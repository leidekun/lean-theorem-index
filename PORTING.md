# 移植 Google `formal-papers` 到另一个 Lean 仓库：实测记录

**结论先说**：78 个文件搬过去，**73 个原样编译通过**，**1 个需要改 2 行**，5 个被它阻塞。**约 1/40 的文件需要一行级补丁。**

---

## 前提：版本必须一致

| | Lean | Mathlib |
|---|---|---|
| `formal-papers` | `v4.36.0` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `goldbach-proofs` 的 `lean/` | `v4.36.0` | 同上 |

**完全一致才能搬。** 不一致的话，先看差几个 Mathlib commit，再决定是改代码还是改环境。

**还要注意 `formal-papers` 的外部依赖**：`TauCeti`（`github.com/TauCetiProject/TauCeti`，rev `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`）和 `cslib`。目标仓库如果没有，用到它们的模块要一并 vendor。

---

## 四步流程

### 1. 算闭包

```bash
python import_closure.py <起始模块>
```

**坑 1**：`formal-papers` 大量使用 `public import`。只匹配 `^import` 会漏掉一半依赖。正则该写 `^(?:public\s+)?import\s+(\S+)`。

**坑 2**：闭包常常跨两个库（`PaperLib.*` 和 `TauCeti.*`），需要多根目录查找。

**例子**：`PaperLib.Combinatorics.PointPlaneIncidence.RudnevProof` 的闭包 =
19 个 `PointPlaneIncidence` 文件 + 3 个其他 `PaperLib` 模块 + **14 个 `TauCeti` 模块**
= **78 个文件、1,880,537 B（1.79 MiB）**。

### 2. 复制成独立子树，只改 `import` 前缀

```python
# 把  PaperLib.Foo  ->  Port.PaperLib.Foo
#       TauCeti.Foo  ->  Port.TauCeti.Foo
IMPORT = re.compile(r"^((?:public\s+)?import\s+)(\S+)", re.MULTILINE)
```

**命名空间和文件内容一律不动**——这样所有交叉引用继续解析。

### 3. 编译

```bash
export PATH="$HOME/.elan/bin:$PATH"          # lake 通常不在这
LP=$(lake env printenv LEAN_PATH | tail -1)  # 取一次，别每个文件都调 lake
export LEAN_PATH="$REPO_ROOT:$LP"            # 仓库根必须在里面
lean -o Foo.olean Foo.lean                   # 必须给 -o，否则不生成 olean
```

**坑 3**：`lean foo.lean` **不生成 `.olean`**。必须 `lean -o foo.olean foo.lean`。

**坑 4**：`lake env` 的 `LEAN_PATH` **不含仓库根**，所以 `import Port.Foo` 会报
`unknown module prefix 'Port'`。要自己 prepend。

**坑 5**：`lake env` 每次都会检查各 package 的 git 状态并打印 `repository has local changes` 警告，把真错误挤掉。**用 `lake env printenv LEAN_PATH` 取一次环境，之后直接调 `lean`。**

**坑 6**：拓扑排序容易错（尤其是跨库的多根依赖）。**不要相信一次排序**——改成迭代扫描：每轮只编译还没有 `.olean` 的文件，直到不再有进展。实测 8 轮收敛：44 → 49 → 52 → 57 → 63 → 68 → 69 → 71 → 73。

**坑 7（最费时间）**：从 Windows 传文件过去，`build_order.txt` 会是 CRLF，文件名末尾带 `\r`，Lean 报 `no such file or directory`。**加 `sed -i 's/\r$//'`**。

### 4. 分类失败原因

编译失败时要区分两类，否则会被"假失败"误导：

| 报错 | 含义 | 处理 |
|---|---|---|
| `object file '...olean' ... does not exist` | **依赖还没编好**，假失败 | 下一轮会好 |
| 其他 | **真实的代码不兼容** | 需要改 |

---

## 实测结果

```
78 个文件
73 OK（零错误、零 sorry）
 1 真错误：BivariateShift.lean（2 处）
 5 被它阻塞（含 RudnevProof.lean 本身）
```

### 那 2 处错误

**(a) `Subtype.val` 与 `Submodule.coe_zero` 的化简没触发**

```lean
-- 原代码
exact ⟨⟨f, hf⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩

-- 报错
-- congrArg Subtype.val h0 : ↑⟨f, hf⟩ = ↑0
-- 但期望 : f = 0
```

两边**定义上相等**，但字面不同，`show` / `by simpa` 都试过，`⟨...⟩` 的类型推断会先卡住。**正确改法是先把目标类型显式化**（`refine ⟨⟨f, hf⟩, ?_⟩` 再 `intro h0`），或者在 `simp` 集合里加 `Submodule.coe_zero`。**这不是数学差异，是 `simp` 集合差异。**

**(b) 心跳超时**

```
(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached
(deterministic) timeout at `«tactic execution»`, maximum number of heartbeats (200000) has been reached
```

`omega` 或 `whnf` 在默认 20 万次心跳内跑不完。**加 `set_option maxHeartbeats 1000000`（可放在文件顶部作全局设置）。**

---

## 移植到"提交"还要注意

如果你的目标仓库有**文件数上限**（例如 `goldbach-proofs` 是"主文件 2 MiB + 最多 64 个辅助文件 / 共 8 MiB"），那么：

- 上面 78 个文件 **超过 64**，需要把若干小文件**合并**（合并时保留命名空间、把跨文件 `import` 改成同文件引用）。
- 1.79 MiB **远低于 8 MiB**，大小不是问题。

---

## 一句话

> **版本对上 ⇒ 搬运成本主要是环境配置，不是数学。**
> **真正的成本在"陈述适配"（比如射影空间 → 仿射空间）和"缺失定理"，那两件事索引帮不上忙。**

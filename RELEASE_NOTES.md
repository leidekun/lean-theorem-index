# v1 — 5,492,694 Lean 4 declarations, with provenance

四个索引文件，覆盖四个机器已验证的形式化语料。每一行都带 `repo` / `commit` / `path` / `line`，可以直接拼出源码地址：

```
https://raw.githubusercontent.com/<repo>/<commit>/<path>
```

## 文件

| 文件 | 解压后 | 条数 | 来源 | 固定版本 |
|---|---:|---:|---|---|
| `index_formalpapers.jsonl.gz` | 1.81 GB | 4,584,229 | [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) 的 `PaperLib` | `main` |
| `index_conjectures.jsonl.gz` | 185 MB | 553,277 | [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) 的 `lean/Conjectures` | `fb471cd6` |
| `index_mathlib.jsonl.gz` | 84 MB | 242,758 | [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `index_migrated.jsonl.gz` | 45 MB | 112,430 | 同一 `goldbach-proofs` 的 `lean/Migrated` | `fb471cd6` |

**压缩后共 210 MB。** 不需要手动解压 —— `search_index.py` 直接读 `.gz`。

## 版本一致性（重要）

`formal-papers` 与 `goldbach-proofs` 都钉在 **Lean `v4.36.0` + Mathlib `fc4f59e5`**。两边的代码可以互相搬运；实测 78 个文件里 73 个原样编译通过（细节见仓库里的 `PORTING.md`）。

## 用法

```bash
curl -LO https://github.com/leidekun/lean-theorem-index/releases/download/v1/index_mathlib.jsonl.gz
python search_index.py polya_vinogradov --sig
```

## 里面有什么（举几个已确认的）

- **Burgess 全系列**：`PaperLib/NumberTheory/LFunctions/BurgessPrimeBound.lean`（一般 `r`、含 `ε`、含 `log` 版本，12 条定理）
- **Pólya–Vinogradov**：`IsPrimitive.norm_sum_Ioc_le_polyaVinogradov`，以及 `goldbach-proofs` 里 19 处
- **Rudnev 关联界完整证明**：`PaperLib/Combinatorics/PointPlaneIncidence/RudnevProof.lean`
- **Stepanov 方法**：`goldbach-proofs` 里 6 个文件
- **Kloosterman–Weil**：395 条，`Conjectures/SieveParity/KloostermanGeneralWeilBound.lean`（225 KB）
- **Gallagher–Sobolev**、**Baker–Harman–Pintz**、**Montgomery 算术大筛**、**圆法机器**

## 里面没有的（全量搜索确认为 0）

Ford 乘法表渐近、Deshouillers–Iwaniec / Kuznetsov 谱大筛、三次特征和的 log 节省（Granville–Soundararajan 型）。

## 局限

1. **只索引声明头**，不含证明体。要确认某条不是 `sorry`，需打开文件或用 `#print axioms`。
2. **正则可捕获的声明有限**，匿名实例等可能漏。
3. **`mathlib4` 部分只有 24 万条**，是源码里能被稳定捕获的声明头，不是完整 Mathlib。
4. **索引会过期**，仓库更新后需重建。

## 复现

见仓库里的 `build_lean_index.py` / `add_provenance.py`。84,003 个文件、12 核，约 7 分钟。

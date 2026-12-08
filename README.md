# lean-theorem-index

**一份可搜索的 Lean 4 定理索引，覆盖约 550 万条声明。**

给 Lean 做题的人（和他们的 agent）用：先查"这个引理有没有人证过、在哪里"，再按 `repo` + `path` 把源码拉下来直接用。

**An index of ~5.5M Lean 4 declarations from four machine-checked corpora, with repository provenance on every row so the source can be fetched directly.**

---

## 为什么需要它

做形式化证明时，最大的浪费是**重复造轮子**：花两天证完一个引理，才发现某个仓库里早就有。

这个索引把"某个定理存不存在"变成一条命令。它**只回答存在性**——不判断"够不够用"，那仍然要靠人。

---

## 覆盖范围

| 索引文件 | 来源 | 声明数 | 固定版本 |
|---|---|---:|---|
| `index_conjectures.jsonl` | [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) 的 `lean/Conjectures` | **553,277** | `fb471cd6` |
| `index_migrated.jsonl` | 同一仓库的 `lean/Migrated`（外部迁移库，含 RH/GRH 形式化） | **112,430** | `fb471cd6` |
| `index_mathlib.jsonl` | [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) | **242,758** | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `index_fp_full.jsonl` | [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) 的 `PaperLib` | **4,584,229** | `main` |
| **合计** | | **5,492,694** | |

**版本一致性**：`goldbach-proofs` 的 `lean/` 与 `formal-papers` 都钉在 **Lean `v4.36.0` + Mathlib `fc4f59e5`**。这意味着两边的代码可以互相搬运（实测见下）。

**`Mathlib` 只索引了 `.lean` 源码里的声明头，不是完整 Mathlib**：Mathlib 有约 170 万条声明，这里的 24 万是**声明头能被正则稳定捕获**的部分，够用于检索。

---

## 每条记录长什么样

```json
{
  "repo": "google-deepmind/formal-papers",
  "commit": "main",
  "path": "PaperLib/NumberTheory/Analytic/LargeSieve/Basic.lean",
  "line": 361,
  "kind": "theorem",
  "name": "gallagher_sobolev_fourier",
  "sig": "theorem gallagher_sobolev_fourier {ι : Type*} [Fintype ι] {δ : ℝ} ...",
  "label": "fp-full"
}
```

- `kind`：`theorem` / `lemma` / `def` / `abbrev` / `structure` / `class` / `instance`
- `sig`：声明头部（名字 + 到第一个 `:=` 或 `where` 之前的类型），压缩空白，≤ 400 字符
- **`repo` + `commit` + `path` + `line` 让你能直接取源码**：

```
https://raw.githubusercontent.com/<repo>/<commit>/<path>
```

---

## 用法

### 1. 下载

从 [Releases](https://github.com/leidekun/lean-theorem-index/releases) 取需要的文件（按来源拆开，通常只需要一个）：

```bash
curl -LO https://github.com/leidekun/lean-theorem-index/releases/download/v1/index_mathlib.jsonl.gz
```

**不需要手动解压** —— 搜索脚本会直接读 `.gz`。

### 2. 查

```bash
python search_index.py polya_vinogradov --sig
python search_index.py "burgess|characterSum" --limit 50
python search_index.py kloosterman --label conjectures --files-only
python search_index.py "large_sieve" --all       # 全量扫描（慢）
```

| 选项 | 作用 |
|---|---|
| `--sig` | 打印声明头部（**推荐**，能直接看类型） |
| `--label` | 只查某个来源（`conjectures` / `migrated` / `mathlib` / `fp-full`） |
| `--limit N` | 最多显示 N 条（默认 40） |
| `--kind theorem` | 只要定理/引理，不要 `def`/`instance` |
| `--files-only` | 只列文件，看"这个话题在哪些文件里" |
| `--all` | 扫完整个索引（默认命中足够多就提前停） |

### 3. 取源码

```bash
# 查到
#   fp-full  theorem gallagher_sobolev_fourier
#   google-deepmind/formal-papers@main:PaperLib/NumberTheory/Analytic/LargeSieve/Basic.lean:361
curl -sL https://raw.githubusercontent.com/google-deepmind/formal-papers/main/PaperLib/NumberTheory/Analytic/LargeSieve/Basic.lean | sed -n '355,400p'
```

---

## 实测有用的几个查询

| 查什么 | 命中 |
|---|---|
| `kloosterman` | **395 条**，33 个文件（最大：`Conjectures/SieveParity/KloostermanGeneralWeilBound.lean`，225 KB） |
| `polya_vinogradov` | **19 条**（`goldbach-proofs`），另 `formal-papers` 有无条件版 `IsPrimitive.norm_sum_Ioc_le_polyaVinogradov` |
| **`le_burgess`** | **`formal-papers@PaperLib/NumberTheory/LFunctions/BurgessPrimeBound.lean` 有整套 Burgess 界**：一般 `r`、含 `ε`、含 `log` 版本，共 12 条定理 |
| `large_sieve` | **74 条**，39 个文件 |
| `gallagher` | `gallagher_sobolev_fourier`（`formal-papers`） |
| `stepanov` | **6 个文件**的完整 Stepanov 方法（Burgess 界的核心机器） |
| `rudnev` | `rudnev_point_plane_incidence_orthogonal`（`formal-papers`，完整证明） |

**明确没有的**（全量 5.49M 条下搜索确认为 0）：Ford 乘法表渐近、Deshouillers–Iwaniec / Kuznetsov 谱大筛、三次特征和的 log 节省（Granville–Soundararajan 型）。

---

## 移植可行性的实测数据

我做过一次真实移植：把 `formal-papers` 的 `RudnevProof` 及其全部依赖（**78 个文件、1.79 MiB**）搬到一个钉在同一版本但**没有装 `TauCeti`** 的环境里编译。

```
78 个文件
73 个原样编译通过（零错误、零 sorry）
 1 个需要改 2 行（Subtype.val 化简 + maxHeartbeats）
 5 个被上述文件阻塞
```

**结论：约 1/40 的文件需要一行级补丁。** 细节与命令见 [PORTING.md](PORTING.md)。

---

## 重建

```bash
# 1. 抓索引
python build_lean_index.py --root <某个 Lean 源码目录> --out index_X.jsonl --label X --jobs 12

# 2. 加来源（改 add_provenance.py 里的 MAPPINGS）
python add_provenance.py index_X.jsonl prov_X.jsonl

# 3. 压缩（可选）
python -c "import gzip,shutil; shutil.copyfileobj(open('prov_X.jsonl','rb'), gzip.open('index_X.jsonl.gz','wb',9))"
```

`build_lean_index.py` 是纯标准库、多进程、约 2,000 文件/分钟（12 核）。84,003 个文件用了约 7 分钟。

---

## 局限（请务必读）

1. **只索引声明头，不含证明体。** 看到 `theorem foo : ...` 只说明它存在；要确认它**已证**（不是 `sorry`），得打开文件，或用 `#print axioms`。
2. **正则能捕获的声明有限。** 匿名实例、`example`、`#check` 后面的东西、以及被 `section`/`where` 特殊排版的声明可能漏掉。
3. **索引会过期。** 仓库一更新就得重建（尤其是 `Conjectures`）。
4. **它回答"有没有"，不回答"够不够"。** 题目需要的定理可能只差一个常数、也可能差整个假设——这必须人（或 agent）读题判断。把"覆盖率"当成可证明性是错的。
5. **`Mathlib` 部分只覆盖源码里正则能认出的声明头**，不完整。

---

## 许可

索引数据本身是各上游仓库的派生物，遵循其原始许可：Mathlib 为 Apache 2.0，`goldbach-proofs` 与 `formal-papers` 见各自仓库。脚本为 MIT。

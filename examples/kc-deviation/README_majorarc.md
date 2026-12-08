# `L-goldbach-kc-deviation-major-arc-model-l2` — COMPILED

**结论：证出来了。文件 `KcDeviationMajorArcModelL2.lean` 编译通过，无 `sorry`、无 `axiom`、
无 `native_decide`、无 `opaque`、无 `admit`；`#print axioms` 只剩标准三条
`[propext, Classical.choice, Quot.sound]`。**

## 定理（冻结题面，逐字未改）

文件名/常量名：`Conjectures.Goldbach.KcDeviationMajorArcModelL2`

```
∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ), 3 ≤ N →
  let Q := 1.9 * Real.sqrt N
  let w := fun u : ℝ => ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))
  let J := fun x : ℝ => ∑ v ∈ Finset.Icc 1 (Nat.floor Q),
      ∑ a ∈ (Finset.range v).filter (fun a => Nat.Coprime a v),
        if ∃ k : ℤ, |x - a/v - k| ≤ 1/(2 v Q) then μ(v)/(φ(v) w(x - a/v)) else 0
  (∫ x in (0:ℝ)..1, ‖J x‖ ^ 2) ≤ C * N * Real.log (3 * N)
```

取 **`C = Real.exp (Real.pi ^ 2)`**（约 19355，足够大即可，题目只要"存在"）。

文件里的题面与被冻结的 JSON 题面 **逐字节相同**（509 字符，已用脚本核对）。

## 证明在干什么（大白话）

把 `J` 看成"很多小山峰"叠起来：每个分数 `a/v` 附近有一座弧状的小峰。

1. **不同的峰互不重叠。** 两座峰的中心是分母为 `v`、`v'` 的两个不同既约分数，
   它们到最近整数的距离至少 `1/(v v')`（整数交叉相乘不为零）；而两座峰的半宽之和
   `1/(2vQ)+1/(2v'Q) < 1/(v v')`，因为 `v+v' < 2Q`。所以每一点至多落在一座峰里。
   于是 `|J|²` 在每一点等于各条峰贡献的平方和（没有交叉项）。
2. **单条峰的 L² 贡献 ≤ (1/φ(v)²)·N/2。** 峰顶高度是 `1/(φ(v)|w(u)|)`，而
   `|w(u)|⁻² = 1/((1/N)²+(2πu)²)` 在整个实轴上的积分恰好是 `N/2`
   （原函数是 `(N/2π)·arctan(2πNu)`；这里直接用 Mathlib 的
   `integral_inv_sq_add_sq` + `intervalIntegral.integral_comp_mul_add` 算出来）。
3. **每个 `v` 有 φ(v) 条峰**（模 v 的既约剩余系个数 = `Nat.totient v`），
   乘起来总和 ≤ `(N/2)·Σ_{v≤Q} 1/φ(v)`。
4. **Σ_{v≤X} 1/φ(v) ≤ e^{π²}(1+log X)。** 这是初等的 Euler 乘积估计：
   `1/φ(v) ≤ v/φ(v)² = (1/v)∏_{p|v}(1-1/p)^{-2}`，把每个因子放大成 `1+6/p`，
   再用"所有既约分解 = 全集 Euler 乘积 ≤ exp(Σ 6/p²) ≤ exp(6)"的办法求和。
   （平台仓库里已有同款定理 `Conjectures.Goldbach.PacketTotientHarmonicBudget`；
   为了不依赖任何社区模块，本文件把它的证明**原样内嵌**进来了，只留 `import Mathlib`。）
5. **收尾：** `Q = 1.9√N ≤ 3N`，且 `log(3N) ≥ 1`，所以
   `(1+log⌊Q⌋)/2 ≤ log(3N)`；于是 `(N/2)·e^{π²}(1+log⌊Q⌋) ≤ e^{π²}·N·log(3N)`。

不需要任何解析数论的深结果（不需要 Mertens 定理、不需要 GRH），全程初等。

## 验证证据（服务器 `sonmi-office`，Lean v4.36.0，Mathlib `fc4f59e5`）

编译方法（与平台环境一致）：

```bash
cd "$HOME/Mathematics for Leidekun/lean"
LP=$(lake env printenv LEAN_PATH | tail -1)
export LEAN_PATH="$L:$LP"          # 只加 Mathlib 的路径，不含任何自定义目录
lean -o MajorArcL2/KcDevFinal.olean MajorArcL2/KcDevFinal.lean
```

结果：

```
0 errors, 0 sorry warnings   （编译耗时约 52 s）
'Conjectures.Goldbach.KcDeviationMajorArcModelL2'
  depends on axioms: [propext, Classical.choice, Quot.sound]
forbidden tokens (sorry/axiom/native_decide/opaque/admit): 0
行数: 865 行, 字节: 39,692
import: 只有 `import Mathlib`（0 个社区模块；社区依赖闭包 = 0 个文件）
```

另外在一个**隔离目录**（LEAN_PATH 只含 Mathlib + 平台仓库根）重新编译同一文件，
同样 0 error，确认没有依赖任何本地影子模块。

## 文件

- `KcDeviationMajorArcModelL2.lean` — **交付物**：自包含的完整证明（只有 `import Mathlib`）。
- `dev/` — 开发过程留档：分块草稿 `Chunk1.lean` / `Main.lean`、两个辅助引理的来源文件
  `SubA.lean`（核函数积分，与最终版同路线）与 `SubB.lean`（弧分离，最终版采用其证明）、
  补丁脚本、合并脚本、题面核对脚本等。

## 注意事项 / 已知限制

1. 证明里保留了 `set_option maxHeartbeats 1000000`：这一版 Mathlib 把 `ℝ`
   实现成 Cauchy 序列完备化的 wrapper，个别定义相等性检查很贵，默认 20 万
   heartbeat 会在 `Continuous` 相关声明上超时；提高上限后一切正常（不是跳过证明）。
2. `set_option linter.unusedVariables false` 只为消掉"多余假设"警告（题面规定的参数
   一个都不能删，所以只能关 linter）；不影响正确性。
3. 题面本身把 `w` 的自变量写成 `x - a/v`（未取模 1），所以边界上的绕回弧贡献比论文
   的周期模型更小，我们的上界依然成立（甚至更松）；数值上 N=10、50、200、1000 时
   真值/N·log(3N) 约 0.30–0.34，与 `C = e^{π²}` 的上界相容。
4. **没有在平台上认领/提交任何东西**（按要求）。

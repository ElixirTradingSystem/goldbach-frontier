import Mathlib

/-
B1 §1–§2：相位函数与**积分 = 碰撞计数**。

* §1：`e(kα) := exp(2πi·k·α)` 的性质与正交性 `∫₀¹ e(kα) dα = δ_{k,0}`。
* §2：`E₄(P,A) := ∫₀¹ ‖Σ_{a∈A} e(αP(a))‖⁸ dα` 精确等于 `A⁴ × A⁴` 中 `P`-和相等的对数。

本文件自包含（只 `import Mathlib`），可以单独编译。

§2 证明路线（完全初等）：
1. `‖z‖⁸ = ((z z̄)⁴).re`；
2. 用 `Finset.sum_pow'` 把 `(Σ_a e(k_aα))⁴` 展开为 `Fintype.piFinset = tupleSet A` 上的和；
3. `efun_conj` 给出共轭幂的展开；相乘得 `Σ_{u,v} e((sval u - sval v)α)`；
4. 逐项积分（正交性）；
5. 求和还原为 `(E4set).card`。
-/


namespace B1

open Finset
open scoped ComplexConjugate

noncomputable section

/-! ## §1 相位函数 -/

/-- 相位 `e(kα) = exp(2πi·k·α)`（`k : ℤ`，`α : ℝ`）。 -/
def efun (k : ℤ) (α : ℝ) : ℂ :=
  Complex.exp ((α : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)))

@[simp]
lemma efun_zero (α : ℝ) : efun 0 α = 1 := by
  simp [efun]

@[simp]
lemma efun_at_zero (k : ℤ) : efun k 0 = 1 := by
  simp [efun]

@[simp]
lemma efun_at_one (k : ℤ) : efun k 1 = 1 := by
  have h : efun k 1 = Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by simp [efun]
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- 相位的指数实部为零。 -/
lemma efun_arg_re (k : ℤ) (α : ℝ) :
    ((α : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))).re = 0 := by
  simp [Complex.mul_re, Complex.mul_im]

/-- 相位落在单位圆上。 -/
lemma efun_norm (k : ℤ) (α : ℝ) : ‖efun k α‖ = 1 := by
  rw [efun, Complex.norm_exp, efun_arg_re, Real.exp_zero]

/-- 把指数写成「实参数 × I」的标准形。 -/
lemma efun_arg_eq (k : ℤ) (α : ℝ) :
    (α : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
      = ((α * (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

/-- 共轭把相位变成反向相位。 -/
lemma efun_conj (k : ℤ) (α : ℝ) : conj (efun k α) = efun (-k) α := by
  simp only [efun]
  rw [efun_arg_eq k α, efun_arg_eq (-k) α, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- 相位对 `α` 连续。 -/
lemma continuous_efun (k : ℤ) : Continuous (efun k) := by
  unfold efun
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

/-- 相位的可乘性。 -/
lemma efun_add (k l : ℤ) (α : ℝ) : efun (k + l) α = efun k α * efun l α := by
  simp only [efun, Int.cast_add, add_mul, mul_add]
  rw [Complex.exp_add]

/-- 有限和的相位等于相位之积。 -/
lemma efun_sum {n : ℕ} (f : Fin n → ℤ) (α : ℝ) :
    efun (∑ i, f i) α = ∏ i, efun (f i) α := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ, efun_add, ih]

/-- **正交性**：`∫₀¹ e(kα) dα` 在 `k = 0` 时为 `1`，在 `k ≠ 0` 时为 `0`。 -/
theorem integral_efun (k : ℤ) :
    ∫ α in (0 : ℝ)..1, efun k α = if k = 0 then (1 : ℂ) else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [if_neg hk]
    set c : ℂ := (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) with hcdef
    have hc : c ≠ 0 := by
      rw [hcdef]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hk)
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun α : ℝ => efun k α / c) (efun k x) x := by
      intro x _
      have hlin : HasDerivAt (fun β : ℝ => (β : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
      have hexp : HasDerivAt (fun β : ℝ => efun k β) (efun k x * c) x := by
        have := (hlin.mul_const c).cexp
        simpa only [efun, hcdef, one_mul] using this
      have h2 := hexp.div_const c
      refine h2.congr_deriv ?_
      exact mul_div_cancel_right₀ _ hc
    have hint : IntervalIntegrable (fun α : ℝ => efun k α) MeasureTheory.volume 0 1 :=
      (continuous_efun k).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [efun_at_one, efun_at_zero]
    ring

/-! ## §2.0 冻结定义（与 v3/divbound/E4Final 一致） -/

/-- 4 元组的 `P`-和。 -/
abbrev sval4 (P : Polynomial ℤ) (u : Fin 4 → ℕ) : ℤ :=
  ∑ i : Fin 4, Polynomial.eval ((u i : ℕ) : ℤ) P

/-- 4 元组的取值集合 `A⁴`。 -/
abbrev tupleSet (A : Finset ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => A)

/-- **碰撞集**：`A⁴ × A⁴` 中 `P`-和相等的对。 -/
abbrev E4set (P : Polynomial ℤ) (A : Finset ℕ) : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  ((tupleSet A) ×ˢ (tupleSet A)).filter (fun z => sval4 P z.1 = sval4 P z.2)

/-- 指数和 `S_{P,A}(α) = Σ_{a∈A} e(αP(a))`。 -/
def Ssum (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) : ℂ :=
  ∑ a ∈ A, efun (P.eval (a : ℤ)) α

/-- **B1 的 `E₄`**：`∫₀¹ ‖S_{P,A}(α)‖⁸ dα`。 -/
def E4 (P : Polynomial ℤ) (A : Finset ℕ) : ℝ :=
  ∫ α in (0 : ℝ)..1, ‖Ssum P A α‖ ^ 8

/-! ## §2.1 模长的八次方化为复代数式 -/

/-- `‖z‖⁸`（作为复数）等于 `(z z̄)⁴`。 -/
lemma ofReal_norm_pow_eight (z : ℂ) : (((‖z‖ : ℝ) ^ 8 : ℝ) : ℂ) = (z * conj z) ^ 4 := by
  have h2 : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_pow]
  rw [show ((‖z‖ : ℝ) : ℂ) ^ 8 = (((‖z‖ : ℝ) : ℂ) ^ 2) ^ 4 from by ring]
  rw [h2]

/-! ## §2.2 四次幂的展开 -/

/-- `S⁴` 展开为 `tupleSet` 上的和。 -/
lemma pow_four_eq (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) :
    (Ssum P A α) ^ 4 = ∑ u ∈ tupleSet A, efun (sval4 P u) α := by
  simp only [Ssum]
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← efun_sum]

/-- 共轭的 `S`。 -/
lemma conj_Ssum (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) :
    conj (Ssum P A α) = ∑ a ∈ A, efun (-(P.eval (a : ℤ))) α := by
  simp only [Ssum]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun a _ => efun_conj (P.eval (a : ℤ)) α)

/-- 共轭 `S` 的四次幂展开。 -/
lemma conj_pow_four_eq (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) :
    (conj (Ssum P A α)) ^ 4 = ∑ v ∈ tupleSet A, efun (-(sval4 P v)) α := by
  rw [conj_Ssum, Finset.sum_pow']
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← efun_sum]
  congr 1
  simp only [sval4, Finset.sum_neg_distrib]

/-- **关键展开**：`(S S̄)⁴ = Σ_{u,v} e((sval u - sval v)α)`。 -/
lemma key_expansion (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) :
    (Ssum P A α * conj (Ssum P A α)) ^ 4
      = ∑ u ∈ tupleSet A, ∑ v ∈ tupleSet A, efun (sval4 P u - sval4 P v) α := by
  rw [mul_pow, pow_four_eq, conj_pow_four_eq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  rw [← efun_add, sub_eq_add_neg]

/-! ## §2.3 逐项积分 -/

/-- 单层：相位有限和的积分（同时给出可积性）。 -/
lemma integral_sum_efun_aux {ι : Type*} (a b : ℝ) (g : ι → ℤ) (s : Finset ι) :
    IntervalIntegrable (fun α => ∑ u ∈ s, efun (g u) α) MeasureTheory.volume a b ∧
      ∫ α in a..b, (∑ u ∈ s, efun (g u) α) = ∑ u ∈ s, ∫ α in a..b, efun (g u) α := by
  classical
  refine Finset.induction_on s ?_ ?_
  · constructor
    · simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ)).intervalIntegrable a b
    · simp
  · intro c s hc ih
    have h1 : IntervalIntegrable (fun α => efun (g c) α) MeasureTheory.volume a b :=
      (continuous_efun (g c)).intervalIntegrable a b
    constructor
    · simpa only [Finset.sum_insert hc] using h1.add ih.1
    · simp only [Finset.sum_insert hc]
      rw [intervalIntegral.integral_add h1 ih.1, ih.2]

/-- 有限个相位的积分等于积分之和。 -/
lemma integral_sum_efun {ι : Type*} (a b : ℝ) (s : Finset ι) (g : ι → ℤ) :
    ∫ α in a..b, (∑ u ∈ s, efun (g u) α) = ∑ u ∈ s, ∫ α in a..b, efun (g u) α :=
  (integral_sum_efun_aux a b g s).2

/-- 双层：相位二重有限和的积分（同时给出可积性）。 -/
lemma integral_sum_sum_efun_aux {ι κ : Type*} (a b : ℝ) (g : ι → κ → ℤ)
    (s : Finset ι) (t : Finset κ) :
    IntervalIntegrable (fun α => ∑ u ∈ s, ∑ v ∈ t, efun (g u v) α) MeasureTheory.volume a b ∧
      ∫ α in a..b, (∑ u ∈ s, ∑ v ∈ t, efun (g u v) α)
        = ∑ u ∈ s, ∑ v ∈ t, ∫ α in a..b, efun (g u v) α := by
  classical
  refine Finset.induction_on s ?_ ?_
  · constructor
    · simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ)).intervalIntegrable a b
    · simp
  · intro c s hc ih
    have h1 : IntervalIntegrable (fun α => ∑ v ∈ t, efun (g c v) α) MeasureTheory.volume a b :=
      (integral_sum_efun_aux a b (g c) t).1
    constructor
    · simpa only [Finset.sum_insert hc] using h1.add ih.1
    · simp only [Finset.sum_insert hc]
      rw [intervalIntegral.integral_add h1 ih.1, ih.2, integral_sum_efun]

/-- 相位二重有限和的积分等于积分之和。 -/
lemma integral_sum_sum_efun {ι κ : Type*} (a b : ℝ) (s : Finset ι) (t : Finset κ)
    (g : ι → κ → ℤ) :
    ∫ α in a..b, (∑ u ∈ s, ∑ v ∈ t, efun (g u v) α)
      = ∑ u ∈ s, ∑ v ∈ t, ∫ α in a..b, efun (g u v) α :=
  (integral_sum_sum_efun_aux a b g s t).2

/-- 双重指示和 = 碰撞集基数（对任意 `AddCommMonoidWithOne` 成立）。 -/
lemma card_eq_double_sum {R : Type*} [AddCommMonoidWithOne R] (P : Polynomial ℤ)
    (A : Finset ℕ) :
    ((E4set P A).card : R)
      = ∑ u ∈ tupleSet A, ∑ v ∈ tupleSet A, (if sval4 P u = sval4 P v then (1 : R) else 0) := by
  simp only [E4set]
  rw [Finset.natCast_card_filter, Finset.sum_product]

/-- **积分恒等式**：`∫₀¹ (S S̄)⁴ = #(E4set)`。 -/
theorem integral_key (P : Polynomial ℤ) (A : Finset ℕ) :
    ∫ α in (0 : ℝ)..1, (Ssum P A α * conj (Ssum P A α)) ^ 4 = ((E4set P A).card : ℂ) := by
  have hexp : (∫ α in (0 : ℝ)..1, (Ssum P A α * conj (Ssum P A α)) ^ 4)
      = ∑ u ∈ tupleSet A, ∑ v ∈ tupleSet A,
          ∫ α in (0 : ℝ)..1, efun (sval4 P u - sval4 P v) α := by
    simp_rw [key_expansion]
    exact integral_sum_sum_efun (0 : ℝ) 1 (tupleSet A) (tupleSet A)
      (fun u v => sval4 P u - sval4 P v)
  have hsimp : (∑ u ∈ tupleSet A, ∑ v ∈ tupleSet A,
        ∫ α in (0 : ℝ)..1, efun (sval4 P u - sval4 P v) α)
      = ∑ u ∈ tupleSet A, ∑ v ∈ tupleSet A,
          (if sval4 P u = sval4 P v then (1 : ℂ) else 0) := by
    simp only [integral_efun, sub_eq_zero]
  rw [hexp, hsimp]
  exact (card_eq_double_sum (R := ℂ) (P := P) (A := A)).symm

/-- **§2 主定理**：积分定义的 `E₄` 等于碰撞计数。 -/
theorem E4_eq_card (P : Polynomial ℤ) (A : Finset ℕ) :
    E4 P A = ((E4set P A).card : ℝ) := by
  have hpoint : ∀ α : ℝ,
      (((‖Ssum P A α‖ : ℝ) ^ 8 : ℝ) : ℂ) = (Ssum P A α * conj (Ssum P A α)) ^ 4 :=
    fun α => ofReal_norm_pow_eight (Ssum P A α)
  have hcast : (((∫ α in (0 : ℝ)..1, ‖Ssum P A α‖ ^ 8 : ℝ)) : ℂ)
      = ∫ α in (0 : ℝ)..1, (Ssum P A α * conj (Ssum P A α)) ^ 4 := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr (fun α _ => hpoint α)
  have hmain : (((∫ α in (0 : ℝ)..1, ‖Ssum P A α‖ ^ 8 : ℝ)) : ℂ)
      = ((E4set P A).card : ℂ) := by
    rw [hcast, integral_key P A]
  have hre := congrArg Complex.re hmain
  have hfin : (∫ α in (0 : ℝ)..1, ‖Ssum P A α‖ ^ 8 : ℝ) = ((E4set P A).card : ℝ) := by
    simpa using hre
  show (∫ α in (0 : ℝ)..1, ‖Ssum P A α‖ ^ 8 : ℝ) = ((E4set P A).card : ℝ)
  exact hfin

end

end B1

/-!
# DL1：差分层分解的定义与桥接

本层给出全部对象（`H_s`、`G`、`H`、`d_U`）的定义，并证明两条桥：
* `Ssum_mul_conj_eq_sum_Hlayer`：`|K_A(t)|² = Σ_{s ∈ A-A} H_s(t)`；
* `Gpart_add_Hpart`：`G + H = |K_A|²`。
-/

namespace DiffLayer

open Finset
open scoped ComplexConjugate

noncomputable section

/-- 差集 `A - A`（作为整数的有限子集）。 -/
def diffSet (A : Finset ℕ) : Finset ℤ :=
  (A ×ˢ A).image (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))

/-- 差映射 `(a,b) ↦ a - b`。 -/
def diffMap (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)

/-- 差为 `s` 的有序对全体。 -/
def pairFiber (A : Finset ℕ) (s : ℤ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p = s)

/-- 单项相位 `e(t(P(a)-P(b)))`。 -/
def flatTerm (P : Polynomial ℤ) (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  B1.efun ((P.eval (p.1 : ℤ)) - (P.eval (p.2 : ℤ))) t

/-- 分层核 `H_s(t) = Σ_{a-b=s} e(t(P(a)-P(b)))`。 -/
def Hlayer (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ) (t : ℝ) : ℂ :=
  ∑ p ∈ pairFiber A s, flatTerm P t p

/-- 保留层 `G = Σ_{s∈U} H_s`。 -/
def Gpart (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) : ℂ :=
  ∑ s ∈ U, Hlayer P A s t

/-- 遗漏层 `H = |K_A|² - G`。 -/
def Hpart (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) : ℂ :=
  B1.Ssum P A t * conj (B1.Ssum P A t) - Gpart P A U t

/-- 遗漏对数 `d_U = #{(a,b) ∈ A² : a - b ∉ U}`。 -/
def dU (A : Finset ℕ) (U : Finset ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∉ U)).card

/-! ## §1 按差分组：fiber 求和的一般形式 -/

/-- 内层：对 `T` 求和，只有 `j = c` 一项非零。 -/
lemma sum_ite_eq_int (T : Finset ℤ) (c : ℤ) (z : ℂ) :
    (∑ j ∈ T, (if c = j then z else 0)) = if c ∈ T then z else 0 := by
  classical
  by_cases h : c ∈ T
  · rw [if_pos h]
    have h1 := Finset.sum_eq_single (s := T)
      (f := fun j : ℤ => (if c = j then z else 0)) c
      (fun j _ hjc => by rw [if_neg (Ne.symm hjc)])
      (fun hc => absurd h hc)
    simpa using h1
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [if_neg]
    intro hcj
    exact h (hcj ▸ hj)

/-- 按 `g` 的取值分组求和（无「像」假设）。 -/
lemma sum_fiber_filter {ι : Type*} (s : Finset ι) (g : ι → ℤ) (f : ι → ℂ) (T : Finset ℤ) :
    (∑ j ∈ T, ∑ i ∈ s.filter (fun a => g a = j), f i) =
      ∑ i ∈ s.filter (fun a => g a ∈ T), f i := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_ite_eq_int]

/-! ## §2 `H_s` 的桥：`|K_A|² = Σ_{s ∈ A-A} H_s` -/

/-- 双线性展开：`K · conj K = Σ_{a,b ∈ A} e(t(P(a)-P(b)))`（按乘积集）。 -/
lemma Ssum_mul_conj_eq_sum_product (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    B1.Ssum P A t * conj (B1.Ssum P A t) = ∑ p ∈ A ×ˢ A, flatTerm P t p := by
  rw [B1.conj_Ssum, B1.Ssum, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  simp only [flatTerm]
  rw [← B1.efun_add]
  congr 1

/-- **桥定理**：`|K_A(t)|² = Σ_{s ∈ A-A} H_s(t)`。 -/
theorem Ssum_mul_conj_eq_sum_Hlayer (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    B1.Ssum P A t * conj (B1.Ssum P A t) = ∑ s ∈ diffSet A, Hlayer P A s t := by
  classical
  rw [Ssum_mul_conj_eq_sum_product]
  have hmem : ∀ p ∈ A ×ˢ A, diffMap p ∈ diffSet A := fun p hp =>
    Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hfilter : (A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∈ diffSet A) = A ×ˢ A :=
    Finset.filter_true_of_mem hmem
  conv_lhs => rw [← hfilter]
  conv_lhs => rw [← sum_fiber_filter (A ×ˢ A) diffMap (flatTerm P t) (diffSet A)]
  rfl

/-- 不在差集中的 `s` 给出零层。 -/
lemma Hlayer_eq_zero_of_notMem {P : Polynomial ℤ} {A : Finset ℕ} {s : ℤ}
    (hs : s ∉ diffSet A) (t : ℝ) : Hlayer P A s t = 0 := by
  classical
  have hempty : pairFiber A s = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hpA, hps⟩ := Finset.mem_filter.mp hp
    exact hs (hps ▸ Finset.mem_image.mpr ⟨p, hpA, rfl⟩)
  simp [Hlayer, hempty]

/-- `U` 上的层和 = 差集上与 `U` 相交部分上的层和。 -/
lemma sum_U_eq_sum_filter (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    (∑ s ∈ U, Hlayer P A s t)
      = ∑ s ∈ (diffSet A).filter (fun s => s ∈ U), Hlayer P A s t := by
  classical
  have hset : U.filter (fun s => s ∈ diffSet A) = (diffSet A).filter (fun s => s ∈ U) := by
    ext s
    simp only [Finset.mem_filter]
    tauto
  have hkey : ∀ x ∈ U, Hlayer P A x t ≠ 0 → x ∈ diffSet A := by
    intro x _ hne
    by_contra hx
    exact hne (Hlayer_eq_zero_of_notMem hx t)
  rw [← hset]
  exact (Finset.sum_filter_of_ne hkey).symm

/-- 遗漏层按差集分组：`H = Σ_{s ∉ U} H_s`。 -/
theorem Hpart_eq_sum_filter (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    Hpart P A U t = ∑ s ∈ (diffSet A).filter (fun s => s ∉ U), Hlayer P A s t := by
  classical
  have hsplit :
      (∑ s ∈ (diffSet A).filter (fun s => s ∈ U), Hlayer P A s t)
        + (∑ s ∈ (diffSet A).filter (fun s => ¬ s ∈ U), Hlayer P A s t)
        = ∑ s ∈ diffSet A, Hlayer P A s t :=
    Finset.sum_filter_add_sum_filter_not (s := diffSet A) (p := fun s => s ∈ U)
      (f := fun s => Hlayer P A s t)
  have hU := sum_U_eq_sum_filter P A U t
  have hmain : Hpart P A U t
      = ∑ s ∈ (diffSet A).filter (fun s => ¬ s ∈ U), Hlayer P A s t := by
    rw [Hpart, Gpart]
    rw [Ssum_mul_conj_eq_sum_Hlayer P A t, hU]
    rw [← hsplit]
    ring
  exact hmain

/-! ## §3 `G + H = |K_A|²` -/

/-- 逐点分解：`G + H = |K_A|²`。 -/
theorem Gpart_add_Hpart (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    Gpart P A U t + Hpart P A U t = B1.Ssum P A t * conj (B1.Ssum P A t) := by
  rw [Hpart]
  ring

/-- 单位复数：`(‖z‖ : ℂ) ^ 2 = z z̄`。 -/
lemma ofReal_norm_sq (z : ℂ) : (((‖z‖ : ℝ) : ℂ) ^ 2) = z * conj z := by
  rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- 单位复数（实数平方的版本）：`(‖z‖² : ℂ) = z z̄`。 -/
lemma ofReal_sq_norm_sq (z : ℂ) : ((((‖z‖ : ℝ) ^ 2) : ℝ) : ℂ) = z * conj z := by
  rw [Complex.ofReal_pow]
  exact ofReal_norm_sq z

/-- 实数形式的逐点分解。 -/
theorem norm_sq_eq_G_add_H (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    (((‖B1.Ssum P A t‖ : ℝ) ^ 2 : ℝ) : ℂ) = Gpart P A U t + Hpart P A U t := by
  rw [ofReal_sq_norm_sq, Gpart_add_Hpart]

/-- 相位的模长恒为一。 -/
lemma norm_flatTerm (P : Polynomial ℤ) (t : ℝ) (p : ℕ × ℕ) : ‖flatTerm P t p‖ = 1 :=
  B1.efun_norm _ _

/-!
# DL2：保留层的展平与范数界

本层证明：
* `G`、`H` 的展平形式（把 `Σ_{s∈U} H_s` 展平成乘积集上的过滤和）；
* 范数界 `‖K_A‖ ≤ n`、`‖G‖ ≤ n²`；
* 各层函数的连续性（供区间积分使用）；
* 四阶展开不等式 `‖u+v‖⁴ ≤ 8(‖u‖⁴+‖v‖⁴)`；
* **层 2 条件** `Step1Hyp`：`∫|G|⁴ ≤ ∫|G|²|K_A|⁴`（见 REPORT 的说明）。
-/

/-! ## §1 `G`、`H` 的展平 -/

/-- `G` 展平为乘积集上的过滤和。 -/
lemma Gpart_eq_filter_sum (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    Gpart P A U t
      = ∑ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∈ U), flatTerm P t p := by
  classical
  simp only [Gpart, Hlayer, pairFiber]
  rw [sum_fiber_filter (A ×ˢ A) diffMap (flatTerm P t) U]

/-- `H` 展平为乘积集上的过滤和。 -/
lemma Hpart_eq_filter_sum (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    Hpart P A U t
      = ∑ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∉ U), flatTerm P t p := by
  classical
  rw [Hpart_eq_sum_filter]
  simp only [Hlayer, pairFiber]
  rw [sum_fiber_filter (A ×ˢ A) diffMap (flatTerm P t)
    ((diffSet A).filter (fun s => s ∉ U))]
  have hset : (A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∈ (diffSet A).filter (fun s => s ∉ U))
      = (A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∉ U) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpA, hmem⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpA, (Finset.mem_filter.mp hmem).2⟩
    · intro hp
      obtain ⟨hpA, hU⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr
        ⟨hpA, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hpA, rfl⟩, hU⟩⟩
  rw [hset]

/-! ## §2 范数界 -/

/-- `|K_A| ≤ n`。 -/
lemma norm_Ssum_le (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    ‖B1.Ssum P A t‖ ≤ (A.card : ℝ) := by
  calc ‖B1.Ssum P A t‖ ≤ ∑ a ∈ A, ‖B1.efun (P.eval (a : ℤ)) t‖ := norm_sum_le _ _
    _ = ∑ a ∈ A, (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        exact B1.efun_norm _ _
    _ = (A.card : ℝ) := by simp

/-- `|G| ≤ n²`。 -/
lemma norm_Gpart_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    ‖Gpart P A U t‖ ≤ (A.card : ℝ) ^ 2 := by
  rw [Gpart_eq_filter_sum]
  have hterm : ∀ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∈ U), ‖flatTerm P t p‖ = 1 :=
    fun p _ => norm_flatTerm P t p
  calc ‖∑ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∈ U), flatTerm P t p‖
      ≤ ∑ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∈ U), ‖flatTerm P t p‖ :=
        norm_sum_le _ _
    _ = (((A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∈ U)).card : ℝ) := by
        rw [Finset.sum_congr rfl hterm]
        simp
    _ ≤ ((A ×ˢ A).card : ℝ) := by
        have h := Finset.card_filter_le (A ×ˢ A) (fun p : ℕ × ℕ => diffMap p ∈ U)
        exact_mod_cast h
    _ = (A.card : ℝ) ^ 2 := by
        rw [Finset.card_product]
        push_cast
        ring

/-! ## §3 连续性 -/

/-- 有限和的连续性（复值）。 -/
lemma continuous_sum_finset_cplx {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have h1 : Continuous (f a) := h a (Finset.mem_insert_self a s)
      have h2 : Continuous (fun t => ∑ i ∈ s, f i t) :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have h3 : Continuous (fun t => f a t + ∑ i ∈ s, f i t) := h1.add h2
      simpa [Finset.sum_insert ha] using h3

/-- 有限和的连续性（实值）。 -/
lemma continuous_sum_finset_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have h1 : Continuous (f a) := h a (Finset.mem_insert_self a s)
      have h2 : Continuous (fun t => ∑ i ∈ s, f i t) :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have h3 : Continuous (fun t => f a t + ∑ i ∈ s, f i t) := h1.add h2
      simpa [Finset.sum_insert ha] using h3

lemma continuous_flatTerm (P : Polynomial ℤ) (p : ℕ × ℕ) :
    Continuous (fun t => flatTerm P t p) :=
  B1.continuous_efun _

lemma continuous_Hlayer (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ) :
    Continuous (fun t => Hlayer P A s t) := by
  have h := continuous_sum_finset_cplx (pairFiber A s) (fun p t => flatTerm P t p)
    (fun p _ => continuous_flatTerm P p)
  simpa [Hlayer] using h

lemma continuous_Ssum (P : Polynomial ℤ) (A : Finset ℕ) :
    Continuous (fun t => B1.Ssum P A t) := by
  have h := continuous_sum_finset_cplx A (fun a t => B1.efun (P.eval (a : ℤ)) t)
    (fun a _ => B1.continuous_efun _)
  simpa [B1.Ssum] using h

lemma continuous_Gpart (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    Continuous (fun t => Gpart P A U t) := by
  have h := continuous_sum_finset_cplx U (fun s t => Hlayer P A s t)
    (fun s _ => continuous_Hlayer P A s)
  simpa [Gpart] using h

lemma continuous_Hpart (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    Continuous (fun t => Hpart P A U t) := by
  have h : Continuous
      (fun t => B1.Ssum P A t * conj (B1.Ssum P A t) - Gpart P A U t) :=
    ((continuous_Ssum P A).mul (Complex.continuous_conj.comp (continuous_Ssum P A))).sub
      (continuous_Gpart P A U)
  exact h

/-! ## §4 四阶展开 -/

/-- 实数四阶展开 `(a+b)⁴ ≤ 8(a⁴+b⁴)`。 -/
lemma add_pow_four_le_eight (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h5 : (0 : ℝ) ≤ (a + b) ^ 2 := sq_nonneg _
  have h6 : (0 : ℝ) ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg a, sq_nonneg b]
  have h4 : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := by nlinarith [h1, h5, h6]
  have h3 : (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
  nlinarith [h2, h3, h4]

/-- 复数的四阶展开 `‖u+v‖⁴ ≤ 8(‖u‖⁴+‖v‖⁴)`。 -/
lemma norm_add_pow_four_le (u v : ℂ) :
    ‖u + v‖ ^ 4 ≤ 8 * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : (0 : ℝ) ≤ ‖u + v‖ := norm_nonneg _
  have h3 : ‖u + v‖ ^ 4 ≤ (‖u‖ + ‖v‖) ^ 4 := pow_le_pow_left₀ h2 h1 4
  have h4 := add_pow_four_le_eight (‖u‖) (‖v‖) (norm_nonneg _) (norm_nonneg _)
  linarith

/-! ## §5 层 2 条件 -/

/-- **层 2 条件**：`∫₀¹ |G|⁴ ≤ ∫₀¹ |G|²|K_A|⁴`。

逐点版本 `|G| ≤ |K_A|²` 为假（见 REPORT 的反例），故此处以积分形式作为显式条件。 -/
def Step1Hyp (P : Polynomial ℤ) : Prop :=
  ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
    (∫ t in (0 : ℝ)..1, ‖Gpart P A U t‖ ^ 4)
      ≤ ∫ t in (0 : ℝ)..1, ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4

/-!
# DL3：保留层的柯西–施瓦茨归约与除数机器条件

本层证明：
* 逐点柯西–施瓦茨：`|G|² ≤ |U| · Σ_{s∈U} |H_s|²`；
* 加权积分归约：`∫|G|²|K|⁴ ≤ |U| · Σ_{s∈U} ∫|H_s|²|K|⁴`（**完全证明**）；
* 由此 `∫|G|⁴ ≤ |U| · Σ_{s∈U} ∫|H_s|²|K|⁴`（用层 2 条件 `Step1Hyp`）；
* 层 3 条件 `QDSumHyp`（q/D 机器的输出：对 `s ∈ U` 求和的六阶型界）；
* 层 4 的条件形式 `H4Hyp`（遗漏层四阶界）。
-/

/-! ## §1 逐点柯西–施瓦茨 -/

/-- 逐点柯西–施瓦茨：`|G|² ≤ |U| · Σ_{s∈U} |H_s|²`。 -/
lemma sq_Gpart_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    ‖Gpart P A U t‖ ^ 2 ≤ (U.card : ℝ) * ∑ s ∈ U, ‖Hlayer P A s t‖ ^ 2 := by
  have h1 : ‖Gpart P A U t‖ ≤ ∑ s ∈ U, ‖Hlayer P A s t‖ := by
    rw [Gpart]
    exact norm_sum_le _ _
  have h2 : (∑ s ∈ U, ‖Hlayer P A s t‖) ^ 2
      ≤ (U.card : ℝ) * ∑ s ∈ U, ‖Hlayer P A s t‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := U)
      (f := fun s => ‖Hlayer P A s t‖) (g := fun _ => (1 : ℝ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using hcs
  calc ‖Gpart P A U t‖ ^ 2 ≤ (∑ s ∈ U, ‖Hlayer P A s t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (U.card : ℝ) * ∑ s ∈ U, ‖Hlayer P A s t‖ ^ 2 := h2

/-! ## §2 有限和与区间积分交换 -/

/-- 连续函数的有限和可以逐项积分。 -/
lemma integral_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Continuous (f i)) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hca : Continuous (f a) := h a (Finset.mem_insert_self a s)
      have hcs : Continuous (fun t => ∑ i ∈ s, f i t) :=
        continuous_sum_finset_cplx s f (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have his : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume 0 1 :=
        hcs.intervalIntegrable 0 1
      have hia : IntervalIntegrable (f a) MeasureTheory.volume 0 1 :=
        hca.intervalIntegrable 0 1
      have hfun : (fun t => ∑ i ∈ insert a s, f i t)
          = (fun t => f a t + ∑ i ∈ s, f i t) := by
        funext t
        rw [Finset.sum_insert ha]
      rw [hfun, intervalIntegral.integral_add hia his,
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- 实值连续函数的有限和可以逐项积分。 -/
lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, Continuous (f i)) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hca : Continuous (f a) := h a (Finset.mem_insert_self a s)
      have hcs : Continuous (fun t => ∑ i ∈ s, f i t) :=
        continuous_sum_finset_real s f (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have his : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume 0 1 :=
        hcs.intervalIntegrable 0 1
      have hia : IntervalIntegrable (f a) MeasureTheory.volume 0 1 :=
        hca.intervalIntegrable 0 1
      have hfun : (fun t => ∑ i ∈ insert a s, f i t)
          = (fun t => f a t + ∑ i ∈ s, f i t) := by
        funext t
        rw [Finset.sum_insert ha]
      rw [hfun, intervalIntegral.integral_add hia his,
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-! ## §3 加权积分归约 -/

/-- **柯西归约**：`∫|G|²|K|⁴ ≤ |U| · Σ_{s∈U} ∫|H_s|²|K|⁴`。 -/
lemma integral_Gsq_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (∫ t in (0 : ℝ)..1, ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
      ≤ (U.card : ℝ)
          * ∑ s ∈ U, ∫ t in (0 : ℝ)..1,
              ‖Hlayer P A s t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4 := by
  classical
  have hFc : Continuous (fun t => ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4) :=
    ((continuous_Gpart P A U).norm.pow 2).mul ((continuous_Ssum P A).norm.pow 4)
  have hGc : Continuous
      (fun t => ∑ s ∈ U, (‖Hlayer P A s t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)) :=
    continuous_sum_finset_real U (fun s t => ‖Hlayer P A s t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
      (fun s _ => ((continuous_Hlayer P A s).norm.pow 2).mul
        ((continuous_Ssum P A).norm.pow 4))
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4
        ≤ (U.card : ℝ) * ∑ s ∈ U, (‖Hlayer P A s t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4) := by
    intro t _
    have hw : (0 : ℝ) ≤ ‖B1.Ssum P A t‖ ^ 4 := by positivity
    have hmain : (∑ s ∈ U, ‖Hlayer P A s t‖ ^ 2) * ‖B1.Ssum P A t‖ ^ 4
        = ∑ s ∈ U, (‖Hlayer P A s t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4) :=
      Finset.sum_mul U (fun s => ‖Hlayer P A s t‖ ^ 2) _
    calc ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4
        ≤ ((U.card : ℝ) * ∑ s ∈ U, ‖Hlayer P A s t‖ ^ 2) * ‖B1.Ssum P A t‖ ^ 4 :=
          mul_le_mul_of_nonneg_right (sq_Gpart_le P A U t) hw
      _ = (U.card : ℝ) * ((∑ s ∈ U, ‖Hlayer P A s t‖ ^ 2) * ‖B1.Ssum P A t‖ ^ 4) := by
          ring
      _ = (U.card : ℝ) * ∑ s ∈ U, (‖Hlayer P A s t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4) := by
          rw [hmain]
  calc ∫ t in (0 : ℝ)..1, ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4
      ≤ ∫ t in (0 : ℝ)..1,
          (U.card : ℝ) * ∑ s ∈ U, (‖Hlayer P A s t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4) :=
        intervalIntegral.integral_mono_on (by norm_num) (hFc.intervalIntegrable 0 1)
          ((continuous_const.mul hGc).intervalIntegrable 0 1) hpt
    _ = (U.card : ℝ) * ∫ t in (0 : ℝ)..1,
          ∑ s ∈ U, (‖Hlayer P A s t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4) :=
        intervalIntegral.integral_const_mul _ _
    _ = (U.card : ℝ) * ∑ s ∈ U, ∫ t in (0 : ℝ)..1,
          ‖Hlayer P A s t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4 := by
        rw [integral_finset_sum_real]
        intro s _
        exact ((continuous_Hlayer P A s).norm.pow 2).mul ((continuous_Ssum P A).norm.pow 4)

/-- 层 2 条件 + 柯西归约 ⟹ `∫|G|⁴ ≤ |U| · Σ_{s∈U} ∫|H_s|²|K|⁴`。 -/
lemma integral_G4_le_of_step1 (P : Polynomial ℤ) (hStep1 : Step1Hyp P)
    (M : ℕ) (hM : 2 ≤ M) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M) (U : Finset ℤ) :
    (∫ t in (0 : ℝ)..1, ‖Gpart P A U t‖ ^ 4)
      ≤ (U.card : ℝ)
          * ∑ s ∈ U, ∫ t in (0 : ℝ)..1,
              ‖Hlayer P A s t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4 :=
  le_trans (hStep1 M hM A hA U) (integral_Gsq_le P A U)

/-! ## §4 层 3 / 层 4 的条件陈述 -/

/-- **层 3 条件（除数机器）**：对 `s ∈ U` 求和的六阶型界。

q/D 机器的输出正是这个「求和后」的形式：把两对坐标展开、`a-b = c-d ⟺ a+d = b+c`、
对 `s` 求和后的重数恰是等和四元组计数 `q(ℓ)`，另一个差的重数是 `D(v)`。 -/
def QDSumHyp (P : Polynomial ℤ) : Prop :=
  ∀ (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M →
    ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
      (∑ s ∈ U, ∫ t in (0 : ℝ)..1, ‖Hlayer P A s t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
        ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 4)

/-- **层 4 结论形式**：`∫|H|⁴ ≤ C M^η (n⁴ + d_U³)`。 -/
def H4Hyp (P : Polynomial ℤ) : Prop :=
  ∀ (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M →
    ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
      (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 4)
        ≤ C * (M : ℝ) ^ η * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3))

/-!
# DL4：遗漏层的四阶界

本层给出：
* `c₀`（多项式差为零的遗漏对数）与 `H_*`（非零差的遗漏层）的定义与分解 `H = c₀ + H_*`；
* `c₀ ≤ 3n`（三次多项式的根数界，**完全证明**）；
* `‖H_*‖ ≤ d_U`（**完全证明**）；
* `∫|H_*|⁴ ≤ d_U² ∫|H_*|²`（**完全证明**）；
* 深层条件 `HH2Hyp`：`∫|H_*|² ≤ C M^η d_U`（`c_v` 除数计数，见 REPORT）；
* 由 `HH2Hyp` 推出层 4 结论 `H4Hyp`。
-/

/-! ## §1 定义 -/

/-- 多项式差为零的遗漏对。 -/
def c0set (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter
    (fun p : ℕ × ℕ => diffMap p ∉ U ∧ P.eval (p.1 : ℤ) = P.eval (p.2 : ℤ))

/-- `c₀`：多项式差为零的遗漏对数。 -/
def c0 (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) : ℕ := (c0set P A U).card

/-- 多项式差非零的遗漏对。 -/
def starSet (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter
    (fun p : ℕ × ℕ => diffMap p ∉ U ∧ P.eval (p.1 : ℤ) ≠ P.eval (p.2 : ℤ))

/-- `H_*`：非零差部分的遗漏层。 -/
def Hstar (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) : ℂ :=
  ∑ p ∈ starSet P A U, flatTerm P t p

/-! ## §2 分解 `H = c₀ + H_*` -/

/-- **分解**：`H = c₀ + H_*`。 -/
theorem Hpart_eq_c0_add_Hstar (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    Hpart P A U t = (c0 P A U : ℂ) + Hstar P A U t := by
  classical
  rw [Hpart_eq_filter_sum]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∉ U))
    (p := fun p : ℕ × ℕ => P.eval (p.1 : ℤ) = P.eval (p.2 : ℤ))
    (f := fun p : ℕ × ℕ => flatTerm P t p)
  rw [← hsplit]
  have hzero : ((A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∉ U)).filter
        (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) = P.eval (p.2 : ℤ)) = c0set P A U := by
    rw [c0set, Finset.filter_filter]
  have hstar : ((A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∉ U)).filter
        (fun p : ℕ × ℕ => ¬ P.eval (p.1 : ℤ) = P.eval (p.2 : ℤ)) = starSet P A U := by
    rw [starSet, Finset.filter_filter]
  rw [hzero, hstar, Hstar]
  congr 1
  have hconst : (∑ p ∈ c0set P A U, flatTerm P t p) = ((c0set P A U).card : ℂ) := by
    have h1 : ∀ p ∈ c0set P A U, flatTerm P t p = (1 : ℂ) := by
      intro p hp
      obtain ⟨_, _, hpP⟩ := Finset.mem_filter.mp hp
      simp only [flatTerm]
      rw [hpP, sub_self]
      exact B1.efun_zero t
    rw [Finset.sum_congr rfl h1]
    simp
  rw [hconst, c0]

/-! ## §3 `c₀ ≤ 3n`（根数界） -/

/-- 固定 `b`，`A` 中与 `b` 取值相同的元素至多 3 个（三次多项式根数界）。 -/
lemma fiber_card_le_three (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ) (b : ℕ) :
    (A.filter (fun a : ℕ => P.eval (a : ℤ) = P.eval (b : ℤ))).card ≤ 3 := by
  classical
  set Q : Polynomial ℤ := P - Polynomial.C (P.eval (b : ℤ)) with hQ
  have hQnat : Q.natDegree = 3 := by rw [hQ, Polynomial.natDegree_sub_C, hdeg]
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0] at hQnat
    simp at hQnat
  have hroot : ∀ a ∈ A.filter (fun a : ℕ => P.eval (a : ℤ) = P.eval (b : ℤ)), (a : ℤ) ∈ Q.roots := by
    intro a ha
    have hpa : P.eval (a : ℤ) = P.eval (b : ℤ) := (Finset.mem_filter.mp ha).2
    rw [Polynomial.mem_roots hQne]
    show Q.eval ((a : ℕ) : ℤ) = 0
    rw [hQ, Polynomial.eval_sub, Polynomial.eval_C, hpa, sub_self]
  have hinj : Set.InjOn (fun a : ℕ => (a : ℤ))
      ↑(A.filter (fun a : ℕ => P.eval (a : ℤ) = P.eval (b : ℤ))) := by
    intro x _ y _ hxy
    exact Nat.cast_injective hxy
  rw [← Finset.card_image_of_injOn hinj]
  calc ((A.filter (fun a : ℕ => P.eval (a : ℤ) = P.eval (b : ℤ))).image (fun a : ℕ => (a : ℤ))).card
      ≤ Q.roots.toFinset.card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        exact Multiset.mem_toFinset.mpr (hroot a ha)
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ 3 := by
        have h3 := Polynomial.card_roots hQne
        rw [Polynomial.degree_eq_natDegree hQne, hQnat] at h3
        exact WithBot.coe_le_coe.mp h3

/-- **`c₀ ≤ 3n`**。 -/
lemma c0_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ) (U : Finset ℤ) :
    ((c0 P A U : ℝ)) ≤ 3 * (A.card : ℝ) := by
  classical
  have hsub : c0set P A U ⊆ A ×ˢ A := Finset.filter_subset _ _
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.2) ↑(c0set P A U) ↑A := by
    intro p hp
    exact (Finset.mem_product.mp (hsub hp)).2
  have hcast : ((c0 P A U : ℝ))
      = ∑ b ∈ A, (((c0set P A U).filter (fun p : ℕ × ℕ => p.2 = b)).card : ℝ) := by
    rw [c0, Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    ring
  rw [hcast]
  calc ∑ b ∈ A, (((c0set P A U).filter (fun p : ℕ × ℕ => p.2 = b)).card : ℝ)
      ≤ ∑ b ∈ A, (3 : ℝ) := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        have hincl : (c0set P A U).filter (fun p : ℕ × ℕ => p.2 = b)
            ⊆ (A.filter (fun a : ℕ => P.eval (a : ℤ) = P.eval (b : ℤ))).image (fun a => (a, b)) := by
          intro p hp
          obtain ⟨hpc0, hpb⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpA, _, hpP⟩ := Finset.mem_filter.mp hpc0
          have hp1A : p.1 ∈ A := (Finset.mem_product.mp hpA).1
          have hPeq : P.eval (p.1 : ℤ) = P.eval (b : ℤ) := by
            rw [← hpb]
            exact hpP
          have hpp : p = (p.1, b) := by
            ext <;> simp [hpb]
          rw [hpp]
          exact Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨hp1A, hPeq⟩, rfl⟩
        have h1 : ((c0set P A U).filter (fun p : ℕ × ℕ => p.2 = b)).card
            ≤ ((A.filter (fun a : ℕ => P.eval (a : ℤ) = P.eval (b : ℤ))).image
                (fun a => (a, b))).card := Finset.card_le_card hincl
        have h2 : ((A.filter (fun a : ℕ => P.eval (a : ℤ) = P.eval (b : ℤ))).image
                (fun a => (a, b))).card
            ≤ (A.filter (fun a : ℕ => P.eval (a : ℤ) = P.eval (b : ℤ))).card :=
            Finset.card_image_le
        have h3 : (A.filter (fun a : ℕ => P.eval (a : ℤ) = P.eval (b : ℤ))).card ≤ 3 :=
          fiber_card_le_three P hdeg A b
        exact_mod_cast le_trans h1 (le_trans h2 h3)
    _ = 3 * (A.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ## §4 `H_*` 的一致界与四阶归约 -/

lemma continuous_Hstar (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    Continuous (fun t => Hstar P A U t) := by
  have h := continuous_sum_finset_cplx (starSet P A U) (fun p t => flatTerm P t p)
    (fun p _ => continuous_flatTerm P p)
  simpa [Hstar] using h

/-- **`‖H_*‖ ≤ d_U`**。 -/
lemma norm_Hstar_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    ‖Hstar P A U t‖ ≤ (dU A U : ℝ) := by
  classical
  have hsub : starSet P A U ⊆ (A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p ∉ U) := by
    intro p hp
    obtain ⟨hpA, hpU, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpA, hpU⟩
  have hcard : (starSet P A U).card ≤ dU A U := Finset.card_le_card hsub
  calc ‖Hstar P A U t‖ ≤ ∑ p ∈ starSet P A U, ‖flatTerm P t p‖ := by
        rw [Hstar]
        exact norm_sum_le _ _
    _ = (starSet P A U).card := by
        rw [Finset.sum_congr rfl (fun p _ => norm_flatTerm P t p)]
        simp
    _ ≤ (dU A U : ℝ) := by exact_mod_cast hcard

/-- 点态：`‖H‖⁴ ≤ 8(c₀⁴ + ‖H_*‖⁴)`。 -/
lemma norm_Hpart_pow_four_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    ‖Hpart P A U t‖ ^ 4 ≤ 8 * (((c0 P A U : ℝ)) ^ 4 + ‖Hstar P A U t‖ ^ 4) := by
  have h := norm_add_pow_four_le ((c0 P A U : ℕ) : ℂ) (Hstar P A U t)
  rw [Complex.norm_natCast] at h
  rwa [Hpart_eq_c0_add_Hstar]

/-- `∫|H|⁴ ≤ 8(c₀⁴ + ∫|H_*|⁴)`。 -/
lemma integral_Hpart4_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 4)
      ≤ 8 * (((c0 P A U : ℝ)) ^ 4 + ∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 4) := by
  have hpt : ∀ t, ‖Hpart P A U t‖ ^ 4
      ≤ 8 * (((c0 P A U : ℝ)) ^ 4 + ‖Hstar P A U t‖ ^ 4) :=
    fun t => norm_Hpart_pow_four_le P A U t
  have hc : Continuous (fun t => ‖Hpart P A U t‖ ^ 4) := (continuous_Hpart P A U).norm.pow 4
  have hc2 : Continuous (fun t => 8 * (((c0 P A U : ℝ)) ^ 4 + ‖Hstar P A U t‖ ^ 4)) :=
    continuous_const.mul (continuous_const.add ((continuous_Hstar P A U).norm.pow 4))
  have hcst : IntervalIntegrable (fun t : ℝ => ((c0 P A U : ℝ)) ^ 4) MeasureTheory.volume 0 1 :=
    (continuous_const : Continuous (fun t : ℝ => ((c0 P A U : ℝ)) ^ 4)).intervalIntegrable 0 1
  calc (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 4)
      ≤ ∫ t in (0 : ℝ)..1, 8 * (((c0 P A U : ℝ)) ^ 4 + ‖Hstar P A U t‖ ^ 4) :=
        intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable 0 1)
          (hc2.intervalIntegrable 0 1) (fun t _ => hpt t)
    _ = 8 * ∫ t in (0 : ℝ)..1, (((c0 P A U : ℝ)) ^ 4 + ‖Hstar P A U t‖ ^ 4) :=
        intervalIntegral.integral_const_mul _ _
    _ = 8 * (((c0 P A U : ℝ)) ^ 4 + ∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 4) := by
        have hstep : (∫ t in (0 : ℝ)..1, (((c0 P A U : ℝ)) ^ 4 + ‖Hstar P A U t‖ ^ 4))
            = (∫ t in (0 : ℝ)..1, ((c0 P A U : ℝ)) ^ 4)
              + ∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 4 :=
          intervalIntegral.integral_add hcst
            (((continuous_Hstar P A U).norm.pow 4).intervalIntegrable 0 1)
        rw [hstep, intervalIntegral.integral_const]
        simp

/-- `∫|H_*|⁴ ≤ d_U² ∫|H_*|²`。 -/
lemma integral_Hstar4_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 4)
      ≤ ((dU A U : ℝ) ^ 2) * ∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 2 := by
  have hpt : ∀ t, ‖Hstar P A U t‖ ^ 4 ≤ ((dU A U : ℝ) ^ 2) * ‖Hstar P A U t‖ ^ 2 := by
    intro t
    have h1 := norm_Hstar_le P A U t
    have h3 : (0 : ℝ) ≤ ‖Hstar P A U t‖ ^ 2 := by positivity
    have h4 : ‖Hstar P A U t‖ ^ 2 ≤ (dU A U : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h5 : ‖Hstar P A U t‖ ^ 4 = ‖Hstar P A U t‖ ^ 2 * ‖Hstar P A U t‖ ^ 2 := by ring
    rw [h5]
    exact mul_le_mul_of_nonneg_right h4 h3
  have hc : Continuous (fun t => ‖Hstar P A U t‖ ^ 4) := (continuous_Hstar P A U).norm.pow 4
  have hc2 : Continuous (fun t => ((dU A U : ℝ) ^ 2) * ‖Hstar P A U t‖ ^ 2) :=
    continuous_const.mul ((continuous_Hstar P A U).norm.pow 2)
  calc (∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 4)
      ≤ ∫ t in (0 : ℝ)..1, ((dU A U : ℝ) ^ 2) * ‖Hstar P A U t‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable 0 1)
          (hc2.intervalIntegrable 0 1) (fun t _ => hpt t)
    _ = ((dU A U : ℝ) ^ 2) * ∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _

/-! ## §5 深层条件与层 4 结论 -/

/-- **深层条件（`c_v` 除数计数）**：`∫|H_*|² ≤ C M^η d_U`。

证明要点（见 REPORT）：把两对坐标展开，`‖H_*‖₂² = Σ_{v≠0} c_v²`，
其中 `c_v` 是有符号非零差 `v` 的遗漏对重数；固定 `h | v` 后 `P(b+h)-P(b) = v`
是真二次方程（至多 2 解），故 `c_v ≤ 4τ(|v|) ≪ M^η`，从而
`Σ_v c_v² ≤ max c_v · Σ_v c_v ≪ M^η d_U`。 -/
def HH2Hyp (P : Polynomial ℤ) : Prop :=
  ∀ (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M →
    ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
      (∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 2) ≤ C * (M : ℝ) ^ η * (dU A U : ℝ)

/-- **层 4 结论**由深层条件推出。 -/
theorem H4Hyp_of_HH2 (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (h : HH2Hyp P) :
    H4Hyp P := by
  intro η hη
  obtain ⟨C, hCpos, hC⟩ := h η hη
  refine ⟨8 * (81 + C), by positivity, ?_⟩
  intro M hM A hA U
  have hc0 := c0_le P hdeg A U
  have hI1 := integral_Hpart4_le P A U
  have hI2 := integral_Hstar4_le P A U
  have hI3 := hC M hM A hA U
  have hn0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ (dU A U : ℝ) := Nat.cast_nonneg _
  have hc00 : (0 : ℝ) ≤ (c0 P A U : ℝ) := Nat.cast_nonneg _
  have hcs : ((c0 P A U : ℝ)) ≤ 3 * (A.card : ℝ) := hc0
  have hMe : (1 : ℝ) ≤ (M : ℝ) ^ η := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    exact Real.one_le_rpow h1 hη.le
  have hI2' : (∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 4)
      ≤ ((dU A U : ℝ) ^ 2) * (C * (M : ℝ) ^ η * (dU A U : ℝ)) :=
    le_trans hI2 (mul_le_mul_of_nonneg_left hI3 (by positivity))
  have hA1 : (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 4)
      ≤ 8 * (((c0 P A U : ℝ)) ^ 4 + ((dU A U : ℝ) ^ 2) * (C * (M : ℝ) ^ η * (dU A U : ℝ))) := by
    refine le_trans hI1 ?_
    have h1 : (((c0 P A U : ℝ)) ^ 4 + ∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 4)
        ≤ (((c0 P A U : ℝ)) ^ 4
            + ((dU A U : ℝ) ^ 2) * (C * (M : ℝ) ^ η * (dU A U : ℝ))) :=
      add_le_add (le_refl _) hI2' 
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hc4 : ((c0 P A U : ℝ)) ^ 4 ≤ (81 : ℝ) * ((A.card : ℝ)) ^ 4 := by
    calc ((c0 P A U : ℝ)) ^ 4 ≤ (3 * (A.card : ℝ)) ^ 4 := pow_le_pow_left₀ hc00 hcs 4
      _ = 81 * ((A.card : ℝ)) ^ 4 := by ring
  have hmm0 : (0 : ℝ) ≤ (M : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg M) η
  have hn40 : (0 : ℝ) ≤ ((A.card : ℝ)) ^ 4 := by positivity
  have hd30 : (0 : ℝ) ≤ ((dU A U : ℝ)) ^ 3 := by positivity
  have hmix : ((c0 P A U : ℝ)) ^ 4
        + ((dU A U : ℝ) ^ 2) * (C * (M : ℝ) ^ η * (dU A U : ℝ))
      ≤ (81 + C) * (M : ℝ) ^ η
          * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3)) := by
    have e1 : ((dU A U : ℝ) ^ 2) * (C * (M : ℝ) ^ η * (dU A U : ℝ))
        = C * (M : ℝ) ^ η * ((dU A U : ℝ) ^ 3) := by ring
    rw [e1]
    have s1 : ((c0 P A U : ℝ)) ^ 4 + C * (M : ℝ) ^ η * ((dU A U : ℝ) ^ 3)
        ≤ (81 : ℝ) * ((A.card : ℝ)) ^ 4 + C * (M : ℝ) ^ η * ((dU A U : ℝ) ^ 3) := by
      linarith [hc4]
    have s2 : (81 : ℝ) * ((A.card : ℝ)) ^ 4 + C * (M : ℝ) ^ η * ((dU A U : ℝ) ^ 3)
        ≤ 81 * ((M : ℝ) ^ η * ((A.card : ℝ) ^ 4))
            + C * (M : ℝ) ^ η * ((dU A U : ℝ) ^ 3) := by
      have h : ((A.card : ℝ)) ^ 4 ≤ (M : ℝ) ^ η * ((A.card : ℝ) ^ 4) := by
        calc ((A.card : ℝ)) ^ 4 = 1 * ((A.card : ℝ)) ^ 4 := by ring
          _ ≤ (M : ℝ) ^ η * ((A.card : ℝ)) ^ 4 :=
              mul_le_mul_of_nonneg_right hMe (by positivity)
      nlinarith [h]
    have s3 : (81 : ℝ) * ((M : ℝ) ^ η * ((A.card : ℝ) ^ 4))
          + C * (M : ℝ) ^ η * ((dU A U : ℝ) ^ 3)
        = (M : ℝ) ^ η * (81 * ((A.card : ℝ) ^ 4) + C * ((dU A U : ℝ) ^ 3)) := by ring
    have s4 : (M : ℝ) ^ η * (81 * ((A.card : ℝ) ^ 4) + C * ((dU A U : ℝ) ^ 3))
        ≤ (M : ℝ) ^ η
            * ((81 + C) * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3))) := by
      apply mul_le_mul_of_nonneg_left _ hmm0
      nlinarith [hn40, hd30, hCpos.le]
    have s5 : (M : ℝ) ^ η * ((81 + C) * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3)))
        = (81 + C) * (M : ℝ) ^ η
            * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3)) := by ring
    calc ((c0 P A U : ℝ)) ^ 4 + C * (M : ℝ) ^ η * ((dU A U : ℝ) ^ 3)
        ≤ (81 : ℝ) * ((A.card : ℝ)) ^ 4
            + C * (M : ℝ) ^ η * ((dU A U : ℝ) ^ 3) := s1
      _ ≤ 81 * ((M : ℝ) ^ η * ((A.card : ℝ) ^ 4))
            + C * (M : ℝ) ^ η * ((dU A U : ℝ) ^ 3) := s2
      _ = (M : ℝ) ^ η * (81 * ((A.card : ℝ) ^ 4) + C * ((dU A U : ℝ) ^ 3)) := s3
      _ ≤ (M : ℝ) ^ η
            * ((81 + C) * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3))) := s4
      _ = (81 + C) * (M : ℝ) ^ η
            * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3)) := s5
  calc (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 4)
      ≤ 8 * (((c0 P A U : ℝ)) ^ 4
          + ((dU A U : ℝ) ^ 2) * (C * (M : ℝ) ^ η * (dU A U : ℝ))) := hA1
    _ ≤ 8 * ((81 + C) * (M : ℝ) ^ η
          * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3))) :=
        mul_le_mul_of_nonneg_left hmix (by norm_num)
    _ = 8 * (81 + C) * (M : ℝ) ^ η
          * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3)) := by ring

/-!
# DL5b：修正后的装配层（DL5 的重做）

原装配层把点态命题 `‖G‖ ≤ ‖K_A‖²` 当成事实使用。该命题**为假**：
`‖K_A‖² = Σ_{s} H_s` 是复数和，部分和的模长可以超过全和的模长
（反例：`A = {1,2}`、`P = X³`、`U = {1}`、`t = 1/14`）。

本层改用只含初等不等式与 Hölder 的装配链，逐步全部机器证明：

```
‖K_A‖⁴ ≤ 2‖G‖² + 2‖H‖²                                     （‖G+H‖ = ‖K_A‖² 加平方展开）
X := ∫‖K_A‖⁸ ≤ 2B + 2D,  B := ∫‖G‖²‖K_A‖⁴,  D := ∫‖H‖²‖K_A‖⁴  （乘 ‖K_A‖⁴ 后积分）
D ≤ (∫‖H‖⁴)^{1/2} · X^{1/2}                                 （Hölder，指数 2 与 2）
X ≤ 4B + 4∫‖H‖⁴                                             （解二次：2√(AC) ≤ A/2 + 2C）
```

于是主定理只需要两条层估计作显式假设：`GKEst`（保留层）与 `HEst`（遗漏层）。
-/

open MeasureTheory

/-! ## §1 点态四阶分解 -/

/-- `‖K_A‖²` 等于 `‖G + H‖`。 -/
lemma norm_Ssum_sq_eq_GH (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    ‖B1.Ssum P A t‖ ^ 2 = ‖Gpart P A U t + Hpart P A U t‖ := by
  rw [Gpart_add_Hpart P A U t, norm_mul, Complex.norm_conj, sq]

/-- 点态：`‖K_A‖⁴ ≤ 2‖G‖² + 2‖H‖²`。 -/
lemma norm_Ssum_pow_four_le_GH (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    ‖B1.Ssum P A t‖ ^ 4 ≤ 2 * ‖Gpart P A U t‖ ^ 2 + 2 * ‖Hpart P A U t‖ ^ 2 := by
  have h1 : ‖B1.Ssum P A t‖ ^ 2 ≤ ‖Gpart P A U t‖ + ‖Hpart P A U t‖ := by
    rw [norm_Ssum_sq_eq_GH P A U t]
    exact norm_add_le _ _
  have h2 : (‖B1.Ssum P A t‖ ^ 2) ^ 2 ≤ (‖Gpart P A U t‖ + ‖Hpart P A U t‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (‖Gpart P A U t‖ + ‖Hpart P A U t‖) ^ 2
      ≤ 2 * ‖Gpart P A U t‖ ^ 2 + 2 * ‖Hpart P A U t‖ ^ 2 := by
    nlinarith [sq_nonneg (‖Gpart P A U t‖ - ‖Hpart P A U t‖)]
  have h4 : ‖B1.Ssum P A t‖ ^ 4 = (‖B1.Ssum P A t‖ ^ 2) ^ 2 := by ring
  rw [h4]
  linarith

/-- 点态：`‖K_A‖⁸ ≤ 2‖G‖²‖K_A‖⁴ + 2‖H‖²‖K_A‖⁴`。 -/
lemma norm_Ssum_pow_eight_le_GH (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    ‖B1.Ssum P A t‖ ^ 8 ≤ 2 * (‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
      + 2 * (‖Hpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4) := by
  have h := norm_Ssum_pow_four_le_GH P A U t
  have hK : (0 : ℝ) ≤ ‖B1.Ssum P A t‖ ^ 4 := by positivity
  have h2 := mul_le_mul_of_nonneg_right h hK
  have e : ‖B1.Ssum P A t‖ ^ 8 = ‖B1.Ssum P A t‖ ^ 4 * ‖B1.Ssum P A t‖ ^ 4 := by ring
  rw [e]
  nlinarith [h2]

/-! ## §2 积分：`X ≤ 2B + 2D` -/

/-- `X ≤ 2B + 2D`：把点态八阶分解逐点积分。 -/
lemma integral_K8_le_two_terms (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (∫ t in (0 : ℝ)..1, ‖B1.Ssum P A t‖ ^ 8)
      ≤ 2 * (∫ t in (0 : ℝ)..1, ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
        + 2 * (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4) := by
  have hL : Continuous fun t => ‖B1.Ssum P A t‖ ^ 8 := (continuous_Ssum P A).norm.pow 8
  have hA1 : Continuous fun t => ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4 :=
    ((continuous_Gpart P A U).norm.pow 2).mul ((continuous_Ssum P A).norm.pow 4)
  have hA2 : Continuous fun t => ‖Hpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4 :=
    ((continuous_Hpart P A U).norm.pow 2).mul ((continuous_Ssum P A).norm.pow 4)
  have hR : Continuous fun t => 2 * (‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
      + 2 * (‖Hpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4) :=
    (continuous_const.mul hA1).add (continuous_const.mul hA2)
  have hmono : (∫ t in (0 : ℝ)..1, ‖B1.Ssum P A t‖ ^ 8)
      ≤ ∫ t in (0 : ℝ)..1, (2 * (‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
          + 2 * (‖Hpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)) :=
    intervalIntegral.integral_mono_on (by norm_num) (hL.intervalIntegrable 0 1)
      (hR.intervalIntegrable 0 1) (fun t _ => norm_Ssum_pow_eight_le_GH P A U t)
  have hsplit : (∫ t in (0 : ℝ)..1, (2 * (‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
          + 2 * (‖Hpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)))
      = 2 * (∫ t in (0 : ℝ)..1, ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
        + 2 * (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4) := by
    have i1 : IntervalIntegrable
        (fun t => 2 * (‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)) volume 0 1 :=
      (continuous_const.mul hA1).intervalIntegrable 0 1
    have i2 : IntervalIntegrable
        (fun t => 2 * (‖Hpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)) volume 0 1 :=
      (continuous_const.mul hA2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hsplit] at hmono
  exact hmono

/-! ## §3 Hölder（指数 2 与 2） -/

/-- 遗漏层的一致界：`‖H‖ ≤ 2n²`。 -/
lemma norm_Hpart_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    ‖Hpart P A U t‖ ≤ 2 * (A.card : ℝ) ^ 2 := by
  have h1 : ‖B1.Ssum P A t * conj (B1.Ssum P A t)‖ ≤ (A.card : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_conj]
    have h2 := norm_Ssum_le P A t
    have h3 : (0 : ℝ) ≤ ‖B1.Ssum P A t‖ := norm_nonneg _
    nlinarith [h2, h3]
  have h4 : ‖Gpart P A U t‖ ≤ (A.card : ℝ) ^ 2 := norm_Gpart_le P A U t
  have h5 : Hpart P A U t = B1.Ssum P A t * conj (B1.Ssum P A t) - Gpart P A U t := rfl
  rw [h5]
  calc ‖B1.Ssum P A t * conj (B1.Ssum P A t) - Gpart P A U t‖
      ≤ ‖B1.Ssum P A t * conj (B1.Ssum P A t)‖ + ‖Gpart P A U t‖ := norm_sub_le _ _
    _ ≤ (A.card : ℝ) ^ 2 + (A.card : ℝ) ^ 2 := by linarith
    _ = 2 * (A.card : ℝ) ^ 2 := by ring

/-- **Hölder**：`∫‖H‖²‖K_A‖⁴ ≤ (∫‖H‖⁴)^{1/2}·(∫‖K_A‖⁸)^{1/2}`。 -/
lemma integral_H2_K4_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
      ≤ Real.sqrt (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 4)
        * Real.sqrt (∫ t in (0 : ℝ)..1, ‖B1.Ssum P A t‖ ^ 8) := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  haveI hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hFc : Continuous fun t => ‖Hpart P A U t‖ ^ 2 := (continuous_Hpart P A U).norm.pow 2
  have hGc : Continuous fun t => ‖B1.Ssum P A t‖ ^ 4 := (continuous_Ssum P A).norm.pow 4
  have hFm : MemLp (fun t => ‖Hpart P A U t‖ ^ 2) (ENNReal.ofReal 2)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound hFc.aestronglyMeasurable (4 * (A.card : ℝ) ^ 4) ?_
    filter_upwards with t
    have h1 := norm_Hpart_le P A U t
    have h3 : ‖Hpart P A U t‖ ^ 2 ≤ (2 * (A.card : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : (2 * (A.card : ℝ) ^ 2) ^ 2 = 4 * (A.card : ℝ) ^ 4 := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have hGm : MemLp (fun t => ‖B1.Ssum P A t‖ ^ 4) (ENNReal.ofReal 2)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound hGc.aestronglyMeasurable ((A.card : ℝ) ^ 4) ?_
    filter_upwards with t
    have h1 := norm_Ssum_le P A t
    have h3 : ‖B1.Ssum P A t‖ ^ 4 ≤ ((A.card : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 4
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact h3
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have key := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (p := 2) (q := 2) hpq
    (f := fun t => ‖Hpart P A U t‖ ^ 2) (g := fun t => ‖B1.Ssum P A t‖ ^ 4)
    (Filter.Eventually.of_forall fun t => by positivity)
    (Filter.Eventually.of_forall fun t => by positivity) hFm hGm
  have e1 : (∫ t in Set.Ioc (0 : ℝ) 1, (‖Hpart P A U t‖ ^ 2) ^ (2 : ℝ))
      = ∫ t in Set.Ioc (0 : ℝ) 1, ‖Hpart P A U t‖ ^ 4 := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc ?_
    intro t _
    show (‖Hpart P A U t‖ ^ 2) ^ (2 : ℝ) = ‖Hpart P A U t‖ ^ 4
    rw [Real.rpow_two]
    ring
  have e2 : (∫ t in Set.Ioc (0 : ℝ) 1, (‖B1.Ssum P A t‖ ^ 4) ^ (2 : ℝ))
      = ∫ t in Set.Ioc (0 : ℝ) 1, ‖B1.Ssum P A t‖ ^ 8 := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc ?_
    intro t _
    show (‖B1.Ssum P A t‖ ^ 4) ^ (2 : ℝ) = ‖B1.Ssum P A t‖ ^ 8
    rw [Real.rpow_two]
    ring
  have key' : (∫ a in Set.Ioc (0 : ℝ) 1, ‖Hpart P A U a‖ ^ 2 * ‖B1.Ssum P A a‖ ^ 4)
      ≤ (∫ a in Set.Ioc (0 : ℝ) 1, ‖Hpart P A U a‖ ^ 4) ^ (1 / 2 : ℝ)
        * (∫ a in Set.Ioc (0 : ℝ) 1, ‖B1.Ssum P A a‖ ^ 8) ^ (1 / 2 : ℝ) := by
    rw [← e1, ← e2]
    exact key
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle]
  exact key'

/-! ## §4 解二次 -/

/-- 均值不等式：`2·(√A·√X) ≤ X/2 + 2A`（`A, X ≥ 0`）。 -/
lemma two_sqrt_mul_le {A X : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X) :
    2 * (Real.sqrt A * Real.sqrt X) ≤ X / 2 + 2 * A := by
  set Z : ℝ := X / 2 + 2 * A with hZ
  have hZ0 : (0 : ℝ) ≤ Z := by rw [hZ]; linarith
  have hsq : 4 * (A * X) ≤ Z ^ 2 := by
    rw [hZ]
    nlinarith [sq_nonneg (X / 2 - 2 * A)]
  have hfour : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : 2 * (Real.sqrt A * Real.sqrt X) = Real.sqrt (4 * (A * X)) := by
    rw [Real.sqrt_mul' (4 : ℝ) (mul_nonneg hA hX), hfour, Real.sqrt_mul' A hX]
  rw [hsqrt]
  exact (Real.sqrt_le_left hZ0).mpr hsq

/-- 解二次：`X ≤ 2B + 2√A·√X ⟹ X ≤ 4B + 4A`（`A, X ≥ 0`）。 -/
lemma quadratic_solve {A B X : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X)
    (h : X ≤ 2 * B + 2 * (Real.sqrt A * Real.sqrt X)) : X ≤ 4 * B + 4 * A := by
  have h1 : 2 * (Real.sqrt A * Real.sqrt X) ≤ X / 2 + 2 * A := two_sqrt_mul_le hA hX
  linarith

/-- 由两条层界推出 `X ≤ 4B + 4C`。 -/
lemma K8_le_of_layer_bounds (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) {B C : ℝ}
    (hB : (∫ t in (0 : ℝ)..1, ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4) ≤ B)
    (hC : (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 4) ≤ C) :
    (∫ t in (0 : ℝ)..1, ‖B1.Ssum P A t‖ ^ 8) ≤ 4 * B + 4 * C := by
  set X : ℝ := ∫ t in (0 : ℝ)..1, ‖B1.Ssum P A t‖ ^ 8 with hXdef
  set Q : ℝ := ∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 4 with hQdef
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun u _ => by positivity)
  have hQ0 : 0 ≤ Q := by
    rw [hQdef]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun u _ => by positivity)
  have hD : (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
      ≤ Real.sqrt Q * Real.sqrt X := by
    refine le_trans (integral_H2_K4_le P A U) (le_of_eq ?_)
    rw [hQdef, hXdef]
  have h1 : X ≤ 2 * B + 2 * (Real.sqrt Q * Real.sqrt X) := by
    rw [hXdef]
    refine le_trans (integral_K8_le_two_terms P A U) ?_
    have hb2 : 2 * (∫ t in (0 : ℝ)..1, ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
        ≤ 2 * B := by linarith
    have hd2 : 2 * (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
        ≤ 2 * (Real.sqrt Q * Real.sqrt X) := by linarith
    linarith
  have h2 : X ≤ 4 * B + 4 * Q := quadratic_solve hQ0 hX0 h1
  have hQ : Q ≤ C := by rw [hQdef]; exact hC
  linarith

/-! ## §5 两条层估计（显式假设） -/

/-- **保留层层估计（显式假设）**：`B = ∫‖G‖²‖K_A‖⁴ ≤ C₁ M^η |U| n⁴`。

它由逐点柯西归约 `‖G‖² ≤ |U|·Σ_{s∈U}‖H_s‖²` 与层 3 除数机器的「对 `s` 求和」形式共同给出；
本层的装配只需要这个合并后的形式。 -/
def GKEst (P : Polynomial ℤ) : Prop :=
  ∀ (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M →
    ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
      (∫ t in (0 : ℝ)..1, ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
        ≤ C * (M : ℝ) ^ η * ((U.card : ℝ) * ((A.card : ℝ) ^ 4))

/-- **遗漏层层估计（显式假设）**：`∫‖H‖⁴ ≤ C₂ M^η (n⁴ + d_U³)`。

与层 4 的结论形式 `H4Hyp` 一致。 -/
def HEst (P : Polynomial ℤ) : Prop := H4Hyp P

/-- 层 3 除数机器的「求和形式」直接给出保留层估计 `GKEst`。 -/
theorem GKEst_of_QDSum (P : Polynomial ℤ) (hQD : QDSumHyp P) : GKEst P := by
  intro η hη
  obtain ⟨C, hCpos, hC⟩ := hQD η hη
  refine ⟨C, hCpos, ?_⟩
  intro M hM A hA U
  have h1 := integral_Gsq_le P A U
  have h2 := hC M hM A hA U
  have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
  calc (∫ t in (0 : ℝ)..1, ‖Gpart P A U t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4)
      ≤ (U.card : ℝ) * ∑ s ∈ U, ∫ t in (0 : ℝ)..1,
          ‖Hlayer P A s t‖ ^ 2 * ‖B1.Ssum P A t‖ ^ 4 := h1
    _ ≤ (U.card : ℝ) * (C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left h2 hU0
    _ = C * (M : ℝ) ^ η * ((U.card : ℝ) * ((A.card : ℝ) ^ 4)) := by ring

/-- 深层除数条件直接给出遗漏层估计 `HEst`（沿用 DL4 的推出）。 -/
theorem HEst_of_HH2 (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (h : HH2Hyp P) :
    HEst P :=
  H4Hyp_of_HH2 P hdeg h

/-! ## §6 主定理（条件式） -/

/-- **主定理（修正装配，显式条件形式）**：差分容错估计。

条件：`hG : GKEst P`、`hH : HEst P`（两条层估计，见 §5）。
结论：`E₄ ≪ M^ε ((1+|U|)n⁴ + d_U³)`。 -/
theorem E4_le_of_diffLayer (P : Polynomial ℤ) (hG : GKEst P) (hH : HEst P)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ∀ (U : Finset ℤ),
        ((B1.E4set P A).card : ℝ)
          ≤ C * (M : ℝ) ^ ε
              * ((1 + (U.card : ℝ)) * ((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3)) := by
  obtain ⟨C1, hC1pos, hGb⟩ := hG ε hε
  obtain ⟨C2, hC2pos, hHb⟩ := hH ε hε
  refine ⟨4 * (C1 + C2), by positivity, ?_⟩
  intro M hM A hA U
  have hMe : (0 : ℝ) ≤ (M : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg M) ε
  have hn4 : (0 : ℝ) ≤ (A.card : ℝ) ^ 4 := by positivity
  have hd3 : (0 : ℝ) ≤ (dU A U : ℝ) ^ 3 := by positivity
  have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
  have hfinal := K8_le_of_layer_bounds P A U
    (B := C1 * (M : ℝ) ^ ε * ((U.card : ℝ) * ((A.card : ℝ) ^ 4)))
    (C := C2 * (M : ℝ) ^ ε * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3)))
    (hGb M hM A hA U) (hHb M hM A hA U)
  have hE : ((B1.E4set P A).card : ℝ) = ∫ t in (0 : ℝ)..1, ‖B1.Ssum P A t‖ ^ 8 :=
    (B1.E4_eq_card P A).symm
  rw [hE]
  have h1 : (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by positivity
  have h2 : (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε * ((dU A U : ℝ) ^ 3) := by positivity
  have h3 : (0 : ℝ) ≤ C2 * (M : ℝ) ^ ε * ((U.card : ℝ) * ((A.card : ℝ) ^ 4)) := by
    positivity
  have h4 : (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε * ((U.card : ℝ) * ((A.card : ℝ) ^ 4)) := by
    positivity
  have h5 : (0 : ℝ) ≤ C2 * (M : ℝ) ^ ε * ((A.card : ℝ) ^ 4) := by positivity
  have h6 : (0 : ℝ) ≤ C2 * (M : ℝ) ^ ε * ((dU A U : ℝ) ^ 3) := by positivity
  nlinarith [hfinal, h1, h2, h3, h4, h5, h6, hC1pos.le, hC2pos.le, hMe, hn4, hd3, hU0]

/-! ## §7 无条件的弱遗漏层界（把 `d_U³` 换成 `d_U⁴`） -/

/-- `∫‖H_*‖² ≤ d_U²`（由 `‖H_*‖ ≤ d_U` 逐点得到）。 -/
lemma integral_Hstar2_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 2) ≤ (dU A U : ℝ) ^ 2 := by
  have hpt : ∀ u, u ∈ Set.Icc (0 : ℝ) 1 → ‖Hstar P A U u‖ ^ 2 ≤ (dU A U : ℝ) ^ 2 := by
    intro u _
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_Hstar_le P A U u) 2
  have hint : IntervalIntegrable (fun t => ‖Hstar P A U t‖ ^ 2) MeasureTheory.volume 0 1 :=
    ((continuous_Hstar P A U).norm.pow 2).intervalIntegrable 0 1
  have hconst : IntervalIntegrable (fun _ : ℝ => (dU A U : ℝ) ^ 2) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have h1 : (∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 2)
      ≤ ∫ t in (0 : ℝ)..1, ((dU A U : ℝ) ^ 2) :=
    intervalIntegral.integral_mono_on (by norm_num) hint hconst hpt
  have h2 : (∫ t in (0 : ℝ)..1, ((dU A U : ℝ) ^ 2)) = (dU A U : ℝ) ^ 2 := by
    rw [intervalIntegral.integral_const]
    simp
  rwa [h2] at h1

/-- **无条件的遗漏层四阶界**：`∫‖H‖⁴ ≤ 8(81 n⁴ + d_U⁴)`。

它把层 4 结论里的 `M^η d_U³` 换成 `d_U⁴`：差别正是缺少的那条除数估计
（`∫‖H_*‖² ≪ M^η d_U`）。 -/
lemma integral_Hpart4_le_uncond (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (A : Finset ℕ) (U : Finset ℤ) :
    (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 4)
      ≤ 8 * (81 * (A.card : ℝ) ^ 4 + (dU A U : ℝ) ^ 4) := by
  have h1 := integral_Hpart4_le P A U
  have h2 := integral_Hstar4_le P A U
  have h3 := integral_Hstar2_le P A U
  have hc0 := c0_le P hdeg A U
  have hc00 : (0 : ℝ) ≤ (c0 P A U : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ (dU A U : ℝ) := Nat.cast_nonneg _
  have hc4 : (c0 P A U : ℝ) ^ 4 ≤ 81 * (A.card : ℝ) ^ 4 := by
    calc (c0 P A U : ℝ) ^ 4 ≤ (3 * (A.card : ℝ)) ^ 4 := pow_le_pow_left₀ hc00 hc0 4
      _ = 81 * (A.card : ℝ) ^ 4 := by ring
  have hd4 : (∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 4) ≤ (dU A U : ℝ) ^ 4 := by
    have hd2 : (0 : ℝ) ≤ (dU A U : ℝ) ^ 2 := by positivity
    calc (∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 4)
        ≤ ((dU A U : ℝ) ^ 2) * (∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 2) := h2
      _ ≤ ((dU A U : ℝ) ^ 2) * ((dU A U : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hd2
      _ = (dU A U : ℝ) ^ 4 := by ring
  linarith

/-- **弱形式主定理**：只用保留层估计，结论里的 `d_U³` 弱化为 `d_U⁴`。 -/
theorem E4_le_of_QDSum (P : Polynomial ℤ) (hQD : QDSumHyp P) (hdeg : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ∀ (U : Finset ℤ),
        ((B1.E4set P A).card : ℝ)
          ≤ C * (M : ℝ) ^ ε
              * ((1 + (U.card : ℝ)) * ((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 4)) := by
  obtain ⟨C1, hC1pos, hGb⟩ := GKEst_of_QDSum P hQD ε hε
  refine ⟨4 * C1 + 2592, by positivity, ?_⟩
  intro M hM A hA U
  have hMe : (0 : ℝ) ≤ (M : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg M) ε
  have hMe1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    exact Real.one_le_rpow h1 hε.le
  have hn4 : (0 : ℝ) ≤ (A.card : ℝ) ^ 4 := by positivity
  have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
  have hd4 : (0 : ℝ) ≤ (dU A U : ℝ) ^ 4 := by positivity
  have hweak := integral_Hpart4_le_uncond P hdeg A U
  have hCbound : (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 4)
      ≤ 648 * (M : ℝ) ^ ε * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 4)) := by
    have hsum : (0 : ℝ) ≤ ((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 4) := by positivity
    have hMm : (1 : ℝ) ≤ (M : ℝ) ^ ε := hMe1
    nlinarith [hweak, hsum, hMm, hMe, hn4, hd4]
  have hfinal := K8_le_of_layer_bounds P A U
    (B := C1 * (M : ℝ) ^ ε * ((U.card : ℝ) * ((A.card : ℝ) ^ 4)))
    (C := 648 * (M : ℝ) ^ ε * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 4)))
    (hGb M hM A hA U) hCbound
  have hE : ((B1.E4set P A).card : ℝ) = ∫ t in (0 : ℝ)..1, ‖B1.Ssum P A t‖ ^ 8 :=
    (B1.E4_eq_card P A).symm
  rw [hE]
  have h1 : (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by positivity
  have h2 : (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε * ((dU A U : ℝ) ^ 4) := by positivity
  have h3 : (0 : ℝ) ≤ 648 * (M : ℝ) ^ ε * ((U.card : ℝ) * ((A.card : ℝ) ^ 4)) := by
    positivity
  have h4 : (0 : ℝ) ≤ C1 * (M : ℝ) ^ ε * ((U.card : ℝ) * ((A.card : ℝ) ^ 4)) := by
    positivity
  nlinarith [hfinal, h1, h2, h3, h4, hC1pos.le, hMe, hn4, hd4, hU0]

/-! ## §6 除数函数界 τ(m) ≪ m^ε（自 v3/divbound/L1_Tau.lean 原样搬入） -/
/-
# 除数函数界 `τ(m) ≤ C_ε · m^ε`

初等证明（小素数 / 大素数分段）：

* 每个素数幂上 `a + 1 ≤ (2/γ²) · p^{aγ}`（`γ ≤ 1`）；
* 大素数 `p > 2^{1/γ}` 上更强：`a + 1 ≤ 2^a ≤ p^{aγ}`（不需要常数）；
* 小素数只有至多 `⌈2^{1/γ}⌉` 个，常数被吸收。

取 `γ = ε/2`（`ε ≤ 1`）得 `τ(m) ≤ (2/γ²)^{⌈2^{1/γ}⌉} · m^{ε/2} ≤ C · m^ε`。
`ε > 1` 时用平凡的 `τ(m) ≤ m ≤ m^ε`。

本文件独立于项目其余部分，只依赖 Mathlib。
-/

namespace TauBound

open Finset

/-! ## §1 三个纯初等的引理 -/

/-- `a + 1 ≤ 2 ^ a`（`a : ℕ`）。 -/
lemma succ_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ n ih =>
    have h1 : 0 < 2 ^ n := pow_pos (by norm_num) n
    rw [pow_succ]
    omega

/-- **关键不等式**：对 `0 < γ ≤ 1`、`a ≥ 1`，有 `a + 1 ≤ (2/γ²) · 2^{aγ}`。 -/
lemma succ_le_const_mul_rpow_two (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (a : ℕ) (ha : 1 ≤ a) :
    (a : ℝ) + 1 ≤ (2 / γ ^ 2) * (2 : ℝ) ^ ((a : ℝ) * γ) := by
  have ht : (0 : ℝ) ≤ (a : ℝ) * γ := by positivity
  -- 第一步：`a + 1 ≤ (aγ + 1)/γ`
  have hstep1 : (a : ℝ) + 1 ≤ ((a : ℝ) * γ + 1) / γ := by
    rw [le_div_iff₀ hγ0]
    nlinarith [ht, hγ1, hγ0]
  -- 第二步：`γ(aγ+1) ≤ 2·2^{aγ}`
  have hexp : (a : ℝ) * γ * Real.log 2 + 1 ≤ Real.exp ((a : ℝ) * γ * Real.log 2) :=
    Real.add_one_le_exp _
  have hrw : (2 : ℝ) ^ ((a : ℝ) * γ) = Real.exp (Real.log 2 * ((a : ℝ) * γ)) :=
    Real.rpow_def_of_pos (by norm_num) _
  have hlog : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hB : ((a : ℝ) * γ + 1) ≤ 2 * (2 : ℝ) ^ ((a : ℝ) * γ) := by
    rw [hrw, mul_comm (Real.log 2) ((a : ℝ) * γ)]
    nlinarith [hexp, ht, hlog]
  have hA : γ * ((a : ℝ) * γ + 1) ≤ ((a : ℝ) * γ + 1) := by
    nlinarith [ht, hγ1, hγ0]
  have hkey : γ * ((a : ℝ) * γ + 1) ≤ 2 * (2 : ℝ) ^ ((a : ℝ) * γ) := le_trans hA hB
  have h2 : ((a : ℝ) * γ + 1) / γ ≤ (2 / γ ^ 2) * (2 : ℝ) ^ ((a : ℝ) * γ) := by
    rw [div_le_iff₀ hγ0]
    rw [show (2 / γ ^ 2) * (2 : ℝ) ^ ((a : ℝ) * γ) * γ
        = (2 * (2 : ℝ) ^ ((a : ℝ) * γ)) / γ from by field_simp]
    rw [le_div_iff₀ hγ0]
    linarith [hkey]
  exact le_trans hstep1 h2

/-- **素数幂上的指数界**：`p ≥ 2`、`a ≥ 1`、`0 < γ ≤ 1` 时
`a + 1 ≤ (2/γ²) · p^{aγ}`。 -/
lemma succ_le_const_mul_prime_rpow (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) :
    (a : ℝ) + 1 ≤ (2 / γ ^ 2) * (p : ℝ) ^ ((a : ℝ) * γ) := by
  have hbase := succ_le_const_mul_rpow_two γ hγ0 hγ1 a ha
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hmono : (2 : ℝ) ^ ((a : ℝ) * γ) ≤ (p : ℝ) ^ ((a : ℝ) * γ) :=
    Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
  have hc : (0 : ℝ) ≤ 2 / γ ^ 2 := by positivity
  exact le_trans hbase (mul_le_mul_of_nonneg_left hmono hc)

/-- **大素数上不要常数**：`p^γ ≥ 2` 时 `a + 1 ≤ p^{aγ}`。 -/
lemma succ_le_prime_rpow_of_two_le_rpow (γ : ℝ)
    {p a : ℕ} (hpγ : (2 : ℝ) ≤ (p : ℝ) ^ γ) (ha : 1 ≤ a) :
    (a : ℝ) + 1 ≤ (p : ℝ) ^ ((a : ℝ) * γ) := by
  have h1 : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
    have := succ_le_two_pow a
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ a ≤ ((p : ℝ) ^ γ) ^ a :=
    pow_le_pow_left₀ (by norm_num) hpγ a
  have h3 : ((p : ℝ) ^ γ) ^ a = (p : ℝ) ^ ((a : ℝ) * γ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ γ) a]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ)) γ (a : ℝ)]
    rw [mul_comm γ (a : ℝ)]
  exact h1.trans (h2.trans h3.le)

/-! ## §2 主定理：`τ(m) ≤ C_ε · m^ε` -/

/-- 非负函数的逐点不等式给出乘积不等式（ℝ 版，供本文件使用）。 -/
lemma prod_le_prod_of_nonneg {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hga : 0 ≤ g a := hg a (Finset.mem_cons_self a s)
    have h1 : f a ≤ g a := h a (Finset.mem_cons_self a s)
    have h2 : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))
        (fun i hi => hg i (Finset.mem_cons.mpr (Or.inr hi)))
        (fun i hi => h i (Finset.mem_cons.mpr (Or.inr hi)))
    have h2' : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
    calc f a * ∏ i ∈ s, f i ≤ g a * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right h1 h2'
      _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left h2 hga

/-- **除数函数界**：对任意 `ε > 0` 存在常数 `C > 0`，使得所有 `m ≥ 1` 满足
`#{d | m : d} ≤ C · m^ε`。 -/
theorem card_divisors_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ((Nat.divisors m).card : ℝ) ≤ C * (m : ℝ) ^ ε := by
  by_cases hε1 : ε ≤ 1
  · -- `0 < ε ≤ 1`：取 `γ = ε/2`
    set γ : ℝ := ε / 2 with hγdef
    have hγ0 : 0 < γ := by positivity
    have hγ1 : γ ≤ 1 := by rw [hγdef]; linarith
    have hK1 : (1 : ℝ) ≤ 2 / γ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hγ0, hγ1]
    set B : ℕ := ⌈(2 : ℝ) ^ (1 / γ)⌉₊ with hBdef
    refine ⟨(2 / γ ^ 2) ^ B, by positivity, ?_⟩
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    -- `τ(m) = ∏_{p | m} (v_p + 1)`
    have hcard : ((Nat.divisors m).card : ℝ)
        = ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hm0]
      push_cast
      rfl
    rw [hcard]
    -- 分小素数 / 大素数
    have hsplit := Finset.prod_filter_mul_prod_filter_not m.primeFactors
      (fun p : ℕ => p ≤ B) (fun p : ℕ => ((m.factorization p : ℝ) + 1))
    have hsplitg := Finset.prod_filter_mul_prod_filter_not m.primeFactors
      (fun p : ℕ => p ≤ B) (fun p : ℕ => (p : ℝ) ^ ((m.factorization p : ℝ) * γ))
    -- 小素数部分：带常数 `2/γ²`
    have hsmall : ∏ p ∈ m.primeFactors.filter (fun p : ℕ => p ≤ B),
          ((m.factorization p : ℝ) + 1)
        ≤ (2 / γ ^ 2) ^ (m.primeFactors.filter (fun p : ℕ => p ≤ B)).card
          * ∏ p ∈ m.primeFactors.filter (fun p : ℕ => p ≤ B),
              (p : ℝ) ^ ((m.factorization p : ℝ) * γ) := by
      have h1 : ∏ p ∈ m.primeFactors.filter (fun p : ℕ => p ≤ B),
            ((m.factorization p : ℝ) + 1)
          ≤ ∏ p ∈ m.primeFactors.filter (fun p : ℕ => p ≤ B),
              ((2 / γ ^ 2) * (p : ℝ) ^ ((m.factorization p : ℝ) * γ)) := by
        refine prod_le_prod_of_nonneg _ (fun p _ => by positivity) (fun p _ => by positivity) ?_
        intro p hp
        have hpS : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
        have hmem := Nat.mem_primeFactors.mp hpS
        have hpos : 0 < m.factorization p :=
          hmem.1.factorization_pos_of_dvd hm0 hmem.2.1
        exact succ_le_const_mul_prime_rpow γ hγ0 hγ1 hmem.1.two_le hpos
      calc ∏ p ∈ m.primeFactors.filter (fun p : ℕ => p ≤ B),
            ((m.factorization p : ℝ) + 1)
          ≤ ∏ p ∈ m.primeFactors.filter (fun p : ℕ => p ≤ B),
              ((2 / γ ^ 2) * (p : ℝ) ^ ((m.factorization p : ℝ) * γ)) := h1
        _ = (2 / γ ^ 2) ^ (m.primeFactors.filter (fun p : ℕ => p ≤ B)).card
              * ∏ p ∈ m.primeFactors.filter (fun p : ℕ => p ≤ B),
                  (p : ℝ) ^ ((m.factorization p : ℝ) * γ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
    -- 大素数部分：不要常数
    have hlarge : ∏ p ∈ m.primeFactors.filter (fun p : ℕ => ¬ p ≤ B),
          ((m.factorization p : ℝ) + 1)
        ≤ ∏ p ∈ m.primeFactors.filter (fun p : ℕ => ¬ p ≤ B),
            (p : ℝ) ^ ((m.factorization p : ℝ) * γ) := by
      refine prod_le_prod_of_nonneg _ (fun p _ => by positivity) (fun p _ => by positivity) ?_
      intro p hp
      have hpS : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
      have hpB : B < p := by
        have := (Finset.mem_filter.mp hp).2
        omega
      have hmem := Nat.mem_primeFactors.mp hpS
      have hpos : 0 < m.factorization p :=
        hmem.1.factorization_pos_of_dvd hm0 hmem.2.1
      -- `p > B ≥ 2^{1/γ}`，故 `p^γ > 2`
      have hBle : (2 : ℝ) ^ (1 / γ) ≤ (B : ℝ) := Nat.le_ceil _
      have hpgt : (2 : ℝ) ^ (1 / γ) < (p : ℝ) :=
        lt_of_le_of_lt hBle (by exact_mod_cast hpB)
      have hpow2 : (2 : ℝ) ≤ (p : ℝ) ^ γ := by
        have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / γ) := by positivity
        have h := Real.rpow_lt_rpow (x := (2 : ℝ) ^ (1 / γ)) h0 hpgt hγ0
        have h2 : ((2 : ℝ) ^ (1 / γ)) ^ γ = 2 := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (1 / γ) γ,
            one_div_mul_cancel hγ0.ne', Real.rpow_one]
        linarith [h2.le, h.le]
      exact succ_le_prime_rpow_of_two_le_rpow γ hpow2 hpos
    -- 所有素数的 `p^{v_p γ}` 之积 `= m^γ`
    have hprod : ∏ p ∈ m.primeFactors, (p : ℝ) ^ ((m.factorization p : ℝ) * γ)
        = (m : ℝ) ^ γ := by
      have h1 : ∏ p ∈ m.primeFactors, (p : ℝ) ^ ((m.factorization p : ℝ) * γ)
          = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) ^ γ := by
        refine Finset.prod_congr rfl ?_
        intro p _
        rw [← Real.rpow_natCast (p : ℝ) (m.factorization p)]
        exact Real.rpow_mul (by positivity) _ _
      rw [h1, Real.finsetProd_rpow m.primeFactors
        (fun p => (p : ℝ) ^ (m.factorization p)) (fun p _ => by positivity) γ]
      have hprod2 : ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p) = (m : ℝ) := by
        have h2 := Nat.prod_primeFactors_pow_factorization hm0
        conv_rhs => rw [h2]
        push_cast
        rfl
      rw [hprod2]
    have hS1card : (m.primeFactors.filter (fun p : ℕ => p ≤ B)).card ≤ B := by
      have hsub : m.primeFactors.filter (fun p : ℕ => p ≤ B) ⊆ Finset.Icc 1 B := by
        intro p hp
        rw [Finset.mem_Icc]
        exact ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.one_lt.le,
          (Finset.mem_filter.mp hp).2⟩
      calc (m.primeFactors.filter (fun p : ℕ => p ≤ B)).card
          ≤ (Finset.Icc 1 B).card := Finset.card_le_card hsub
        _ = B := by simp
    calc ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1)
        = (∏ p ∈ m.primeFactors.filter (fun p : ℕ => p ≤ B),
              ((m.factorization p : ℝ) + 1))
          * ∏ p ∈ m.primeFactors.filter (fun p : ℕ => ¬ p ≤ B),
              ((m.factorization p : ℝ) + 1) := hsplit.symm
      _ ≤ ((2 / γ ^ 2) ^ (m.primeFactors.filter (fun p : ℕ => p ≤ B)).card
              * ∏ p ∈ m.primeFactors.filter (fun p : ℕ => p ≤ B),
                  (p : ℝ) ^ ((m.factorization p : ℝ) * γ))
            * ∏ p ∈ m.primeFactors.filter (fun p : ℕ => ¬ p ≤ B),
                (p : ℝ) ^ ((m.factorization p : ℝ) * γ) :=
          mul_le_mul hsmall hlarge (by positivity) (by positivity)
      _ = (2 / γ ^ 2) ^ (m.primeFactors.filter (fun p : ℕ => p ≤ B)).card
            * ∏ p ∈ m.primeFactors, (p : ℝ) ^ ((m.factorization p : ℝ) * γ) := by
          rw [mul_assoc, hsplitg]
      _ = (2 / γ ^ 2) ^ (m.primeFactors.filter (fun p : ℕ => p ≤ B)).card
            * (m : ℝ) ^ γ := by rw [hprod]
      _ ≤ (2 / γ ^ 2) ^ B * (m : ℝ) ^ γ := by
          have hp := pow_le_pow_right₀ hK1 hS1card
          exact mul_le_mul_of_nonneg_right hp (by positivity)
      _ ≤ (2 / γ ^ 2) ^ B * (m : ℝ) ^ ε := by
          have hle : (m : ℝ) ^ γ ≤ (m : ℝ) ^ ε :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by rw [hγdef]; linarith)
          exact mul_le_mul_of_nonneg_left hle (by positivity)
  · -- `ε > 1`：`τ(m) ≤ m ≤ m^ε`
    refine ⟨1, one_pos, ?_⟩
    intro m hm
    have h1 : ((Nat.divisors m).card : ℝ) ≤ (m : ℝ) := by
      have := Nat.card_divisors_le_self m
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ ε := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm1 (le_of_lt (not_le.mp hε1))
    calc ((Nat.divisors m).card : ℝ) ≤ (m : ℝ) := h1
      _ ≤ (m : ℝ) ^ ε := h2
      _ = 1 * (m : ℝ) ^ ε := by ring

end TauBound


/-! ## §7 三次多项式的差因式分解、二次根数界与除数计数 -/



/-! ### §7.1 求值展开与因式分解 -/
/-- `P(x)` 的四项展开。 -/
theorem eval_eq_four (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 0 + P.coeff 1 * x + P.coeff 2 * x ^ 2 + P.coeff 3 * x ^ 3 := by
  rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega) x]
  simp [Finset.sum_range_succ]

/-- **因式分解**：`P(x) - P(y) = (x - y) * (c₁ + c₂(x+y) + c₃(x²+xy+y²))`。 -/
theorem eval_sub_eval_eq (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (x y : ℤ) :
    P.eval x - P.eval y
      = (x - y) * (P.coeff 1 + P.coeff 2 * (x + y)
          + P.coeff 3 * (x ^ 2 + x * y + y ^ 2)) := by
  have hx := eval_eq_four P hdeg x
  have hy := eval_eq_four P hdeg y
  rw [hx, hy]
  ring


/-! ### §7.2 二次方程与根数界 -/
/-- 关于 `b` 的二次方程（固定差 `h` 与目标值 `v`）。 -/
def quadPoly (c1 c2 c3 h v : ℤ) : Polynomial ℤ :=
  Polynomial.C (3 * c3 * h) * Polynomial.X ^ 2
    + Polynomial.C (2 * c2 * h + 3 * c3 * h ^ 2) * Polynomial.X
    + Polynomial.C (c1 * h + c2 * h ^ 2 + c3 * h ^ 3 - v)

/-- 二次方程求值。 -/
theorem quadPoly_eval (c1 c2 c3 h v b : ℤ) :
    (quadPoly c1 c2 c3 h v).eval b
      = 3 * c3 * h * b ^ 2 + (2 * c2 * h + 3 * c3 * h ^ 2) * b
          + (c1 * h + c2 * h ^ 2 + c3 * h ^ 3 - v) := by
  simp [quadPoly]

/-- 首项系数非零时次数为 2。 -/
theorem quadPoly_natDegree (c1 c2 c3 h v : ℤ) (hc3 : c3 ≠ 0) (hh : h ≠ 0) :
    (quadPoly c1 c2 c3 h v).natDegree = 2 := by
  have ha : 3 * c3 * h ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · norm_num at h2
      · exact hc3 h2
    · exact hh h1
  have hq := Polynomial.natDegree_quadratic (a := 3 * c3 * h)
    (b := 2 * c2 * h + 3 * c3 * h ^ 2) (c := c1 * h + c2 * h ^ 2 + c3 * h ^ 3 - v) ha
  simpa [quadPoly] using hq

/-- 本原多项式非零。 -/
theorem quadPoly_ne_zero (c1 c2 c3 h v : ℤ) (hc3 : c3 ≠ 0) (hh : h ≠ 0) :
    quadPoly c1 c2 c3 h v ≠ 0 := by
  intro h0
  have := quadPoly_natDegree c1 c2 c3 h v hc3 hh
  rw [h0] at this
  simp at this

/-- 三次多项式的首项系数非零。 -/
theorem coeff_three_ne_zero (P : Polynomial ℤ) (hdeg : P.natDegree = 3) : P.coeff 3 ≠ 0 := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0] at hdeg
    simp at hdeg
  rw [← hdeg, Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hP0


/-! ### §7.3 固定差的 fiber 至多 2 个 -/
/-- **固定 `h ≠ 0`：`P(b+h) - P(b) = v` 在 `b` 上至多 2 解**（差为 `h`、`P`-差为 `v` 的对至多 2 个）。 -/
theorem fiber_diff_card_le_two (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (A : Finset ℕ) (h v : ℤ) (hh : h ≠ 0) :
    (((A ×ˢ A).filter
      (fun p : ℕ × ℕ => diffMap p = h ∧ P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = v)).card) ≤ 2 := by
  classical
  have hc3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hdeg
  set R : Polynomial ℤ := quadPoly (P.coeff 1) (P.coeff 2) (P.coeff 3) h v with hRdef
  have hR0 : R ≠ 0 := quadPoly_ne_zero _ _ _ _ _ hc3 hh
  have hRdeg : R.natDegree = 2 := quadPoly_natDegree _ _ _ _ _ hc3 hh
  set T : Finset (ℕ × ℕ) :=
    (A ×ˢ A).filter
      (fun p : ℕ × ℕ => diffMap p = h ∧ P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = v) with hTdef
  have hTp : ∀ p ∈ T, diffMap p = h ∧ P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = v := by
    intro p hp
    rw [hTdef] at hp
    exact (Finset.mem_filter.mp hp).2
  -- 映射 `p ↦ (p.2 : ℤ)` 在 `T` 上单射
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.2 : ℤ)) ↑T := by
    intro p hp q hq hpq
    have hp' := hTp p hp
    have hq' := hTp q hq
    have h3 : (p.1 : ℤ) = (q.1 : ℤ) := by
      have hpd := hp'.1
      have hqd := hq'.1
      simp only [diffMap] at hpd hqd
      have hpq' : (p.2 : ℤ) = (q.2 : ℤ) := hpq
      rw [hpq'] at hpd
      linarith
    exact Prod.ext (by exact_mod_cast h3) (Nat.cast_injective hpq)
  -- `T` 的元素对应二次方程的根
  have hmem : ∀ p ∈ T, R.eval (p.2 : ℤ) = 0 := by
    intro p hp
    obtain ⟨hpd, hpv⟩ := hTp p hp
    have h1 : (p.1 : ℤ) = (p.2 : ℤ) + h := by
      simp only [diffMap] at hpd
      linarith
    rw [h1] at hpv
    rw [eval_sub_eval_eq P hdeg] at hpv
    rw [show ((p.2 : ℤ) + h) - (p.2 : ℤ) = h from by ring] at hpv
    rw [hRdef, quadPoly_eval]
    linear_combination hpv
  have hcard1 : T.card = (T.image (fun p : ℕ × ℕ => (p.2 : ℤ))).card :=
    (Finset.card_image_of_injOn hinj).symm
  have hsub : T.image (fun p : ℕ × ℕ => (p.2 : ℤ)) ⊆ R.roots.toFinset := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    exact Multiset.mem_toFinset.mpr (by
      rw [Polynomial.mem_roots hR0]
      exact hmem p hp)
  rw [hcard1]
  calc (T.image (fun p : ℕ × ℕ => (p.2 : ℤ))).card
      ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ R.roots.card := Multiset.toFinset_card_le _
    _ ≤ 2 := by
        have h := Polynomial.card_roots' (p := R)
        rw [hRdeg] at h
        omega


/-! ### §7.4 整数约数个数 -/
/-- `{h : ℤ | h ∣ v, h ≠ 0}` 的基数 ≤ `2 * τ(|v|)`。 -/
theorem card_int_divisors_le_two_mul (v : ℤ) (Hs : Finset ℤ)
    (hdvd : ∀ h ∈ Hs, h ∣ v) (hv0 : v ≠ 0) :
    Hs.card ≤ 2 * (v.natAbs).divisors.card := by
  classical
  have hvabs : v.natAbs ≠ 0 := by
    intro h0
    exact hv0 (Int.natAbs_eq_zero.mp h0)
  have hdiv : ∀ h ∈ Hs, h.natAbs ∈ (v.natAbs).divisors := by
    intro h hh
    rw [Nat.mem_divisors]
    exact ⟨(Int.natAbs_dvd_natAbs).mpr (hdvd h hh), hvabs⟩
  -- 非负部分
  set Hp : Finset ℤ := Hs.filter (fun h => 0 ≤ h) with hHp
  set Hn : Finset ℤ := Hs.filter (fun h => h < 0) with hHn
  have hsplit : Hs.card = Hp.card + Hn.card := by
    have hthis := Finset.card_filter_add_card_filter_not (s := Hs) (p := fun h : ℤ => 0 ≤ h)
    have hHn' : Hs.filter (fun h : ℤ => ¬ 0 ≤ h) = Hn := by
      rw [hHn]
      congr 1
      ext h
      simp only [not_le]
    rw [hHn'] at hthis
    exact hthis.symm
  have hinjP : Set.InjOn (fun h : ℤ => h.natAbs) ↑Hp := by
    intro x hx y hy hxy
    have hx' : 0 ≤ x := by
      rw [hHp] at hx
      exact (Finset.mem_filter.mp hx).2
    have hy' : 0 ≤ y := by
      rw [hHp] at hy
      exact (Finset.mem_filter.mp hy).2
    exact (Int.natAbs_inj_of_nonneg_of_nonneg hx' hy').mp hxy
  have hinjN : Set.InjOn (fun h : ℤ => h.natAbs) ↑Hn := by
    intro x hx y hy hxy
    have hx' : x < 0 := by
      rw [hHn] at hx
      exact (Finset.mem_filter.mp hx).2
    have hy' : y < 0 := by
      rw [hHn] at hy
      exact (Finset.mem_filter.mp hy).2
    exact (Int.natAbs_inj_of_nonpos_of_nonpos (le_of_lt hx') (le_of_lt hy')).mp hxy
  have hPle : Hp.card ≤ (v.natAbs).divisors.card := by
    have himg : (Hp.image (fun h : ℤ => h.natAbs)).card = Hp.card := Finset.card_image_of_injOn hinjP
    rw [← himg]
    exact Finset.card_le_card (fun d hd => by
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hd
      have hsub : Hp ⊆ Hs := by rw [hHp]; exact Finset.filter_subset _ _
      exact hdiv h (hsub hh))
  have hNle : Hn.card ≤ (v.natAbs).divisors.card := by
    have himg : (Hn.image (fun h : ℤ => h.natAbs)).card = Hn.card := Finset.card_image_of_injOn hinjN
    rw [← himg]
    exact Finset.card_le_card (fun d hd => by
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hd
      have hsub : Hn ⊆ Hs := by rw [hHn]; exact Finset.filter_subset _ _
      exact hdiv h (hsub hh))
  omega

/-- **`P`-差为 `v ≠ 0` 的对数 ≤ `4 τ(|v|)`**（按差 `h` 分桶：`h ∣ v`、每桶 ≤ 2 个）。 -/
theorem pair_v_card_le_four_tau (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    (v : ℤ) (hv : v ≠ 0) :
    (((A ×ˢ A).filter
      (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = v)).card)
      ≤ 4 * ((v.natAbs).divisors.card) := by
  classical
  set T : Finset (ℕ × ℕ) :=
    (A ×ˢ A).filter (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = v) with hTdef
  set Himg : Finset ℤ := T.image diffMap with hHimg
  have hTp : ∀ p ∈ T, P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = v := by
    intro p hp
    rw [hTdef] at hp
    exact (Finset.mem_filter.mp hp).2
  have hTA : ∀ p ∈ T, p ∈ A ×ˢ A := by
    intro p hp
    rw [hTdef] at hp
    exact (Finset.mem_filter.mp hp).1
  have hfib : T.card = ∑ b ∈ Himg, (T.filter (fun a => diffMap a = b)).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := diffMap) (s := T) (t := Himg) ?_
    intro x hx
    rw [hHimg]
    exact Finset.mem_image_of_mem diffMap hx
  -- 每个桶 ≤ 2
  have hterm : ∀ b ∈ Himg, (T.filter (fun a => diffMap a = b)).card ≤ 2 := by
    intro b hb
    obtain ⟨p, hpT, hpb⟩ := Finset.mem_image.mp (by rw [← hHimg]; exact hb)
    have hbne : b ≠ 0 := by
      intro h0
      have hp1 := hTp p hpT
      have hd : diffMap p = 0 := by rw [hpb, h0]
      have hcast : (p.1 : ℤ) = (p.2 : ℤ) := by
        have h2 := hd
        simp only [diffMap] at h2
        linarith
      have heq : p.1 = p.2 := Nat.cast_injective hcast
      rw [heq] at hp1
      exact hv (by simpa using hp1.symm)
    have hsub : T.filter (fun a => diffMap a = b) ⊆
        (A ×ˢ A).filter
          (fun q : ℕ × ℕ => diffMap q = b ∧ P.eval (q.1 : ℤ) - P.eval (q.2 : ℤ) = v) := by
      intro q hq
      obtain ⟨hqT, hqd⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hTA q hqT, hqd, hTp q hqT⟩
    exact le_trans (Finset.card_le_card hsub) (fiber_diff_card_le_two P hdeg A b v hbne)
  have hsum : T.card ≤ 2 * Himg.card := by
    rw [hfib]
    calc ∑ b ∈ Himg, (T.filter (fun a => diffMap a = b)).card
        ≤ ∑ b ∈ Himg, 2 := Finset.sum_le_sum hterm
      _ = 2 * Himg.card := by
          rw [Finset.sum_const, smul_eq_mul]
          ring
  -- 桶标签集：非零且整除 `v`
  have hdvd : ∀ h ∈ Himg, h ∣ v := by
    intro h hh
    obtain ⟨p, hpT, hpb⟩ := Finset.mem_image.mp (by rw [← hHimg]; exact hh)
    have hsub : (p.1 : ℤ) - (p.2 : ℤ) ∣ P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) :=
      Polynomial.sub_dvd_eval_sub (p.1 : ℤ) (p.2 : ℤ) P
    have hval : P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = v := hTp p hpT
    rw [hval] at hsub
    have hdm : (p.1 : ℤ) - (p.2 : ℤ) = h := by
      have h' := hpb
      simp only [diffMap] at h'
      exact h'
    rw [← hdm]
    exact hsub
  have hne : ∀ h ∈ Himg, h ≠ 0 := by
    intro h hh
    obtain ⟨p, hpT, hpb⟩ := Finset.mem_image.mp (by rw [← hHimg]; exact hh)
    intro h0
    have hp1 := hTp p hpT
    have hd : diffMap p = 0 := by rw [hpb, h0]
    have hcast : (p.1 : ℤ) = (p.2 : ℤ) := by
      have h2 := hd
      simp only [diffMap] at h2
      linarith
    have heq : p.1 = p.2 := Nat.cast_injective hcast
    rw [heq] at hp1
    exact hv (by simpa using hp1.symm)
  have hHcard := card_int_divisors_le_two_mul v Himg hdvd hv
  omega



/-! ## §8 `∫‖H_*‖²` 的二阶矩展开（正交性） -/

/-- `H_*` 中每个对的相位频率 `P(a) - P(b)`。 -/
def Hfreq (P : Polynomial ℤ) (p : ℕ × ℕ) : ℤ := P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ)

lemma flatTerm_eq_efun (P : Polynomial ℤ) (t : ℝ) (p : ℕ × ℕ) :
    flatTerm P t p = B1.efun (Hfreq P p) t := rfl

/-- 点态展开：`H_* · conj H_* = Σ_{p,q} e((freq p - freq q) t)`。 -/
lemma Hstar_mul_conj_eq (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (t : ℝ) :
    Hstar P A U t * conj (Hstar P A U t)
      = ∑ p ∈ starSet P A U, ∑ q ∈ starSet P A U,
          B1.efun (Hfreq P p - Hfreq P q) t := by
  rw [Hstar, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  show flatTerm P t p * conj (flatTerm P t q) = B1.efun (Hfreq P p - Hfreq P q) t
  rw [flatTerm_eq_efun, flatTerm_eq_efun, B1.efun_conj, ← B1.efun_add, sub_eq_add_neg]

/-- **二阶矩恒等式**：`∫‖H_*‖² = Σ_{p,q ∈ starSet} [freq p = freq q]`。 -/
lemma integral_Hstar_sq_eq (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 2)
      = ∑ p ∈ starSet P A U, ∑ q ∈ starSet P A U,
          (if Hfreq P p = Hfreq P q then (1 : ℝ) else 0) := by
  have hstep1 : (((∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 2) : ℝ) : ℂ)
      = ∫ t in (0 : ℝ)..1, (Hstar P A U t * conj (Hstar P A U t)) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr (fun t _ => ofReal_sq_norm_sq _)
  have hstep2 : (∫ t in (0 : ℝ)..1, (Hstar P A U t * conj (Hstar P A U t)))
      = ∑ p ∈ starSet P A U, ∑ q ∈ starSet P A U,
          ∫ t in (0 : ℝ)..1, B1.efun (Hfreq P p - Hfreq P q) t := by
    simp_rw [Hstar_mul_conj_eq]
    exact B1.integral_sum_sum_efun (0 : ℝ) 1 (starSet P A U) (starSet P A U)
      (fun p q => Hfreq P p - Hfreq P q)
  have hstep3 : (∑ p ∈ starSet P A U, ∑ q ∈ starSet P A U,
        ∫ t in (0 : ℝ)..1, B1.efun (Hfreq P p - Hfreq P q) t)
      = ∑ p ∈ starSet P A U, ∑ q ∈ starSet P A U,
          (if Hfreq P p = Hfreq P q then (1 : ℂ) else 0) := by
    simp only [B1.integral_efun, sub_eq_zero]
  have hmain : (((∫ t in (0 : ℝ)..1, ‖Hstar P A U t‖ ^ 2) : ℝ) : ℂ)
      = ∑ p ∈ starSet P A U, ∑ q ∈ starSet P A U,
          (if Hfreq P p = Hfreq P q then (1 : ℂ) else 0) := by
    rw [hstep1, hstep2, hstep3]
  have hre : (∑ p ∈ starSet P A U, ∑ q ∈ starSet P A U,
        (if Hfreq P p = Hfreq P q then (1 : ℂ) else 0)).re
      = ∑ p ∈ starSet P A U, ∑ q ∈ starSet P A U,
          (if Hfreq P p = Hfreq P q then (1 : ℝ) else 0) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    by_cases hc : Hfreq P p = Hfreq P q
    · simp [hc]
    · simp [hc]
  have hfin := congrArg Complex.re hmain
  rw [Complex.ofReal_re, hre] at hfin
  exact hfin


/-! ## §9 系数界：`|P(a)| ≤ C_P M³` -/

/-- 四次系数绝对值之和（`+1` 保证正性）。 -/
def coefSum (P : Polynomial ℤ) : ℝ := (∑ i ∈ Finset.range 4, |((P.coeff i : ℤ) : ℝ)|) + 1

/-- `coefSum` 为正。 -/
lemma coefSum_pos (P : Polynomial ℤ) : 0 < coefSum P := by
  have h1 : (0 : ℝ) ≤ ∑ i ∈ Finset.range 4, |((P.coeff i : ℤ) : ℝ)| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg _)
  simp only [coefSum]
  linarith

/-- **求值界**：`|P(a)| ≤ C_P M³`（`deg P = 3`、`a ≤ M`、`M ≥ 1`）。 -/
lemma eval_abs_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (a M : ℕ) (hM : 1 ≤ M)
    (ha : a ≤ M) :
    |((P.eval (a : ℤ) : ℤ) : ℝ)| ≤ coefSum P * (M : ℝ) ^ 3 := by
  have haM : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast ha
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hval : ((P.eval (a : ℤ) : ℤ) : ℝ)
      = ∑ i ∈ Finset.range 4, ((P.coeff i : ℤ) : ℝ) * (a : ℝ) ^ i := by
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega) (a : ℤ)]
    push_cast
    rfl
  rw [hval]
  calc |∑ i ∈ Finset.range 4, ((P.coeff i : ℤ) : ℝ) * (a : ℝ) ^ i|
      ≤ ∑ i ∈ Finset.range 4, |((P.coeff i : ℤ) : ℝ) * (a : ℝ) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range 4, |((P.coeff i : ℤ) : ℝ)| * (M : ℝ) ^ 3 := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hi4 : i < 4 := Finset.mem_range.mp hi
        have hpow : (0 : ℝ) ≤ (a : ℝ) ^ i := by positivity
        have habs : |((P.coeff i : ℤ) : ℝ) * (a : ℝ) ^ i|
            = |((P.coeff i : ℤ) : ℝ)| * (a : ℝ) ^ i := by
          rw [abs_mul, abs_of_nonneg hpow]
        rw [habs]
        have hstep : (a : ℝ) ^ i ≤ (M : ℝ) ^ 3 := by
          calc (a : ℝ) ^ i ≤ (M : ℝ) ^ i := pow_le_pow_left₀ ha0 haM i
            _ ≤ (M : ℝ) ^ 3 := pow_le_pow_right₀ hM1 (by omega)
        exact mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
    _ = (∑ i ∈ Finset.range 4, |((P.coeff i : ℤ) : ℝ)|) * (M : ℝ) ^ 3 := by
        rw [Finset.sum_mul]
    _ ≤ coefSum P * (M : ℝ) ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simp only [coefSum]
        linarith

/-- **差值的界**：`|P(a) - P(b)| ≤ 2 C_P M³`。 -/
lemma freq_abs_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (M : ℕ) (hM : 1 ≤ M)
    (a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    |((Hfreq P (a, b) : ℤ) : ℝ)| ≤ 2 * coefSum P * (M : ℝ) ^ 3 := by
  have h1 := eval_abs_le P hdeg a M hM ha
  have h2 := eval_abs_le P hdeg b M hM hb
  have h3 : ((Hfreq P (a, b) : ℤ) : ℝ)
      = ((P.eval (a : ℤ) : ℤ) : ℝ) - ((P.eval (b : ℤ) : ℤ) : ℝ) := by
    simp only [Hfreq]
    push_cast
    ring
  rw [h3]
  have h4 : |((P.eval (a : ℤ) : ℤ) : ℝ) - ((P.eval (b : ℤ) : ℤ) : ℝ)|
      ≤ |((P.eval (a : ℤ) : ℤ) : ℝ)| + |((P.eval (b : ℤ) : ℤ) : ℝ)| := by
    rw [abs_le]
    constructor <;>
      linarith [le_abs_self ((P.eval (a : ℤ) : ℤ) : ℝ), neg_abs_le ((P.eval (a : ℤ) : ℤ) : ℝ),
        le_abs_self ((P.eval (b : ℤ) : ℤ) : ℝ), neg_abs_le ((P.eval (b : ℤ) : ℤ) : ℝ)]
  linarith

/-! ## §10 除数函数界的落地：`τ(|v|) ≤ C_τ C_b^{η/3} M^η` -/

/-- 由 `|v| ≤ C_b M³` 与 `τ(m) ≤ C_τ m^{η/3}` 得 `τ(|v|) ≤ C_τ C_b^{η/3} M^η`。 -/
lemma tau_natAbs_le (v : ℤ) (Cτ Cb Mx : ℝ) (η : ℝ) (hη : 0 < η)
    (hCτ : ∀ m : ℕ, 1 ≤ m → ((Nat.divisors m).card : ℝ) ≤ Cτ * (m : ℝ) ^ (η / 3))
    (hv : v ≠ 0) (hCb : 0 ≤ Cb) (hMx : 0 ≤ Mx)
    (hbound : |((v : ℤ) : ℝ)| ≤ Cb * Mx ^ 3) :
    ((v.natAbs).divisors.card : ℝ) ≤ Cτ * Cb ^ (η / 3) * Mx ^ η := by
  have hCτpos : 0 < Cτ := lt_of_lt_of_le one_pos (by simpa using hCτ 1 le_rfl)
  have hpos : 1 ≤ v.natAbs := by
    have hne : v.natAbs ≠ 0 := by
      intro h0
      exact hv (Int.natAbs_eq_zero.mp h0)
    omega
  have h1 := hCτ v.natAbs hpos
  have hcast : ((v.natAbs : ℕ) : ℝ) = |((v : ℤ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hcast] at h1
  have h2 : |((v : ℤ) : ℝ)| ^ (η / 3) ≤ (Cb * Mx ^ 3) ^ (η / 3) :=
    Real.rpow_le_rpow (abs_nonneg _) hbound (by positivity)
  have h3 : (Cb * Mx ^ 3) ^ (η / 3) = Cb ^ (η / 3) * Mx ^ η := by
    rw [Real.mul_rpow hCb (by positivity)]
    congr 1
    rw [show Mx ^ 3 = Mx ^ (3 : ℝ) from (Real.rpow_natCast Mx 3).symm]
    rw [← Real.rpow_mul hMx 3 (η / 3)]
    rw [show (3 : ℝ) * (η / 3) = η by ring]
  calc ((v.natAbs).divisors.card : ℝ) ≤ Cτ * |((v : ℤ) : ℝ)| ^ (η / 3) := h1
    _ ≤ Cτ * (Cb * Mx ^ 3) ^ (η / 3) :=
        mul_le_mul_of_nonneg_left h2 hCτpos.le
    _ = Cτ * (Cb ^ (η / 3) * Mx ^ η) := by rw [h3]
    _ = Cτ * Cb ^ (η / 3) * Mx ^ η := by ring


/-! ## §11 `HH2Hyp` 的证明（`c_v ≪ M^η` + 二阶矩正交性） -/

/-- `pair_v_card_le_four_tau` 的实数版。 -/
lemma pair_v_card_le_four_tau_real (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (A : Finset ℕ) (v : ℤ) (hv : v ≠ 0) :
    ((((A ×ˢ A).filter
      (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = v)).card : ℝ))
      ≤ 4 * ((v.natAbs).divisors.card : ℝ) := by
  have h := pair_v_card_le_four_tau P hdeg A v hv
  have hcast : ((4 * (v.natAbs).divisors.card : ℕ) : ℝ)
      = 4 * (((v.natAbs).divisors.card : ℕ) : ℝ) := by
    push_cast
    ring
  calc (((A ×ˢ A).filter
        (fun p : ℕ × ℕ => P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = v)).card : ℝ)
      ≤ ((4 * (v.natAbs).divisors.card : ℕ) : ℝ) := by exact_mod_cast h
    _ = 4 * ((v.natAbs).divisors.card : ℝ) := hcast

/-- **深层条件 `HH2Hyp` 成立**：`∫‖H_*‖² ≤ C M^η d_U`。 -/
theorem HH2Hyp_proved (P : Polynomial ℤ) (hdeg : P.natDegree = 3) : HH2Hyp P := by
  intro η hη
  obtain ⟨Cτ, hCτpos, hCτ⟩ := TauBound.card_divisors_le_rpow (η / 3) (by linarith)
  have hK : (0 : ℝ) < 2 * coefSum P := by
    have h := coefSum_pos P
    linarith
  refine ⟨4 * Cτ * (2 * coefSum P) ^ (η / 3), ?_, ?_⟩
  · have : (0 : ℝ) < (2 * coefSum P) ^ (η / 3) := Real.rpow_pos_of_pos hK _
    positivity
  intro M hM A hA U
  have hM1 : 1 ≤ M := by omega
  set S : Finset (ℕ × ℕ) := starSet P A U with hS
  have hSA : ∀ p ∈ S, p ∈ A ×ˢ A := by
    intro p hp
    rw [hS] at hp
    exact (Finset.mem_filter.mp hp).1
  have hSne : ∀ p ∈ S, Hfreq P p ≠ 0 := by
    intro p hp
    rw [hS] at hp
    have hne := (Finset.mem_filter.mp hp).2.2
    intro h0
    apply hne
    simp only [Hfreq] at h0
    linarith
  -- 每个频率桶 ≤ `4 C_τ (2C_P)^{η/3} M^η`
  have hfiber : ∀ p ∈ S, (∑ q ∈ S, (if Hfreq P q = Hfreq P p then (1 : ℝ) else 0))
      ≤ 4 * Cτ * (2 * coefSum P) ^ (η / 3) * (M : ℝ) ^ η := by
    intro p hp
    have hpAA : p ∈ A ×ˢ A := hSA p hp
    have hp1A : p.1 ∈ A := (Finset.mem_product.mp hpAA).1
    have hp2A : p.2 ∈ A := (Finset.mem_product.mp hpAA).2
    have hp1M : p.1 ≤ M := (Finset.mem_Icc.mp (hA hp1A)).2
    have hp2M : p.2 ≤ M := (Finset.mem_Icc.mp (hA hp2A)).2
    have hv := hSne p hp
    have h1 : (∑ q ∈ S, (if Hfreq P q = Hfreq P p then (1 : ℝ) else 0))
        = ((S.filter (fun q => Hfreq P q = Hfreq P p)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    rw [h1]
    have h2 : ((S.filter (fun q => Hfreq P q = Hfreq P p)).card : ℝ)
        ≤ (((A ×ˢ A).filter (fun q : ℕ × ℕ => Hfreq P q = Hfreq P p)).card : ℝ) := by
      have hsub : S.filter (fun q => Hfreq P q = Hfreq P p)
          ⊆ (A ×ˢ A).filter (fun q : ℕ × ℕ => Hfreq P q = Hfreq P p) := by
        intro q hq
        exact Finset.mem_filter.mpr
          ⟨hSA q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
      exact_mod_cast Finset.card_le_card hsub
    have h3 : (((A ×ˢ A).filter (fun q : ℕ × ℕ => Hfreq P q = Hfreq P p)).card : ℝ)
        ≤ 4 * (((Hfreq P p).natAbs).divisors.card : ℝ) := by
      have h := pair_v_card_le_four_tau_real P hdeg A (Hfreq P p) hv
      simp only [Hfreq] at h ⊢
      exact h
    have h4 : (((Hfreq P p).natAbs).divisors.card : ℝ)
        ≤ Cτ * (2 * coefSum P) ^ (η / 3) * (M : ℝ) ^ η := by
      refine tau_natAbs_le (Hfreq P p) Cτ (2 * coefSum P) (M : ℝ) η hη hCτ hv hK.le
        (by positivity) ?_
      exact freq_abs_le P hdeg M hM1 p.1 p.2 hp1M hp2M
    linarith
  -- 内层顺序翻转
  have hflip : (∑ p ∈ S, ∑ q ∈ S, (if Hfreq P p = Hfreq P q then (1 : ℝ) else 0))
      = ∑ p ∈ S, ∑ q ∈ S, (if Hfreq P q = Hfreq P p then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    by_cases hc : Hfreq P p = Hfreq P q
    · simp only [hc]
    · simp [hc, Ne.symm hc]
  have hsum2 : (∑ p ∈ S, ∑ q ∈ S, (if Hfreq P q = Hfreq P p then (1 : ℝ) else 0))
      ≤ (S.card : ℝ) * (4 * Cτ * (2 * coefSum P) ^ (η / 3) * (M : ℝ) ^ η) := by
    calc (∑ p ∈ S, ∑ q ∈ S, (if Hfreq P q = Hfreq P p then (1 : ℝ) else 0))
        ≤ ∑ _p ∈ S, (4 * Cτ * (2 * coefSum P) ^ (η / 3) * (M : ℝ) ^ η) :=
          Finset.sum_le_sum hfiber
      _ = (S.card : ℝ) * (4 * Cτ * (2 * coefSum P) ^ (η / 3) * (M : ℝ) ^ η) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hSdU : (S.card : ℝ) ≤ (dU A U : ℝ) := by
    have hc : S.card ≤ dU A U := by
      rw [hS]
      refine Finset.card_le_card (fun p hp => ?_)
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    exact_mod_cast hc
  rw [integral_Hstar_sq_eq P A U]
  calc (∑ p ∈ starSet P A U, ∑ q ∈ starSet P A U,
        (if Hfreq P p = Hfreq P q then (1 : ℝ) else 0))
      = ∑ p ∈ S, ∑ q ∈ S, (if Hfreq P p = Hfreq P q then (1 : ℝ) else 0) := by rw [hS]
    _ = ∑ p ∈ S, ∑ q ∈ S, (if Hfreq P q = Hfreq P p then (1 : ℝ) else 0) := hflip
    _ ≤ (S.card : ℝ) * (4 * Cτ * (2 * coefSum P) ^ (η / 3) * (M : ℝ) ^ η) := hsum2
    _ ≤ (dU A U : ℝ) * (4 * Cτ * (2 * coefSum P) ^ (η / 3) * (M : ℝ) ^ η) := by
        refine mul_le_mul_of_nonneg_right hSdU ?_
        have hpos : (0 : ℝ) < (2 * coefSum P) ^ (η / 3) := Real.rpow_pos_of_pos hK _
        positivity
    _ = 4 * Cτ * (2 * coefSum P) ^ (η / 3) * (M : ℝ) ^ η * (dU A U : ℝ) := by ring

/-- **`HEst` 成立**：`∫‖H‖⁴ ≤ C M^η (n⁴ + d_U³)`。 -/
theorem HEst_proved (P : Polynomial ℤ) (hdeg : P.natDegree = 3) : HEst P :=
  H4Hyp_of_HH2 P hdeg (HH2Hyp_proved P hdeg)

/-! ## §12 主定理：只剩一条（或零条新）层假设 -/

/-- **定理 (1)**：只条件于保留层估计 `GKEst`（遗漏层不再需要假设）。 -/
theorem E4_le_of_GKEst (P : Polynomial ℤ) (hG : GKEst P) (hdeg : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ∀ (U : Finset ℤ),
        ((B1.E4set P A).card : ℝ)
          ≤ C * (M : ℝ) ^ ε
              * ((1 + (U.card : ℝ)) * ((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3)) :=
  E4_le_of_diffLayer P hG (HEst_proved P hdeg) ε hε

/-- **定理 (1)（`QDSumHyp` 版）**：`GKEst` 由层 3 的除数机器提供，故只剩 `QDSumHyp` 一条假设。 -/
theorem E4_le_of_QDSum_only (P : Polynomial ℤ) (hQD : QDSumHyp P) (hdeg : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ∀ (U : Finset ℤ),
        ((B1.E4set P A).card : ℝ)
          ≤ C * (M : ℝ) ^ ε
              * ((1 + (U.card : ℝ)) * ((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3)) :=
  E4_le_of_diffLayer P (GKEst_of_QDSum P hQD) (HEst_proved P hdeg) ε hε



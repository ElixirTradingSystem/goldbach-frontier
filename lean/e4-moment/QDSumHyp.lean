import Mathlib

/-!
# QDSum6 — 收尾：把除数函数界 `tau(m) <<_eps m^eps` 接进链，得到无额外假设的 QDSumHyp

单体文件（import Mathlib；无占位符、无全局选项；行首不以 add_ 起头）。
内容分区：
* B1      —— 相位 e(k alpha) 与正交性（承 qdsum4/P1_Identity.lean）
* QDS3    —— 计数层 + 积分恒等式 + 纤维重组（承 qdsum4/Q4_Main.lean）
* QDS3 §2b —— q_U(0) <= 3n^2 与 q_U(l) <= 4*tau(|l|)^2（承 qdsum4/QDSum2.lean）
* QDS3 §P2 —— 三次系数分解（承 qdsum4/P2_Interface.lean）
* QDS3 §F  —— 最终装配（新增）
-/

/-! ## §L1 除数函数界（逐字移植自 `v3/divbound/L1_Tau.lean`，命名空间原样保留）

`card_divisors_le_rpow`：对任意 `eps > 0` 存在 `C > 0`，使所有 `m >= 1` 满足
`#(Nat.divisors m) <= C * m^eps`。证明为初等分段估计（小素数带常数、大素数不要常数），
只依赖 Mathlib。
-/
namespace DivBound.L1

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

end DivBound.L1


namespace QDS6Root

namespace B1

open Finset
open scoped ComplexConjugate

noncomputable section

/-- 相位 `e(kα) = exp(2πi·k·α)`。 -/
def efun (k : ℤ) (α : ℝ) : ℂ :=
  Complex.exp ((α : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)))

@[simp]
lemma efun_zero (α : ℝ) : efun 0 α = 1 := by simp [efun]

@[simp]
lemma efun_at_zero (k : ℤ) : efun k 0 = 1 := by simp [efun]

@[simp]
lemma efun_at_one (k : ℤ) : efun k 1 = 1 := by
  have h : efun k 1 = Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by simp [efun]
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma efun_arg_re (k : ℤ) (α : ℝ) :
    ((α : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))).re = 0 := by
  simp [Complex.mul_re, Complex.mul_im]

lemma efun_norm (k : ℤ) (α : ℝ) : ‖efun k α‖ = 1 := by
  rw [efun, Complex.norm_exp, efun_arg_re, Real.exp_zero]

lemma efun_arg_eq (k : ℤ) (α : ℝ) :
    (α : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
      = ((α * (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

lemma efun_conj (k : ℤ) (α : ℝ) : conj (efun k α) = efun (-k) α := by
  simp only [efun]
  rw [efun_arg_eq k α, efun_arg_eq (-k) α, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma continuous_efun (k : ℤ) : Continuous (efun k) := by
  unfold efun
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

lemma efun_add (k l : ℤ) (α : ℝ) : efun (k + l) α = efun k α * efun l α := by
  simp only [efun, Int.cast_add, add_mul, mul_add]
  rw [Complex.exp_add]

/-- **正交性**：`∫₀¹ e(kα) dα = 1（k = 0）或 0（k ≠ 0）`。 -/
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

/-- 有限个相位的积分等于积分之和。 -/
lemma integral_sum_efun {ι : Type*} (a b : ℝ) (s : Finset ι) (g : ι → ℤ) :
    ∫ α in a..b, (∑ u ∈ s, efun (g u) α) = ∑ u ∈ s, ∫ α in a..b, efun (g u) α := by
  classical
  rw [intervalIntegral.integral_finsetSum]
  intro i _
  exact (continuous_efun (g i)).intervalIntegrable a b

end

end B1

namespace QDS3

open Finset
open scoped ComplexConjugate

noncomputable section


open Finset
open scoped ComplexConjugate

noncomputable section

/-! ## §1 与 `v3/difflayer5/DL1_Defs.lean` 逐字一致的层定义 -/

/-- 差映射 `(a,b) ↦ a - b`。 -/
def diffMap (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)

/-- 差为 `s` 的有序对全体。 -/
def pairFiber (A : Finset ℕ) (s : ℤ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p : ℕ × ℕ => diffMap p = s)

/-- 有序对的特征 `P(a) - P(b)`。 -/
def pairFeat (P : Polynomial ℤ) (p : ℕ × ℕ) : ℤ :=
  Polynomial.eval ((p.1 : ℕ) : ℤ) P - Polynomial.eval ((p.2 : ℕ) : ℤ) P

/-- 单项相位。 -/
def flatTerm (P : Polynomial ℤ) (t : ℝ) (p : ℕ × ℕ) : ℂ := B1.efun (pairFeat P p) t

/-- 分层核 `H_s(t) = Σ_{a-b=s} e(t(P(a)-P(b)))`。 -/
def Hlayer (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ) (t : ℝ) : ℂ :=
  ∑ p ∈ pairFiber A s, flatTerm P t p

/-- 指数和 `K_A(t) = Σ_{a∈A} e(t P(a))`。 -/
def Ssum (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ A, B1.efun (Polynomial.eval ((a : ℕ) : ℤ) P) t

/-! ## §2 `QCore` 的计数层（逐字重述，单体文件不 import 子模块） -/

/-- 四元组的 `P`-差分。 -/
def Pdiff (P : Polynomial ℤ) (u : Fin 4 → ℕ) : ℤ :=
  (Polynomial.eval ((u 0 : ℕ) : ℤ) P + Polynomial.eval ((u 1 : ℕ) : ℤ) P)
    - (Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P)

/-- 交错 `P`-差分。 -/
def Qdiff (P : Polynomial ℤ) (u : Fin 4 → ℕ) : ℤ :=
  Polynomial.eval ((u 0 : ℕ) : ℤ) P - Polynomial.eval ((u 1 : ℕ) : ℤ) P
    - Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P

/-- `A⁴`。 -/
def quadSet (A : Finset ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => A)

/-- `D(λ)` 的计数集。 -/
def Dset (P : Polynomial ℤ) (A : Finset ℕ) (l : ℤ) : Finset (Fin 4 → ℕ) :=
  (quadSet A).filter (fun u => Pdiff P u = l)

/-- `D(λ) = #Dset`。 -/
def Dcard (P : Polynomial ℤ) (A : Finset ℕ) (l : ℤ) : ℕ := (Dset P A l).card

/-- `q_U(ℓ)` 的计数集。 -/
def Qset (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (l : ℤ) : Finset (Fin 4 → ℕ) :=
  (quadSet A).filter (fun u =>
    (u 0 : ℤ) - (u 1 : ℤ) = (u 2 : ℤ) - (u 3 : ℤ)
      ∧ ((u 2 : ℤ) - (u 3 : ℤ)) ∈ U ∧ Qdiff P u = l)

/-- `q_U(ℓ) = #Qset`。 -/
def Qcard (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (l : ℤ) : ℕ :=
  (Qset P A U l).card

/-! ## §3 两半的「双线性指标」打包 -/

/-- 一个四元组（两对）的 `P`-交错特征：`P(a)-P(b)-P(c)+P(d)`。 -/
def featA (P : Polynomial ℤ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  pairFeat P z.1 - pairFeat P z.2

/-- 另一个四元组的 `P`-和特征：`P(x)-P(y)+P(z)-P(w)`。 -/
def featB (P : Polynomial ℤ) (w : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  pairFeat P w.1 + pairFeat P w.2

/-- 八元的整体特征 `featA + featB`（为零即 `∫` 的非零项）。 -/
def feat6 (P : Polynomial ℤ) (z : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) : ℤ :=
  featA P z.1 + featB P z.2

/-- `H_s` 的对指标集：纤维 × 纤维。 -/
def dblFiber (A : Finset ℕ) (s : ℤ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  pairFiber A s ×ˢ pairFiber A s

/-- `K_A` 的对指标集：`A² × A²`。 -/
def dblAll (A : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (A ×ˢ A) ×ˢ (A ×ˢ A)

/-- 六重指标集（无约束）：`dblFiber s × dblAll`。 -/
def ZF (A : Finset ℕ) (s : ℤ) :
    Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  dblFiber A s ×ˢ dblAll A

/-- 积分非零项集：`∫₀¹|H_s|²|K|⁴` 逐项积分后只剩 `feat6 = 0` 的项。 -/
def S4set (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ) :
    Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  (ZF A s).filter (fun y => feat6 P y = 0)

/-- 八元全空间。 -/
def Big (A : Finset ℕ) : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  dblAll A ×ˢ dblAll A

/-- 第一半的差。 -/
def diffFst (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ := diffMap z.1

/-- 第一半第二个差的约束用（此处即 `diffMap z.2`）。 -/
def diffSnd (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ := diffMap z.2

/-- **八元计数集**：`a-b = c-d ∈ U` 且 `feat6 = 0`。 -/
def NZ (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  (Big A).filter (fun y => diffFst y.1 = diffSnd y.1 ∧ diffFst y.1 ∈ U ∧ feat6 P y = 0)

/-- 按 `ℓ` 分组的 `q` 集（嵌套对形式）。 -/
def qsetN (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (l : ℤ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (dblAll A).filter (fun y => diffFst y = diffSnd y ∧ diffFst y ∈ U ∧ featA P y = l)

/-- 按 `ℓ` 分组的 `D` 集（嵌套对形式）。 -/
def dsetN (P : Polynomial ℤ) (A : Finset ℕ) (l : ℤ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (dblAll A).filter (fun y => featB P y = l)

/-! ## §4 模方展开 -/

lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := by
  rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma ofReal_norm_pow4 (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ^ 4 = (z * conj z) ^ 2 := by
  rw [show ((‖z‖ : ℝ) : ℂ) ^ 4 = (((‖z‖ : ℝ) : ℂ) ^ 2) ^ 2 from by ring, ofReal_norm_sq]

lemma conj_Hlayer (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ) (t : ℝ) :
    conj (Hlayer P A s t) = ∑ q ∈ pairFiber A s, B1.efun (-(pairFeat P q)) t := by
  simp only [Hlayer, flatTerm]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun q _ => B1.efun_conj (pairFeat P q) t)

/-- `|H_s(t)|²` 的复展开。 -/
def Hsq (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ) (t : ℝ) : ℂ :=
  ∑ p ∈ pairFiber A s, ∑ q ∈ pairFiber A s, B1.efun (pairFeat P p - pairFeat P q) t

lemma Hsq_eq (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ) (t : ℝ) :
    ((‖Hlayer P A s t‖ : ℝ) : ℂ) ^ 2 = Hsq P A s t := by
  rw [ofReal_norm_sq, conj_Hlayer]
  simp only [Hlayer, flatTerm, Hsq]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  rw [← B1.efun_add]
  congr 1 <;> ring

lemma conj_Ssum (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    conj (Ssum P A t) = ∑ a ∈ A, B1.efun (-(Polynomial.eval ((a : ℕ) : ℤ) P)) t := by
  simp only [Ssum]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun a _ => B1.efun_conj _ t)

/-- `K_A · conj K_A` 的复展开。 -/
def K2 (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ r ∈ A ×ˢ A, B1.efun (pairFeat P r) t

lemma K2_eq (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    Ssum P A t * conj (Ssum P A t) = K2 P A t := by
  rw [conj_Ssum]
  simp only [Ssum, K2, Finset.sum_product]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [← B1.efun_add]
  congr 1 <;> ring

lemma Kfour_eq (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    ((‖Ssum P A t‖ : ℝ) : ℂ) ^ 4 = K2 P A t ^ 2 := by
  rw [ofReal_norm_pow4, K2_eq]

lemma K2_sq_eq (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    K2 P A t ^ 2
      = ∑ r ∈ A ×ˢ A, ∑ s' ∈ A ×ˢ A, B1.efun (pairFeat P r + pairFeat P s') t := by
  rw [pow_two, K2, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s' _ => ?_))
  rw [← B1.efun_add]

/-! ## §5 逐点展开：`|H_s|²|K|⁴` 收成一个 Finset 上的单重和 -/

lemma pointwise6 (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ) (t : ℝ) :
    ((‖Hlayer P A s t‖ ^ 2 * ‖Ssum P A t‖ ^ 4 : ℝ) : ℂ)
      = ∑ z ∈ ZF A s, B1.efun (feat6 P z) t := by
  have h1 : ((‖Hlayer P A s t‖ ^ 2 * ‖Ssum P A t‖ ^ 4 : ℝ) : ℂ)
      = Hsq P A s t * K2 P A t ^ 2 := by
    push_cast
    rw [Hsq_eq, Kfour_eq]
  have h2 : Hsq P A s t = ∑ z ∈ dblFiber A s, B1.efun (featA P z) t := by
    rw [Hsq]
    rw [show (∑ z ∈ dblFiber A s, B1.efun (featA P z) t)
        = ∑ p ∈ pairFiber A s, ∑ q ∈ pairFiber A s, B1.efun (featA P (p, q)) t from by
      simp only [dblFiber]
      rw [Finset.sum_product]]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    rfl
  have h3 : K2 P A t ^ 2 = ∑ y ∈ dblAll A, B1.efun (featB P y) t := by
    rw [K2_sq_eq]
    rw [show (∑ y ∈ dblAll A, B1.efun (featB P y) t)
        = ∑ r ∈ A ×ˢ A, ∑ s' ∈ A ×ˢ A, B1.efun (featB P (r, s')) t from by
      simp only [dblAll]
      rw [Finset.sum_product]]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s' _ => ?_))
    rfl
  rw [h1, h2, h3]
  rw [show (∑ z ∈ ZF A s, B1.efun (feat6 P z) t)
      = ∑ z1 ∈ dblFiber A s, ∑ z2 ∈ dblAll A, B1.efun (feat6 P (z1, z2)) t from by
    simp only [ZF]
    rw [Finset.sum_product]]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun z1 _ => Finset.sum_congr rfl (fun z2 _ => ?_))
  rw [← B1.efun_add]
  rfl

/-! ## §6 单层积分恒等式（恒等式 (1) 的单 `s` 版本） -/

theorem integral_HsqK (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ) :
    (∫ t in (0 : ℝ)..1, ‖Hlayer P A s t‖ ^ 2 * ‖Ssum P A t‖ ^ 4)
      = ((S4set P A s).card : ℝ) := by
  have hcast : (((∫ t in (0 : ℝ)..1, ‖Hlayer P A s t‖ ^ 2 * ‖Ssum P A t‖ ^ 4 : ℝ)) : ℂ)
      = ∫ t in (0 : ℝ)..1, (∑ z ∈ ZF A s, B1.efun (feat6 P z) t) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr (fun t _ => pointwise6 P A s t)
  have hsumA := B1.integral_sum_efun (0 : ℝ) 1 (ZF A s) (fun z => feat6 P z)
  have hsum : (∫ t in (0 : ℝ)..1, (∑ z ∈ ZF A s, B1.efun (feat6 P z) t))
      = ∑ z ∈ ZF A s, (if feat6 P z = 0 then (1 : ℂ) else 0) := by
    rw [hsumA]
    exact Finset.sum_congr rfl (fun z _ => B1.integral_efun (feat6 P z))
  have hcard : (∑ z ∈ ZF A s, (if feat6 P z = 0 then (1 : ℂ) else 0))
      = ((S4set P A s).card : ℂ) := by
    rw [S4set, Finset.natCast_card_filter]
  have hmain : (((∫ t in (0 : ℝ)..1, ‖Hlayer P A s t‖ ^ 2 * ‖Ssum P A t‖ ^ 4 : ℝ)) : ℂ)
      = ((S4set P A s).card : ℂ) := by
    rw [hcast, hsum, hcard]
  have hre := congrArg Complex.re hmain
  simpa using hre

/-! ## §7 对 `s ∈ U` 求和：纤维重组 -/

/-! ## §8 按 ℓ = featA 分组：NZ = Σ_ℓ q_U(ℓ)·D(-ℓ) -/


lemma feat6_iff (P : Polynomial ℤ)
    (z : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    feat6 P z = 0 ↔ featB P z.2 = -(featA P z.1) := by
  simp only [feat6]
  omega

lemma fiber_NZ_card (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (l : ℤ) :
    ((NZ P A U).filter (fun y => featA P y.1 = l)).card
      = (qsetN P A U l).card * (dsetN P A (-l)).card := by
  have hset : (NZ P A U).filter (fun y => featA P y.1 = l)
      = qsetN P A U l ×ˢ dsetN P A (-l) := by
    ext x
    have hmemNZ : (x ∈ NZ P A U) ↔
        (x.1 ∈ dblAll A ∧ x.2 ∈ dblAll A ∧ diffFst x.1 = diffSnd x.1
          ∧ diffFst x.1 ∈ U ∧ feat6 P x = 0) := by
      simp only [NZ, Big, Finset.mem_filter, Finset.mem_product]
      tauto
    have hmemQ : (x.1 ∈ qsetN P A U l) ↔
        (x.1 ∈ dblAll A ∧ diffFst x.1 = diffSnd x.1 ∧ diffFst x.1 ∈ U ∧ featA P x.1 = l) := by
      simp only [qsetN, Finset.mem_filter]
    have hmemD : (x.2 ∈ dsetN P A (-l)) ↔ (x.2 ∈ dblAll A ∧ featB P x.2 = -l) := by
      simp only [dsetN, Finset.mem_filter]
    rw [Finset.mem_filter, hmemNZ, Finset.mem_product, hmemQ, hmemD, feat6_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
      exact ⟨⟨h1, h3, h4, h6⟩, h2, by omega⟩
    · rintro ⟨⟨h1, h3, h4, h6⟩, h2, h5⟩
      exact ⟨⟨h1, h2, h3, h4, by omega⟩, h6⟩
  rw [hset, Finset.card_product]

/-- **恒等式 (1)（`q/D` 形式）**：`Σ_{s∈U}∫|H_s|²|K|⁴ = Σ_ℓ q_U(ℓ)·D(-ℓ)`。 -/
theorem card_NZ_eq_sum (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (NZ P A U).card
      = ∑ l ∈ (NZ P A U).image (fun z => featA P z.1),
          (qsetN P A U l).card * (dsetN P A (-l)).card := by
  rw [Finset.card_eq_sum_card_image (fun z => featA P z.1)]
  exact Finset.sum_congr rfl (fun l _ => fiber_NZ_card P A U l)
lemma mem_quadSet {A : Finset ℕ} {x : Fin 4 → ℕ} : x ∈ quadSet A ↔ ∀ i, x i ∈ A := by
  simp [quadSet]

/-! ## A. 纤维重组 -/

lemma mem_dblAll {A : Finset ℕ} {z : (ℕ × ℕ) × (ℕ × ℕ)} :
    z ∈ dblAll A ↔ (z.1.1 ∈ A ∧ z.1.2 ∈ A ∧ z.2.1 ∈ A ∧ z.2.2 ∈ A) := by
  simp [dblAll, Finset.mem_product, and_assoc]

lemma mem_pairFiber {A : Finset ℕ} {s : ℤ} {q : ℕ × ℕ} :
    q ∈ pairFiber A s ↔ (q.1 ∈ A ∧ q.2 ∈ A ∧ diffMap q = s) := by
  simp [pairFiber, Finset.mem_product, and_assoc]

lemma mem_dblAll_filter (A : Finset ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ) → Prop) [DecidablePred p]
    (z : (ℕ × ℕ) × (ℕ × ℕ)) :
    z ∈ (dblAll A).filter p ↔ (z.1.1 ∈ A ∧ z.1.2 ∈ A ∧ z.2.1 ∈ A ∧ z.2.2 ∈ A) ∧ p z := by
  rw [Finset.mem_filter, mem_dblAll]

lemma mem_Big_filter (A : Finset ℕ)
    (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) [DecidablePred p]
    (y : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    y ∈ (Big A).filter p ↔
      ((y.1.1.1 ∈ A ∧ y.1.1.2 ∈ A ∧ y.1.2.1 ∈ A ∧ y.1.2.2 ∈ A)
        ∧ (y.2.1.1 ∈ A ∧ y.2.1.2 ∈ A ∧ y.2.2.1 ∈ A ∧ y.2.2.2 ∈ A)) ∧ p y := by
  rw [Finset.mem_filter, Big, Finset.mem_product, mem_dblAll, mem_dblAll]

lemma mem_quadSet_filter (A : Finset ℕ) (q : (Fin 4 → ℕ) → Prop) [DecidablePred q]
    (u : Fin 4 → ℕ) :
    u ∈ (quadSet A).filter q ↔ (∀ i, u i ∈ A) ∧ q u := by
  rw [Finset.mem_filter, mem_quadSet]

/-- `dblFiber` 写成 `dblAll` 上的一次筛选（`diffMap` 形式）。 -/
lemma dblFiber_eq_filterM (A : Finset ℕ) (s : ℤ) :
    dblFiber A s = (dblAll A).filter (fun z => diffMap z.1 = s ∧ diffMap z.2 = s) := by
  classical
  ext z
  rw [mem_dblAll_filter (p := fun z => diffMap z.1 = s ∧ diffMap z.2 = s)]
  rw [dblFiber, Finset.mem_product, mem_pairFiber, mem_pairFiber]
  tauto

/-- `dblFiber` 写成 `dblAll` 上的一次筛选。 -/
lemma dblFiber_eq_filter (A : Finset ℕ) (s : ℤ) :
    dblFiber A s = (dblAll A).filter (fun z => diffFst z = s ∧ diffSnd z = s) := by
  rw [dblFiber_eq_filterM]
  refine Finset.filter_congr (fun z _ => ?_)
  show (diffMap z.1 = s ∧ diffMap z.2 = s) ↔ (diffFst z = s ∧ diffSnd z = s)
  exact Iff.rfl

/-- `ZF` 写成 `Big` 上的一次筛选（`diffMap` 形式）。 -/
lemma ZF_eq_filterM (A : Finset ℕ) (s : ℤ) :
    ZF A s
      = (Big A).filter (fun y => diffMap y.1.1 = s ∧ diffMap y.1.2 = s) := by
  classical
  ext y
  rw [mem_Big_filter (p := fun y => diffMap y.1.1 = s ∧ diffMap y.1.2 = s)]
  rw [ZF, Finset.mem_product, mem_dblAll, dblFiber, Finset.mem_product,
    mem_pairFiber, mem_pairFiber]
  tauto

/-- `ZF` 写成 `Big` 上的一次筛选。 -/
lemma ZF_eq_filter (A : Finset ℕ) (s : ℤ) :
    ZF A s = (Big A).filter (fun y => diffFst y.1 = s ∧ diffSnd y.1 = s) := by
  rw [ZF_eq_filterM]
  refine Finset.filter_congr (fun y _ => ?_)
  show (diffMap y.1.1 = s ∧ diffMap y.1.2 = s) ↔ (diffFst y.1 = s ∧ diffSnd y.1 = s)
  exact Iff.rfl

lemma S4set_eq_filter (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ) :
    S4set P A s
      = ((Big A).filter (fun y => diffSnd y.1 = diffFst y.1 ∧ feat6 P y = 0)).filter
          (fun y => diffFst y.1 = s) := by
  have h1 : S4set P A s
      = (Big A).filter (fun y => (diffFst y.1 = s ∧ diffSnd y.1 = s) ∧ feat6 P y = 0) := by
    rw [S4set, ZF_eq_filter, Finset.filter_filter]
  have h2 : ((Big A).filter (fun y => diffSnd y.1 = diffFst y.1 ∧ feat6 P y = 0)).filter
        (fun y => diffFst y.1 = s)
      = (Big A).filter (fun y => (diffFst y.1 = s ∧ diffSnd y.1 = s) ∧ feat6 P y = 0) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr (fun y _ => ?_)
    constructor
    · rintro ⟨⟨hA, hB⟩, hC⟩
      exact ⟨⟨hC, hA.trans hC⟩, hB⟩
    · rintro ⟨⟨hA, hB⟩, hC⟩
      exact ⟨⟨hB.trans hA.symm, hC⟩, hA⟩
  rw [h1, h2]

lemma NZ_eq_filter (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    NZ P A U
      = ((Big A).filter (fun y => diffSnd y.1 = diffFst y.1 ∧ feat6 P y = 0)).filter
          (fun y => diffFst y.1 ∈ U) := by
  simp only [NZ]
  rw [Finset.filter_filter]
  refine Finset.filter_congr (fun y _ => ?_)
  constructor
  · rintro ⟨hA, hB, hC⟩
    exact ⟨⟨hA.symm, hC⟩, hB⟩
  · rintro ⟨⟨hA, hB⟩, hC⟩
    exact ⟨hA.symm, hC, hB⟩

lemma sum_card_fiber'
    (G : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) (U : Finset ℤ) :
    ∑ s ∈ U, (G.filter (fun y => diffFst y.1 = s)).card
      = (G.filter (fun y => diffFst y.1 ∈ U)).card :=
  Finset.sum_card_fiberwise_eq_card_filter G U (fun y => diffFst y.1)

theorem sum_S4set_card_eq_NZ_card (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    ∑ s ∈ U, (S4set P A s).card = (NZ P A U).card := by
  classical
  have hstep : ∑ s ∈ U, (S4set P A s).card
      = ∑ s ∈ U, (((Big A).filter
          (fun y => diffSnd y.1 = diffFst y.1 ∧ feat6 P y = 0)).filter
            (fun y => diffFst y.1 = s)).card := by
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [S4set_eq_filter]
  rw [hstep, NZ_eq_filter]
  exact sum_card_fiber' _ U

/-! ## B. 嵌套对 ↔ 四元组 -/

def flat (y : (ℕ × ℕ) × (ℕ × ℕ)) : Fin 4 → ℕ := ![y.1.1, y.1.2, y.2.1, y.2.2]

def unflat (u : Fin 4 → ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := ((u 0, u 1), (u 2, u 3))

def swp (u : Fin 4 → ℕ) : Fin 4 → ℕ := ![u 0, u 2, u 1, u 3]

lemma unflat_flat (y : (ℕ × ℕ) × (ℕ × ℕ)) : unflat (flat y) = y := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := y
  rfl

lemma flat_unflat (u : Fin 4 → ℕ) : flat (unflat u) = u := by
  funext i
  fin_cases i <;> rfl

lemma swp_invol (u : Fin 4 → ℕ) : swp (swp u) = u := by
  funext i
  fin_cases i <;> rfl

lemma flat_mem_quadSet {A : Finset ℕ} {y : (ℕ × ℕ) × (ℕ × ℕ)}
    (h : y.1.1 ∈ A ∧ y.1.2 ∈ A ∧ y.2.1 ∈ A ∧ y.2.2 ∈ A) :
    ∀ i, flat y i ∈ A := by
  intro i
  fin_cases i
  · simpa [flat] using h.1
  · simpa [flat] using h.2.1
  · simpa [flat] using h.2.2.1
  · simpa [flat] using h.2.2.2

lemma unflat_mem_conj {A : Finset ℕ} {u : Fin 4 → ℕ} (h : ∀ i, u i ∈ A) :
    (unflat u).1.1 ∈ A ∧ (unflat u).1.2 ∈ A ∧ (unflat u).2.1 ∈ A ∧ (unflat u).2.2 ∈ A :=
  ⟨h 0, h 1, h 2, h 3⟩

lemma swp_mem_quadSet {A : Finset ℕ} {u : Fin 4 → ℕ} (h : ∀ i, u i ∈ A) :
    ∀ i, swp u i ∈ A := by
  intro i
  fin_cases i
  · simpa [swp] using h 0
  · simpa [swp] using h 2
  · simpa [swp] using h 1
  · simpa [swp] using h 3

lemma card_filter_flat (A : Finset ℕ) (p : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) [DecidablePred p] :
    ((dblAll A).filter p).card = ((quadSet A).filter (fun u => p (unflat u))).card := by
  classical
  refine Finset.card_bij (fun y _ => flat y) ?_ ?_ ?_
  · intro y hy
    rw [mem_dblAll_filter] at hy
    rw [mem_quadSet_filter]
    exact ⟨flat_mem_quadSet hy.1, by rw [unflat_flat]; exact hy.2⟩
  · intro y hy y' hy' heq
    have h2 : unflat (flat y) = unflat (flat y') := by rw [heq]
    rwa [unflat_flat, unflat_flat] at h2
  · intro u hu
    rw [mem_quadSet_filter] at hu
    refine ⟨unflat u, ?_, flat_unflat u⟩
    rw [mem_dblAll_filter]
    exact ⟨unflat_mem_conj hu.1, hu.2⟩

lemma card_dblAll (A : Finset ℕ) : (dblAll A).card = A.card ^ 4 := by
  simp only [dblAll, Finset.card_product]
  ring

lemma card_quadSet (A : Finset ℕ) : (quadSet A).card = A.card ^ 4 := by
  have h := card_filter_flat A (fun _ : (ℕ × ℕ) × (ℕ × ℕ) => True)
  have h1 : (dblAll A).filter (fun _ : (ℕ × ℕ) × (ℕ × ℕ) => True) = dblAll A :=
    Finset.filter_true_of_mem (fun _ _ => trivial)
  have h2 : (quadSet A).filter (fun _ : Fin 4 → ℕ => True) = quadSet A :=
    Finset.filter_true_of_mem (fun _ _ => trivial)
  rw [h1, h2, card_dblAll] at h
  exact h.symm

lemma card_filter_swp (A : Finset ℕ) (q : (Fin 4 → ℕ) → Prop) [DecidablePred q] :
    ((quadSet A).filter (fun u => q (swp u))).card = ((quadSet A).filter q).card := by
  classical
  refine Finset.card_bij (fun u _ => swp u) ?_ ?_ ?_
  · intro u hu
    rw [mem_quadSet_filter] at hu ⊢
    exact ⟨swp_mem_quadSet hu.1, hu.2⟩
  · intro u hu v hv heq
    have h2 : swp (swp u) = swp (swp v) := by rw [heq]
    rwa [swp_invol, swp_invol] at h2
  · intro v hv
    rw [mem_quadSet_filter] at hv
    exact ⟨swp v, Finset.mem_filter.mpr ⟨mem_quadSet.mpr (swp_mem_quadSet hv.1),
      by rw [swp_invol]; exact hv.2⟩, swp_invol v⟩

/-! ## C. 特征量对表 -/

lemma diffFst_unflat (u : Fin 4 → ℕ) : diffFst (unflat u) = (u 0 : ℤ) - (u 1 : ℤ) := by
  have h1 : unflat u = ((u 0, u 1), (u 2, u 3)) := rfl
  rw [h1]
  rfl

lemma diffSnd_unflat (u : Fin 4 → ℕ) : diffSnd (unflat u) = (u 2 : ℤ) - (u 3 : ℤ) := by
  have h1 : unflat u = ((u 0, u 1), (u 2, u 3)) := rfl
  rw [h1]
  rfl

lemma featA_unflat (P : Polynomial ℤ) (u : Fin 4 → ℕ) : featA P (unflat u) = Qdiff P u := by
  have h1 : unflat u = ((u 0, u 1), (u 2, u 3)) := rfl
  rw [h1]
  show (Polynomial.eval ((u 0 : ℕ) : ℤ) P - Polynomial.eval ((u 1 : ℕ) : ℤ) P)
      - (Polynomial.eval ((u 2 : ℕ) : ℤ) P - Polynomial.eval ((u 3 : ℕ) : ℤ) P)
    = Polynomial.eval ((u 0 : ℕ) : ℤ) P - Polynomial.eval ((u 1 : ℕ) : ℤ) P
      - Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P
  ring

lemma swp_zero (u : Fin 4 → ℕ) : swp u 0 = u 0 := rfl
lemma swp_one (u : Fin 4 → ℕ) : swp u 1 = u 2 := rfl
lemma swp_two (u : Fin 4 → ℕ) : swp u 2 = u 1 := rfl
lemma swp_three (u : Fin 4 → ℕ) : swp u 3 = u 3 := rfl

lemma featB_unflat_eq (P : Polynomial ℤ) (u : Fin 4 → ℕ) :
    featB P (unflat u) = Pdiff P (swp u) := by
  have h1 : unflat u = ((u 0, u 1), (u 2, u 3)) := rfl
  rw [h1]
  show (Polynomial.eval ((u 0 : ℕ) : ℤ) P - Polynomial.eval ((u 1 : ℕ) : ℤ) P)
      + (Polynomial.eval ((u 2 : ℕ) : ℤ) P - Polynomial.eval ((u 3 : ℕ) : ℤ) P)
    = (Polynomial.eval ((swp u 0 : ℕ) : ℤ) P + Polynomial.eval ((swp u 1 : ℕ) : ℤ) P)
      - (Polynomial.eval ((swp u 2 : ℕ) : ℤ) P + Polynomial.eval ((swp u 3 : ℕ) : ℤ) P)
  rw [swp_zero, swp_one, swp_two, swp_three]
  ring

/-! ## D. `q_U` / `D` 两种写法基数一致 -/

lemma qsetN_card_eq (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (l : ℤ) :
    (qsetN P A U l).card = Qcard P A U l := by
  classical
  have hp : ∀ u : Fin 4 → ℕ,
      (diffFst (unflat u) = diffSnd (unflat u) ∧ diffFst (unflat u) ∈ U
        ∧ featA P (unflat u) = l)
      ↔ ((u 0 : ℤ) - (u 1 : ℤ) = (u 2 : ℤ) - (u 3 : ℤ)
        ∧ ((u 2 : ℤ) - (u 3 : ℤ)) ∈ U ∧ Qdiff P u = l) := by
    intro u
    rw [diffFst_unflat, diffSnd_unflat, featA_unflat]
    constructor
    · rintro ⟨hA, hB, hC⟩
      exact ⟨hA, hA ▸ hB, hC⟩
    · rintro ⟨hA, hB, hC⟩
      exact ⟨hA, hA.symm ▸ hB, hC⟩
  have h1 : ((dblAll A).filter (fun y => diffFst y = diffSnd y ∧ diffFst y ∈ U
        ∧ featA P y = l)).card
      = ((quadSet A).filter (fun u => diffFst (unflat u) = diffSnd (unflat u)
        ∧ diffFst (unflat u) ∈ U ∧ featA P (unflat u) = l)).card :=
    card_filter_flat A (fun y => diffFst y = diffSnd y ∧ diffFst y ∈ U ∧ featA P y = l)
  rw [qsetN, Qcard, Qset, h1]
  exact congrArg Finset.card (Finset.filter_congr (fun u _ => hp u))

lemma dsetN_card_eq (P : Polynomial ℤ) (A : Finset ℕ) (l : ℤ) :
    (dsetN P A l).card = Dcard P A l := by
  classical
  have h1 : ((dblAll A).filter (fun y => featB P y = l)).card
      = ((quadSet A).filter (fun u => featB P (unflat u) = l)).card :=
    card_filter_flat A (fun y => featB P y = l)
  have h2 : ((quadSet A).filter (fun u => featB P (unflat u) = l)).card
      = ((quadSet A).filter (fun u => Pdiff P u = l)).card := by
    rw [Finset.filter_congr (fun u (_ : u ∈ quadSet A) => by rw [featB_unflat_eq])]
    exact card_filter_swp A (fun u => Pdiff P u = l)
  rw [dsetN, Dcard, Dset, h1, h2]

/-! ## E. `Σ_v D(v) = n⁴`、`D(0) = E₃` -/

lemma sum_Dcard_eq (P : Polynomial ℤ) (A : Finset ℕ) :
    ∑ l ∈ (quadSet A).image (Pdiff P), Dcard P A l = A.card ^ 4 := by
  classical
  have hmem : ∀ x ∈ quadSet A, Pdiff P x ∈ (quadSet A).image (Pdiff P) :=
    fun x hx => Finset.mem_image_of_mem (Pdiff P) hx
  have h := Finset.sum_card_fiberwise_eq_card_filter (quadSet A)
    ((quadSet A).image (Pdiff P)) (Pdiff P)
  rw [Finset.filter_true_of_mem hmem] at h
  rw [← card_quadSet, ← h]
  exact Finset.sum_congr rfl (fun l _ => rfl)

lemma Dcard_zero_eq_sumColl (P : Polynomial ℤ) (A : Finset ℕ) :
    Dcard P A 0
      = ((quadSet A).filter (fun u =>
          Polynomial.eval ((u 0 : ℕ) : ℤ) P + Polynomial.eval ((u 1 : ℕ) : ℤ) P
            = Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P)).card := by
  have h : Dset P A 0
      = (quadSet A).filter (fun u =>
          Polynomial.eval ((u 0 : ℕ) : ℤ) P + Polynomial.eval ((u 1 : ℕ) : ℤ) P
            = Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P) := by
    refine Finset.filter_congr (fun u _ => ?_)
    simp only [Pdiff]
    constructor <;> intro h <;> linarith
  simp only [Dcard, h]
end


/-! ## Section 2b : q_U(0) <= 3n^2 与 q_U(l) <= 4*tau(|l|)^2 (承 QDSum2.lean) -/

/-! ## §2 三次分解恒等式（承 `QCore.lean`） -/

/-- 式 (2)：`P` 三次、`a - b = c - d` 时
`P(a)-P(b)-P(c)+P(d) = (c-d)(b-d)(3a(2d+(c-d)+(b-d)) + 2b)`。 -/
theorem cubic_factor (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (a b c d : ℤ) (hab : a - b = c - d) :
    Polynomial.eval a P - Polynomial.eval b P - Polynomial.eval c P + Polynomial.eval d P
      = (c - d) * (b - d) * (3 * α * (2 * d + (c - d) + (b - d)) + 2 * β) := by
  have ha : a = b + c - d := by linarith
  rw [ha, hP]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- 四元组版本。 -/
theorem Qdiff_eq_factor (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (u : Fin 4 → ℕ) (h : (u 0 : ℤ) - (u 1 : ℤ) = (u 2 : ℤ) - (u 3 : ℤ)) :
    Qdiff P u
      = ((u 2 : ℤ) - (u 3 : ℤ)) * ((u 1 : ℤ) - (u 3 : ℤ))
        * (3 * α * (2 * (u 3 : ℤ) + ((u 2 : ℤ) - (u 3 : ℤ))
            + ((u 1 : ℤ) - (u 3 : ℤ))) + 2 * β) := by
  have := cubic_factor P hP ((u 0 : ℕ) : ℤ) ((u 1 : ℕ) : ℤ) ((u 2 : ℕ) : ℤ) ((u 3 : ℕ) : ℤ) h
  simpa only [Qdiff] using this

/-- `l != 0`、`α != 0`：同 `u = c-d`、同 `v = b-d`、同交错差分且非零 => 四元组相同。 -/
theorem j_unique_on_fiber (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (hα : α ≠ 0) (x y : Fin 4 → ℕ)
    (hx : (x 0 : ℤ) - (x 1 : ℤ) = (x 2 : ℤ) - (x 3 : ℤ))
    (hy : (y 0 : ℤ) - (y 1 : ℤ) = (y 2 : ℤ) - (y 3 : ℤ))
    (hu : (x 2 : ℤ) - (x 3 : ℤ) = (y 2 : ℤ) - (y 3 : ℤ))
    (hv : (x 1 : ℤ) - (x 3 : ℤ) = (y 1 : ℤ) - (y 3 : ℤ))
    (hl : Qdiff P x = Qdiff P y) (hl0 : Qdiff P x ≠ 0) :
    x = y := by
  have h1 : Qdiff P x = ((x 2 : ℤ) - (x 3 : ℤ)) * ((x 1 : ℤ) - (x 3 : ℤ))
      * (3 * α * (2 * (x 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ))
          + ((x 1 : ℤ) - (x 3 : ℤ))) + 2 * β) := Qdiff_eq_factor P hP x hx
  have h2' : Qdiff P y = ((x 2 : ℤ) - (x 3 : ℤ)) * ((x 1 : ℤ) - (x 3 : ℤ))
      * (3 * α * (2 * (y 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ))
          + ((x 1 : ℤ) - (x 3 : ℤ))) + 2 * β) := by
    have h2 := Qdiff_eq_factor P hP y hy
    rw [h2, ← hu, ← hv]
  have hUV : ((x 2 : ℤ) - (x 3 : ℤ)) * ((x 1 : ℤ) - (x 3 : ℤ)) ≠ 0 := by
    intro hz
    apply hl0
    rw [h1, hz]; ring
  have hfac0 : ((x 2 : ℤ) - (x 3 : ℤ)) * ((x 1 : ℤ) - (x 3 : ℤ))
      * (6 * α * ((x 3 : ℤ) - (y 3 : ℤ))) = 0 := by
    have hh := hl
    rw [h1, h2'] at hh
    linear_combination hh
  have hj : (x 3 : ℤ) = (y 3 : ℤ) := by
    rcases mul_eq_zero.mp hfac0 with hz | hz
    · exact absurd hz hUV
    · rcases mul_eq_zero.mp hz with h1' | h2''
      · rcases mul_eq_zero.mp h1' with hA | hB
        · exact absurd hA (by norm_num)
        · exact absurd hB hα
      · linarith
  have hx3 : x 3 = y 3 := by exact_mod_cast hj
  have hx1 : x 1 = y 1 := by
    have : (x 1 : ℤ) = (y 1 : ℤ) := by linarith [hv, hj]
    exact_mod_cast this
  have hx2 : x 2 = y 2 := by
    have : (x 2 : ℤ) = (y 2 : ℤ) := by linarith [hu, hj]
    exact_mod_cast this
  have hx0 : x 0 = y 0 := by
    have : (x 0 : ℤ) = (y 0 : ℤ) := by linarith [hx, hu, hv, hj]
    exact_mod_cast this
  funext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3

/-! ## §3 ③：`qU(0) <= 3n^2` 的三种退化 -/

/-- 退化一：`u = c - d = 0`（即 `c = d`）。 -/
def Qzero1 (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) : Finset (Fin 4 → ℕ) :=
  (Qset P A U 0).filter (fun x => x 2 = x 3)

/-- 退化二：`v = b - d = 0`（即 `b = d`）。 -/
def Qzero2 (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) : Finset (Fin 4 → ℕ) :=
  (Qset P A U 0).filter (fun x => x 1 = x 3)

/-- 退化三：`u != 0` 且 `v != 0`，此时线性型 `3a(2d+u+v)+2b` 必须为零。 -/
def Qzero3 (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) : Finset (Fin 4 → ℕ) :=
  (Qset P A U 0).filter (fun x => x 2 ≠ x 3 ∧ x 1 ≠ x 3)

/-- `Qset ... 0` 被三种退化覆盖。 -/
lemma Qset_zero_subset_cover (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    Qset P A U 0 ⊆ Qzero1 P A U ∪ Qzero2 P A U ∪ Qzero3 P A U := by
  intro x hx
  simp only [Qzero1, Qzero2, Qzero3, Finset.mem_union, Finset.mem_filter]
  by_cases h23 : x 2 = x 3
  · exact Or.inl (Or.inl ⟨hx, h23⟩)
  · by_cases h13 : x 1 = x 3
    · exact Or.inl (Or.inr ⟨hx, h13⟩)
    · exact Or.inr ⟨hx, h23, h13⟩

/-- 退化一的界：`|{(a,a,c,c)}| <= n^2`。 -/
lemma Qzero1_card_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (Qzero1 P A U).card ≤ A.card * A.card := by
  have hmaps : Set.MapsTo (fun x : Fin 4 → ℕ => (x 0, x 2))
      ↑(Qzero1 P A U) ↑(A ×ˢ A) := by
    intro x hx
    obtain ⟨hxQ, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxq, _, _, _⟩ := Finset.mem_filter.mp hxQ
    have hmem : ∀ i, x i ∈ A := mem_quadSet.mp hxq
    exact Finset.mem_product.mpr ⟨hmem 0, hmem 2⟩
  have hinj : Set.InjOn (fun x : Fin 4 → ℕ => (x 0, x 2)) ↑(Qzero1 P A U) := by
    intro x hx y hy heq
    obtain ⟨hxQ, hx23⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyQ, hy23⟩ := Finset.mem_filter.mp hy
    obtain ⟨_, hxd, _, _⟩ := Finset.mem_filter.mp hxQ
    obtain ⟨_, hyd, _, _⟩ := Finset.mem_filter.mp hyQ
    obtain ⟨h0, h2⟩ := (Prod.mk.injEq _ _ _ _).mp heq
    have hx1 : x 1 = y 1 := by
      have e1 : (x 0 : ℤ) = (x 1 : ℤ) := by
        have hh := hxd; rw [hx23, sub_self] at hh; linarith
      have e2 : (y 0 : ℤ) = (y 1 : ℤ) := by
        have hh := hyd; rw [hy23, sub_self] at hh; linarith
      have hc : (x 1 : ℤ) = (y 1 : ℤ) := by rw [← e1, h0, e2]
      exact_mod_cast hc
    have h3 : x 3 = y 3 := by rw [← hx23, ← hy23, h2]
    funext i
    fin_cases i <;> assumption
  have hres := Finset.card_le_card_of_injOn (fun x : Fin 4 → ℕ => (x 0, x 2)) hmaps hinj
  rwa [Finset.card_product] at hres

/-- 退化二的界：`|{(a,b,a,b)}| <= n^2`。 -/
lemma Qzero2_card_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (Qzero2 P A U).card ≤ A.card * A.card := by
  have hmaps : Set.MapsTo (fun x : Fin 4 → ℕ => (x 0, x 1))
      ↑(Qzero2 P A U) ↑(A ×ˢ A) := by
    intro x hx
    obtain ⟨hxQ, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxq, _, _, _⟩ := Finset.mem_filter.mp hxQ
    have hmem : ∀ i, x i ∈ A := mem_quadSet.mp hxq
    exact Finset.mem_product.mpr ⟨hmem 0, hmem 1⟩
  have hinj : Set.InjOn (fun x : Fin 4 → ℕ => (x 0, x 1)) ↑(Qzero2 P A U) := by
    intro x hx y hy heq
    obtain ⟨hxQ, hx13⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyQ, hy13⟩ := Finset.mem_filter.mp hy
    obtain ⟨_, hxd, _, _⟩ := Finset.mem_filter.mp hxQ
    obtain ⟨_, hyd, _, _⟩ := Finset.mem_filter.mp hyQ
    obtain ⟨h0, h1⟩ := (Prod.mk.injEq _ _ _ _).mp heq
    have hx2 : x 2 = y 2 := by
      have e1 : (x 2 : ℤ) = (x 0 : ℤ) := by
        have hh := hxd; rw [hx13] at hh; linarith
      have e2 : (y 2 : ℤ) = (y 0 : ℤ) := by
        have hh := hyd; rw [hy13] at hh; linarith
      have hc : (x 2 : ℤ) = (y 2 : ℤ) := by rw [e1, h0, ← e2]
      exact_mod_cast hc
    have h3 : x 3 = y 3 := by rw [← hx13, ← hy13, h1]
    funext i
    fin_cases i <;> assumption
  have hres := Finset.card_le_card_of_injOn (fun x : Fin 4 → ℕ => (x 0, x 1)) hmaps hinj
  rwa [Finset.card_product] at hres

/-- 退化三的关键线性关系：`u != 0`、`v != 0`、交错差分为零
=> `3a(x1+x2) + 2b = 0`。 -/
lemma third_linear (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (x : Fin 4 → ℕ)
    (hd : (x 0 : ℤ) - (x 1 : ℤ) = (x 2 : ℤ) - (x 3 : ℤ))
    (hq : Qdiff P x = 0)
    (hu : (x 2 : ℤ) - (x 3 : ℤ) ≠ 0) (hv : (x 1 : ℤ) - (x 3 : ℤ) ≠ 0) :
    3 * α * ((x 1 : ℤ) + (x 2 : ℤ)) + 2 * β = 0 := by
  have hfac : ((x 2 : ℤ) - (x 3 : ℤ)) * ((x 1 : ℤ) - (x 3 : ℤ))
      * (3 * α * (2 * (x 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ))
          + ((x 1 : ℤ) - (x 3 : ℤ))) + 2 * β) = 0 := by
    have h := Qdiff_eq_factor P hP x hd
    rw [hq] at h
    exact h.symm
  have hUV : ((x 2 : ℤ) - (x 3 : ℤ)) * ((x 1 : ℤ) - (x 3 : ℤ)) ≠ 0 := by
    intro hz
    rcases mul_eq_zero.mp hz with h | h
    · exact hu h
    · exact hv h
  have hz : 3 * α * (2 * (x 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ))
      + ((x 1 : ℤ) - (x 3 : ℤ))) + 2 * β = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hUV
    · exact h
  have hkey : 2 * (x 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ)) + ((x 1 : ℤ) - (x 3 : ℤ))
      = (x 1 : ℤ) + (x 2 : ℤ) := by ring
  rwa [hkey] at hz

/-- 退化三的界：`j = d` 定后 `u + v` 定，`(b, c)` 至多 `n` 对，`j` 至多 `n` 个。 -/
lemma Qzero3_card_le (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (hα : α ≠ 0) (A : Finset ℕ) (U : Finset ℤ) :
    (Qzero3 P A U).card ≤ A.card * A.card := by
  have h3a : (3 : ℤ) * α ≠ 0 := mul_ne_zero (by norm_num) hα
  have hlin : ∀ x ∈ Qzero3 P A U, 3 * α * ((x 1 : ℤ) + (x 2 : ℤ)) + 2 * β = 0 := by
    intro x hx
    obtain ⟨hxQ, h23, h13⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hd, _, hq⟩ := Finset.mem_filter.mp hxQ
    refine third_linear P hP x hd hq ?_ ?_
    · intro h; exact h23 (by exact_mod_cast (sub_eq_zero.mp h))
    · intro h; exact h13 (by exact_mod_cast (sub_eq_zero.mp h))
  have hmaps : Set.MapsTo (fun x : Fin 4 → ℕ => (x 3, x 1))
      ↑(Qzero3 P A U) ↑(A ×ˢ A) := by
    intro x hx
    obtain ⟨hxQ, _, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxq, _, _, _⟩ := Finset.mem_filter.mp hxQ
    have hmem : ∀ i, x i ∈ A := mem_quadSet.mp hxq
    exact Finset.mem_product.mpr ⟨hmem 3, hmem 1⟩
  have hinj : Set.InjOn (fun x : Fin 4 → ℕ => (x 3, x 1)) ↑(Qzero3 P A U) := by
    intro x hx y hy heq
    obtain ⟨hxQ, _, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyQ, _, _⟩ := Finset.mem_filter.mp hy
    obtain ⟨_, hxd, _, _⟩ := Finset.mem_filter.mp hxQ
    obtain ⟨_, hyd, _, _⟩ := Finset.mem_filter.mp hyQ
    obtain ⟨h3, h1⟩ := (Prod.mk.injEq _ _ _ _).mp heq
    have hEq : 3 * α * ((x 1 : ℤ) + (x 2 : ℤ)) = 3 * α * ((y 1 : ℤ) + (y 2 : ℤ)) := by
      have lx := hlin x hx
      have ly := hlin y hy
      linarith
    have hsum : (x 1 : ℤ) + (x 2 : ℤ) = (y 1 : ℤ) + (y 2 : ℤ) := mul_left_cancel₀ h3a hEq
    have h1c : (x 1 : ℤ) = (y 1 : ℤ) := by rw [h1]
    have h2 : x 2 = y 2 := by
      have : (x 2 : ℤ) = (y 2 : ℤ) := by linarith
      exact_mod_cast this
    have h0 : x 0 = y 0 := by
      have e1 : (x 0 : ℤ) = (x 1 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ)) := by linarith
      have e2 : (y 0 : ℤ) = (y 1 : ℤ) + ((y 2 : ℤ) - (y 3 : ℤ)) := by linarith
      have hgoal : (x 0 : ℤ) = (y 0 : ℤ) := by rw [e1, e2, h1, h2, h3]
      exact_mod_cast hgoal
    funext i
    fin_cases i <;> assumption
  have hres := Finset.card_le_card_of_injOn (fun x : Fin 4 → ℕ => (x 3, x 1)) hmaps hinj
  rwa [Finset.card_product] at hres

/-- **③：`q_U(0) <= 3 * |A|^2`**。 -/
theorem qU_zero_le (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (hα : α ≠ 0) (A : Finset ℕ) (U : Finset ℤ) :
    Qcard P A U 0 ≤ 3 * A.card ^ 2 := by
  have hcover := Qset_zero_subset_cover P A U
  have h1 := Qzero1_card_le P A U
  have h2 := Qzero2_card_le P A U
  have h3 := Qzero3_card_le P hP hα A U
  have hu12 : (Qzero1 P A U ∪ Qzero2 P A U).card
      ≤ (Qzero1 P A U).card + (Qzero2 P A U).card := by
    have := Finset.card_union_add_card_inter (Qzero1 P A U) (Qzero2 P A U)
    omega
  have hU : (Qzero1 P A U ∪ Qzero2 P A U ∪ Qzero3 P A U).card
      ≤ (Qzero1 P A U).card + (Qzero2 P A U).card + (Qzero3 P A U).card := by
    have hun : (Qzero1 P A U ∪ Qzero2 P A U ∪ Qzero3 P A U).card
        ≤ (Qzero1 P A U ∪ Qzero2 P A U).card + (Qzero3 P A U).card := by
      have := Finset.card_union_add_card_inter (Qzero1 P A U ∪ Qzero2 P A U) (Qzero3 P A U)
      omega
    omega
  calc Qcard P A U 0 = (Qset P A U 0).card := rfl
    _ ≤ (Qzero1 P A U ∪ Qzero2 P A U ∪ Qzero3 P A U).card := Finset.card_le_card hcover
    _ ≤ A.card * A.card + A.card * A.card + A.card * A.card := by omega
    _ = 3 * A.card ^ 2 := by ring

/-! ## §4 ②：`l != 0` 时 `qU(l) <= 4 * tau(|l|)^2` -/

/-- `l` 的所有非零有符号约数。 -/
def sdivSet (l : ℤ) : Finset ℤ :=
  ((Nat.divisors l.natAbs).image (fun d : ℕ => (d : ℤ)))
    ∪ ((Nat.divisors l.natAbs).image (fun d : ℕ => -(d : ℤ)))

/-- 任意整数是 `|u|` 或 `-|u|`。 -/
lemma int_eq_natAbs_or_neg (u : ℤ) : u = (u.natAbs : ℤ) ∨ u = -(u.natAbs : ℤ) :=
  Int.natAbs_eq u
lemma sdivSet_card_le (l : ℤ) :
    (sdivSet l).card ≤ 2 * (Nat.divisors l.natAbs).card := by
  have hun : (sdivSet l).card
      ≤ ((Nat.divisors l.natAbs).image (fun d : ℕ => (d : ℤ))).card
        + ((Nat.divisors l.natAbs).image (fun d : ℕ => -(d : ℤ))).card := by
    have := Finset.card_union_add_card_inter
      ((Nat.divisors l.natAbs).image (fun d : ℕ => (d : ℤ)))
      ((Nat.divisors l.natAbs).image (fun d : ℕ => -(d : ℤ)))
    simp only [sdivSet]
    omega
  have h1 : ((Nat.divisors l.natAbs).image (fun d : ℕ => (d : ℤ))).card
      ≤ (Nat.divisors l.natAbs).card := Finset.card_image_le
  have h2 : ((Nat.divisors l.natAbs).image (fun d : ℕ => -(d : ℤ))).card
      ≤ (Nat.divisors l.natAbs).card := Finset.card_image_le
  omega

/-- 若 `u` 是非零有符号约数，则 `u ∈ sdivSet l`。 -/
lemma mem_sdivSet {l u : ℤ} (hl : l ≠ 0) (hu : u ∣ l) : u ∈ sdivSet l := by
  have hdvd : u.natAbs ∣ l.natAbs := Int.natAbs_dvd_natAbs.mpr hu
  have hl0 : l.natAbs ≠ 0 := by
    intro h
    rw [Int.natAbs_eq_zero] at h
    exact hl h
  have hmem : u.natAbs ∈ Nat.divisors l.natAbs := by
    rw [Nat.mem_divisors]
    exact ⟨hdvd, hl0⟩
  rcases int_eq_natAbs_or_neg u with h | h
  · rw [h]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hmem))
  · rw [h]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hmem))

/-- **②：`l != 0` 时 `q_U(l) <= 4 * tau(|l|)^2`**。 -/
theorem qU_le_tau (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (hα : α ≠ 0) (A : Finset ℕ) (U : Finset ℤ) {l : ℤ} (hl : l ≠ 0) :
    Qcard P A U l ≤ 4 * (Nat.divisors l.natAbs).card ^ 2 := by
  have hmaps : Set.MapsTo
      (fun x : Fin 4 → ℕ => ((x 2 : ℤ) - (x 3 : ℤ), (x 1 : ℤ) - (x 3 : ℤ)))
      ↑(Qset P A U l) ↑(sdivSet l ×ˢ sdivSet l) := by
    intro x hx
    obtain ⟨_, hd, _, hq⟩ := Finset.mem_filter.mp hx
    have hfac := Qdiff_eq_factor P hP x hd
    rw [hq] at hfac
    -- `l = u * v * w`
    have hu_ne : (x 2 : ℤ) - (x 3 : ℤ) ≠ 0 := by
      intro h
      apply hl
      rw [hfac, h, zero_mul, zero_mul]
    have hv_ne : (x 1 : ℤ) - (x 3 : ℤ) ≠ 0 := by
      intro h
      apply hl
      rw [hfac, h, mul_zero, zero_mul]
    have hu_dvd : ((x 2 : ℤ) - (x 3 : ℤ)) ∣ l :=
      ⟨((x 1 : ℤ) - (x 3 : ℤ)) * (3 * α * (2 * (x 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ))
        + ((x 1 : ℤ) - (x 3 : ℤ))) + 2 * β), by rw [hfac]; ring⟩
    have hv_dvd : ((x 1 : ℤ) - (x 3 : ℤ)) ∣ l :=
      ⟨((x 2 : ℤ) - (x 3 : ℤ)) * (3 * α * (2 * (x 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ))
        + ((x 1 : ℤ) - (x 3 : ℤ))) + 2 * β), by rw [hfac]; ring⟩
    exact Finset.mem_product.mpr
      ⟨mem_sdivSet hl hu_dvd, mem_sdivSet hl hv_dvd⟩
  have hinj : Set.InjOn
      (fun x : Fin 4 → ℕ => ((x 2 : ℤ) - (x 3 : ℤ), (x 1 : ℤ) - (x 3 : ℤ)))
      ↑(Qset P A U l) := by
    intro x hx y hy heq
    obtain ⟨_, hxd, _, hxq⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hyd, _, hyq⟩ := Finset.mem_filter.mp hy
    obtain ⟨hu, hv⟩ := (Prod.mk.injEq _ _ _ _).mp heq
    refine j_unique_on_fiber P hP hα x y hxd hyd hu hv ?_ ?_
    · rw [hxq, hyq]
    · rw [hxq]; exact hl
  have hres := Finset.card_le_card_of_injOn
    (fun x : Fin 4 → ℕ => ((x 2 : ℤ) - (x 3 : ℤ), (x 1 : ℤ) - (x 3 : ℤ))) hmaps hinj
  rw [Finset.card_product] at hres
  have hb := sdivSet_card_le l
  calc Qcard P A U l = (Qset P A U l).card := rfl
    _ ≤ (sdivSet l).card * (sdivSet l).card := hres
    _ ≤ (2 * (Nat.divisors l.natAbs).card) * (2 * (Nat.divisors l.natAbs).card) := by
        exact Nat.mul_le_mul hb hb
    _ = 4 * (Nat.divisors l.natAbs).card ^ 2 := by ring

/-! ## Section P2 : 三次系数分解 (承 P2_Interface.lean) -/

/-- **接口引理**：三次整系数多项式必可写成 `C α * X³ + C β * X² + C γ * X + C δ`，首项系数非零。 -/
theorem exists_cubic_coeffs (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    ∃ α β γ δ : ℤ, α ≠ 0 ∧ P = Polynomial.C α * Polynomial.X ^ 3
      + Polynomial.C β * Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + Polynomial.C δ := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by norm_num)
  have hα : P.coeff 3 ≠ 0 := by
    have h : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    simpa [Polynomial.leadingCoeff, hdeg] using h
  refine ⟨P.coeff 3, P.coeff 2, P.coeff 1, P.coeff 0, hα, ?_⟩
  have has : P = ∑ i ∈ Finset.range 4, Polynomial.C (P.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' P (by rw [hdeg]; norm_num)
  conv_lhs => rw [has]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- 与 `Polynomial.as_sum_range_C_mul_X_pow'` 的接口检查：`n = 4` 版本。 -/
theorem as_sum_cubic (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    P = Polynomial.C (P.coeff 3) * Polynomial.X ^ 3 + Polynomial.C (P.coeff 2) * Polynomial.X ^ 2
      + Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
  have has : P = ∑ i ∈ Finset.range 4, Polynomial.C (P.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' P (by rw [hdeg]; norm_num)
  conv_lhs => rw [has]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring


/-! ## Section F : 最终装配 -/

/-- 三次加性能量 `E₃`：与 `Dcard_zero_eq_sumColl` 右端逐字一致。 -/
def E3 (P : Polynomial ℤ) (A : Finset ℕ) : ℕ :=
  ((quadSet A).filter (fun u =>
    Polynomial.eval ((u 0 : ℕ) : ℤ) P + Polynomial.eval ((u 1 : ℕ) : ℤ) P
      = Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P)).card

/-- `D(0)` 就是 `E₃`。 -/
lemma Dcard_zero_eq_E3 (P : Polynomial ℤ) (A : Finset ℕ) : Dcard P A 0 = E3 P A :=
  Dcard_zero_eq_sumColl P A

/-- **链的第 1、2 环**：`∑_{s∈U}∫|H_s|²|K|⁴ = #{NZ}`。 -/
theorem LHS_eq_NZ_card (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (∑ s ∈ U, ∫ t in (0 : ℝ)..1, ‖Hlayer P A s t‖ ^ 2 * ‖Ssum P A t‖ ^ 4)
      = ((NZ P A U).card : ℝ) := by
  have h1 : (∑ s ∈ U, ∫ t in (0 : ℝ)..1, ‖Hlayer P A s t‖ ^ 2 * ‖Ssum P A t‖ ^ 4)
      = ∑ s ∈ U, ((S4set P A s).card : ℝ) :=
    Finset.sum_congr rfl (fun s _ => integral_HsqK P A s)
  rw [h1, ← Nat.cast_sum, sum_S4set_card_eq_NZ_card]

/-- **链的第 2、3、4、5 环**：`#{NZ} ≤ 3n²·D(0) + max_{ℓ≠0} q_U(ℓ)·n⁴`。

`hKq` 就是「`ℓ ≠ 0` 时 `q_U(ℓ)` 一致有界」这一条；在零件层它由
`qU_le_tau`（`q_U(ℓ) ≤ 4τ(|ℓ|)²`）加上除数估计 `τ(m) ≪_ε m^ε` 提供。 -/
theorem NZ_card_le (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (hα : α ≠ 0) (A : Finset ℕ) (U : Finset ℤ) {Kq : ℝ}
    (hKq0 : 0 ≤ Kq) (hKq : ∀ l : ℤ, l ≠ 0 → (Qcard P A U l : ℝ) ≤ Kq) :
    ((NZ P A U).card : ℝ)
      ≤ 3 * (A.card : ℝ) ^ 2 * (Dcard P A 0 : ℝ) + Kq * (A.card : ℝ) ^ 4 := by
  classical
  set S : Finset ℤ := (NZ P A U).image (fun z => featA P z.1) with hS
  set f : ℤ → ℝ := fun l => (Qcard P A U l : ℝ) * (Dcard P A (-l) : ℝ) with hf
  have hcard : ((NZ P A U).card : ℝ) = ∑ l ∈ S, f l := by
    rw [card_NZ_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Nat.cast_mul, qsetN_card_eq, dsetN_card_eq]
  have hfnonneg : ∀ l : ℤ, 0 ≤ f l := by
    intro l
    have h1 : (0 : ℝ) ≤ (Qcard P A U l : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (Dcard P A (-l) : ℝ) := by positivity
    rw [hf]
    exact mul_nonneg h1 h2
  -- 把 ℓ = 0 单独切出来
  have hsub : S ⊆ insert (0 : ℤ) (S.erase 0) := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx0, hx⟩)
  have hsum_split : ∑ l ∈ S, f l ≤ f 0 + ∑ l ∈ S.erase 0, f l := by
    have hle : ∑ l ∈ S, f l ≤ ∑ l ∈ insert (0 : ℤ) (S.erase 0), f l :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hfnonneg x)
    have hins : ∑ l ∈ insert (0 : ℤ) (S.erase 0), f l = f 0 + ∑ l ∈ S.erase 0, f l :=
      Finset.sum_insert (Finset.notMem_erase (0 : ℤ) S)
    linarith
  -- ℓ = 0 项
  have hq0 : (Qcard P A U 0 : ℝ) ≤ 3 * (A.card : ℝ) ^ 2 := by
    have h := qU_zero_le P hP hα A U
    calc (Qcard P A U 0 : ℝ) ≤ ((3 * A.card ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
      _ = 3 * (A.card : ℝ) ^ 2 := by rw [Nat.cast_mul, Nat.cast_pow]; norm_num
  have hterm0 : f 0 ≤ 3 * (A.card : ℝ) ^ 2 * (Dcard P A 0 : ℝ) := by
    have hD : (0 : ℝ) ≤ (Dcard P A 0 : ℝ) := by positivity
    rw [hf]
    exact mul_le_mul_of_nonneg_right hq0 hD
  -- ℓ ≠ 0 项
  have hterm : ∀ l ∈ S.erase 0, f l ≤ Kq * (Dcard P A (-l) : ℝ) := by
    intro l hl
    have hl0 : l ≠ 0 := Finset.ne_of_mem_erase hl
    have hD : (0 : ℝ) ≤ (Dcard P A (-l) : ℝ) := by positivity
    rw [hf]
    exact mul_le_mul_of_nonneg_right (hKq l hl0) hD
  have hDsum_nat : ∑ l ∈ S.erase 0, Dcard P A (-l) ≤ A.card ^ 4 := by
    have hfil : ∀ l : ℤ, (dsetN P A (-l)).card
        = ((dblAll A).filter (fun z => -featB P z = l)).card := by
      intro l
      congr 1
      simp only [dsetN]
      refine Finset.filter_congr (fun z _ => ?_)
      constructor <;> intro h <;> omega
    have hfib : ∑ l ∈ S.erase 0, ((dblAll A).filter (fun z => -featB P z = l)).card
        ≤ (dblAll A).card := by
      have h := Finset.sum_card_fiberwise_eq_card_filter (dblAll A) (S.erase 0)
        (fun z => -featB P z)
      rw [h]
      exact Finset.card_filter_le _ _
    calc ∑ l ∈ S.erase 0, Dcard P A (-l)
        = ∑ l ∈ S.erase 0, ((dblAll A).filter (fun z => -featB P z = l)).card := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [← dsetN_card_eq, hfil l]
      _ ≤ (dblAll A).card := hfib
      _ = A.card ^ 4 := card_dblAll A
  have hDsum : ∑ l ∈ S.erase 0, (Dcard P A (-l) : ℝ) ≤ (A.card : ℝ) ^ 4 := by
    have hcast : ((∑ l ∈ S.erase 0, Dcard P A (-l) : ℕ) : ℝ) ≤ ((A.card ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast hDsum_nat
    calc ∑ l ∈ S.erase 0, (Dcard P A (-l) : ℝ)
        = ((∑ l ∈ S.erase 0, Dcard P A (-l) : ℕ) : ℝ) := by simp only [Nat.cast_sum]
      _ ≤ ((A.card ^ 4 : ℕ) : ℝ) := hcast
      _ = (A.card : ℝ) ^ 4 := by rw [Nat.cast_pow]
  have hrest : ∑ l ∈ S.erase 0, f l ≤ Kq * (A.card : ℝ) ^ 4 := by
    have h1 : ∑ l ∈ S.erase 0, f l ≤ ∑ l ∈ S.erase 0, Kq * (Dcard P A (-l) : ℝ) :=
      Finset.sum_le_sum hterm
    have h2 : ∑ l ∈ S.erase 0, Kq * (Dcard P A (-l) : ℝ)
        = Kq * ∑ l ∈ S.erase 0, (Dcard P A (-l) : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    have h3 : Kq * ∑ l ∈ S.erase 0, (Dcard P A (-l) : ℝ) ≤ Kq * (A.card : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hDsum hKq0
    linarith
  calc ((NZ P A U).card : ℝ) = ∑ l ∈ S, f l := hcard
    _ ≤ f 0 + ∑ l ∈ S.erase 0, f l := hsum_split
    _ ≤ 3 * (A.card : ℝ) ^ 2 * (Dcard P A 0 : ℝ) + Kq * (A.card : ℝ) ^ 4 :=
        add_le_add hterm0 hrest

/-- **主结论（条件形）**：`E₃Hyp`（`D(0) = E₃` 的多项式界）+ 除数估计给出的
`max_{ℓ≠0} q_U(ℓ) ≪_η M^{η/2}` ⟹ `QDSumHyp` 的多项式版本。 -/
theorem QDSumHyp_proved_of_E3 {P : Polynomial ℤ}
    (E3Hyp : ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
        A ⊆ Finset.Icc 1 M → ((E3 P A : ℝ) ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 2)))
    (hdeg : P.natDegree = 3)
    (QmaxHyp : ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
        A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ), ∀ l : ℤ, l ≠ 0 →
          (Qcard P A U l : ℝ) ≤ C * (M : ℝ) ^ η) :
    ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
      A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
        (∑ s ∈ U, ∫ t in (0 : ℝ)..1, ‖Hlayer P A s t‖ ^ 2 * ‖Ssum P A t‖ ^ 4)
          ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 4) := by
  intro η hη
  obtain ⟨α, β, γ, δ, hα, hP⟩ := exists_cubic_coeffs P hdeg
  have hη2 : 0 < η / 2 := by linarith
  obtain ⟨C1, hC1pos, hC1⟩ := E3Hyp (η / 2) hη2
  obtain ⟨C2, hC2pos, hC2⟩ := QmaxHyp (η / 2) hη2
  refine ⟨3 * C1 + C2, by positivity, ?_⟩
  intro M hM A hA U
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    have h1 : 1 ≤ M := by omega
    exact_mod_cast h1
  have hexp : (M : ℝ) ^ (η / 2) ≤ (M : ℝ) ^ η :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  set a : ℝ := (M : ℝ) ^ (η / 2) with ha
  set b : ℝ := (M : ℝ) ^ η with hb
  have hab : a ≤ b := by rw [ha, hb]; exact hexp
  have ha0 : (0 : ℝ) ≤ a := by rw [ha]; positivity
  have hb0 : (0 : ℝ) ≤ b := by rw [hb]; positivity
  have hC1nn : (0 : ℝ) ≤ C1 := le_of_lt hC1pos
  have hC2nn : (0 : ℝ) ≤ C2 := le_of_lt hC2pos
  set n2 : ℝ := (A.card : ℝ) ^ 2 with hn2
  have hn2nn : (0 : ℝ) ≤ n2 := by rw [hn2]; positivity
  have hD0 : (Dcard P A 0 : ℝ) ≤ C1 * a * n2 := by
    have h1 : (Dcard P A 0 : ℝ) = (E3 P A : ℝ) := by rw [Dcard_zero_eq_E3]
    rw [h1, ha, hn2]
    exact hC1 M hM A hA
  have hKq : ∀ l : ℤ, l ≠ 0 → (Qcard P A U l : ℝ) ≤ C2 * a := by
    intro l hl
    rw [ha]
    exact hC2 M hM A hA U l hl
  have hKq0 : (0 : ℝ) ≤ C2 * a := by positivity
  have hmain : ((NZ P A U).card : ℝ)
      ≤ 3 * (A.card : ℝ) ^ 2 * (Dcard P A 0 : ℝ) + (C2 * a) * (A.card : ℝ) ^ 4 :=
    NZ_card_le P hP hα A U hKq0 hKq
  rw [LHS_eq_NZ_card]
  refine le_trans hmain ?_
  have hAn : (A.card : ℝ) ^ 2 = n2 := by rw [hn2]
  have hstep1 : 3 * (A.card : ℝ) ^ 2 * (Dcard P A 0 : ℝ) ≤ 3 * n2 * (C1 * a * n2) := by
    rw [hAn]
    exact mul_le_mul_of_nonneg_left hD0 (by positivity)
  have hstep2 : (C2 * a) * (A.card : ℝ) ^ 4 ≤ (C2 * b) * (A.card : ℝ) ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab hC2nn) (by positivity)
  have hfinal : 3 * n2 * (C1 * a * n2) + (C2 * b) * (A.card : ℝ) ^ 4
      ≤ (3 * C1 + C2) * b * (A.card : ℝ) ^ 4 := by
    have h4 : (A.card : ℝ) ^ 4 = n2 * n2 := by rw [hn2]; ring
    have hk : 3 * C1 * a * (n2 * n2) ≤ 3 * C1 * b * (n2 * n2) := by
      have h1 : (0 : ℝ) ≤ 3 * C1 := by positivity
      have h2 : (0 : ℝ) ≤ n2 * n2 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hab h1) le_rfl h2 (by positivity)
    rw [h4]
    nlinarith [hk]
  calc 3 * (A.card : ℝ) ^ 2 * (Dcard P A 0 : ℝ) + (C2 * a) * (A.card : ℝ) ^ 4
      ≤ 3 * n2 * (C1 * a * n2) + (C2 * b) * (A.card : ℝ) ^ 4 := add_le_add hstep1 hstep2
    _ ≤ (3 * C1 + C2) * b * (A.card : ℝ) ^ 4 := hfinal
    _ = (3 * C1 + C2) * (M : ℝ) ^ η * (A.card : ℝ) ^ 4 := by rw [hb]

/-- **把 `QmaxHyp` 归约到除数估计**：只要 `4τ(|ℓ|)² ≤ C·M^{η/2}`（`ℓ ≠ 0`），
`QmaxHyp` 就成立。这一步是**纯归约**，用的是已验证零件 `qU_le_tau`。 -/
theorem QmaxHyp_of_tau
    (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (hα : α ≠ 0)
    (TauHyp : ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
        A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ), ∀ l : ℤ, l ≠ 0 →
          4 * ((Nat.divisors l.natAbs).card : ℝ) ^ 2 ≤ C * (M : ℝ) ^ η) :
    ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
        A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ), ∀ l : ℤ, l ≠ 0 →
          (Qcard P A U l : ℝ) ≤ C * (M : ℝ) ^ η := by
  intro η hη
  obtain ⟨C, hCpos, hC⟩ := TauHyp η hη
  refine ⟨C, hCpos, fun M hM A hA U l hl => ?_⟩
  refine le_trans ?_ (hC M hM A hA U l hl)
  calc (Qcard P A U l : ℝ) ≤ ((4 * (Nat.divisors l.natAbs).card ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast qU_le_tau P hP hα A U hl
    _ = 4 * ((Nat.divisors l.natAbs).card : ℝ) ^ 2 := by
        rw [Nat.cast_mul, Nat.cast_pow]; norm_num

/-- **一步归约版**：E3Hyp + 除数估计 ⟹ 结论（不再显式出现 QmaxHyp）。 -/
theorem QDSumHyp_proved_of_E3_and_tau {P : Polynomial ℤ}
    (E3Hyp : ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
        A ⊆ Finset.Icc 1 M → ((E3 P A : ℝ) ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 2)))
    (hdeg : P.natDegree = 3)
    (TauHyp : ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
        A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ), ∀ l : ℤ, l ≠ 0 →
          4 * ((Nat.divisors l.natAbs).card : ℝ) ^ 2 ≤ C * (M : ℝ) ^ η) :
    ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
      A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
        (∑ s ∈ U, ∫ t in (0 : ℝ)..1, ‖Hlayer P A s t‖ ^ 2 * ‖Ssum P A t‖ ^ 4)
          ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 4) := by
  obtain ⟨α, β, γ, δ, hα, hP⟩ := exists_cubic_coeffs P hdeg
  exact QDSumHyp_proved_of_E3 E3Hyp hdeg (QmaxHyp_of_tau P hP hα TauHyp)
end



/-! ## §Tau 除数函数界 `τ(m) ≪_ε m^ε` 接成 `QmaxHyp`

本节的输入是缺口的真正数学内容：`v3/divbound/L1_Tau.lean` 里已机器验证的
`DivBound.L1.card_divisors_le_rpow`（本文件头部逐字移植，`import Mathlib` 下 exit 0）。
链条：
* `abs_Qdiff_le`：`|ℓ| = |Qdiff P u| ≤ 4(|α|+|β|+|γ|+|δ|)M³`（`u ∈ A⁴`、`A ⊆ Icc 1 M`）；
* `QmaxHyp_of_divisor`：`ℓ ≠ 0` 时，`Qset` 为空则 `q_U(ℓ) = 0`；否则取见证把 `|ℓ|` 压到
  `O_P(M³)`，代入 `τ(|ℓ|) ≤ C_δ|ℓ|^δ`（取 `δ = η/6`）得
  `q_U(ℓ) ≤ 4τ² ≤ 4C_δ²(4B)^{2δ}·M^η`；
* `QDSumHyp_final`：把 `QmaxHyp` 喂给 `QDSumHyp_proved_of_E3`，结论里不再出现 `QmaxHyp`。

注意 `QDSum5.lean` 里的 `TauHyp`（对**所有** `ℓ ≠ 0` 一致要求 `4τ(|ℓ|)² ≤ C·M^η`）
作为命题是假的（`ℓ` 无界），所以这里**不能**走 `QmaxHyp_of_tau`：必须按 `Qset`
非空/为空分情形，只对真正出现的 `ℓ` 用 `|ℓ| ≤ O_P(M³)`。
-/

/-- 三次多项式在 `[0,M]` 上的粗界：`|P(a)| ≤ (|α|+|β|+|γ|+|δ|)·M³`。 -/
theorem eval_abs_le_cubic {P : Polynomial ℤ} {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    {M a : ℕ} (hM : 1 ≤ M) (haM : a ≤ M) :
    |Polynomial.eval ((a : ℕ) : ℤ) P| ≤ (|α| + |β| + |γ| + |δ|) * (M : ℤ) ^ 3 := by
  have heval : Polynomial.eval ((a : ℕ) : ℤ) P
      = α * (a : ℤ) ^ 3 + β * (a : ℤ) ^ 2 + γ * (a : ℤ) + δ := by
    rw [hP]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [heval]
  have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hM3ge1 : (1 : ℤ) ≤ (M : ℤ) ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) hM1 3
  have hA0 : (0 : ℤ) ≤ (a : ℤ) := by positivity
  have hAM : (a : ℤ) ≤ (M : ℤ) := by exact_mod_cast haM
  have ha3 : (a : ℤ) ^ 3 ≤ (M : ℤ) ^ 3 := pow_le_pow_left₀ hA0 hAM 3
  have ha2 : (a : ℤ) ^ 2 ≤ (M : ℤ) ^ 3 := by
    have h1 : (a : ℤ) ^ 2 ≤ (M : ℤ) ^ 2 := pow_le_pow_left₀ hA0 hAM 2
    have h2 : (M : ℤ) ^ 2 ≤ (M : ℤ) ^ 3 := pow_le_pow_right₀ hM1 (by norm_num : 2 ≤ 3)
    linarith
  have ha1 : (a : ℤ) ≤ (M : ℤ) ^ 3 := by
    have h2 : (M : ℤ) ≤ (M : ℤ) ^ 3 := by
      simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 3)
    linarith
  have s1 : |α * (a : ℤ) ^ 3| ≤ |α| * (M : ℤ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (a : ℤ) ^ 3)]
    exact mul_le_mul_of_nonneg_left ha3 (abs_nonneg α)
  have s2 : |β * (a : ℤ) ^ 2| ≤ |β| * (M : ℤ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (a : ℤ) ^ 2)]
    exact mul_le_mul_of_nonneg_left ha2 (abs_nonneg β)
  have s3 : |γ * (a : ℤ)| ≤ |γ| * (M : ℤ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg hA0]
    exact mul_le_mul_of_nonneg_left ha1 (abs_nonneg γ)
  have s4 : |δ| ≤ |δ| * (M : ℤ) ^ 3 := by
    simpa using mul_le_mul_of_nonneg_left hM3ge1 (abs_nonneg δ)
  have t1 := abs_add_le (α * (a : ℤ) ^ 3 + β * (a : ℤ) ^ 2) (γ * (a : ℤ))
  have t2 := abs_add_le (α * (a : ℤ) ^ 3) (β * (a : ℤ) ^ 2)
  have t3 := abs_add_le (α * (a : ℤ) ^ 3 + β * (a : ℤ) ^ 2 + γ * (a : ℤ)) δ
  linarith

/-- 四项链的三角不等式：`|a - b - c + d| ≤ 4K`（每项 `≤ K`）。 -/
theorem abs_sub_sub_add_le {a b c d K : ℤ} (h0 : |a| ≤ K) (h1 : |b| ≤ K)
    (h2 : |c| ≤ K) (h3 : |d| ≤ K) : |a - b - c + d| ≤ 4 * K := by
  have hrw : a - b - c + d = a + -b + -c + d := by ring
  rw [hrw]
  have u1 := abs_add_le (a + -b + -c) d
  have u2 := abs_add_le (a + -b) (-c)
  have u3 := abs_add_le a (-b)
  rw [abs_neg] at u2 u3
  linarith

/-- **`|ℓ| ≤ 4BM³`**：对 `u ∈ A⁴`、`A ⊆ Icc 1 M`，交错差分被 `4(|α|+|β|+|γ|+|δ|)M³` 控制。 -/
theorem abs_Qdiff_le {P : Polynomial ℤ} {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    {M : ℕ} (hM : 1 ≤ M) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M) {u : Fin 4 → ℕ}
    (hu : ∀ i, u i ∈ A) :
    |Qdiff P u| ≤ 4 * (|α| + |β| + |γ| + |δ|) * (M : ℤ) ^ 3 := by
  have huM : ∀ i, u i ≤ M := by
    intro i
    have h := hA (hu i)
    rw [Finset.mem_Icc] at h
    exact h.2
  have h0 := eval_abs_le_cubic hP hM (huM 0)
  have h1 := eval_abs_le_cubic hP hM (huM 1)
  have h2 := eval_abs_le_cubic hP hM (huM 2)
  have h3 := eval_abs_le_cubic hP hM (huM 3)
  have hqd : Qdiff P u = Polynomial.eval ((u 0 : ℕ) : ℤ) P - Polynomial.eval ((u 1 : ℕ) : ℤ) P
      - Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P := rfl
  rw [hqd]
  have htri := abs_sub_sub_add_le h0 h1 h2 h3
  calc |Polynomial.eval ((u 0 : ℕ) : ℤ) P - Polynomial.eval ((u 1 : ℕ) : ℤ) P
        - Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P|
      ≤ 4 * ((|α| + |β| + |γ| + |δ|) * (M : ℤ) ^ 3) := htri
    _ = 4 * (|α| + |β| + |γ| + |δ|) * (M : ℤ) ^ 3 := by ring

/-- **`QmaxHyp` 的无条件证明**（输入：零件 `q_U(ℓ) ≤ 4τ(|ℓ|)²`）。

对 `ℓ ≠ 0` 分两种情形：`Qset` 为空则左端为 `0`；非空则取出见证 `u`，
由 `abs_Qdiff_le` 得 `|ℓ| ≤ 4BM³`，再代入 `τ(m) ≤ C_ε m^ε`（取 `ε = η/6`）。 -/
theorem QmaxHyp_of_divisor (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (hq : ∀ (A : Finset ℕ) (U : Finset ℤ) (l : ℤ), l ≠ 0 →
        (Qcard P A U l : ℝ) ≤ 4 * ((Nat.divisors l.natAbs).card : ℝ) ^ 2) :
    ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
        A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ), ∀ l : ℤ, l ≠ 0 →
          (Qcard P A U l : ℝ) ≤ C * (M : ℝ) ^ η := by
  intro η hη
  obtain ⟨α, β, γ, δ, hα, hP⟩ := exists_cubic_coeffs P hdeg
  set B : ℤ := |α| + |β| + |γ| + |δ| with hB
  have hBpos : (0 : ℤ) < B := by
    have ha : (0 : ℤ) < |α| := abs_pos.mpr hα
    have hb : (0 : ℤ) ≤ |β| := abs_nonneg β
    have hc : (0 : ℤ) ≤ |γ| := abs_nonneg γ
    have hd : (0 : ℤ) ≤ |δ| := abs_nonneg δ
    rw [hB]; linarith
  set ε : ℝ := η / 6 with hεdef
  have hεpos : (0 : ℝ) < ε := by rw [hεdef]; linarith
  obtain ⟨C0, hC0pos, hC0⟩ := DivBound.L1.card_divisors_le_rpow ε hεpos
  set Br : ℝ := (B : ℝ) with hBr
  have hBrpos : (0 : ℝ) < Br := by rw [hBr]; exact_mod_cast hBpos
  set Cc : ℝ := 4 * C0 ^ 2 * (4 * Br) ^ (2 * ε) with hCc
  have hCcpos : (0 : ℝ) < Cc := by
    rw [hCc]
    have h4 : (0 : ℝ) < 4 * Br := by linarith
    exact mul_pos (mul_pos (by norm_num) (pow_pos hC0pos 2)) (Real.rpow_pos_of_pos h4 _)
  refine ⟨Cc, hCcpos, ?_⟩
  intro M hM A hA U l hl
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    have h1 : 1 ≤ M := by omega
    exact_mod_cast h1
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlne : l.natAbs ≠ 0 := fun h => hl (Int.natAbs_eq_zero.mp h)
  have hl1 : 1 ≤ l.natAbs := Nat.one_le_iff_ne_zero.mpr hlne
  set x : ℝ := (l.natAbs : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hl1
  have hxpos : (0 : ℝ) < x := by linarith
  have h2ε0 : (0 : ℝ) ≤ 2 * ε := by linarith
  have hτ : ((Nat.divisors l.natAbs).card : ℝ) ≤ C0 * x ^ ε := by
    rw [hx]
    exact hC0 l.natAbs hl1
  have hτ2 : ((Nat.divisors l.natAbs).card : ℝ) ^ 2 ≤ C0 ^ 2 * x ^ (2 * ε) := by
    have h1 : ((Nat.divisors l.natAbs).card : ℝ) ^ 2 ≤ (C0 * x ^ ε) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hτ 2
    have hsq' : (x ^ ε) ^ 2 = x ^ (2 * ε) := by
      have step1 : (x ^ ε) ^ 2 = (x ^ ε) ^ ((2 : ℕ) : ℝ) :=
        (Real.rpow_natCast (x ^ ε) 2).symm
      have step2 : (x ^ ε) ^ ((2 : ℕ) : ℝ) = x ^ (ε * ((2 : ℕ) : ℝ)) :=
        (Real.rpow_mul (le_of_lt hxpos) ε ((2 : ℕ) : ℝ)).symm
      have step3 : ε * ((2 : ℕ) : ℝ) = 2 * ε := by push_cast; ring
      rw [step1, step2, step3]
    have h2 : (C0 * x ^ ε) ^ 2 = C0 ^ 2 * x ^ (2 * ε) := by
      rw [mul_pow, hsq']
    rw [h2] at h1
    exact h1
  have hM3 : ((M : ℝ) ^ 3) ^ (2 * ε) = (M : ℝ) ^ η := by
    rw [← Real.rpow_natCast (M : ℝ) 3]
    rw [← Real.rpow_mul (le_of_lt hMpos) ((3 : ℕ) : ℝ) (2 * ε)]
    have hexp2 : ((3 : ℕ) : ℝ) * (2 * ε) = η := by
      push_cast
      rw [hεdef]; ring
    rw [hexp2]
  rcases Finset.eq_empty_or_nonempty (Qset P A U l) with hemp | ⟨u, hu⟩
  · have hzero : (Qset P A U l).card = 0 := by rw [hemp]; rfl
    rw [Qcard, hzero]
    simpa using le_of_lt (mul_pos hCcpos (Real.rpow_pos_of_pos hMpos η))
  · obtain ⟨huquad, hcond⟩ := Finset.mem_filter.mp hu
    have huA : ∀ i, u i ∈ A := mem_quadSet.mp huquad
    have hqdl : Qdiff P u = l := hcond.2.2
    have hb0 : |Qdiff P u| ≤ 4 * (|α| + |β| + |γ| + |δ|) * (M : ℤ) ^ 3 :=
      abs_Qdiff_le hP (by omega : 1 ≤ M) hA huA
    have hb : |l| ≤ 4 * B * (M : ℤ) ^ 3 := by
      rw [← hqdl, hB]
      exact hb0
    have hxR : x ≤ 4 * Br * (M : ℝ) ^ 3 := by
      have hz : (l.natAbs : ℤ) ≤ 4 * B * (M : ℤ) ^ 3 := by
        rw [Int.natCast_natAbs]
        exact hb
      have hzR : ((l.natAbs : ℤ) : ℝ) ≤ ((4 * B * (M : ℤ) ^ 3 : ℤ) : ℝ) := by
        exact_mod_cast hz
      push_cast at hzR
      simpa [hx, hBr] using hzR
    have hpow1 : x ^ (2 * ε) ≤ (4 * Br * (M : ℝ) ^ 3) ^ (2 * ε) :=
      Real.rpow_le_rpow (le_of_lt hxpos) hxR h2ε0
    have hsplit : (4 * Br * (M : ℝ) ^ 3) ^ (2 * ε)
        = (4 * Br) ^ (2 * ε) * ((M : ℝ) ^ 3) ^ (2 * ε) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
    have hx2 : x ^ (2 * ε) ≤ (4 * Br) ^ (2 * ε) * (M : ℝ) ^ η := by
      calc x ^ (2 * ε) ≤ (4 * Br * (M : ℝ) ^ 3) ^ (2 * ε) := hpow1
        _ = (4 * Br) ^ (2 * ε) * ((M : ℝ) ^ 3) ^ (2 * ε) := hsplit
        _ = (4 * Br) ^ (2 * ε) * (M : ℝ) ^ η := by rw [hM3]
    calc (Qcard P A U l : ℝ)
        ≤ 4 * ((Nat.divisors l.natAbs).card : ℝ) ^ 2 := hq A U l hl
      _ ≤ 4 * (C0 ^ 2 * x ^ (2 * ε)) := by linarith [hτ2]
      _ ≤ 4 * (C0 ^ 2 * ((4 * Br) ^ (2 * ε) * (M : ℝ) ^ η)) := by
          have hm := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ C0 ^ 2)
          linarith [hm]
      _ = Cc * (M : ℝ) ^ η := by rw [hCc]; ring

/-- **最终定理**：`E3Hyp` + `deg P = 3` ⟹ 目标 `QDSumHyp` 形态，**无其它假设**。

`QmaxHyp` 已由 `QmaxHyp_of_divisor`（除数估计 + `|ℓ| ≤ 4BM³`）无条件给出。 -/
theorem QDSumHyp_final {P : Polynomial ℤ}
    (E3Hyp : ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
        A ⊆ Finset.Icc 1 M → ((E3 P A : ℝ) ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 2)))
    (hdeg : P.natDegree = 3) :
    ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
      A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
        (∑ s ∈ U, ∫ t in (0 : ℝ)..1, ‖Hlayer P A s t‖ ^ 2 * ‖Ssum P A t‖ ^ 4)
          ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 4) := by
  obtain ⟨α, β, γ, δ, hα, hP⟩ := exists_cubic_coeffs P hdeg
  refine QDSumHyp_proved_of_E3 E3Hyp hdeg (QmaxHyp_of_divisor P hdeg ?_)
  intro A U l hl
  have h := qU_le_tau P hP hα A U hl
  calc (Qcard P A U l : ℝ) ≤ ((4 * (Nat.divisors l.natAbs).card ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast h
    _ = 4 * ((Nat.divisors l.natAbs).card : ℝ) ^ 2 := by
        rw [Nat.cast_mul, Nat.cast_pow]; norm_num

end QDS3

end QDS6Root


/-! ## Section Audit : 依赖审计与接口确认 -/

#check @QDS6Root.QDS3.QDSumHyp_final
#check @QDS6Root.QDS3.QmaxHyp_of_divisor
#check @QDS6Root.QDS3.abs_Qdiff_le
#check @QDS6Root.QDS3.eval_abs_le_cubic
#check @DivBound.L1.card_divisors_le_rpow
#check @QDS6Root.QDS3.LHS_eq_NZ_card
#check @QDS6Root.QDS3.NZ_card_le
#check @QDS6Root.QDS3.QDSumHyp_proved_of_E3
#check @QDS6Root.QDS3.QDSumHyp_proved_of_E3_and_tau

#print axioms QDS6Root.QDS3.QDSumHyp_final
#print axioms QDS6Root.QDS3.QmaxHyp_of_divisor
#print axioms QDS6Root.QDS3.abs_Qdiff_le
#print axioms QDS6Root.QDS3.eval_abs_le_cubic
#print axioms DivBound.L1.card_divisors_le_rpow
#print axioms QDS6Root.QDS3.QDSumHyp_proved_of_E3
import Mathlib

/-!
# 定理 (1) 的无条件（机器验证）版本

本文件把两块分别独立机器验证过的拼图拼在同一个单文件里，并消掉定理 (1) 的最后一个假设
`E3Hyp`：

* 拼图 A ——`v3/thm1/Thm1Final.lean`：命名空间 `DivBound.L1`、`QDS6Root.B1`、`QDS6Root.QDS3`、
  `B1`、`DiffLayer`、`Thm1Assembly`；终件 `E4_le_of_diffLayer_final`，形状为
  `E3Hyp + natDegree P = 3 ⟹ 目标界`，其中 `E3Hyp` 是关于 `QDS6Root.QDS3.E3` 的多项式界。
* 拼图 B ——`v3/e3/E3Main.lean`：命名空间 `E4Doubling`；终件 `E4Doubling.E3_le_rpow`，
  无条件地给出 `η > 0 ⟹ ∃ C > 0, E₃(P,A) ≤ C·M^η·|A|²`，但 `E₃` 取 `E4Doubling.E3`
  （四元组写成嵌套点对 `(ℕ × ℕ) × (ℕ × ℕ)`）。

两个 `E3` 的定义体不同（`Fin 4 → ℕ` 上的 `Fintype.piFinset` 过滤 vs 嵌套点对积集过滤），
`rfl` 过不去。本文件末尾新增命名空间 `E3Bridge`，用显式基数双射
`u ↦ ((u 0, u 1), (u 2, u 3))`（逆映射 `((a, b), (c, d)) ↦ ![a, b, c, d]`）证明
`QDS6Root.QDS3.E3 P A = E4Doubling.E3 P A`，再把 `E4Doubling.E3_le_rpow` 作为 `E3Hyp`
的实例接入，得到无条件定理 `E4_le_of_diffLayer_unconditional`。

单体文件（`import Mathlib`）；无占位符；无全局选项；行首不以 `add_` 起头。
-/

/-!
# 定理 (1) 的机器验证版本

本文件把两块已在别处机器验证的拼图拼进同一个单文件：

* 拼图 A —— `v3/qdsum6/QDSum6.lean`：命名空间 `DivBound.L1`、`QDS6Root.B1`、`QDS6Root.QDS3`，
  终件 `QDS6Root.QDS3.QDSumHyp_final`（`E3Hyp + natDegree P = 3 ⟹` 层 3 的六阶型界）。
* 拼图 B —— `v3/difflayer3/DL6_HEst.lean`：命名空间 `B1`、`DiffLayer`、`DiffLayer.TauBound`，
  终件 `DiffLayer.E4_le_of_QDSum_only`（`QDSumHyp P + natDegree P = 3 ⟹` 碰撞集上界）。

两块的命名空间互不相交，故整段合并无需改名。两块各自定义了一份同名同体的
`efun` / `diffMap` / `pairFiber` / `pairFeat` / `flatTerm` / `Hlayer` / `Ssum`，
装配段给出它们之间的逐点等式（全部由 `rfl` 判定，即定义上相等），
再把 A 的结论改写成 B 所需的 `QDSumHyp P` 实例，最后接到 B 的终件上。
-/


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

/-! # 拼图 B：`v3/difflayer3/DL6_HEst.lean`（整段拷贝） -/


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




/-! 收尾：拼图 B 在文件末尾还留着一个 `noncomputable section` 与 `namespace DiffLayer`，先关 section、再关命名空间，装配段落在根命名空间。 -/
end
end DiffLayer


/-! # 装配段：两块同名定义的逐点等式，以及最终定理 -/

namespace Thm1Assembly

/-- 两块的相位函数逐点相同（同一 `def` 体，命名空间不同）。 -/
lemma QDS6_efun_eq : ∀ (k : ℤ) (α : ℝ), QDS6Root.B1.efun k α = _root_.B1.efun k α := by
  intro k α
  rfl

/-- 两块的单项相位逐点相同。 -/
lemma QDS6_flatTerm_eq (P : Polynomial ℤ) (t : ℝ) (p : ℕ × ℕ) :
    QDS6Root.QDS3.flatTerm P t p = _root_.DiffLayer.flatTerm P t p := by
  rfl

/-- 两块的层核 `H_s` 逐点相同。 -/
lemma QDS6_Hlayer_eq (P : Polynomial ℤ) (A : Finset ℕ) (s : ℤ) (t : ℝ) :
    QDS6Root.QDS3.Hlayer P A s t = _root_.DiffLayer.Hlayer P A s t := by
  rfl

/-- 两块的指数和 `K_A` 逐点相同。 -/
lemma QDS6_Ssum_eq (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    QDS6Root.QDS3.Ssum P A t = _root_.B1.Ssum P A t := by
  rfl

/-- 拼图 A 的终件结论，改写成拼图 B 所需的 `QDSumHyp P`。 -/
theorem QDSumHyp_of_QDSumHyp_final {P : Polynomial ℤ}
    (E3Hyp : ∀ (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
        A ⊆ Finset.Icc 1 M →
          ((QDS6Root.QDS3.E3 P A : ℝ) ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 2)))
    (hdeg : P.natDegree = 3) : _root_.DiffLayer.QDSumHyp P := by
  intro η hη
  obtain ⟨C, hCpos, hC⟩ := QDS6Root.QDS3.QDSumHyp_final E3Hyp hdeg η hη
  refine ⟨C, hCpos, ?_⟩
  intro M hM A hA U
  have h := hC M hM A hA U
  have hcongr : (∑ s ∈ U, ∫ t in (0 : ℝ)..1,
        ‖QDS6Root.QDS3.Hlayer P A s t‖ ^ 2 * ‖QDS6Root.QDS3.Ssum P A t‖ ^ 4)
      = (∑ s ∈ U, ∫ t in (0 : ℝ)..1,
        ‖_root_.DiffLayer.Hlayer P A s t‖ ^ 2 * ‖_root_.B1.Ssum P A t‖ ^ 4) := by
    simp only [QDS6_Hlayer_eq, QDS6_Ssum_eq]
  rw [hcongr] at h
  exact h

end Thm1Assembly

/-- **定理 (1) 的机器验证版本**：`E3Hyp` 一路传下去，
`QDSumHyp P` 由拼图 A 的 `QDSumHyp_final` 提供，主机结论取拼图 B 的 `E4_le_of_QDSum_only`。 -/
theorem E4_le_of_diffLayer_final (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (E3Hyp : ∀ (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
        A ⊆ Finset.Icc 1 M →
          ((QDS6Root.QDS3.E3 P A : ℝ) ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 2))) :
    ∀ (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
      A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
        ((_root_.B1.E4set P A).card : ℝ)
          ≤ C * (M : ℝ) ^ ε
              * ((1 + (U.card : ℝ)) * ((A.card : ℝ) ^ 4) + ((_root_.DiffLayer.dU A U : ℝ) ^ 3)) := by
  intro ε hε
  exact _root_.DiffLayer.E4_le_of_QDSum_only P
    (Thm1Assembly.QDSumHyp_of_QDSumHyp_final E3Hyp hdeg) hdeg ε hε

/-! # 依赖审计 -/

#check @E4_le_of_diffLayer_final
#check @Thm1Assembly.QDSumHyp_of_QDSumHyp_final
#print axioms E4_le_of_diffLayer_final
#print axioms Thm1Assembly.QDSumHyp_of_QDSumHyp_final
#print axioms QDS6Root.QDS3.QDSumHyp_final
#print axioms DiffLayer.E4_le_of_QDSum_only
/-
`E₄ ≤ C·M^ε·|A|⁴·|A+A|`的**可信链条**：柯西证书 + `Z` 的碰撞形式 + `q·D` 分解 + 条件式主定理。

本文件是 `v3/doubling/E4Doubling.lean`（已编译 exit 0）的**整段复用** + 新增 §7–§10：

* §0–§6：逐字照抄 `E4Doubling.lean`（定义、二次纤维、三次因式分解、`E₄ = Σ 纤维²`、条件版主定理）。
* §7（**新，已证无条件**）：层纤维 `F_s(k)`、`Z = Σ_{k,s} F_s(k)²`、
  每层柯西 `(Σ_s F_s(k))² ≤ |A+A|·Σ_s F_s(k)²`，相加得 **`E₄ ≤ |A+A|·Z`**。
* §8（**新，已证无条件**）：`Z` 的碰撞形式（`Z = #{P-和相等且坐标和相等的对}`）与
  **`Z = Σ_ℓ q(ℓ)·D(−ℓ)`** 的分解（`q(ℓ) = #{等和且 P-差分 = ℓ}`、`D(ℓ) = #{P-差分 = ℓ}`），
  以及 `Σ_ℓ D(−ℓ) ≤ |A|⁴`。
* §9（**条件式**）：把**三因子除数界** `q(ℓ) ≪ M^ε`（`ℓ ≠ 0`）与两个 ℓ=0 例外项
  写成显式假设 `DivBound`，得与任务书逐字同形的主定理（`ε` 重分配为 `ε/2`）。

分级：§7、§8 无条件已证；§9 是**条件式**，唯一未证输入是 `DivBound`（即纸面的三因子除数界）。
无占位符、无不可信判定捷径。
-/


namespace E4Doubling

open Finset

open scoped Pointwise

/-! ## §0 冻结定义 -/

/-- 4 元组的 `P`-和：`Σ_{i < 4} P(uᵢ)`。 -/
abbrev sval4 (P : Polynomial ℤ) (u : Fin 4 → ℕ) : ℤ :=
  ∑ i : Fin 4, Polynomial.eval ((u i : ℕ) : ℤ) P

/-- **E₄ 集合**：`A⁴ × A⁴` 中 `P`-和相等的对。 -/
abbrev E4set (P : Polynomial ℤ) (A : Finset ℕ) : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  ((Fintype.piFinset (fun _ : Fin 4 => A)).product
    (Fintype.piFinset (fun _ : Fin 4 => A))).filter
    (fun p => sval4 P p.1 = sval4 P p.2)

/-- **母题集合**（冻结陈述原文，整段照抄）。 -/
abbrev MSet (P : Polynomial ℤ) (M : ℕ) (A : Finset ℕ) : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  {x11 ∈ {x11 ∈ {x11 ∈ {x11 ∈ (Fintype.piFinset fun (_ : Fin (4 : ℕ)) => A).product (Fintype.piFinset fun (_ : Fin (4 : ℕ)) => A) | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) P = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) P ∧ ∀ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11.1 x12.1 ≠ x11.2 x12.2} | ∀ (x12 x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 → x13.1 ≠ x13.2 → x11.1 x12.1 + x11.1 x12.2 ≠ x11.2 x13.1 + x11.2 x13.2 ∧ x11.1 x12.1 ^ (2 : ℕ) + x11.1 x12.2 ^ (2 : ℕ) ≠ x11.2 x13.1 ^ (2 : ℕ) + x11.2 x13.2 ^ (2 : ℕ)} | (Finset.image x11.1 Finset.univ ∪ Finset.image x11.2 Finset.univ).card = (8 : ℕ) ∧ ∑ x12 : Fin (4 : ℕ), x11.1 x12 ≠ ∑ x12 : Fin (4 : ℕ), x11.2 x12} | {x12 ∈ Finset.Icc (1 : ℤ) (Int.ofNat M) | Polynomial.eval x12 P = Polynomial.eval (↑(x11.1 (0 : Fin (4 : ℕ))) : ℤ) P + Polynomial.eval (↑(x11.1 (1 : Fin (4 : ℕ))) : ℤ) P + Polynomial.eval (↑(x11.1 (2 : Fin (4 : ℕ))) : ℤ) P}.card = (0 : ℕ)}

/-! ## §1 反向归约（母题 ⟸ E₄），已证 -/

/-- **母题 ⊆ E₄**：后 3 层筛选条件全部丢弃，只留基底与「`P`-和相等」。 -/
lemma MSet_subset_E4set (P : Polynomial ℤ) (M : ℕ) (A : Finset ℕ) :
    MSet P M A ⊆ E4set P A := by
  intro x hx
  unfold MSet at hx
  simp only [Finset.mem_filter] at hx
  unfold E4set
  rw [Finset.mem_filter]
  exact ⟨hx.1.1.1.1, hx.1.1.1.2.1⟩

/-- 母题的基数 ≤ E₄ 的基数（实数版）。 -/
lemma MSet_card_le_E4set_card (P : Polynomial ℤ) (M : ℕ) (A : Finset ℕ) :
    ((MSet P M A).card : ℝ) ≤ ((E4set P A).card : ℝ) := by
  exact_mod_cast Finset.card_le_card (MSet_subset_E4set P M A)

/-- **反向归约**：常数 `C` 原样通过。 -/
theorem mother_iff_E4_reverse
    (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε)
    (C : ℝ) (hC : 0 < C) :
    ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((E4set P A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 →
      ((MSet P M A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  intro M hM A hA hE4
  have _ := hdeg
  have _ := hε
  have _ := hC
  exact le_trans (MSet_card_le_E4set_card P M A) hE4

/-! ## §2 三次系数展开、二次层面、关键因式分解 -/

/-- `natDegree = 3` 的多项式在整数点的四次项展开（系数形式）。 -/
lemma eval_eq_cubic_coeff (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hdeg,
    show (3 + 1 : ℕ) = 4 by norm_num,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- **每层是二次函数**：`f_s(x) = P(x) + P(s − x)` 的显式二次表达（`α β γ ν` 为系数）。 -/
lemma fiber_quadratic (α β γ ν s x : ℤ) :
    (α * x ^ 3 + β * x ^ 2 + γ * x + ν) + (α * (s - x) ^ 3 + β * (s - x) ^ 2 + γ * (s - x) + ν)
      = (3 * α * s + 2 * β) * x ^ 2 - s * (3 * α * s + 2 * β) * x
        + (α * s ^ 3 + β * s ^ 2 + γ * s + 2 * ν) := by
  ring

/-- **关键因式分解**：同一层 `s = a + b = c + d` 上，
`f_s(a) − f_s(c) = −(3αs + 2β)(a − c)(b − c)`（即 `(a − c)((s − a) − c)` 的三因子积）。 -/
lemma fiber_diff_factor (α β γ ν s a c : ℤ) :
    ((α * a ^ 3 + β * a ^ 2 + γ * a + ν) + (α * (s - a) ^ 3 + β * (s - a) ^ 2 + γ * (s - a) + ν))
      - ((α * c ^ 3 + β * c ^ 2 + γ * c + ν)
          + (α * (s - c) ^ 3 + β * (s - c) ^ 2 + γ * (s - c) + ν))
      = -((3 * α * s + 2 * β) * (a - c) * ((s - a) - c)) := by
  ring

/-- 上面的二次形状对任意 `natDegree = 3` 的整系数多项式成立。 -/
lemma fiber_quadratic_of_P (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (s x : ℤ) :
    P.eval x + P.eval (s - x)
      = (3 * P.coeff 3 * s + 2 * P.coeff 2) * x ^ 2
        - s * (3 * P.coeff 3 * s + 2 * P.coeff 2) * x
        + (P.coeff 3 * s ^ 3 + P.coeff 2 * s ^ 2 + P.coeff 1 * s + 2 * P.coeff 0) := by
  rw [eval_eq_cubic_coeff P hdeg x, eval_eq_cubic_coeff P hdeg (s - x)]
  ring

/-- 因式分解对任意 `natDegree = 3` 的整系数多项式成立。 -/
lemma fiber_diff_factor_of_P (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (s a c : ℤ) :
    (P.eval a + P.eval (s - a)) - (P.eval c + P.eval (s - c))
      = -((3 * P.coeff 3 * s + 2 * P.coeff 2) * (a - c) * ((s - a) - c)) := by
  rw [eval_eq_cubic_coeff P hdeg a, eval_eq_cubic_coeff P hdeg (s - a),
    eval_eq_cubic_coeff P hdeg c, eval_eq_cubic_coeff P hdeg (s - c)]
  ring

/-! ## §3 固定层固定值至多两个点（二次 = 至多两解） -/

/-- 和等于 `s` 的有序点对。 -/
def pairsWithSum (A : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 + p.2 = s)

/-- 点对的 `P`-和。 -/
def pairPSum (P : Polynomial ℤ) (p : ℕ × ℕ) : ℤ :=
  P.eval ((p.1 : ℕ) : ℤ) + P.eval ((p.2 : ℕ) : ℤ)

/-- 层 `s` 上 `P`-和等于 `t` 的点对。 -/
def pairFiber (P : Polynomial ℤ) (A : Finset ℕ) (s : ℕ) (t : ℤ) : Finset (ℕ × ℕ) :=
  (pairsWithSum A s).filter (fun p => pairPSum P p = t)

/-- **层内两点必同或互换**：非退化层上，同一 `(s, t)` 的两个点对只差一次换位。 -/
lemma pairFiber_eq_or_swap (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    {s : ℕ} {t : ℤ} (hs : 3 * P.coeff 3 * (s : ℤ) + 2 * P.coeff 2 ≠ 0)
    {p q : ℕ × ℕ} (hp : p ∈ pairFiber P A s t) (hq : q ∈ pairFiber P A s t) :
    p = q ∨ (p.1 = q.2 ∧ p.2 = q.1) := by
  have hps : p.1 + p.2 = s := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hpt : pairPSum P p = t := (Finset.mem_filter.mp hp).2
  have hqs : q.1 + q.2 = s := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
  have hqt : pairPSum P q = t := (Finset.mem_filter.mp hq).2
  have hpcast : ((p.1 : ℕ) : ℤ) + ((p.2 : ℕ) : ℤ) = ((s : ℕ) : ℤ) := by exact_mod_cast hps
  have hqcast : ((q.1 : ℕ) : ℤ) + ((q.2 : ℕ) : ℤ) = ((s : ℕ) : ℤ) := by exact_mod_cast hqs
  have hp2 : ((s : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ) = ((p.2 : ℕ) : ℤ) := by linarith
  have hq2 : ((s : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ) = ((q.2 : ℕ) : ℤ) := by linarith
  have hfact := fiber_diff_factor_of_P P hdeg ((s : ℕ) : ℤ) ((p.1 : ℕ) : ℤ) ((q.1 : ℕ) : ℤ)
  rw [hp2, hq2] at hfact
  have hzero : P.eval ((p.1 : ℕ) : ℤ) + P.eval ((p.2 : ℕ) : ℤ)
      - (P.eval ((q.1 : ℕ) : ℤ) + P.eval ((q.2 : ℕ) : ℤ)) = 0 := by
    have h1 : pairPSum P p = t := hpt
    have h2 : pairPSum P q = t := hqt
    simp only [pairPSum] at h1 h2
    linarith
  have hprod : (3 * P.coeff 3 * ((s : ℕ) : ℤ) + 2 * P.coeff 2) * (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ))
      * (((p.2 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 hs
    · left
      have hcast : ((p.1 : ℕ) : ℤ) = ((q.1 : ℕ) : ℤ) := by linarith
      have h1' : p.1 = q.1 := by exact_mod_cast hcast
      have h2' : p.2 = q.2 := by omega
      exact Prod.ext h1' h2'
  · right
    have hcast : ((p.2 : ℕ) : ℤ) = ((q.1 : ℕ) : ℤ) := by linarith
    have hpq : p.2 = q.1 := by exact_mod_cast hcast
    constructor
    · omega
    · exact hpq

/-- 若一个有限集包含在两个点之内，则其基数 ≤ 2。 -/
lemma card_le_two_of_subset_pair {α : Type*} [DecidableEq α] (S : Finset α) (a b : α)
    (h : S ⊆ {a, b}) : S.card ≤ 2 :=
  le_trans (Finset.card_le_card h) Finset.card_le_two

/-- **§3 主结论**：非退化层上，固定 `(s, t)` 的点对至多两个。 -/
theorem pairFiber_card_le_two (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    {s : ℕ} {t : ℤ} (hs : 3 * P.coeff 3 * (s : ℤ) + 2 * P.coeff 2 ≠ 0) :
    (pairFiber P A s t).card ≤ 2 := by
  classical
  rcases Finset.eq_empty_or_nonempty (pairFiber P A s t) with hem | ⟨p, hp⟩
  · rw [hem]
    simp
  · refine card_le_two_of_subset_pair _ p (p.2, p.1) ?_
    intro q hq
    rcases pairFiber_eq_or_swap P hdeg A hs hp hq with h | ⟨h1, h2⟩
    · simp [h]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right
      exact Prod.ext h2.symm h1.symm

/-! ## §3.1 `|A+A|` 的进入点：固定 `P`-和的点对纤维 ≤ `2|A+A| + |A|` -/

/-- `natDegree = 3` 时三次项系数非零。 -/
lemma coeff_three_ne_zero (P : Polynomial ℤ) (hdeg : P.natDegree = 3) : P.coeff 3 ≠ 0 := by
  have hP : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hcoeff : P.coeff 3 = P.leadingCoeff := by
    rw [← hdeg]
    exact Polynomial.coeff_natDegree
  rw [hcoeff]
  exact Polynomial.leadingCoeff_ne_zero.mpr hP

/-- **退化层至多一个**：`3αb + 2β = 0` 在 `b ∈ A+A` 上至多一个解。 -/
lemma card_degenerate_sums_le_one (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ) :
    ((A + A).filter (fun (b : ℕ) => 3 * P.coeff 3 * (b : ℤ) + 2 * P.coeff 2 = 0)).card ≤ 1 := by
  classical
  have hα : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hdeg
  have h3α : 3 * P.coeff 3 ≠ 0 := mul_ne_zero (by norm_num) hα
  rcases Finset.eq_empty_or_nonempty
    ((A + A).filter (fun (b : ℕ) => 3 * P.coeff 3 * (b : ℤ) + 2 * P.coeff 2 = 0)) with h | ⟨b0, hb0⟩
  · rw [h]
    simp
  · have hsub : ((A + A).filter (fun (b : ℕ) => 3 * P.coeff 3 * (b : ℤ) + 2 * P.coeff 2 = 0))
        ⊆ {b0} := by
      intro b hb
      rw [Finset.mem_singleton]
      have h1 : 3 * P.coeff 3 * (b : ℤ) + 2 * P.coeff 2 = 0 := (Finset.mem_filter.mp hb).2
      have h0 : 3 * P.coeff 3 * (b0 : ℤ) + 2 * P.coeff 2 = 0 := (Finset.mem_filter.mp hb0).2
      have h3 : 3 * P.coeff 3 * ((b : ℤ) - (b0 : ℤ)) = 0 := by linarith
      have h4 : (b : ℤ) - (b0 : ℤ) = 0 := by
        rcases mul_eq_zero.mp h3 with h' | h'
        · exact absurd h' h3α
        · exact h'
      have h5 : (b : ℤ) = (b0 : ℤ) := by linarith
      exact_mod_cast h5
    calc ((A + A).filter (fun (b : ℕ) => 3 * P.coeff 3 * (b : ℤ) + 2 * P.coeff 2 = 0)).card
        ≤ ({b0} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton b0

/-- 点对的 `P`-和纤维（不固定层）。 -/
def pairPSumFiber (P : Polynomial ℤ) (A : Finset ℕ) (t : ℤ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => pairPSum P p = t)

/-- **§3.1 主结论**：把点对按 `s = x + y ∈ A+A` 分纤维，每个非退化层 ≤ 2 点、
退化层（至多一个）≤ `|A|`，于是固定 `P`-和的点对总数 ≤ `2|A+A| + |A|`。
这是 `|A+A|` 在本问题里出现的唯一位置。 -/
theorem pairPSumFiber_card_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    (t : ℤ) :
    (pairPSumFiber P A t).card ≤ 2 * (A + A).card + A.card := by
  classical
  have hmaps : ∀ p ∈ pairPSumFiber P A t, p.1 + p.2 ∈ A + A := by
    intro p hp
    have h1 : p ∈ A ×ˢ A := (Finset.mem_filter.mp hp).1
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp h1
    exact Finset.mem_add.mpr ⟨p.1, ha, p.2, hb, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ b ∈ A + A, ((pairPSumFiber P A t).filter (fun a => a.1 + a.2 = b)).card
      ≤ 2 + (if 3 * P.coeff 3 * (b : ℤ) + 2 * P.coeff 2 = 0 then A.card else 0) := by
    intro b _
    by_cases hb : 3 * P.coeff 3 * (b : ℤ) + 2 * P.coeff 2 = 0
    · simp only [hb, ↓reduceIte]
      have hinj : ∀ p ∈ (pairPSumFiber P A t).filter (fun a => a.1 + a.2 = b), p.1 ∈ A := by
        intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      have hinjOn : Set.InjOn (fun p : ℕ × ℕ => p.1)
          ↑((pairPSumFiber P A t).filter (fun a => a.1 + a.2 = b)) := by
        intro p hp q hq hpq
        have hp1 : p.1 + p.2 = b := (Finset.mem_filter.mp hp).2
        have hq1 : q.1 + q.2 = b := (Finset.mem_filter.mp hq).2
        have hpq' : p.1 = q.1 := hpq
        exact Prod.ext hpq' (by omega)
      have hle := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1) hinj hinjOn
      omega
    · simp only [hb, ↓reduceIte]
      have hsub : (pairPSumFiber P A t).filter (fun a => a.1 + a.2 = b) ⊆ pairFiber P A b t := by
        intro p hp
        obtain ⟨hpR, hpb⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpA, hpt⟩ := Finset.mem_filter.mp hpR
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpA, hpb⟩, hpt⟩
      have h2 : (pairFiber P A b t).card ≤ 2 := pairFiber_card_le_two P hdeg A hb
      have h3 : ((pairPSumFiber P A t).filter (fun a => a.1 + a.2 = b)).card
          ≤ (pairFiber P A b t).card := Finset.card_le_card hsub
      omega
  have hsumDeg : ∑ b ∈ A + A,
      (if 3 * P.coeff 3 * (b : ℤ) + 2 * P.coeff 2 = 0 then A.card else 0) ≤ A.card := by
    have hD1 := card_degenerate_sums_le_one P hdeg A
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    calc ((A + A).filter (fun (b : ℕ) => 3 * P.coeff 3 * (b : ℤ) + 2 * P.coeff 2 = 0)).card * A.card
        ≤ 1 * A.card := Nat.mul_le_mul_right _ hD1
      _ = A.card := one_mul _
  calc ∑ b ∈ A + A, ((pairPSumFiber P A t).filter (fun a => a.1 + a.2 = b)).card
      ≤ ∑ b ∈ A + A,
          (2 + (if 3 * P.coeff 3 * (b : ℤ) + 2 * P.coeff 2 = 0 then A.card else 0)) :=
        Finset.sum_le_sum hterm
    _ = 2 * (A + A).card + ∑ b ∈ A + A,
          (if 3 * P.coeff 3 * (b : ℤ) + 2 * P.coeff 2 = 0 then A.card else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        ring
    _ ≤ 2 * (A + A).card + A.card := Nat.add_le_add_left hsumDeg _

/-! ## §4 碰撞分解：E₄ = Σ_k（纤维 k）²，故 E₄ ≤（最大纤维）·|A|⁴ -/

/-- 一般碰撞数的精确纤维平方和（`β` 可为任意可判定等词类型）。 -/
theorem collisionCard_eq_sum_fiber_sq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (F : α → β) :
    ((S ×ˢ S).filter (fun z => F z.1 = F z.2)).card
      = ∑ b ∈ S.image F, (S.filter (fun x => F x = b)).card ^ 2 := by
  have hbi : (S ×ˢ S).filter (fun z => F z.1 = F z.2)
      = (S.image F).biUnion (fun b => S.filter (fun x => F x = b) ×ˢ S.filter (fun x => F x = b)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_image]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨F x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
    · rintro ⟨b, -, ⟨hx, hxb⟩, ⟨hy, hyb⟩⟩
      exact ⟨⟨hx, hy⟩, hxb.trans hyb.symm⟩
  have hdisj : Set.PairwiseDisjoint (↑(S.image F) : Set β)
      (fun b => S.filter (fun x => F x = b) ×ˢ S.filter (fun x => F x = b)) := by
    intro b₁ _ b₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [mem_product, mem_filter] at h1 h2
    exact hne (h1.1.2.symm.trans h2.1.2)
  rw [hbi, card_biUnion hdisj]
  apply sum_congr rfl
  intro b _
  rw [card_product, sq]

/-- 4 元组的取值集合 `A⁴`。 -/
abbrev tupleSet (A : Finset ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => A)

/-- `P`-和等于 `k` 的 4 元组个数（碰撞的纤维大小）。 -/
def e4fiber (P : Polynomial ℤ) (A : Finset ℕ) (k : ℤ) : ℕ :=
  ((tupleSet A).filter (fun u => sval4 P u = k)).card

/-- `E₄` 就是这个碰撞集：`A⁴ × A⁴` 中 `P`-和相等的对。 -/
lemma E4set_eq_collision (P : Polynomial ℤ) (A : Finset ℕ) :
    E4set P A = ((tupleSet A) ×ˢ (tupleSet A)).filter
      (fun z => sval4 P z.1 = sval4 P z.2) := rfl

/-- **精确分解**：`E₄ = Σ_k（纤维 k）²`。 -/
theorem E4set_card_eq_sum_fiber_sq (P : Polynomial ℤ) (A : Finset ℕ) :
    (E4set P A).card
      = ∑ k ∈ (tupleSet A).image (sval4 P), (e4fiber P A k) ^ 2 := by
  rw [E4set_eq_collision]
  exact collisionCard_eq_sum_fiber_sq (tupleSet A) (sval4 P)

/-- `A⁴` 的基数是 `|A|⁴`。 -/
lemma tupleSet_card (A : Finset ℕ) : (tupleSet A).card = A.card ^ 4 := by
  rw [Fintype.card_piFinset, Finset.prod_const]
  simp

/-- 纤维之和 = `|A|⁴`。 -/
lemma sum_e4fiber (P : Polynomial ℤ) (A : Finset ℕ) :
    ∑ k ∈ (tupleSet A).image (sval4 P), e4fiber P A k = A.card ^ 4 := by
  rw [← tupleSet_card A]
  exact (Finset.card_eq_sum_card_image (sval4 P) (tupleSet A)).symm

/-- **§4 主结论**：最大纤维乘 `|A|⁴` 控制 `E₄`（实数版，便于代入常数）。 -/
theorem E4set_card_le_max_fiber_mul (P : Polynomial ℤ) (A : Finset ℕ) (K : ℝ)
    (hK0 : 0 ≤ K) (hK : ∀ k : ℤ, (e4fiber P A k : ℝ) ≤ K) :
    ((E4set P A).card : ℝ) ≤ K * (A.card : ℝ) ^ 4 := by
  classical
  have _ := hK0
  have hsquares : ∑ k ∈ (tupleSet A).image (sval4 P), ((e4fiber P A k : ℝ)) ^ 2
      = ((E4set P A).card : ℝ) := by
    rw [E4set_card_eq_sum_fiber_sq P A, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  have hsumR : ∑ k ∈ (tupleSet A).image (sval4 P), (e4fiber P A k : ℝ) = (A.card : ℝ) ^ 4 := by
    rw [← Nat.cast_sum, sum_e4fiber P A]
    push_cast
    ring
  have hbound : ∑ k ∈ (tupleSet A).image (sval4 P), ((e4fiber P A k : ℝ)) ^ 2
      ≤ ∑ k ∈ (tupleSet A).image (sval4 P), K * (e4fiber P A k : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro k _
    have h1 : (e4fiber P A k : ℝ) ≤ K := hK k
    have h2 : (0 : ℝ) ≤ (e4fiber P A k : ℝ) := Nat.cast_nonneg _
    nlinarith
  calc ((E4set P A).card : ℝ)
      = ∑ k ∈ (tupleSet A).image (sval4 P), ((e4fiber P A k : ℝ)) ^ 2 := hsquares.symm
    _ ≤ ∑ k ∈ (tupleSet A).image (sval4 P), K * (e4fiber P A k : ℝ) := hbound
    _ = K * (A.card : ℝ) ^ 4 := by rw [← Finset.mul_sum, hsumR]

/-! ## §4.1 一个无条件定量结论：平凡纤维界给出 `E₄ ≤ 3|A|⁷`

这一节不依赖任何假设，用来表明 §4 的归约不是空的：把「最大纤维 = `M^ε·|A+A|`」
换成无条件可得的 `3|A|³`（固定三个坐标后第四个坐标至多 `deg P = 3` 个解），
链路自动闭合到 `E₄ ≤ 3|A|⁷`。目标值约为 `|A|⁵`，差两个幂次 —— 这正是 §6 说的缺口。 -/

/-- 取定值次数的上界：`deg P ≥ 1` 时 `P` 在 `A` 上取定值 `c` 的点数 ≤ `deg P`。 -/
lemma fiber_eval_card_le_natDegree (P : Polynomial ℤ) (hdeg : 1 ≤ P.natDegree)
    (A : Finset ℕ) (c : ℤ) :
    (A.filter (fun y => Polynomial.eval ((y : ℕ) : ℤ) P = c)).card ≤ P.natDegree := by
  set Q : Polynomial ℤ := P - Polynomial.C c with hQ
  have hQdeg : Q.natDegree = P.natDegree := by
    dsimp only [Q]
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    exact Polynomial.natDegree_add_C
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQdeg
    omega
  have hsub : (A.filter (fun y => Polynomial.eval ((y : ℕ) : ℤ) P = c)).image
        (fun y : ℕ => ((y : ℕ) : ℤ)) ⊆ Q.roots.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hev : Polynomial.eval ((y : ℕ) : ℤ) P = c := (Finset.mem_filter.mp hy).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
    simp [Q, hev]
  calc (A.filter (fun y => Polynomial.eval ((y : ℕ) : ℤ) P = c)).card
      = ((A.filter (fun y => Polynomial.eval ((y : ℕ) : ℤ) P = c)).image
          (fun y : ℕ => ((y : ℕ) : ℤ))).card := by
        rw [Finset.card_image_of_injective]
        intro a b hab
        exact Nat.cast_injective hab
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ = P.natDegree := hQdeg

/-- 若每个纤维都不超过 `c`，则 `|s| ≤ c·|f(s)|`。 -/
lemma card_le_mul_card_image {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (f : α → β) (c : ℕ) (h : ∀ b, (s.filter (fun a => f a = b)).card ≤ c) :
    s.card ≤ c * (s.image f).card := by
  rw [Finset.card_eq_sum_card_image f s]
  calc ∑ b ∈ s.image f, (s.filter (fun a => f a = b)).card
      ≤ ∑ _b ∈ s.image f, c := Finset.sum_le_sum (fun b _ => h b)
    _ = c * (s.image f).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- 前三个坐标的投影。 -/
def proj3 (u : Fin 4 → ℕ) : ℕ × ℕ × ℕ := (u 0, u 1, u 2)

/-- **平凡纤维界**：固定三个坐标后，第四个坐标至多 `deg P = 3` 个解，故每条纤维 ≤ `3|A|³`。 -/
lemma e4fiber_le_three_mul (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ) (k : ℤ) :
    e4fiber P A k ≤ 3 * A.card ^ 3 := by
  classical
  have hdeg1 : 1 ≤ P.natDegree := by rw [hdeg]; norm_num
  set Fib := (tupleSet A).filter (fun u => sval4 P u = k) with hFib
  have hfib : ∀ p : ℕ × ℕ × ℕ, (Fib.filter (fun u => proj3 u = p)).card ≤ P.natDegree := by
    rintro ⟨a, b, c⟩
    set S := Fib.filter (fun u => proj3 u = (a, b, c)) with hS
    have u0 : ∀ u ∈ S, u 0 = a := by
      intro u hu
      have h2 : proj3 u = (a, b, c) := (Finset.mem_filter.mp hu).2
      simpa [proj3] using congrArg (fun q : ℕ × ℕ × ℕ => q.1) h2
    have u1 : ∀ u ∈ S, u 1 = b := by
      intro u hu
      have h2 : proj3 u = (a, b, c) := (Finset.mem_filter.mp hu).2
      simpa [proj3] using congrArg (fun q : ℕ × ℕ × ℕ => q.2.1) h2
    have u2 : ∀ u ∈ S, u 2 = c := by
      intro u hu
      have h2 : proj3 u = (a, b, c) := (Finset.mem_filter.mp hu).2
      simpa [proj3] using congrArg (fun q : ℕ × ℕ × ℕ => q.2.2) h2
    have hval : ∀ u ∈ S, Polynomial.eval ((u 3 : ℕ) : ℤ) P
        = k - (Polynomial.eval ((a : ℕ) : ℤ) P + Polynomial.eval ((b : ℕ) : ℤ) P
            + Polynomial.eval ((c : ℕ) : ℤ) P) := by
      intro u hu
      have hk : sval4 P u = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      simp only [sval4, Fin.sum_univ_four] at hk
      rw [u0 u hu, u1 u hu, u2 u hu] at hk
      linarith
    have hmaps : ∀ u ∈ S, (u 3 : ℕ) ∈ A.filter (fun y =>
        Polynomial.eval ((y : ℕ) : ℤ) P
          = k - (Polynomial.eval ((a : ℕ) : ℤ) P + Polynomial.eval ((b : ℕ) : ℤ) P
              + Polynomial.eval ((c : ℕ) : ℤ) P)) := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨?_, hval u hu⟩
      have h1 : u ∈ tupleSet A := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      exact (Fintype.mem_piFinset.mp h1) 3
    have hinj : Set.InjOn (fun u : Fin 4 → ℕ => (u 3 : ℕ)) ↑S := by
      intro u hu v hv huv
      have hv0 := u0 v hv
      have hv1 := u1 v hv
      have hv2 := u2 v hv
      have hu0 := u0 u hu
      have hu1 := u1 u hu
      have hu2 := u2 u hu
      funext i
      fin_cases i
      · simpa using hu0.trans hv0.symm
      · simpa using hu1.trans hv1.symm
      · simpa using hu2.trans hv2.symm
      · simpa using huv
    exact le_trans (Finset.card_le_card_of_injOn (fun u : Fin 4 → ℕ => (u 3 : ℕ)) hmaps hinj)
      (fiber_eval_card_le_natDegree P hdeg1 A _)
  have himg : (Fib.image proj3).card ≤ A.card ^ 3 := by
    have hsub : Fib.image proj3 ⊆ A ×ˢ A ×ˢ A := by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      have h1 : u ∈ tupleSet A := (Finset.mem_filter.mp hu).1
      have hmem := Fintype.mem_piFinset.mp h1
      simp only [proj3, Finset.mem_product]
      exact ⟨hmem 0, hmem 1, hmem 2⟩
    calc (Fib.image proj3).card ≤ (A ×ˢ A ×ˢ A).card := Finset.card_le_card hsub
      _ = A.card ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring
  have hmain := card_le_mul_card_image Fib proj3 P.natDegree hfib
  calc e4fiber P A k = Fib.card := rfl
    _ ≤ P.natDegree * (Fib.image proj3).card := hmain
    _ = 3 * (Fib.image proj3).card := by rw [hdeg]
    _ ≤ 3 * A.card ^ 3 := Nat.mul_le_mul_left 3 himg

/-- **无条件定量结论**：`E₄ ≤ 3|A|⁷`（把 §4 的最大纤维换成平凡界 `3|A|³`）。 -/
theorem E4set_card_le_trivial_seventh (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (A : Finset ℕ) :
    ((E4set P A).card : ℝ) ≤ 3 * (A.card : ℝ) ^ 7 := by
  have hK : ∀ k : ℤ, (e4fiber P A k : ℝ) ≤ 3 * (A.card : ℝ) ^ 3 := by
    intro k
    have h := e4fiber_le_three_mul P hdeg A k
    have h' : ((e4fiber P A k : ℕ) : ℝ) ≤ ((3 * A.card ^ 3 : ℕ) : ℝ) := by exact_mod_cast h
    simpa using h'
  have hK0 : (0 : ℝ) ≤ 3 * (A.card : ℝ) ^ 3 := by positivity
  calc ((E4set P A).card : ℝ) ≤ (3 * (A.card : ℝ) ^ 3) * (A.card : ℝ) ^ 4 :=
        E4set_card_le_max_fiber_mul P A _ hK0 hK
    _ = 3 * (A.card : ℝ) ^ 7 := by ring

/-! ## §5 主定理与推论（条件版）：显式假设 = 最大纤维的 `M^ε·|A+A|` 界 -/

/-- 本文件唯一的外部输入：每条碰撞纤维都不超过 `C₀·M^ε·|A+A|`。
（这是 Hua／Vinogradov 型四次均值估计的结论，本文件不含其证明。） -/
def FiberBound (P : Polynomial ℤ) (ε : ℝ) : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
    ∀ (k : ℤ), (e4fiber P A k : ℝ) ≤ C₀ * (M : ℝ) ^ ε * ((A + A).card : ℝ)

/-- **主定理（固定常数形式，条件版）**：给定纤维界，结论与任务书逐字同形。 -/
theorem E4_le_card_add_mul_of_max_fiber
    (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε)
    (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hmf : ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M → ∀ (k : ℤ),
      (e4fiber P A k : ℝ) ≤ C₀ * (M : ℝ) ^ ε * ((A + A).card : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((E4set P A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 * ((A + A).card : ℝ) := by
  have _ := hdeg
  have _ := hε
  refine ⟨C₀, hC₀, ?_⟩
  intro M hM A hA
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hpow : (0 : ℝ) < (M : ℝ) ^ ε := Real.rpow_pos_of_pos hMpos ε
  have hcard : (0 : ℝ) ≤ ((A + A).card : ℝ) := Nat.cast_nonneg _
  have hK0 : 0 ≤ C₀ * (M : ℝ) ^ ε * ((A + A).card : ℝ) := by positivity
  have hle := E4set_card_le_max_fiber_mul P A (C₀ * (M : ℝ) ^ ε * ((A + A).card : ℝ)) hK0
    (fun k => hmf M hM A hA k)
  calc ((E4set P A).card : ℝ)
      ≤ (C₀ * (M : ℝ) ^ ε * ((A + A).card : ℝ)) * (A.card : ℝ) ^ 4 := hle
    _ = C₀ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 * ((A + A).card : ℝ) := by ring

/-- **主定理（存在常数形式，条件版）**：外层 `∃ C` 的形状与任务书逐字一致。 -/
theorem E4_le_card_add_mul_of_fiber_bound
    (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε)
    (hfib : FiberBound P ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((E4set P A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 * ((A + A).card : ℝ) := by
  obtain ⟨C₀, hC₀, hmf⟩ := hfib
  exact E4_le_card_add_mul_of_max_fiber P hdeg ε hε C₀ hC₀ hmf

/-- **推论（条件版）**：`|A+A| ≤ M^{ε/2}·|A|` 时母题得 `M^ε·|A|⁵`。
（主定理取指数 `ε/2`，纤维界也用 `ε/2`。） -/
theorem mother_of_small_doubling_of_max_fiber
    (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε)
    (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hmf : ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M → ∀ (k : ℤ),
      (e4fiber P A k : ℝ) ≤ C₀ * (M : ℝ) ^ (ε / 2) * ((A + A).card : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      (((A + A).card : ℝ) ≤ (M : ℝ) ^ (ε / 2) * ((A.card : ℝ))) →
      ((MSet P M A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, hE4⟩ :=
    E4_le_card_add_mul_of_max_fiber P hdeg (ε / 2) (by linarith) C₀ hC₀ hmf
  refine ⟨C, hC, ?_⟩
  intro M hM A hA hS
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hpow : (0 : ℝ) < (M : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hMpos (ε / 2)
  have hCsq : (0 : ℝ) ≤ C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4 := by positivity
  have hstep : C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4 * ((A + A).card : ℝ)
      ≤ C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4
        * ((M : ℝ) ^ (ε / 2) * (A.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hS hCsq
  have hpow2 : (M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) = (M : ℝ) ^ ε := by
    rw [← Real.rpow_add hMpos]
    norm_num
  have heq : C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4
      * ((M : ℝ) ^ (ε / 2) * (A.card : ℝ)) = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    rw [← hpow2]
    ring
  calc ((MSet P M A).card : ℝ)
      ≤ ((E4set P A).card : ℝ) := MSet_card_le_E4set_card P M A
    _ ≤ C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4 * ((A + A).card : ℝ) := hE4 M hM A hA
    _ ≤ C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4
          * ((M : ℝ) ^ (ε / 2) * (A.card : ℝ)) := hstep
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := heq

/-- **推论（存在常数形式，条件版）**。 -/
theorem mother_of_small_doubling_of_fiber_bound
    (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε)
    (hfib : FiberBound P (ε / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      (((A + A).card : ℝ) ≤ (M : ℝ) ^ (ε / 2) * ((A.card : ℝ))) →
      ((MSet P M A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  obtain ⟨C₀, hC₀, hmf⟩ := hfib
  exact mother_of_small_doubling_of_max_fiber P hdeg ε hε C₀ hC₀ hmf

/-! ## §6 分级与缺口（诚实记录）

### 已证（无条件）
1. `mother_iff_E4_reverse`：反向归约，常数不变。
2. `fiber_quadratic` / `fiber_diff_factor`（及其对任意三次多项式的版本
   `fiber_quadratic_of_P` / `fiber_diff_factor_of_P`）：层面是二次函数，
   层内差恰为三因子积 `(3αs+2β)(a−c)(b−c)`。
3. `pairFiber_card_le_two`：非退化层上固定 `(s, t)` 至多两个点对 —— 这正是
   二次层面「至多两解」的定量形式，是除数型计数里 `q(ℓ)` 的局部来源。
4. `pairPSumFiber_card_le`：`|{(x,y) ∈ A×A : P(x)+P(y) = t}| ≤ 2|A+A| + |A|
   （`|A+A|` 在本问题里出现的唯一位置，**无条件**成立，不依赖任何算术输入）。
5. `E4set_card_eq_sum_fiber_sq`：`E₄ = Σ_k（纤维 k）²`（精确，无损失）。
6. `E4set_card_le_max_fiber_mul`：`E₄ ≤（最大纤维）·|A|⁴` —— 柯西／分纤维那一步。
7. `E4set_card_le_trivial_seventh`：`E₄ ≤ 3|A|⁷`（**无条件定量结论**；
   把最大纤维换成平凡界 `3|A|³` 后整条链路自动闭合）。
8. `E4_le_card_add_mul_of_max_fiber` / `E4_le_card_add_mul_of_fiber_bound`：
   给定纤维界即得与任务书逐字同形的主定理。
9. `mother_of_small_doubling_of_max_fiber` / `mother_of_small_doubling_of_fiber_bound`：
   给定纤维界即得推论（`|A+A| ≤ M^{ε/2}|A| ⟹ 母题 ≤ C·M^ε·|A|⁵`）。

### 未成（需要外部算术输入，本文件不含）
`FiberBound P ε`：即 `∀ k, #{u ∈ A⁴ : Σ P(u) = k} ≤ C·M^ε·|A+A|`。
这是四次加法（8 变量、1 个三次方程）的纤维上界，等价于 Hua 型四次均值估计；
仓库内已核验的资产（三重重能量的 `C M^ε |A|³`、双条件四重能量的 `C M^ε |A|⁵`）
都只控「层内」二条件计数，不能给出单条件 8 变量的纤维上界，故本轮无法闭合。

### 与纸面稿的一处差异（如实记录）
纸面稿第 1 步写 `E₄ = Σ_k (Σ_{s∈A+A} H_s(k))²`，其中 `H_s(k)` 按 `a+b = s` 分纤维。
但一个 4 元组的 `a+b` 与另一个 4 元组的 `c+d` 不必相等，所以
`E₄ ≥ Σ_k (Σ_s H_s(k))²`（等号只在共享和的那一部分上成立），
分纤维 + 柯西能得到的正确形式是本文件的
`E₄ = Σ_k（纤维 k）² ≤（最大纤维）·|A|⁴`（§4），其中 `|A+A|` 只在
「共享和」的那一支出现。要把 `|A+A|` 放进全过程，仍需回到 §6 的纤维界。
-/

/-! ## §7 双层纤维 `F_s(k)`、`Z = Σ_{k,s} F_s(k)²` 与柯西证书 `E₄ ≤ |A+A|·Z` -/

/-- 元组集合的成员判定。 -/
lemma mem_tupleSet {A : Finset ℕ} {u : Fin 4 → ℕ} : u ∈ tupleSet A ↔ ∀ i : Fin 4, u i ∈ A :=
  Fintype.mem_piFinset

/-- `sval4` 的四项展开形式。 -/
lemma sval4_eq (P : Polynomial ℤ) (u : Fin 4 → ℕ) :
    sval4 P u = Polynomial.eval ((u 0 : ℕ) : ℤ) P + Polynomial.eval ((u 1 : ℕ) : ℤ) P
      + Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P := by
  simp [sval4, Fin.sum_univ_four]

/-- 层纤维 `F_s(k) = #{x ∈ A⁴ : x₀ + x₁ = s ∧ Σ P(xᵢ) = k}`（纸面的 `F_s(k)`）。 -/
def quadFiber (P : Polynomial ℤ) (A : Finset ℕ) (s : ℕ) (k : ℤ) : ℕ :=
  ((tupleSet A).filter (fun u => u 0 + u 1 = s ∧ sval4 P u = k)).card

/-- 层纤维 = 纤维 `k` 内再按坐标和分层。 -/
lemma quadFiber_eq_filter (P : Polynomial ℤ) (A : Finset ℕ) (s : ℕ) (k : ℤ) :
    quadFiber P A s k
      = (((tupleSet A).filter (fun u => sval4 P u = k)).filter (fun u => u 0 + u 1 = s)).card := by
  rw [quadFiber, Finset.filter_filter]
  exact congrArg Finset.card (Finset.filter_congr (fun u _ => by tauto))

/-- 联合纤维：按 `(坐标和, P-和)` 一起分类。 -/
def levelFiber (P : Polynomial ℤ) (A : Finset ℕ) (b : ℕ × ℤ) : ℕ :=
  ((tupleSet A).filter (fun u => (u 0 + u 1, sval4 P u) = b)).card

/-- 联合纤维在 `b = (s,k)` 处就是层纤维。 -/
lemma levelFiber_eq (P : Polynomial ℤ) (A : Finset ℕ) (b : ℕ × ℤ) :
    levelFiber P A b = quadFiber P A b.1 b.2 := by
  obtain ⟨s, k⟩ := b
  rw [levelFiber, quadFiber]
  exact congrArg Finset.card (Finset.filter_congr (fun u _ => by simp [Prod.mk.injEq]))

/-- 若 `b` 不在联合像里，则层纤维为 `0`。 -/
lemma quadFiber_eq_zero_of_notMem_level (P : Polynomial ℤ) (A : Finset ℕ) {b : ℕ × ℤ}
    (h : b ∉ (tupleSet A).image (fun u => (u 0 + u 1, sval4 P u))) :
    quadFiber P A b.1 b.2 = 0 := by
  obtain ⟨s, k⟩ := b
  rw [quadFiber, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu hcon
  exact h (Finset.mem_image.mpr ⟨u, hu, by rw [hcon.1, hcon.2]⟩)

/-- 联合像落在 `(A+A) × (P 的像)` 里。 -/
lemma level_image_subset (P : Polynomial ℤ) (A : Finset ℕ) :
    (tupleSet A).image (fun u => (u 0 + u 1, sval4 P u))
      ⊆ (A + A) ×ˢ ((tupleSet A).image (sval4 P)) := by
  intro b hb
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
  rw [Finset.mem_product]
  refine ⟨?_, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
  rw [Finset.mem_add]
  exact ⟨u 0, (mem_tupleSet.mp hu) 0, u 1, (mem_tupleSet.mp hu) 1, rfl⟩

/-- **纤维 = 层求和**：`Σ_s F_s(k) = #纤维 k`。 -/
lemma sum_quadFiber_eq_e4fiber (P : Polynomial ℤ) (A : Finset ℕ) (k : ℤ) :
    ∑ s ∈ A + A, quadFiber P A s k = e4fiber P A k := by
  classical
  have hmaps : Set.MapsTo (fun u : Fin 4 → ℕ => u 0 + u 1)
      ↑((tupleSet A).filter (fun u => sval4 P u = k)) ↑(A + A) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu
    rw [Finset.mem_coe, Finset.mem_add]
    exact ⟨u 0, (mem_tupleSet.mp hu.1) 0, u 1, (mem_tupleSet.mp hu.1) 1, rfl⟩
  rw [e4fiber, Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl (fun s _ => quadFiber_eq_filter P A s k)

/-- **层内柯西**：`(Σ_s F_s(k))² ≤ |A+A|·Σ_s F_s(k)²`。 -/
lemma sq_sum_quadFiber_le (P : Polynomial ℤ) (A : Finset ℕ) (k : ℤ) :
    (∑ s ∈ A + A, (quadFiber P A s k : ℝ)) ^ 2
      ≤ ((A + A).card : ℝ) * ∑ s ∈ A + A, (quadFiber P A s k : ℝ) ^ 2 :=
  sq_sum_le_card_mul_sum_sq

/-- 纸面的 `Z = Σ_{k,s} F_s(k)²`。 -/
noncomputable def Zsum (P : Polynomial ℤ) (A : Finset ℕ) : ℝ :=
  ∑ k ∈ (tupleSet A).image (sval4 P), ∑ s ∈ A + A, (quadFiber P A s k : ℝ) ^ 2

/-- **§7 主结论（无条件）**：`E₄ ≤ |A+A|·Z`。 -/
theorem E4set_card_le_card_add_mul_Zsum (P : Polynomial ℤ) (A : Finset ℕ) :
    ((E4set P A).card : ℝ) ≤ ((A + A).card : ℝ) * Zsum P A := by
  classical
  have hE4 : ((E4set P A).card : ℝ)
      = ∑ k ∈ (tupleSet A).image (sval4 P), (e4fiber P A k : ℝ) ^ 2 := by
    rw [E4set_card_eq_sum_fiber_sq P A, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [Nat.cast_pow])
  have hfib : ∀ k ∈ (tupleSet A).image (sval4 P),
      (e4fiber P A k : ℝ) = ∑ s ∈ A + A, (quadFiber P A s k : ℝ) := by
    intro k _
    rw [← sum_quadFiber_eq_e4fiber P A k, Nat.cast_sum]
  calc ((E4set P A).card : ℝ)
      = ∑ k ∈ (tupleSet A).image (sval4 P), (e4fiber P A k : ℝ) ^ 2 := hE4
    _ = ∑ k ∈ (tupleSet A).image (sval4 P),
          (∑ s ∈ A + A, (quadFiber P A s k : ℝ)) ^ 2 :=
        Finset.sum_congr rfl (fun k hk => by rw [hfib k hk])
    _ ≤ ∑ k ∈ (tupleSet A).image (sval4 P),
          ((A + A).card : ℝ) * ∑ s ∈ A + A, (quadFiber P A s k : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun k _ => sq_sum_quadFiber_le P A k)
    _ = ((A + A).card : ℝ) * Zsum P A := by
        rw [Zsum, Finset.mul_sum]

/-! ## §8 `Z` 的碰撞形式与 `q(ℓ)·D(−ℓ)` 分解 -/

/-- 四元组的 P-差分 `P(u₀)+P(u₁)−P(u₂)−P(u₃)`。 -/
def Pdiff (P : Polynomial ℤ) (u : Fin 4 → ℕ) : ℤ :=
  (Polynomial.eval ((u 0 : ℕ) : ℤ) P + Polynomial.eval ((u 1 : ℕ) : ℤ) P)
    - (Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P)

/-- `q(ℓ)` 的集合：等和（`a+b = c+d`）且 P-差分等于 `ℓ` 的四元组。 -/
def Qset (P : Polynomial ℤ) (A : Finset ℕ) (l : ℤ) : Finset (Fin 4 → ℕ) :=
  (tupleSet A).filter (fun u => u 0 + u 1 = u 2 + u 3 ∧ Pdiff P u = l)

/-- `D(ℓ)` 的集合：P-差分等于 `ℓ` 的四元组。 -/
def Dset (P : Polynomial ℤ) (A : Finset ℕ) (l : ℤ) : Finset (Fin 4 → ℕ) :=
  (tupleSet A).filter (fun u => Pdiff P u = l)

/-- `q(ℓ) = #Qset`。 -/
def Qcard (P : Polynomial ℤ) (A : Finset ℕ) (l : ℤ) : ℕ := (Qset P A l).card

/-- `D(ℓ) = #Dset`。 -/
def Dcard (P : Polynomial ℤ) (A : Finset ℕ) (l : ℤ) : ℕ := (Dset P A l).card

/-- `Z` 的碰撞形式：`A⁴ × A⁴` 中「坐标和相等且 P-和相等」的对。 -/
def Zset (P : Polynomial ℤ) (A : Finset ℕ) : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  ((tupleSet A) ×ˢ (tupleSet A)).filter
    (fun z => z.1 0 + z.1 1 = z.2 0 + z.2 1 ∧ sval4 P z.1 = sval4 P z.2)

/-- 一对四元组的「前半差分」`P(x₀)+P(x₁)−P(y₀)−P(y₁)`。 -/
def Ahalf (P : Polynomial ℤ) (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℤ :=
  (Polynomial.eval ((z.1 0 : ℕ) : ℤ) P + Polynomial.eval ((z.1 1 : ℕ) : ℤ) P)
    - (Polynomial.eval ((z.2 0 : ℕ) : ℤ) P + Polynomial.eval ((z.2 1 : ℕ) : ℤ) P)

/-- 一对的前一半 `(x₀,x₁,y₀,y₁)`。 -/
def halfA (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Fin 4 → ℕ := ![z.1 0, z.1 1, z.2 0, z.2 1]

/-- 一对的后一半 `(x₂,x₃,y₂,y₃)`。 -/
def halfB (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Fin 4 → ℕ := ![z.1 2, z.1 3, z.2 2, z.2 3]

/-- 两半拼回：`(u,w) ↦ ((u₀,u₁,w₀,w₁), (u₂,u₃,w₂,w₃))`。 -/
def glueHalves (u w : Fin 4 → ℕ) : (Fin 4 → ℕ) × (Fin 4 → ℕ) :=
  (![u 0, u 1, w 0, w 1], ![u 2, u 3, w 2, w 3])

/-- 前一半的 P-差分就是前半差分。 -/
lemma Pdiff_halfA (P : Polynomial ℤ) (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :
    Pdiff P (halfA z) = Ahalf P z := by
  simp [Pdiff, Ahalf, halfA]

/-- 后一半的 P-差分是前半差分的相反数（用 `Σ P(xᵢ) = Σ P(yᵢ)`）。 -/
lemma Pdiff_halfB (P : Polynomial ℤ) (z : (Fin 4 → ℕ) × (Fin 4 → ℕ))
    (h : sval4 P z.1 = sval4 P z.2) : Pdiff P (halfB z) = - Ahalf P z := by
  have hB : Pdiff P (halfB z)
      = (Polynomial.eval ((z.1 2 : ℕ) : ℤ) P + Polynomial.eval ((z.1 3 : ℕ) : ℤ) P)
        - (Polynomial.eval ((z.2 2 : ℕ) : ℤ) P + Polynomial.eval ((z.2 3 : ℕ) : ℤ) P) := by
    simp [Pdiff, halfB]
  have h1 := sval4_eq P z.1
  have h2 := sval4_eq P z.2
  rw [h1, h2] at h
  rw [hB]
  simp only [Ahalf]
  linarith

/-- 拼回的前半 = 原来的 `u`。 -/
lemma halfA_glue (u w : Fin 4 → ℕ) : halfA (glueHalves u w) = u := by
  funext i
  fin_cases i <;> simp [halfA, glueHalves]

/-- 拼回的后半 = 原来的 `w`。 -/
lemma halfB_glue (u w : Fin 4 → ℕ) : halfB (glueHalves u w) = w := by
  funext i
  fin_cases i <;> simp [halfB, glueHalves]

/-- 先拆两半再拼回是恒等。 -/
lemma glue_half (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :
    glueHalves (halfA z) (halfB z) = z := by
  have h1 : (glueHalves (halfA z) (halfB z)).1 = z.1 := by
    funext i
    fin_cases i <;> simp [halfA, halfB, glueHalves]
  have h2 : (glueHalves (halfA z) (halfB z)).2 = z.2 := by
    funext i
    fin_cases i <;> simp [halfA, halfB, glueHalves]
  exact Prod.ext h1 h2

/-- 前一半仍在 `A⁴` 中。 -/
lemma halfA_mem (A : Finset ℕ) {z : (Fin 4 → ℕ) × (Fin 4 → ℕ)}
    (hz : z ∈ (tupleSet A) ×ˢ (tupleSet A)) : halfA z ∈ tupleSet A := by
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
  have hx' := mem_tupleSet.mp hx
  have hy' := mem_tupleSet.mp hy
  rw [mem_tupleSet]
  intro i
  fin_cases i
  · simpa [halfA] using hx' 0
  · simpa [halfA] using hx' 1
  · simpa [halfA] using hy' 0
  · simpa [halfA] using hy' 1

/-- 后一半仍在 `A⁴` 中。 -/
lemma halfB_mem (A : Finset ℕ) {z : (Fin 4 → ℕ) × (Fin 4 → ℕ)}
    (hz : z ∈ (tupleSet A) ×ˢ (tupleSet A)) : halfB z ∈ tupleSet A := by
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
  have hx' := mem_tupleSet.mp hx
  have hy' := mem_tupleSet.mp hy
  rw [mem_tupleSet]
  intro i
  fin_cases i
  · simpa [halfB] using hx' 2
  · simpa [halfB] using hx' 3
  · simpa [halfB] using hy' 2
  · simpa [halfB] using hy' 3

/-- 拼回后的前一半坐标仍在 `A⁴` 中。 -/
lemma glue_fst_mem (A : Finset ℕ) {u w : Fin 4 → ℕ} (hu : u ∈ tupleSet A)
    (hw : w ∈ tupleSet A) : (glueHalves u w).1 ∈ tupleSet A := by
  have hu' := mem_tupleSet.mp hu
  have hw' := mem_tupleSet.mp hw
  rw [mem_tupleSet]
  intro i
  fin_cases i
  · simpa [glueHalves] using hu' 0
  · simpa [glueHalves] using hu' 1
  · simpa [glueHalves] using hw' 0
  · simpa [glueHalves] using hw' 1

/-- 拼回后的后一半坐标仍在 `A⁴` 中。 -/
lemma glue_snd_mem (A : Finset ℕ) {u w : Fin 4 → ℕ} (hu : u ∈ tupleSet A)
    (hw : w ∈ tupleSet A) : (glueHalves u w).2 ∈ tupleSet A := by
  have hu' := mem_tupleSet.mp hu
  have hw' := mem_tupleSet.mp hw
  rw [mem_tupleSet]
  intro i
  fin_cases i
  · simpa [glueHalves] using hu' 2
  · simpa [glueHalves] using hu' 3
  · simpa [glueHalves] using hw' 2
  · simpa [glueHalves] using hw' 3

/-- 拼回后的坐标和条件。 -/
lemma glue_sum_cond {u w : Fin 4 → ℕ} (h : u 0 + u 1 = u 2 + u 3) :
    (glueHalves u w).1 0 + (glueHalves u w).1 1
      = (glueHalves u w).2 0 + (glueHalves u w).2 1 := by
  simpa [glueHalves] using h

/-- 拼回后的 P-和差 = 两半的 P-差分之和。 -/
lemma glue_sval_sub (P : Polynomial ℤ) (u w : Fin 4 → ℕ) :
    sval4 P (glueHalves u w).1 - sval4 P (glueHalves u w).2 = Pdiff P u + Pdiff P w := by
  have h1 : sval4 P (glueHalves u w).1
      = Polynomial.eval ((u 0 : ℕ) : ℤ) P + Polynomial.eval ((u 1 : ℕ) : ℤ) P
        + Polynomial.eval ((w 0 : ℕ) : ℤ) P + Polynomial.eval ((w 1 : ℕ) : ℤ) P := by
    simp [sval4, glueHalves, Fin.sum_univ_four]
  have h2 : sval4 P (glueHalves u w).2
      = Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P
        + Polynomial.eval ((w 2 : ℕ) : ℤ) P + Polynomial.eval ((w 3 : ℕ) : ℤ) P := by
    simp [sval4, glueHalves, Fin.sum_univ_four]
  rw [h1, h2]
  simp only [Pdiff]
  ring

/-- 拼回后的前半差分 = `u` 的 P-差分。 -/
lemma Ahalf_glue (P : Polynomial ℤ) (u w : Fin 4 → ℕ) :
    Ahalf P (glueHalves u w) = Pdiff P u := by
  have h1 : Ahalf P (glueHalves u w)
      = (Polynomial.eval ((u 0 : ℕ) : ℤ) P + Polynomial.eval ((u 1 : ℕ) : ℤ) P)
        - (Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P) := by
    simp [Ahalf, glueHalves]
  rw [h1]
  simp only [Pdiff]

/-- **纤维双射**：`Z` 中半差分 `= ℓ` 的纤维与 `q(ℓ) × D(−ℓ)` 等势。 -/
lemma Zfiber_card_eq (P : Polynomial ℤ) (A : Finset ℕ) (l : ℤ) :
    ((Zset P A).filter (fun z => Ahalf P z = l)).card
      = Qcard P A l * Dcard P A (-l) := by
  classical
  have hmain : ((Zset P A).filter (fun z => Ahalf P z = l)).card
      = ((Qset P A l) ×ˢ (Dset P A (-l))).card := by
    refine Finset.card_bij (fun z _ => (halfA z, halfB z)) ?hi ?hinj ?hsurj
    · intro z hz
      rw [Finset.mem_product]
      have hzZ : z ∈ Zset P A := (Finset.mem_filter.mp hz).1
      have hl : Ahalf P z = l := (Finset.mem_filter.mp hz).2
      obtain ⟨hzmem, hsum, hsv⟩ := Finset.mem_filter.mp hzZ
      refine ⟨?_, ?_⟩
      · rw [Qset, Finset.mem_filter]
        exact ⟨halfA_mem A hzmem, by simpa [halfA] using hsum, by rw [Pdiff_halfA, hl]⟩
      · rw [Dset, Finset.mem_filter]
        exact ⟨halfB_mem A hzmem, (Pdiff_halfB P z hsv).trans (congrArg Neg.neg hl)⟩
    · intro z1 _ z2 _ h
      have h1 : halfA z1 = halfA z2 := congrArg Prod.fst h
      have h2 : halfB z1 = halfB z2 := congrArg Prod.snd h
      calc z1 = glueHalves (halfA z1) (halfB z1) := (glue_half z1).symm
        _ = glueHalves (halfA z2) (halfB z2) := by rw [h1, h2]
        _ = z2 := glue_half z2
    · intro b hb
      rw [Finset.mem_product] at hb
      obtain ⟨hu, hw⟩ := hb
      rw [Qset, Finset.mem_filter] at hu
      rw [Dset, Finset.mem_filter] at hw
      obtain ⟨huA, husum, hudiff⟩ := hu
      obtain ⟨hwA, hwdiff⟩ := hw
      refine ⟨glueHalves b.1 b.2, ?_, ?_⟩
      · rw [Finset.mem_filter]
        have hz1 := glue_fst_mem A huA hwA
        have hz2 := glue_snd_mem A huA hwA
        refine ⟨?_, ?_⟩
        · rw [Zset, Finset.mem_filter]
          refine ⟨Finset.mem_product.mpr ⟨hz1, hz2⟩, ?_, ?_⟩
          · exact glue_sum_cond husum
          · have h := glue_sval_sub P b.1 b.2
            rw [hudiff, hwdiff] at h
            have hz : l + -l = 0 := by ring
            rw [hz] at h
            linarith
        · rw [Ahalf_glue, hudiff]
      · rw [halfA_glue, halfB_glue]
  rw [hmain, Finset.card_product]
  rfl

/-- **`Z` 的碰撞形式 = 层纤维平方和**。 -/
lemma Zset_card_eq_Zsum (P : Polynomial ℤ) (A : Finset ℕ) :
    ((Zset P A).card : ℝ) = Zsum P A := by
  classical
  set F : (Fin 4 → ℕ) → ℕ × ℤ := fun u => (u 0 + u 1, sval4 P u) with hF
  have hZe : Zset P A = ((tupleSet A) ×ˢ (tupleSet A)).filter (fun z => F z.1 = F z.2) := by
    rw [Zset, hF]
    exact Finset.filter_congr (fun z _ => by simp [Prod.mk.injEq])
  have hcol := collisionCard_eq_sum_fiber_sq (tupleSet A) F
  rw [hZe, hcol, Nat.cast_sum]
  simp only [Nat.cast_pow]
  rw [Zsum]
  have hstep1 : ∑ b ∈ (tupleSet A).image F,
        (((tupleSet A).filter (fun u => F u = b)).card : ℝ) ^ 2
      = ∑ b ∈ (tupleSet A).image F, (quadFiber P A b.1 b.2 : ℝ) ^ 2 := by
    exact Finset.sum_congr rfl (fun b _ =>
      congrArg (fun n : ℕ => (n : ℝ) ^ 2) (levelFiber_eq P A b).symm)
  rw [hstep1]
  have hstep2 : ∑ b ∈ (tupleSet A).image F, (quadFiber P A b.1 b.2 : ℝ) ^ 2
      = ∑ b ∈ (A + A) ×ˢ ((tupleSet A).image (sval4 P)), (quadFiber P A b.1 b.2 : ℝ) ^ 2 := by
    refine Finset.sum_subset (level_image_subset P A) ?_
    intro b _ hnb
    have hb : b ∉ (tupleSet A).image (fun u => (u 0 + u 1, sval4 P u)) := by
      simpa using hnb
    rw [quadFiber_eq_zero_of_notMem_level P A hb]
    simp
  rw [hstep2, Finset.sum_product, Finset.sum_comm]

/-- **`Z = Σ_ℓ q(ℓ)·D(−ℓ)`**（`ℕ` 版）。 -/
lemma Zset_card_eq_sum_QD (P : Polynomial ℤ) (A : Finset ℕ) :
    (Zset P A).card
      = ∑ l ∈ (tupleSet A).image (Pdiff P), Qcard P A l * Dcard P A (-l) := by
  classical
  have hmaps : Set.MapsTo (Ahalf P) ↑(Zset P A) ↑((tupleSet A).image (Pdiff P)) := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨halfA z, halfA_mem A (Finset.mem_filter.mp hz).1, Pdiff_halfA P z⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl (fun l _ => Zfiber_card_eq P A l)

/-- `Σ_ℓ D(−ℓ) ≤ |A|⁴`：各 `D(−ℓ)` 是 `A⁴` 的不交子集。 -/
lemma sum_Dcard_le (P : Polynomial ℤ) (A : Finset ℕ) :
    ∑ l ∈ (tupleSet A).image (Pdiff P), Dcard P A (-l) ≤ (tupleSet A).card := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑((tupleSet A).image (Pdiff P)) : Set ℤ)
      (fun l : ℤ => Dset P A (-l)) := by
    intro l1 _ l2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro u h1 h2
    have h1' : Pdiff P u = -l1 := (Finset.mem_filter.mp h1).2
    have h2' : Pdiff P u = -l2 := (Finset.mem_filter.mp h2).2
    exact hne (by linarith)
  simp only [Dcard]
  rw [← Finset.card_biUnion hdisj]
  refine Finset.card_le_card ?_
  rw [Finset.biUnion_subset]
  intro l _
  exact Finset.filter_subset _ _

/-! ## §9 条件式主定理：把三因子除数界 `q(ℓ) ≪ M^ε` 留作显式假设 -/

/-- 显式假设（**唯一未证输入**）：三因子除数界。
`q(ℓ) ≪ M^δ`（`ℓ ≠ 0`），以及 `ℓ = 0` 的两个例外项 `q(0) ≪ M^δ|A|²`、`D(0) ≪ M^δ|A|²`。 -/
def DivBound (P : Polynomial ℤ) (δ : ℝ) : Prop :=
  ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      (∀ l : ℤ, l ≠ 0 → (Qcard P A l : ℝ) ≤ C₁ * (M : ℝ) ^ δ) ∧
      ((Qcard P A 0 : ℝ) ≤ C₂ * (M : ℝ) ^ δ * (A.card : ℝ) ^ 2) ∧
      ((Dcard P A 0 : ℝ) ≤ C₃ * (M : ℝ) ^ δ * (A.card : ℝ) ^ 2)

/-- **主定理（条件式）**：给定 `DivBound P (ε/2)`，任务书的定理逐字成立。
`ε` 重新分配为 `ε/2`（`M^{ε/2}·M^{ε/2} = M^ε`），`|A+A|` 因子保留。 -/
theorem E4_le_card_add_mul_of_div_bound
    (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε)
    (hdiv : DivBound P (ε / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((E4set P A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 * ((A + A).card : ℝ) := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hbound⟩ := hdiv
  refine ⟨C₁ + C₂ * C₃, by positivity, ?_⟩
  intro M hM A hA
  obtain ⟨hQ, hQ0, hD0⟩ := hbound M hM A hA
  have _ := hdeg
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hMδ : (0 : ℝ) < (M : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hMpos _
  have hle : (M : ℝ) ^ (ε / 2) ≤ (M : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hMδδ : (M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) = (M : ℝ) ^ ε := by
    rw [← Real.rpow_add hMpos, show ε / 2 + ε / 2 = ε by ring]
  have hZ1 : Zsum P A = ((Zset P A).card : ℝ) := (Zset_card_eq_Zsum P A).symm
  have hZ2 : ((Zset P A).card : ℝ)
      = ∑ l ∈ (tupleSet A).image (Pdiff P), (Qcard P A l : ℝ) * (Dcard P A (-l) : ℝ) := by
    rw [Zset_card_eq_sum_QD P A, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun l _ => by rw [Nat.cast_mul])
  have hDsum : ∑ l ∈ (tupleSet A).image (Pdiff P), (Dcard P A (-l) : ℝ) ≤ (A.card : ℝ) ^ 4 := by
    have hnat : (∑ l ∈ (tupleSet A).image (Pdiff P), Dcard P A (-l)) ≤ A.card ^ 4 := by
      rw [← tupleSet_card A]
      exact sum_Dcard_le P A
    have hcast : ((∑ l ∈ (tupleSet A).image (Pdiff P), Dcard P A (-l) : ℕ) : ℝ)
        ≤ (A.card : ℝ) ^ 4 := by exact_mod_cast hnat
    rwa [Nat.cast_sum] at hcast
  have hZbound : Zsum P A ≤ (C₁ + C₂ * C₃) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
    rw [hZ1, hZ2]
    have hterm : ∀ l ∈ (tupleSet A).image (Pdiff P),
        (Qcard P A l : ℝ) * (Dcard P A (-l) : ℝ)
          ≤ (C₁ * (M : ℝ) ^ (ε / 2)) * (Dcard P A (-l) : ℝ)
            + (if l = 0 then (Qcard P A l : ℝ) * (Dcard P A (-l) : ℝ) else 0) := by
      intro l _
      by_cases hl : l = 0
      · subst hl
        have hD0nn : (0 : ℝ) ≤ (Dcard P A (-(0 : ℤ)) : ℝ) := Nat.cast_nonneg _
        have hnn : (0 : ℝ)
            ≤ C₁ * (M : ℝ) ^ (ε / 2) * (Dcard P A (-(0 : ℤ)) : ℝ) :=
          mul_nonneg (mul_nonneg (le_of_lt hC₁) (le_of_lt hMδ)) hD0nn
        have hif : (if (0 : ℤ) = 0 then (Qcard P A 0 : ℝ) * (Dcard P A (-(0 : ℤ)) : ℝ) else 0)
            = (Qcard P A 0 : ℝ) * (Dcard P A (-(0 : ℤ)) : ℝ) := by simp
        rw [hif]
        linarith
      · have hDnn : (0 : ℝ) ≤ (Dcard P A (-l) : ℝ) := Nat.cast_nonneg _
        have hif : (if l = 0 then (Qcard P A l : ℝ) * (Dcard P A (-l) : ℝ) else 0) = 0 := by
          simp [hl]
        rw [hif]
        have h1 : (Qcard P A l : ℝ) * (Dcard P A (-l) : ℝ)
            ≤ (C₁ * (M : ℝ) ^ (ε / 2)) * (Dcard P A (-l) : ℝ) :=
          mul_le_mul_of_nonneg_right (hQ l hl) hDnn
        linarith
    have hstep : ∑ l ∈ (tupleSet A).image (Pdiff P),
          ((C₁ * (M : ℝ) ^ (ε / 2)) * (Dcard P A (-l) : ℝ)
            + (if l = 0 then (Qcard P A l : ℝ) * (Dcard P A (-l) : ℝ) else 0))
        = (C₁ * (M : ℝ) ^ (ε / 2))
            * ∑ l ∈ (tupleSet A).image (Pdiff P), (Dcard P A (-l) : ℝ)
          + (if (0 : ℤ) ∈ (tupleSet A).image (Pdiff P)
              then (Qcard P A 0 : ℝ) * (Dcard P A (-(0 : ℤ)) : ℝ) else 0) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_ite_eq']
    calc ∑ l ∈ (tupleSet A).image (Pdiff P), (Qcard P A l : ℝ) * (Dcard P A (-l) : ℝ)
        ≤ ∑ l ∈ (tupleSet A).image (Pdiff P),
            ((C₁ * (M : ℝ) ^ (ε / 2)) * (Dcard P A (-l) : ℝ)
              + (if l = 0 then (Qcard P A l : ℝ) * (Dcard P A (-l) : ℝ) else 0)) :=
          Finset.sum_le_sum hterm
      _ = (C₁ * (M : ℝ) ^ (ε / 2))
            * ∑ l ∈ (tupleSet A).image (Pdiff P), (Dcard P A (-l) : ℝ)
          + (if (0 : ℤ) ∈ (tupleSet A).image (Pdiff P)
              then (Qcard P A 0 : ℝ) * (Dcard P A (-(0 : ℤ)) : ℝ) else 0) := hstep
      _ ≤ (C₁ * (M : ℝ) ^ (ε / 2)) * (A.card : ℝ) ^ 4
            + (Qcard P A 0 : ℝ) * (Dcard P A (-(0 : ℤ)) : ℝ) := by
          have h1 : (C₁ * (M : ℝ) ^ (ε / 2))
                * ∑ l ∈ (tupleSet A).image (Pdiff P), (Dcard P A (-l) : ℝ)
              ≤ (C₁ * (M : ℝ) ^ (ε / 2)) * (A.card : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left hDsum (by positivity)
          have h2 : (if (0 : ℤ) ∈ (tupleSet A).image (Pdiff P)
                then (Qcard P A 0 : ℝ) * (Dcard P A (-(0 : ℤ)) : ℝ) else 0)
              ≤ (Qcard P A 0 : ℝ) * (Dcard P A (-(0 : ℤ)) : ℝ) := by
            split_ifs with hh
            · exact le_rfl
            · positivity
          exact add_le_add h1 h2
      _ ≤ (C₁ + C₂ * C₃) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
          have hQ0' : (Qcard P A 0 : ℝ) ≤ C₂ * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := hQ0
          have hD0' : (Dcard P A (-(0 : ℤ)) : ℝ)
              ≤ C₃ * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := by simpa using hD0
          have hD0nn : (0 : ℝ) ≤ (Dcard P A (-(0 : ℤ)) : ℝ) := Nat.cast_nonneg _
          have hmul : (Qcard P A 0 : ℝ) * (Dcard P A (-(0 : ℤ)) : ℝ)
              ≤ (C₂ * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2)
                * (C₃ * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2) :=
            mul_le_mul hQ0' hD0' hD0nn (by positivity)
          have heq : (C₂ * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2)
                * (C₃ * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2)
              = C₂ * C₃ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
            rw [← hMδδ]
            ring
          rw [heq] at hmul
          have hscal : (C₁ * (M : ℝ) ^ (ε / 2)) * (A.card : ℝ) ^ 4
              ≤ (C₁ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 4 := by
            have h2 : C₁ * (M : ℝ) ^ (ε / 2) ≤ C₁ * (M : ℝ) ^ ε :=
              mul_le_mul_of_nonneg_left hle (le_of_lt hC₁)
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
          nlinarith [hmul, hscal]
  calc ((E4set P A).card : ℝ)
      ≤ ((A + A).card : ℝ) * Zsum P A := E4set_card_le_card_add_mul_Zsum P A
    _ ≤ ((A + A).card : ℝ) * ((C₁ + C₂ * C₃) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hZbound (Nat.cast_nonneg _)
    _ = (C₁ + C₂ * C₃) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 * ((A + A).card : ℝ) := by ring

/-! ## §10 分级（诚实记录）

### 已证（无条件，本文件 §7–§8）
1. `E4set_card_le_card_add_mul_Zsum`：**`E₄ ≤ |A+A|·Z`**。每个 `k` 上对 `s` 用柯西
   `sq_sum_le_card_mul_sum_sq`，再对 `k` 求和。
2. `sum_quadFiber_eq_e4fiber`：`Σ_s F_s(k) = #{元组 : ΣP = k}`（按坐标和分层、唯一性）。
3. `Zset_card_eq_Zsum`：`Z` = 碰撞集 `{(x,y) ∈ A⁴×A⁴ : x₀+x₁ = y₀+y₁ ∧ ΣP(x) = ΣP(y)}` 的基数。
4. `Zfiber_card_eq` + `Zset_card_eq_sum_QD`：**`Z = Σ_ℓ q(ℓ)·D(−ℓ)`**（半差分纤维与
   `q(ℓ) × D(−ℓ)` 双射：`halfA` / `halfB` / `glueHalves`）。
5. `sum_Dcard_le`：`Σ_ℓ D(−ℓ) ≤ |A|⁴`（各 `D(−ℓ)` 是 `A⁴` 的不交子集）。

### 条件式
6. `E4_le_card_add_mul_of_div_bound`：给定 `DivBound P (ε/2)`（三因子除数界 + `ℓ = 0` 两个例外项），
   任务书的主定理逐字成立：`|A+A|` 因子保留、`|A|⁴` 不变成 `|A|⁵`，`ε` 重新分配为 `ε/2`
   以吸收 `M^{ε/2}·M^{ε/2} = M^ε`。

### 未成（唯一缺口）
7. `DivBound P δ` 本身，需要两件事：
   * `q(ℓ) ≤ C·M^δ`（`ℓ ≠ 0`）：靠三因子 `(3αs+2β)·(u−v)·(u+v−s) = ℓ` 的符号分解——
     `ℓ ≠ 0` 迫使 `u ≠ v`、`u+v ≠ s`、且 `3αs+2β | ℓ`；每个 `s` 至多 `τ(|ℓ|)` 个解、
     可选 `s` 也至多 `τ(|ℓ|)` 个，故 `q(ℓ) ≤ τ(|ℓ|)² ≤ C_δ M^δ`。所需素朴输入是
     `τ(m) ≤ C_δ m^δ`（除数函数估计：初等可证，但 mathlib 无现成版本，本轮未做）。
   * `D(0) ≤ C·M^δ·|A|²`：`a³+b³ = c³+d³` 在固定 `a+b` 的层上至多 `2` 解，而可实现的
     `a+b` 只有 `τ` 个，故 `Σ_t r(t)² ≤ (max_t r)·Σ_t r(t) ≤ 2τ(t)·|A|²`。
   本文件不含第 7 项，故**无条件主定理未成**；但唯一未证输入已从「华/维诺格拉多夫型
   最大纤维界」（§5 的 `FiberBound`，四次加法均值估计）降为「素朴除数函数估计」。

-/  -- §10 结束

/-! ## §10 除数函数界 `τ(m) ≤ C·m^δ`（自足推导）

> **补记（诚实性）**：上文「§10 分级」记录的第 7 项缺口（`DivBound` 未证、无条件主定理未成）
> 已在本部分 §10–§13 补上：本节给出除数函数界；§11 给出 `D(0)` 的界；§12 给出三因子差分注入
> 与 `q(ℓ)`、`q(0)` 的界；§13 把这些组装成 `DivBound P δ` 与无条件主定理。
> 因此上文的「未成」结论只描述本文件 §0–§9（历史部分）的状态。

小素数 / 大素数分段：每个素数幂上 `a + 1 ≤ (2/γ²)·p^{aγ}`；大素数 `p > 2^{1/γ}` 上
`a + 1 ≤ 2^a ≤ p^{aγ}` 无需常数；小素数只有 `⌈2^{1/γ}⌉` 个，常数被吸收。 -/

/-- `a + 1 ≤ 2 ^ a`（`a : ℕ`）。 -/
lemma succ_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ n ih =>
    have h1 : 0 < 2 ^ n := pow_pos (by norm_num) n
    rw [pow_succ]
    omega

/-- 关键不等式：`0 < γ ≤ 1`、`a ≥ 1` 时 `a + 1 ≤ (2/γ²)·2^{aγ}`。 -/
lemma succ_le_const_mul_rpow_two (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (a : ℕ) :
    (a : ℝ) + 1 ≤ (2 / γ ^ 2) * (2 : ℝ) ^ ((a : ℝ) * γ) := by
  have ht : (0 : ℝ) ≤ (a : ℝ) * γ := by positivity
  have hstep1 : (a : ℝ) + 1 ≤ ((a : ℝ) * γ + 1) / γ := by
    rw [le_div_iff₀ hγ0]
    nlinarith [ht, hγ1, hγ0]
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

/-- 素数幂上的指数界：`p ≥ 2`、`a ≥ 1`、`0 < γ ≤ 1` 时 `a + 1 ≤ (2/γ²)·p^{aγ}`。 -/
lemma succ_le_const_mul_prime_rpow (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) :
    (a : ℝ) + 1 ≤ (2 / γ ^ 2) * (p : ℝ) ^ ((a : ℝ) * γ) := by
  have hbase := succ_le_const_mul_rpow_two γ hγ0 hγ1 a
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hmono : (2 : ℝ) ^ ((a : ℝ) * γ) ≤ (p : ℝ) ^ ((a : ℝ) * γ) :=
    Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
  have hc : (0 : ℝ) ≤ 2 / γ ^ 2 := by positivity
  exact hbase.trans (mul_le_mul_of_nonneg_left hmono hc)

/-- 大素数上不要常数：`p^γ ≥ 2` 时 `a + 1 ≤ p^{aγ}`。 -/
lemma succ_le_prime_rpow_of_two_le_rpow (γ : ℝ) {p a : ℕ}
    (hpγ : (2 : ℝ) ≤ (p : ℝ) ^ γ) (ha : 1 ≤ a) :
    (a : ℝ) + 1 ≤ (p : ℝ) ^ ((a : ℝ) * γ) := by
  have h1 : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
    have := succ_le_two_pow a
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ a ≤ ((p : ℝ) ^ γ) ^ a := pow_le_pow_left₀ (by norm_num) hpγ a
  have h3 : ((p : ℝ) ^ γ) ^ a = (p : ℝ) ^ ((a : ℝ) * γ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ γ) a]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ)) γ (a : ℝ)]
    rw [mul_comm γ (a : ℝ)]
  exact h1.trans (h2.trans h3.le)

/-- 非负函数的逐点不等式给出乘积不等式。 -/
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

/-- 除数函数界：对任意 `δ > 0` 存在 `C > 0`，使所有 `m ≥ 1` 满足
`#{d | m} ≤ C·m^δ`。 -/
theorem card_divisors_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ((Nat.divisors m).card : ℝ) ≤ C * (m : ℝ) ^ δ := by
  by_cases hδ1 : δ ≤ 1
  · set γ : ℝ := δ / 2 with hγdef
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
    have hcard : ((Nat.divisors m).card : ℝ)
        = ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hm0]
      push_cast
      rfl
    rw [hcard]
    have hsplit := Finset.prod_filter_mul_prod_filter_not m.primeFactors
      (fun p : ℕ => p ≤ B) (fun p : ℕ => ((m.factorization p : ℝ) + 1))
    have hsplitg := Finset.prod_filter_mul_prod_filter_not m.primeFactors
      (fun p : ℕ => p ≤ B) (fun p : ℕ => (p : ℝ) ^ ((m.factorization p : ℝ) * γ))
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
      _ ≤ (2 / γ ^ 2) ^ B * (m : ℝ) ^ δ := by
          have hle : (m : ℝ) ^ γ ≤ (m : ℝ) ^ δ :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by rw [hγdef]; linarith)
          exact mul_le_mul_of_nonneg_left hle (by positivity)
  · refine ⟨1, one_pos, ?_⟩
    intro m hm
    have h1 : ((Nat.divisors m).card : ℝ) ≤ (m : ℝ) := by
      have := Nat.card_divisors_le_self m
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ δ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm1 (le_of_lt (not_le.mp hδ1))
    calc ((Nat.divisors m).card : ℝ) ≤ (m : ℝ) := h1
      _ ≤ (m : ℝ) ^ δ := h2
      _ = 1 * (m : ℝ) ^ δ := by ring

/-! ## §11 `D(0)`：方程 `P(x)+P(y) = P(z)+P(w)` 的解数 `≤ C·M^δ·|A|²` -/

/-- 点对上的 `P`-差 `P(p₁) − P(p₂)`。 -/
def subPDiff (P : Polynomial ℤ) (p : ℕ × ℕ) : ℤ :=
  P.eval ((p.1 : ℕ) : ℤ) - P.eval ((p.2 : ℕ) : ℤ)

/-- 三次差分解：`P(y) − P(w) = (y−w)·(α(y²+yw+w²)+β(y+w)+γ)`。 -/
lemma subPDiff_factor (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (y w : ℕ) :
    subPDiff P (y, w)
      = (((y : ℕ) : ℤ) - ((w : ℕ) : ℤ)) *
        (P.coeff 3 * (((y : ℕ) : ℤ) ^ 2 + ((y : ℕ) : ℤ) * ((w : ℕ) : ℤ)+ ((w : ℕ) : ℤ) ^ 2)
          + P.coeff 2 * (((y : ℕ) : ℤ) + ((w : ℕ) : ℤ)) + P.coeff 1) := by
  simp only [subPDiff]
  rw [eval_eq_cubic_coeff P hdeg, eval_eq_cubic_coeff P hdeg]
  ring

/-- 固定差 `d` 后的一元二次式 `Q_d(w)`。 -/
def subQuad (P : Polynomial ℤ) (d w : ℤ) : ℤ :=
  3 * P.coeff 3 * w ^ 2 + (3 * P.coeff 3 * d + 2 * P.coeff 2) * w
    + (P.coeff 3 * d ^ 2 + P.coeff 2 * d + P.coeff 1)

lemma subQuad_sub (P : Polynomial ℤ) (d w₁ w₂ : ℤ) :
    subQuad P d w₁ - subQuad P d w₂
      = (w₁ - w₂) * (3 * P.coeff 3 * (w₁ + w₂) + 3 * P.coeff 3 * d + 2 * P.coeff 2) := by
  simp only [subQuad]
  ring

lemma subPDiff_eq_of_diff (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {y w : ℕ} {d : ℤ}
    (h : ((y : ℕ) : ℤ) - ((w : ℕ) : ℤ) = d) :
    subPDiff P (y, w) = d * subQuad P d ((w : ℕ) : ℤ) := by
  have hfac := subPDiff_factor P hdeg y w
  have hy : ((y : ℕ) : ℤ) = ((w : ℕ) : ℤ) + d := by linarith
  rw [hfac, h, hy]
  simp only [subQuad]
  ring

/-- 固定差 `d ≠ 0`、固定值 `c` 的点对至多两个。 -/
lemma subPDiff_fiber_card_le_two (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    {d c : ℤ} (hd : d ≠ 0) :
    ((A ×ˢ A).filter (fun p : ℕ × ℕ =>
        ((p.1 : ℤ) - (p.2 : ℤ)) = d ∧ subPDiff P p = c)).card ≤ 2 := by
  classical
  set S := (A ×ˢ A).filter (fun p : ℕ × ℕ =>
      ((p.1 : ℤ) - (p.2 : ℤ)) = d ∧ subPDiff P p = c) with hS
  have hα : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hdeg
  have hw : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ((p.2 : ℤ)) ≠ ((q.2 : ℤ)) := by
    intro p hp q hq hpq hcon
    have hp1 : ((p.1 : ℤ)) = ((p.2 : ℤ)) + d := by
      have := (Finset.mem_filter.mp hp).2.1
      linarith
    have hq1 : ((q.1 : ℤ)) = ((q.2 : ℤ)) + d := by
      have := (Finset.mem_filter.mp hq).2.1
      linarith
    have h11 : p.1 = q.1 := by
      have : ((p.1 : ℤ)) = ((q.1 : ℤ)) := by rw [hp1, hq1, hcon]
      exact_mod_cast this
    have h22 : p.2 = q.2 := by exact_mod_cast hcon
    exact hpq (Prod.ext h11 h22)
  have hkey : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      3 * P.coeff 3 * (((p.2 : ℤ)) + ((q.2 : ℤ))) + 3 * P.coeff 3 * d + 2 * P.coeff 2 = 0 := by
    intro p hp q hq hpq
    have hpd := (Finset.mem_filter.mp hp).2
    have hqd := (Finset.mem_filter.mp hq).2
    have hp_eq : subPDiff P p = d * subQuad P d ((p.2 : ℤ)) :=
      subPDiff_eq_of_diff P hdeg hpd.1
    have hq_eq : subPDiff P q = d * subQuad P d ((q.2 : ℤ)) :=
      subPDiff_eq_of_diff P hdeg hqd.1
    have hquad : subQuad P d ((p.2 : ℤ)) = subQuad P d ((q.2 : ℤ)) := by
      have h1 : d * subQuad P d ((p.2 : ℤ)) = d * subQuad P d ((q.2 : ℤ)) := by
        rw [← hp_eq, ← hq_eq, hpd.2, hqd.2]
      exact mul_left_cancel₀ hd h1
    have hdiff := subQuad_sub P d ((p.2 : ℤ)) ((q.2 : ℤ))
    rw [hquad, sub_self] at hdiff
    rcases mul_eq_zero.mp hdiff.symm with h | h
    · exact absurd (by linarith : ((p.2 : ℤ)) = ((q.2 : ℤ))) (hw p hp q hq hpq)
    · exact h
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp hlt
  have h1 := hkey p hp r hr hpr
  have h2 := hkey q hq r hr hqr
  have h3 : ((p.2 : ℤ)) = ((q.2 : ℤ)) := by
    have h4 : 3 * P.coeff 3 * (((p.2 : ℤ)) - ((q.2 : ℤ))) = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h | h
    · exact absurd h (mul_ne_zero (by norm_num) hα)
    · linarith
  exact hpq (by
    have hp1 : ((p.1 : ℤ)) = ((p.2 : ℤ)) + d := by
      have := (Finset.mem_filter.mp hp).2.1
      linarith
    have hq1 : ((q.1 : ℤ)) = ((q.2 : ℤ)) + d := by
      have := (Finset.mem_filter.mp hq).2.1
      linarith
    have h11 : p.1 = q.1 := by
      have h : ((p.1 : ℤ)) = ((q.1 : ℤ)) := by rw [hp1, hq1, h3]
      exact_mod_cast h
    have h22 : p.2 = q.2 := by exact_mod_cast h3
    exact Prod.ext h11 h22)

/-- `n` 的所有整数因数。 -/
def intDivisors (n : ℕ) : Finset ℤ :=
  (Nat.divisors n).image (fun m : ℕ => (m : ℤ)) ∪
    (Nat.divisors n).image (fun m : ℕ => -((m : ℤ)))

lemma card_intDivisors_le (n : ℕ) : (intDivisors n).card ≤ 2 * (Nat.divisors n).card := by
  have h1 : (intDivisors n).card
      ≤ ((Nat.divisors n).image (fun m : ℕ => (m : ℤ))).card
        + ((Nat.divisors n).image (fun m : ℕ => -((m : ℤ)))).card :=
    Finset.card_union_le _ _
  have h2 : ((Nat.divisors n).image (fun m : ℕ => (m : ℤ))).card ≤ (Nat.divisors n).card :=
    Finset.card_image_le
  have h3 : ((Nat.divisors n).image (fun m : ℕ => -((m : ℤ)))).card ≤ (Nat.divisors n).card :=
    Finset.card_image_le
  linarith

lemma mem_intDivisors_of_dvd {c d : ℤ} (hc : c ≠ 0) (hd : d ∣ c) :
    d ∈ intDivisors c.natAbs := by
  have hdn : d.natAbs ∣ c.natAbs := by
    have h1 : ((d.natAbs : ℕ) : ℤ) ∣ c := by
      rw [Int.natAbs_dvd]
      exact hd
    exact Int.natCast_dvd.mp h1
  have hmem : d.natAbs ∈ Nat.divisors c.natAbs := by
    rw [Nat.mem_divisors]
    exact ⟨hdn, by simpa using hc⟩
  obtain h | h := Int.natAbs_eq d
  · rw [h]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)
  · rw [h]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)

/-- 固定非零值的点对纤维 `≤ 2·(整数因数个数)`。 -/
lemma subPDiff_fiber_card_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    {c : ℤ} (hc : c ≠ 0) :
    ((A ×ˢ A).filter (fun p => subPDiff P p = c)).card ≤ 2 * (intDivisors c.natAbs).card := by
  classical
  set S := (A ×ˢ A).filter (fun p => subPDiff P p = c) with hS
  set f : ℕ × ℕ → ℤ := fun p => ((p.1 : ℤ) - (p.2 : ℤ)) with hf
  have hfib : ∀ d ∈ S.image f, (S.filter (fun p => f p = d)).card ≤ 2 := by
    intro d hd
    obtain ⟨p, hp, hpd⟩ := Finset.mem_image.mp hd
    have hpc : subPDiff P p = c := (Finset.mem_filter.mp hp).2
    have hdne : d ≠ 0 := by
      rw [← hpd]
      intro h0
      have hfac := subPDiff_factor P hdeg p.1 p.2
      have hzero : subPDiff P p = 0 := by
        rw [hfac]
        simp only [hf] at h0
        rw [h0, zero_mul]
      rw [hzero] at hpc
      exact hc hpc.symm
    have hsub : S.filter (fun p => f p = d) = (A ×ˢ A).filter
        (fun p : ℕ × ℕ => ((p.1 : ℤ) - (p.2 : ℤ)) = d ∧ subPDiff P p = c) := by
      ext q
      simp only [Finset.mem_filter, S, hf]
      tauto
    rw [hsub]
    exact subPDiff_fiber_card_le_two P hdeg A hdne
  have hsub2 : S.image f ⊆ intDivisors c.natAbs := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    have hpc : subPDiff P p = c := (Finset.mem_filter.mp hp).2
    have hfac := subPDiff_factor P hdeg p.1 p.2
    have hdvd : f p ∣ c := by
      rw [← hpc, hfac]
      exact Dvd.intro _ rfl
    exact mem_intDivisors_of_dvd hc hdvd
  calc S.card = ∑ d ∈ S.image f, (S.filter (fun p => f p = d)).card :=
        Finset.card_eq_sum_card_image f S
    _ ≤ ∑ _d ∈ S.image f, 2 := Finset.sum_le_sum hfib
    _ = 2 * (S.image f).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * (intDivisors c.natAbs).card := by
        have := Finset.card_le_card hsub2
        omega

/-- 值为零的点对纤维 `≤ 3|A|`（每个 `y` 至多 3 个 `w`）。 -/
lemma subPDiff_zero_fiber_card_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ) :
    ((A ×ˢ A).filter (fun p => subPDiff P p = 0)).card ≤ 3 * A.card := by
  classical
  set S := (A ×ˢ A).filter (fun p => subPDiff P p = 0) with hS
  have hdeg1 : 1 ≤ P.natDegree := by rw [hdeg]; norm_num
  have hfib : ∀ y : ℕ, (S.filter (fun p => p.1 = y)).card ≤ 3 := by
    intro y
    have himg : ∀ p ∈ S.filter (fun p => p.1 = y),
        p.2 ∈ A.filter (fun w => Polynomial.eval ((w : ℕ) : ℤ) P
          = Polynomial.eval ((y : ℕ) : ℤ) P) := by
      intro p hp
      obtain ⟨hpS, hpy⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpA, hpz⟩ := Finset.mem_filter.mp hpS
      obtain ⟨-, hpb⟩ := Finset.mem_product.mp hpA
      refine Finset.mem_filter.mpr ⟨hpb, ?_⟩
      simp only [subPDiff] at hpz
      rw [hpy] at hpz
      linarith
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2) ↑(S.filter (fun p => p.1 = y)) := by
      intro p hp q hq hpq
      have hp1 : p.1 = y := (Finset.mem_filter.mp hp).2
      have hq1 : q.1 = y := (Finset.mem_filter.mp hq).2
      exact Prod.ext (by rw [hp1, hq1]) hpq
    calc (S.filter (fun p => p.1 = y)).card
        ≤ (A.filter (fun w => Polynomial.eval ((w : ℕ) : ℤ) P
            = Polynomial.eval ((y : ℕ) : ℤ) P)).card :=
          Finset.card_le_card_of_injOn _ himg hinj
      _ ≤ P.natDegree := fiber_eval_card_le_natDegree P hdeg1 A _
      _ = 3 := hdeg
  have himgcard : (S.image (fun p : ℕ × ℕ => p.1)).card ≤ A.card := by
    have hsub : S.image (fun p : ℕ × ℕ => p.1) ⊆ A := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    exact Finset.card_le_card hsub
  calc S.card = ∑ y ∈ S.image (fun p : ℕ × ℕ => p.1), (S.filter (fun p => p.1 = y)).card :=
        Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _y ∈ S.image (fun p : ℕ × ℕ => p.1), 3 := Finset.sum_le_sum (fun y _ => hfib y)
    _ = 3 * (S.image (fun p : ℕ × ℕ => p.1)).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 3 * A.card := by gcongr

/-- 系数绝对值之和。 -/
def Pmass (P : Polynomial ℤ) : ℕ :=
  (P.coeff 0).natAbs + (P.coeff 1).natAbs + (P.coeff 2).natAbs + (P.coeff 3).natAbs

lemma Pmass_pos (P : Polynomial ℤ) (hdeg : P.natDegree = 3) : 0 < Pmass P := by
  have h3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hdeg
  have hpos : 0 < (P.coeff 3).natAbs := by
    rw [Nat.pos_iff_ne_zero, Int.natAbs_ne_zero]
    exact h3
  simp only [Pmass]
  omega

lemma eval_natAbs_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {M n : ℕ}
    (hn : n ∈ Finset.Icc 1 M) :
    (Polynomial.eval ((n : ℕ) : ℤ) P).natAbs ≤ Pmass P * M ^ 3 := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
  have hM1 : 1 ≤ M := le_trans hn1 hnM
  have hM3 : 1 ≤ M ^ 3 := by
    simpa using pow_le_pow_right₀ hM1 (Nat.zero_le 3)
  have hpow : ∀ k : ℕ, k ≤ 3 → n ^ k ≤ M ^ 3 := by
    intro k hk
    calc n ^ k ≤ M ^ k := Nat.pow_le_pow_left hnM k
      _ ≤ M ^ 3 := pow_le_pow_right₀ hM1 hk
  have hb : ∀ (c : ℤ) (k : ℕ), k ≤ 3 → (c * ((n : ℤ)) ^ k).natAbs ≤ c.natAbs * M ^ 3 := by
    intro c k hk
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (hpow k hk)
  rw [eval_eq_cubic_coeff P hdeg]
  have hrw : P.coeff 3 * ((n : ℤ)) ^ 3 + P.coeff 2 * ((n : ℤ)) ^ 2
      + P.coeff 1 * ((n : ℤ)) + P.coeff 0
      = P.coeff 3 * ((n : ℤ)) ^ 3 + (P.coeff 2 * ((n : ℤ)) ^ 2
        + (P.coeff 1 * ((n : ℤ)) + P.coeff 0)) := by ring
  rw [hrw]
  have e3 := hb (P.coeff 3) 3 le_rfl
  have e2 := hb (P.coeff 2) 2 (by norm_num)
  have e1 : (P.coeff 1 * ((n : ℤ))).natAbs ≤ (P.coeff 1).natAbs * M ^ 3 := by
    simpa using hb (P.coeff 1) 1 (by norm_num)
  have e0 : (P.coeff 0).natAbs ≤ (P.coeff 0).natAbs * M ^ 3 := by
    calc (P.coeff 0).natAbs = (P.coeff 0).natAbs * 1 := by ring
      _ ≤ (P.coeff 0).natAbs * M ^ 3 := Nat.mul_le_mul_left _ hM3
  have s1 := Int.natAbs_add_le (P.coeff 3 * ((n : ℤ)) ^ 3)
    (P.coeff 2 * ((n : ℤ)) ^ 2 + (P.coeff 1 * ((n : ℤ)) + P.coeff 0))
  have s2 := Int.natAbs_add_le (P.coeff 2 * ((n : ℤ)) ^ 2)
    (P.coeff 1 * ((n : ℤ)) + P.coeff 0)
  have s3 := Int.natAbs_add_le (P.coeff 1 * ((n : ℤ))) (P.coeff 0)
  have hR : Pmass P * M ^ 3 = (P.coeff 0).natAbs * M ^ 3 + (P.coeff 1).natAbs * M ^ 3
      + (P.coeff 2).natAbs * M ^ 3 + (P.coeff 3).natAbs * M ^ 3 := by
    simp only [Pmass]
    ring
  rw [hR]
  linarith [s1, s2, s3, e3, e2, e1, e0]

lemma subPDiff_natAbs_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {M : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)) :
    (subPDiff P p).natAbs ≤ 2 * Pmass P * M ^ 3 := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
  have e1 := eval_natAbs_le P hdeg h1
  have e2 := eval_natAbs_le P hdeg h2
  simp only [subPDiff]
  calc (P.eval ((p.1 : ℕ) : ℤ) - P.eval ((p.2 : ℕ) : ℤ)).natAbs
      ≤ (P.eval ((p.1 : ℕ) : ℤ)).natAbs + (P.eval ((p.2 : ℕ) : ℤ)).natAbs :=
        Int.natAbs_sub_le _ _
    _ ≤ Pmass P * M ^ 3 + Pmass P * M ^ 3 := by linarith
    _ = 2 * Pmass P * M ^ 3 := by ring

/-- `D(0)` 按 `(u₀,u₂)` 分层：每层是一个差分纤维。 -/
lemma Dcard_zero_eq_sum (P : Polynomial ℤ) (A : Finset ℕ) :
    Dcard P A 0 = ∑ p ∈ A ×ˢ A,
      ((A ×ˢ A).filter (fun q => subPDiff P q = - subPDiff P p)).card := by
  classical
  have hmaps : Set.MapsTo (fun u : Fin 4 → ℕ => (u 0, u 2)) ↑(Dset P A 0) ↑(A ×ˢ A) := by
    intro u hu
    rw [Finset.mem_coe, Dset, Finset.mem_filter] at hu
    rw [Finset.mem_coe, Finset.mem_product]
    have hmem := mem_tupleSet.mp hu.1
    exact ⟨hmem 0, hmem 2⟩
  rw [Dcard, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  obtain ⟨x, z⟩ := p
  refine Finset.card_bij (fun u _ => (u 1, u 3)) ?_ ?_ ?_
  · -- 像落在差分纤维里
    intro u hu
    obtain ⟨huD, hu2⟩ := Finset.mem_filter.mp hu
    obtain ⟨huT, huP⟩ := Finset.mem_filter.mp huD
    have hmem := mem_tupleSet.mp huT
    have hx : u 0 = x := by simpa using congrArg Prod.fst hu2
    have hz : u 2 = z := by simpa using congrArg Prod.snd hu2
    have hP' : (P.eval ((u 1 : ℕ) : ℤ) - P.eval ((u 3 : ℕ) : ℤ))
        = -((P.eval ((x : ℕ) : ℤ) - P.eval ((z : ℕ) : ℤ))) := by
      simp only [Pdiff] at huP
      rw [hx, hz] at huP
      linarith
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hmem 1, hmem 3⟩, hP'⟩
  · -- 单射
    intro u hu v hv huv
    obtain ⟨huD, hu2⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvD, hv2⟩ := Finset.mem_filter.mp hv
    have hx : u 0 = x := by simpa using congrArg Prod.fst hu2
    have hz : u 2 = z := by simpa using congrArg Prod.snd hu2
    have hx' : v 0 = x := by simpa using congrArg Prod.fst hv2
    have hz' : v 2 = z := by simpa using congrArg Prod.snd hv2
    have h1 : u 1 = v 1 := by simpa using congrArg Prod.fst huv
    have h3 : u 3 = v 3 := by simpa using congrArg Prod.snd huv
    funext i
    fin_cases i
    · simpa using hx.trans hx'.symm
    · simpa using h1
    · simpa using hz.trans hz'.symm
    · simpa using h3
  · -- 满射
    intro q hq
    obtain ⟨hqmem, hqc⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqmem
    refine ⟨![x, q.1, z, q.2], ?_, ?_⟩
    · rw [Finset.mem_filter, Dset, Finset.mem_filter]
      have hval : Pdiff P ![x, q.1, z, q.2]
          = (P.eval ((x : ℕ) : ℤ) + P.eval ((q.1 : ℕ) : ℤ))
            - (P.eval ((z : ℕ) : ℤ) + P.eval ((q.2 : ℕ) : ℤ)) := by
        simp [Pdiff]
      have hcoord : ((![x, q.1, z, q.2] : Fin 4 → ℕ) 0, (![x, q.1, z, q.2] : Fin 4 → ℕ) 2)
          = (x, z) := by
        simp
      refine ⟨⟨?_, ?_⟩, hcoord⟩
      · rw [mem_tupleSet]
        intro i
        fin_cases i <;> simp [hp1, hp2, hq1, hq2]
      · rw [hval]
        simp only [subPDiff] at hqc
        linarith
    · simp

/-- 抽像形式的 `D(0)` 界：所有非零差分纤维一致地 `≤ L`，零纤维 `≤ 3|A|`。 -/
lemma Dcard_zero_le_of_fiber (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ c : ℤ, c ≠ 0 →
      (((A ×ˢ A).filter (fun q => subPDiff P q = c)).card : ℝ) ≤ L) :
    (Dcard P A 0 : ℝ) ≤ 9 * (A.card : ℝ) ^ 2 + L * (A.card : ℝ) ^ 2 := by
  classical
  rw [Dcard_zero_eq_sum, Nat.cast_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (A ×ˢ A) (fun p => subPDiff P p = 0)]
  have hzero : ∑ p ∈ (A ×ˢ A).filter (fun p => subPDiff P p = 0),
      (((A ×ˢ A).filter (fun q => subPDiff P q = - subPDiff P p)).card : ℝ)
      ≤ 9 * (A.card : ℝ) ^ 2 := by
    have hN : ∀ p ∈ (A ×ˢ A).filter (fun p => subPDiff P p = 0),
        (((A ×ˢ A).filter (fun q => subPDiff P q = - subPDiff P p)).card : ℝ)
          ≤ 3 * (A.card : ℝ) := by
      intro p hp
      have h0 : subPDiff P p = 0 := (Finset.mem_filter.mp hp).2
      have heq : (A ×ˢ A).filter (fun q => subPDiff P q = - subPDiff P p)
          = (A ×ˢ A).filter (fun q => subPDiff P q = 0) := by
        rw [h0, neg_zero]
      have hb := subPDiff_zero_fiber_card_le P hdeg A
      rw [heq]
      have : (((A ×ˢ A).filter (fun q => subPDiff P q = 0)).card : ℝ)
          ≤ ((3 * A.card : ℕ) : ℝ) := by exact_mod_cast hb
      simpa using this
    calc ∑ p ∈ (A ×ˢ A).filter (fun p => subPDiff P p = 0),
          (((A ×ˢ A).filter (fun q => subPDiff P q = - subPDiff P p)).card : ℝ)
        ≤ ∑ _p ∈ (A ×ˢ A).filter (fun p => subPDiff P p = 0), (3 * (A.card : ℝ)) :=
          Finset.sum_le_sum hN
      _ = (((A ×ˢ A).filter (fun p => subPDiff P p = 0)).card : ℝ) * (3 * (A.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (A.card : ℝ)) * (3 * (A.card : ℝ)) := by
          have hb : (((A ×ˢ A).filter (fun p => subPDiff P p = 0)).card : ℝ)
              ≤ 3 * (A.card : ℝ) := by
            have := subPDiff_zero_fiber_card_le P hdeg A
            have h' : (((A ×ˢ A).filter (fun p => subPDiff P p = 0)).card : ℝ)
                ≤ ((3 * A.card : ℕ) : ℝ) := by exact_mod_cast this
            simpa using h'
          exact mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 9 * (A.card : ℝ) ^ 2 := by ring
  have hnonzero : ∑ p ∈ (A ×ˢ A).filter (fun p => ¬ subPDiff P p = 0),
      (((A ×ˢ A).filter (fun q => subPDiff P q = - subPDiff P p)).card : ℝ)
      ≤ L * (A.card : ℝ) ^ 2 := by
    have hN : ∀ p ∈ (A ×ˢ A).filter (fun p => ¬ subPDiff P p = 0),
        (((A ×ˢ A).filter (fun q => subPDiff P q = - subPDiff P p)).card : ℝ) ≤ L := by
      intro p hp
      have h0 : subPDiff P p ≠ 0 := (Finset.mem_filter.mp hp).2
      exact hL _ (by simpa using h0)
    calc ∑ p ∈ (A ×ˢ A).filter (fun p => ¬ subPDiff P p = 0),
          (((A ×ˢ A).filter (fun q => subPDiff P q = - subPDiff P p)).card : ℝ)
        ≤ ∑ _p ∈ (A ×ˢ A).filter (fun p => ¬ subPDiff P p = 0), L := Finset.sum_le_sum hN
      _ = (((A ×ˢ A).filter (fun p => ¬ subPDiff P p = 0)).card : ℝ) * L := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A ×ˢ A).card : ℝ) * L := by
          have := Finset.card_filter_le (A ×ˢ A) (fun p => ¬ subPDiff P p = 0)
          have h' : (((A ×ˢ A).filter (fun p => ¬ subPDiff P p = 0)).card : ℝ)
              ≤ ((A ×ˢ A).card : ℝ) := by exact_mod_cast this
          exact mul_le_mul_of_nonneg_right h' hL0
      _ = L * (A.card : ℝ) ^ 2 := by
          rw [Finset.card_product]; push_cast; ring
  linarith [hzero, hnonzero]

/-- **`D(0)` 的无条件界**：`D(0) ≤ C·M^δ·|A|²`。 -/
theorem Dcard_zero_le_rpow (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      (Dcard P A 0 : ℝ) ≤ C * (M : ℝ) ^ δ * (A.card : ℝ) ^ 2 := by
  obtain ⟨Cτ, hCτ0, hCτ⟩ := card_divisors_le_rpow (δ / 3) (by linarith)
  have hPm : 0 < Pmass P := Pmass_pos P hdeg
  set K : ℝ := (2 * Pmass P : ℝ) ^ (δ / 3) with hK
  have hK0 : 0 < K := by
    rw [hK]
    exact Real.rpow_pos_of_pos (by positivity) _
  refine ⟨9 + 4 * Cτ * K, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hMδ1 : (1 : ℝ) ≤ (M : ℝ) ^ δ := Real.one_le_rpow hM1 hδ.le
  have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hfiber : ∀ c : ℤ, c ≠ 0 →
      (((A ×ˢ A).filter (fun q => subPDiff P q = c)).card : ℝ)
        ≤ 4 * Cτ * K * (M : ℝ) ^ δ := by
    intro c hc
    have h1 := subPDiff_fiber_card_le P hdeg A hc
    have h2 := card_intDivisors_le c.natAbs
    have hc1 : 1 ≤ c.natAbs := by
      rw [Nat.one_le_iff_ne_zero, Int.natAbs_ne_zero]
      exact hc
    have h3 : ((Nat.divisors c.natAbs).card : ℝ) ≤ Cτ * (c.natAbs : ℝ) ^ (δ / 3) :=
      hCτ _ hc1
    rcases Finset.eq_empty_or_nonempty ((A ×ˢ A).filter (fun q => subPDiff P q = c)) with
      hem | ⟨q, hq⟩
    · rw [hem]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have hqA : q ∈ A ×ˢ A := (Finset.mem_filter.mp hq).1
      have hqc : subPDiff P q = c := (Finset.mem_filter.mp hq).2
      have hqI : q ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M) := by
        rw [Finset.mem_product] at hqA ⊢
        exact ⟨hA hqA.1, hA hqA.2⟩
      have hcabs : (c.natAbs : ℝ) ≤ 2 * Pmass P * (M : ℝ) ^ 3 := by
        have h := subPDiff_natAbs_le P hdeg hqI
        rw [hqc] at h
        have h1 : (((c.natAbs : ℕ)) : ℝ) ≤ (((2 * Pmass P * M ^ 3 : ℕ)) : ℝ) := by
          exact_mod_cast h
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h1
      have h4 : (c.natAbs : ℝ) ^ (δ / 3) ≤ K * (M : ℝ) ^ δ := by
        have h5 : (c.natAbs : ℝ) ^ (δ / 3) ≤ (2 * Pmass P * (M : ℝ) ^ 3) ^ (δ / 3) :=
          Real.rpow_le_rpow (by positivity) hcabs (by linarith)
        have h6 : (2 * Pmass P * (M : ℝ) ^ 3) ^ (δ / 3)
            = (2 * Pmass P : ℝ) ^ (δ / 3) * ((M : ℝ) ^ 3) ^ (δ / 3) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
        have h7 : ((M : ℝ) ^ 3) ^ (δ / 3) = (M : ℝ) ^ δ := by
          rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul (by positivity)]
          congr 1
          ring
        rw [h6, h7] at h5
        exact h5.trans (le_of_eq (by rw [hK]))
      calc (((A ×ˢ A).filter (fun q => subPDiff P q = c)).card : ℝ)
          ≤ (((2 * (intDivisors c.natAbs).card : ℕ)) : ℝ) := by exact_mod_cast h1
        _ ≤ (((2 * (2 * (Nat.divisors c.natAbs).card) : ℕ)) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_left 2 h2
        _ = 4 * ((Nat.divisors c.natAbs).card : ℝ) := by push_cast; ring
        _ ≤ 4 * (Cτ * (c.natAbs : ℝ) ^ (δ / 3)) := by
            exact mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ ≤ 4 * Cτ * K * (M : ℝ) ^ δ := by
            have hC0 : (0 : ℝ) ≤ Cτ := le_of_lt hCτ0
            have hmul : Cτ * (c.natAbs : ℝ) ^ (δ / 3) ≤ Cτ * (K * (M : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left h4 hC0
            have heq : 4 * (Cτ * (K * (M : ℝ) ^ δ)) = 4 * Cτ * K * (M : ℝ) ^ δ := by ring
            linarith [hmul, heq]
  have hD := Dcard_zero_le_of_fiber P hdeg A (4 * Cτ * K * (M : ℝ) ^ δ)
    (by positivity) hfiber
  have hstep : 9 * (A.card : ℝ) ^ 2 + (4 * Cτ * K * (M : ℝ) ^ δ) * (A.card : ℝ) ^ 2
      ≤ (9 + 4 * Cτ * K) * (M : ℝ) ^ δ * (A.card : ℝ) ^ 2 := by
    have e1 : 9 * (A.card : ℝ) ^ 2 ≤ 9 * (M : ℝ) ^ δ * (A.card : ℝ) ^ 2 := by
      calc 9 * (A.card : ℝ) ^ 2 = 9 * 1 * (A.card : ℝ) ^ 2 := by ring
        _ ≤ 9 * (M : ℝ) ^ δ * (A.card : ℝ) ^ 2 := by gcongr
    have hX0 : (0 : ℝ) ≤ (4 * Cτ * K * (M : ℝ) ^ δ) * (A.card : ℝ) ^ 2 := by positivity
    nlinarith [e1]
  linarith [hD, hstep]

/-! ## §12 `Q(ℓ)`：等和四元组的差分纤维 `q(ℓ) ≪ M^δ`，以及 `q(0) ≤ 3|A|²` -/

/-- 等和四元组的层参数 `3αs + 2β`（`s = u₀ + u₁`）。 -/
def QsumP (P : Polynomial ℤ) (u : Fin 4 → ℕ) : ℤ :=
  3 * P.coeff 3 * ((u 0 + u 1 : ℕ) : ℤ) + 2 * P.coeff 2

/-- 差分 `u₀ − u₂`。 -/
def Qe (u : Fin 4 → ℕ) : ℤ := ((u 0 : ℕ) : ℤ) - ((u 2 : ℕ) : ℤ)

/-- 差分 `u₁ − u₂`。 -/
def Qh (u : Fin 4 → ℕ) : ℤ := ((u 1 : ℕ) : ℤ) - ((u 2 : ℕ) : ℤ)

/-- **等和四元组的三因子差分恒等式**：`ℓ = −(3αs+2β)·(u₀−u₂)·(u₁−u₂)`。 -/
lemma Qdiff_factor (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ) {l : ℤ}
    {u : Fin 4 → ℕ} (hu : u ∈ Qset P A l) :
    l = -(QsumP P u * Qe u * Qh u) := by
  rw [Qset, Finset.mem_filter] at hu
  obtain ⟨huT, hconj⟩ := hu
  have hsum : u 0 + u 1 = u 2 + u 3 := hconj.1
  have hpd : Pdiff P u = l := hconj.2
  have hs : (((u 0 + u 1 : ℕ)) : ℤ) - ((u 0 : ℕ) : ℤ) = ((u 1 : ℕ) : ℤ) := by
    push_cast
    ring
  have hs2 : (((u 0 + u 1 : ℕ)) : ℤ) - ((u 2 : ℕ) : ℤ) = ((u 3 : ℕ) : ℤ) := by
    have h : ((u 0 + u 1 : ℕ) : ℤ) = ((u 2 + u 3 : ℕ) : ℤ) := by rw [hsum]
    push_cast at h
    linarith
  have hfact := fiber_diff_factor_of_P P hdeg (((u 0 + u 1 : ℕ)) : ℤ)
    ((u 0 : ℕ) : ℤ) ((u 2 : ℕ) : ℤ)
  rw [hs, hs2] at hfact
  have hpd' : (Polynomial.eval ((u 0 : ℕ) : ℤ) P + Polynomial.eval ((u 1 : ℕ) : ℤ) P)
      - (Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P) = l := hpd
  rw [← hpd', hfact]
  simp only [QsumP, Qe, Qh]

/-- **`q(ℓ)` 的注入性**：`ℓ ≠ 0` 时，`u ↦ (层参数, u₀ − u₂)` 在 `Qset` 上单射。 -/
lemma Qset_inj (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ) {l : ℤ}
    (hl : l ≠ 0) :
    Set.InjOn (fun u : Fin 4 → ℕ => (QsumP P u, Qe u)) ↑(Qset P A l) := by
  intro u hu v hv huv
  rw [Finset.mem_coe, Qset, Finset.mem_filter] at hu hv
  obtain ⟨hsum_eq, he_eq⟩ := Prod.ext_iff.mp huv
  have hα : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hdeg
  have h3α : 3 * P.coeff 3 ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h | h
    · norm_num at h
    · exact hα h
  have hs_eq : ((u 0 + u 1 : ℕ) : ℤ) = ((v 0 + v 1 : ℕ) : ℤ) := by
    have h := hsum_eq
    simp only [QsumP] at h
    have h' : 3 * P.coeff 3 * (((u 0 + u 1 : ℕ) : ℤ) - ((v 0 + v 1 : ℕ) : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h2 | h2
    · exact absurd h2 h3α
    · linarith
  have hlu := Qdiff_factor P hdeg A (u := u) (by rw [Qset, Finset.mem_filter]; exact hu)
  have hlv := Qdiff_factor P hdeg A (u := v) (by rw [Qset, Finset.mem_filter]; exact hv)
  have hsu : (u 0 + u 1 : ℕ) = u 2 + u 3 := hu.2.1
  have hsv : (v 0 + v 1 : ℕ) = v 2 + v 3 := hv.2.1
  have hA0ne : QsumP P u ≠ 0 := by
    intro h0
    have hz : QsumP P u * Qe u * Qh u = 0 := by rw [h0]; ring
    rw [hz] at hlu
    have h2 : l = 0 := by simpa using hlu
    exact hl h2
  have hEne : Qe u ≠ 0 := by
    intro h0
    have hz : QsumP P u * Qe u * Qh u = 0 := by rw [h0]; ring
    rw [hz] at hlu
    have h2 : l = 0 := by simpa using hlu
    exact hl h2
  have hh_eq : Qh u = Qh v := by
    have hU : QsumP P u = QsumP P v := hsum_eq
    have hE : Qe u = Qe v := he_eq
    have hprod : QsumP P u * Qe u * Qh u = QsumP P v * Qe v * Qh v := by linarith
    rw [← hU, ← hE] at hprod
    exact mul_left_cancel₀ (mul_ne_zero hA0ne hEne) hprod
  have h2u : 2 * ((u 2 : ℕ) : ℤ)
      = ((u 0 + u 1 : ℕ) : ℤ) - Qe u - Qh u := by
    simp only [Qe, Qh]
    push_cast
    ring
  have h2v : 2 * ((v 2 : ℕ) : ℤ)
      = ((v 0 + v 1 : ℕ) : ℤ) - Qe v - Qh v := by
    simp only [Qe, Qh]
    push_cast
    ring
  have hu2 : ((u 2 : ℕ) : ℤ) = ((v 2 : ℕ) : ℤ) := by linarith [h2u, h2v, hs_eq, he_eq, hh_eq]
  have he' : ((u 0 : ℕ) : ℤ) - ((u 2 : ℕ) : ℤ) = ((v 0 : ℕ) : ℤ) - ((v 2 : ℕ) : ℤ) := he_eq
  have hh' : ((u 1 : ℕ) : ℤ) - ((u 2 : ℕ) : ℤ) = ((v 1 : ℕ) : ℤ) - ((v 2 : ℕ) : ℤ) := hh_eq
  have hu0 : ((u 0 : ℕ) : ℤ) = ((v 0 : ℕ) : ℤ) := by linarith
  have hu1 : ((u 1 : ℕ) : ℤ) = ((v 1 : ℕ) : ℤ) := by linarith
  have hu3 : ((u 3 : ℕ) : ℤ) = ((v 3 : ℕ) : ℤ) := by
    have h1 : ((u 0 + u 1 : ℕ) : ℤ) = ((u 2 + u 3 : ℕ) : ℤ) := by rw [hsu]
    have h2 : ((v 0 + v 1 : ℕ) : ℤ) = ((v 2 + v 3 : ℕ) : ℤ) := by rw [hsv]
    push_cast at h1 h2
    linarith
  funext i
  fin_cases i
  · exact_mod_cast hu0
  · exact_mod_cast hu1
  · exact_mod_cast hu2
  · exact_mod_cast hu3

/-- **`q(ℓ)` 的除数界**：`ℓ ≠ 0` 时 `q(ℓ) ≤ (2τ(|ℓ|))²`。 -/
lemma Qcard_le_divisors (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ) {l : ℤ}
    (hl : l ≠ 0) :
    Qcard P A l ≤ (2 * (Nat.divisors l.natAbs).card) ^ 2 := by
  classical
  have hinj := Qset_inj P hdeg A hl
  have hmem : ∀ u ∈ Qset P A l,
      (QsumP P u, Qe u) ∈ intDivisors l.natAbs ×ˢ intDivisors l.natAbs := by
    intro u hu
    have hfac := Qdiff_factor P hdeg A hu
    have hdvdA : QsumP P u ∣ l := by
      rw [hfac]
      exact ⟨-(Qe u * Qh u), by ring⟩
    have hdvdE : Qe u ∣ l := by
      rw [hfac]
      exact ⟨-(QsumP P u * Qh u), by ring⟩
    exact Finset.mem_product.mpr ⟨mem_intDivisors_of_dvd hl hdvdA, mem_intDivisors_of_dvd hl hdvdE⟩
  have hcard := Finset.card_le_card_of_injOn (fun u : Fin 4 → ℕ => (QsumP P u, Qe u)) hmem hinj
  calc Qcard P A l = (Qset P A l).card := rfl
    _ ≤ (intDivisors l.natAbs ×ˢ intDivisors l.natAbs).card := hcard
    _ = (intDivisors l.natAbs).card ^ 2 := by
        rw [Finset.card_product]
        ring
    _ ≤ (2 * (Nat.divisors l.natAbs).card) ^ 2 := by
        have h := card_intDivisors_le l.natAbs
        gcongr

/-- 非负项之平方和不超过和之平方（`ℕ` 版）。 -/
lemma sum_sq_le_sq_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    refine le_trans (Nat.add_le_add_left ih _) ?_
    have hsq : (f a + ∑ i ∈ s, f i) ^ 2
        = f a ^ 2 + (∑ i ∈ s, f i) ^ 2 + 2 * (f a * ∑ i ∈ s, f i) := by ring
    rw [hsq]
    exact Nat.le_add_right _ _
/-- 退化和层上的点对计数 ≤ |A|：退化层至多一个，且给定和时点对 ≤ |A|。 -/
lemma pairsWithSum_degenerate_card_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ) :
    ((A ×ˢ A).filter
        (fun p : ℕ × ℕ => 3 * P.coeff 3 * ((p.1 + p.2 : ℕ) : ℤ) + 2 * P.coeff 2 = 0)).card
      ≤ A.card := by
  classical
  have hα : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hdeg
  have h3α : 3 * P.coeff 3 ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h | h
    · norm_num at h
    · exact hα h
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.1)
      ↑((A ×ˢ A).filter
        (fun p : ℕ × ℕ => 3 * P.coeff 3 * ((p.1 + p.2 : ℕ) : ℤ) + 2 * P.coeff 2 = 0)) ↑A := by
    intro p hp
    rw [Finset.mem_coe] at hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1)
      ↑((A ×ˢ A).filter
        (fun p : ℕ × ℕ => 3 * P.coeff 3 * ((p.1 + p.2 : ℕ) : ℤ) + 2 * P.coeff 2 = 0)) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe] at hp hq
    have hpd : 3 * P.coeff 3 * ((p.1 + p.2 : ℕ) : ℤ) + 2 * P.coeff 2 = 0 :=
      (Finset.mem_filter.mp hp).2
    have hqd : 3 * P.coeff 3 * ((q.1 + q.2 : ℕ) : ℤ) + 2 * P.coeff 2 = 0 :=
      (Finset.mem_filter.mp hq).2
    have hsums : p.1 + p.2 = q.1 + q.2 := by
      have h : 3 * P.coeff 3 * (((p.1 + p.2 : ℕ) : ℤ) - ((q.1 + q.2 : ℕ) : ℤ)) = 0 := by
        linarith
      rcases mul_eq_zero.mp h with h2 | h2
      · exact absurd h2 h3α
      · have h3 : ((p.1 + p.2 : ℕ) : ℤ) = ((q.1 + q.2 : ℕ) : ℤ) := by linarith
        exact_mod_cast h3
    have hpq' : p.1 = q.1 := hpq
    have h2 : p.2 = q.2 := by omega
    exact Prod.ext hpq' h2
  exact Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1) hmaps hinj

/-- 点对的「坐标和 + `P`-和」标记。 -/
def pairG (P : Polynomial ℤ) (p : ℕ × ℕ) : ℕ × ℤ := (p.1 + p.2, pairPSum P p)

/-- `q(0)` 的碰撞形式：`u ↦ ((u₀,u₁),(u₂,u₃))` 把 `Qset P A 0` 双射到
`(A×A)²` 中「坐标和与 `P`-和都相等」的对上。 -/
lemma Qcard_zero_eq_collision (P : Polynomial ℤ) (A : Finset ℕ) :
    Qcard P A 0
      = (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun z => pairG P z.1 = pairG P z.2)).card := by
  classical
  rw [Qcard]
  refine Finset.card_bij (fun u _ => ((u 0, u 1), (u 2, u 3))) ?_ ?_ ?_
  · intro u hu
    rw [Qset, Finset.mem_filter] at hu
    obtain ⟨huT, hconj⟩ := hu
    have hmem := mem_tupleSet.mp huT
    have hsum : u 0 + u 1 = u 2 + u 3 := hconj.1
    have hpd : Pdiff P u = 0 := hconj.2
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
    refine ⟨⟨⟨hmem 0, hmem 1⟩, ⟨hmem 2, hmem 3⟩⟩, ?_⟩
    simp only [pairG, pairPSum, Pdiff] at hpd ⊢
    rw [hsum]
    congr 1
    linarith
  · intro u _ v _ huv
    have h1 : (u 0, u 1) = (v 0, v 1) := congrArg Prod.fst huv
    have h2 : (u 2, u 3) = (v 2, v 3) := congrArg Prod.snd huv
    have e0 : u 0 = v 0 := by simpa using congrArg Prod.fst h1
    have e1 : u 1 = v 1 := by simpa using congrArg Prod.snd h1
    have e2 : u 2 = v 2 := by simpa using congrArg Prod.fst h2
    have e3 : u 3 = v 3 := by simpa using congrArg Prod.snd h2
    funext i
    fin_cases i
    · simpa using e0
    · simpa using e1
    · simpa using e2
    · simpa using e3
  · intro z hz
    obtain ⟨hzmem, hzpred⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzmem
    obtain ⟨hz11, hz12⟩ := Finset.mem_product.mp hz1
    obtain ⟨hz21, hz22⟩ := Finset.mem_product.mp hz2
    refine ⟨![z.1.1, z.1.2, z.2.1, z.2.2], ?_, ?_⟩
    · rw [Qset, Finset.mem_filter]
      refine ⟨mem_tupleSet.mpr ?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [hz11, hz12, hz21, hz22]
      · simp only [pairG, Prod.mk.injEq] at hzpred
        simpa using hzpred.1
      · have hgoal : Pdiff P ![z.1.1, z.1.2, z.2.1, z.2.2]
            = (P.eval ((z.1.1 : ℕ) : ℤ) + P.eval ((z.1.2 : ℕ) : ℤ))
              - (P.eval ((z.2.1 : ℕ) : ℤ) + P.eval ((z.2.2 : ℕ) : ℤ)) := by
          simp [Pdiff]
        rw [hgoal]
        simp only [pairG, pairPSum, Prod.mk.injEq] at hzpred
        linarith [hzpred.2]
    · simp

/-- **`q(0) ≤ 3|A|²`**。 -/
theorem Qcard_zero_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (A : Finset ℕ) :
    Qcard P A 0 ≤ 3 * A.card ^ 2 := by
  classical
  rw [Qcard_zero_eq_collision, collisionCard_eq_sum_fiber_sq (A ×ˢ A) (pairG P)]
  have hfiber : ∀ b : ℕ × ℤ, ((A ×ˢ A).filter (fun p => pairG P p = b))
      = pairFiber P A b.1 b.2 := by
    intro b
    obtain ⟨s, t⟩ := b
    ext p
    simp only [Finset.mem_filter, pairFiber, pairsWithSum, pairG, pairPSum, Prod.mk.injEq]
    tauto
  have hsplit := Finset.sum_filter_add_sum_filter_not ((A ×ˢ A).image (pairG P))
    (fun b : ℕ × ℤ => 3 * P.coeff 3 * ((b.1 : ℤ)) + 2 * P.coeff 2 = 0)
    (fun b : ℕ × ℤ => ((A ×ˢ A).filter (fun p => pairG P p = b)).card ^ 2)
  have htotal : ∑ b ∈ (A ×ˢ A).image (pairG P),
      ((A ×ˢ A).filter (fun p => pairG P p = b)).card = A.card ^ 2 := by
    rw [← Finset.card_eq_sum_card_image (pairG P) (A ×ˢ A), Finset.card_product]
    ring
  -- 非退化部分
  have hnd : ∑ b ∈ ((A ×ˢ A).image (pairG P)).filter
        (fun b : ℕ × ℤ => ¬ (3 * P.coeff 3 * ((b.1 : ℤ)) + 2 * P.coeff 2 = 0)),
        ((A ×ˢ A).filter (fun p => pairG P p = b)).card ^ 2 ≤ 2 * A.card ^ 2 := by
    set T := ((A ×ˢ A).image (pairG P)).filter
      (fun b : ℕ × ℤ => ¬ (3 * P.coeff 3 * ((b.1 : ℤ)) + 2 * P.coeff 2 = 0)) with hT
    have hterm : ∀ b ∈ T, ((A ×ˢ A).filter (fun p => pairG P p = b)).card ^ 2
        ≤ 2 * ((A ×ˢ A).filter (fun p => pairG P p = b)).card := by
      intro b hb
      have hndeg : ¬ (3 * P.coeff 3 * ((b.1 : ℤ)) + 2 * P.coeff 2 = 0) :=
        (Finset.mem_filter.mp hb).2
      have h2 : ((A ×ˢ A).filter (fun p => pairG P p = b)).card ≤ 2 := by
        rw [hfiber]
        exact pairFiber_card_le_two P hdeg A hndeg
      nlinarith
    calc ∑ b ∈ T, ((A ×ˢ A).filter (fun p => pairG P p = b)).card ^ 2
        ≤ ∑ b ∈ T, 2 * ((A ×ˢ A).filter (fun p => pairG P p = b)).card :=
          Finset.sum_le_sum hterm
      _ = 2 * ∑ b ∈ T, ((A ×ˢ A).filter (fun p => pairG P p = b)).card := by
          rw [Finset.mul_sum]
      _ ≤ 2 * ∑ b ∈ (A ×ˢ A).image (pairG P),
            ((A ×ˢ A).filter (fun p => pairG P p = b)).card := by
          have hsub : T ⊆ (A ×ˢ A).image (pairG P) := Finset.filter_subset _ _
          have hle : ∑ b ∈ T, ((A ×ˢ A).filter (fun p => pairG P p = b)).card
              ≤ ∑ b ∈ (A ×ˢ A).image (pairG P),
                ((A ×ˢ A).filter (fun p => pairG P p = b)).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => Nat.zero_le _)
          exact Nat.mul_le_mul_left 2 hle
      _ = 2 * A.card ^ 2 := by rw [htotal]
  -- 退化部分
  have hdeg : ∑ b ∈ ((A ×ˢ A).image (pairG P)).filter
        (fun b : ℕ × ℤ => (3 * P.coeff 3 * ((b.1 : ℤ)) + 2 * P.coeff 2 = 0)),
        ((A ×ˢ A).filter (fun p => pairG P p = b)).card ^ 2 ≤ A.card ^ 2 := by
    set T := ((A ×ˢ A).image (pairG P)).filter
      (fun b : ℕ × ℤ => (3 * P.coeff 3 * ((b.1 : ℤ)) + 2 * P.coeff 2 = 0)) with hT
    have hsum_eq : ∑ b ∈ T, ((A ×ˢ A).filter (fun p => pairG P p = b)).card
        = ((A ×ˢ A).filter
            (fun p : ℕ × ℕ => 3 * P.coeff 3 * ((p.1 + p.2 : ℕ) : ℤ) + 2 * P.coeff 2 = 0)).card := by
      have hmaps : Set.MapsTo (pairG P)
          ↑((A ×ˢ A).filter
            (fun p : ℕ × ℕ => 3 * P.coeff 3 * ((p.1 + p.2 : ℕ) : ℤ) + 2 * P.coeff 2 = 0))
          ↑T := by
        intro p hp
        rw [Finset.mem_coe] at hp
        obtain ⟨hpS, hpdeg⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hpS, rfl⟩, ?_⟩
        simp only [pairG]
        exact hpdeg
      have h := Finset.card_eq_sum_card_fiberwise hmaps
      have hfib : ∀ b ∈ T,
          ({a ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ =>
              3 * P.coeff 3 * ((p.1 + p.2 : ℕ) : ℤ) + 2 * P.coeff 2 = 0) | pairG P a = b})
            = ((A ×ˢ A).filter (fun p => pairG P p = b)) := by
        intro b hb
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hpS, hpdeg⟩, hpb⟩
          exact ⟨hpS, hpb⟩
        · rintro ⟨hpS, hpb⟩
          refine ⟨⟨hpS, ?_⟩, hpb⟩
          have hbdeg : 3 * P.coeff 3 * ((b.1 : ℤ)) + 2 * P.coeff 2 = 0 :=
            (Finset.mem_filter.mp hb).2
          have h1 : ((pairG P p).1 : ℤ) = (b.1 : ℤ) := by rw [hpb]
          simp only [pairG] at h1 ⊢
          rw [h1]
          exact hbdeg
      rw [h]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [hfib b hb]
    have hsmall : ((A ×ˢ A).filter
        (fun p : ℕ × ℕ => 3 * P.coeff 3 * ((p.1 + p.2 : ℕ) : ℤ) + 2 * P.coeff 2 = 0)).card
        ≤ A.card := pairsWithSum_degenerate_card_le P hdeg A
    calc ∑ b ∈ T, ((A ×ˢ A).filter (fun p => pairG P p = b)).card ^ 2
        ≤ (∑ b ∈ T, ((A ×ˢ A).filter (fun p => pairG P p = b)).card) ^ 2 :=
          sum_sq_le_sq_sum_nat _ _
      _ = ((A ×ˢ A).filter
            (fun p : ℕ × ℕ => 3 * P.coeff 3 * ((p.1 + p.2 : ℕ) : ℤ) + 2 * P.coeff 2 = 0)).card ^ 2 := by
          rw [hsum_eq]
      _ ≤ A.card ^ 2 := Nat.pow_le_pow_left hsmall 2
  calc ∑ b ∈ (A ×ˢ A).image (pairG P),
        ((A ×ˢ A).filter (fun p => pairG P p = b)).card ^ 2
      = (∑ b ∈ ((A ×ˢ A).image (pairG P)).filter
            (fun b : ℕ × ℤ => (3 * P.coeff 3 * ((b.1 : ℤ)) + 2 * P.coeff 2 = 0)),
            ((A ×ˢ A).filter (fun p => pairG P p = b)).card ^ 2)
        + (∑ b ∈ ((A ×ˢ A).image (pairG P)).filter
            (fun b : ℕ × ℤ => ¬ (3 * P.coeff 3 * ((b.1 : ℤ)) + 2 * P.coeff 2 = 0)),
            ((A ×ˢ A).filter (fun p => pairG P p = b)).card ^ 2) := hsplit.symm
    _ ≤ A.card ^ 2 + 2 * A.card ^ 2 := Nat.add_le_add hdeg hnd
    _ = 3 * A.card ^ 2 := by ring

/-! ## §13 闭合 `DivBound` 与**无条件**主定理 -/

/-- `P`-差分的显式上界：`|P(u₀)+P(u₁)−P(u₂)−P(u₃)| ≤ 4·(系数绝对值和)·M³`。 -/
lemma Pdiff_natAbs_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {M : ℕ} {u : Fin 4 → ℕ}
    (hu : ∀ i : Fin 4, u i ∈ Finset.Icc 1 M) :
    (Pdiff P u).natAbs ≤ 4 * Pmass P * M ^ 3 := by
  have e0 := eval_natAbs_le P hdeg (hu 0)
  have e1 := eval_natAbs_le P hdeg (hu 1)
  have e2 := eval_natAbs_le P hdeg (hu 2)
  have e3 := eval_natAbs_le P hdeg (hu 3)
  have h1 := Int.natAbs_sub_le (Polynomial.eval ((u 0 : ℕ) : ℤ) P + Polynomial.eval ((u 1 : ℕ) : ℤ) P)
    (Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P)
  have h2 := Int.natAbs_add_le (Polynomial.eval ((u 0 : ℕ) : ℤ) P) (Polynomial.eval ((u 1 : ℕ) : ℤ) P)
  have h3 := Int.natAbs_add_le (Polynomial.eval ((u 2 : ℕ) : ℤ) P) (Polynomial.eval ((u 3 : ℕ) : ℤ) P)
  simp only [Pdiff]
  have hR : 4 * Pmass P * M ^ 3
      = Pmass P * M ^ 3 + Pmass P * M ^ 3 + (Pmass P * M ^ 3 + Pmass P * M ^ 3) := by ring
  rw [hR]
  linarith

/-- **`DivBound` 无条件成立**：三因子除数界与两个 `ℓ = 0` 例外项全部证成。 -/
theorem divBound_unconditional (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {δ : ℝ}
    (hδ : 0 < δ) :
    DivBound P δ := by
  obtain ⟨C₃, hC₃0, hC₃⟩ := Dcard_zero_le_rpow P hdeg hδ
  obtain ⟨Cτ, hCτ0, hCτ⟩ := card_divisors_le_rpow (δ / 6) (by linarith)
  have hPm : (0 : ℝ) < (Pmass P : ℝ) := by exact_mod_cast Pmass_pos P hdeg
  refine ⟨4 * Cτ ^ 2 * (4 * Pmass P : ℝ) ^ (δ / 3), 3, C₃, by positivity, by norm_num, hC₃0, ?_⟩
  intro M hM A hA
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hMδ1 : (1 : ℝ) ≤ (M : ℝ) ^ δ := Real.one_le_rpow hM1 hδ.le
  have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hAP : (0 : ℝ) < (4 * Pmass P : ℝ) := by positivity
  refine ⟨?_, ?_, hC₃ M hM A hA⟩
  · -- `ℓ ≠ 0`
    intro l hl
    have hl1 : 1 ≤ l.natAbs := by
      rw [Nat.one_le_iff_ne_zero, Int.natAbs_ne_zero]
      exact hl
    have h1 := Qcard_le_divisors P hdeg A hl
    have h2 : ((Nat.divisors l.natAbs).card : ℝ) ≤ Cτ * (l.natAbs : ℝ) ^ (δ / 6) :=
      hCτ _ hl1
    rcases Finset.eq_empty_or_nonempty (Qset P A l) with hem | ⟨u, hu⟩
    · rw [Qcard, hem]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have huT : u ∈ tupleSet A := (Finset.mem_filter.mp hu).1
      have huI : ∀ i : Fin 4, u i ∈ Finset.Icc 1 M := fun i => hA ((mem_tupleSet.mp huT) i)
      have hlE : Pdiff P u = l := (Finset.mem_filter.mp hu).2.2
      have hlab : (l.natAbs : ℝ) ≤ 4 * Pmass P * (M : ℝ) ^ 3 := by
        have h := Pdiff_natAbs_le P hdeg huI
        rw [← hlE]
        have h' : (((Pdiff P u).natAbs : ℕ) : ℝ) ≤ ((4 * Pmass P * M ^ 3 : ℕ) : ℝ) := by
          exact_mod_cast h
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h'
      have h3 : (l.natAbs : ℝ) ^ (δ / 6)
          ≤ (4 * Pmass P : ℝ) ^ (δ / 6) * (M : ℝ) ^ (δ / 2) := by
        have h4 : (l.natAbs : ℝ) ^ (δ / 6) ≤ (4 * Pmass P * (M : ℝ) ^ 3) ^ (δ / 6) :=
          Real.rpow_le_rpow (by positivity) hlab (by linarith)
        have h5 : (4 * Pmass P * (M : ℝ) ^ 3) ^ (δ / 6)
            = (4 * Pmass P : ℝ) ^ (δ / 6) * ((M : ℝ) ^ 3) ^ (δ / 6) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
        have h6 : ((M : ℝ) ^ 3) ^ (δ / 6) = (M : ℝ) ^ (δ / 2) := by
          rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul (by positivity)]
          congr 1
          ring
        rw [h5, h6] at h4
        exact h4
      have hX : ((4 * Pmass P : ℝ) ^ (δ / 6)) ^ 2 = (4 * Pmass P : ℝ) ^ (δ / 3) := by
        rw [← Real.rpow_natCast ((4 * Pmass P : ℝ) ^ (δ / 6)) 2,
          ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      have hY : ((M : ℝ) ^ (δ / 2)) ^ 2 = (M : ℝ) ^ δ := by
        rw [← Real.rpow_natCast ((M : ℝ) ^ (δ / 2)) 2, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      calc (Qcard P A l : ℝ)
          ≤ (((2 * (Nat.divisors l.natAbs).card) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
        _ = 4 * ((Nat.divisors l.natAbs).card : ℝ) ^ 2 := by push_cast; ring
        _ ≤ 4 * (Cτ * (l.natAbs : ℝ) ^ (δ / 6)) ^ 2 := by
            have h2' : (0 : ℝ) ≤ (Nat.divisors l.natAbs).card := Nat.cast_nonneg _
            have h4 : (0 : ℝ) ≤ (l.natAbs : ℝ) ^ (δ / 6) := by positivity
            nlinarith [h2, h2', h4, hCτ0]
        _ ≤ 4 * (Cτ * ((4 * Pmass P : ℝ) ^ (δ / 6) * (M : ℝ) ^ (δ / 2))) ^ 2 := by
            have hC0 : (0 : ℝ) ≤ Cτ := le_of_lt hCτ0
            have h4 : (0 : ℝ) ≤ (4 * Pmass P : ℝ) ^ (δ / 6) * (M : ℝ) ^ (δ / 2) := by positivity
            have hmul : Cτ * (l.natAbs : ℝ) ^ (δ / 6)
                ≤ Cτ * ((4 * Pmass P : ℝ) ^ (δ / 6) * (M : ℝ) ^ (δ / 2)) :=
              mul_le_mul_of_nonneg_left h3 hC0
            have h5 : (0 : ℝ) ≤ Cτ * (l.natAbs : ℝ) ^ (δ / 6) := by positivity
            nlinarith [hmul, h5, h4, hCτ0]
        _ = (4 * Cτ ^ 2 * (4 * Pmass P : ℝ) ^ (δ / 3)) * (M : ℝ) ^ δ := by
            have hstep : 4 * (Cτ * ((4 * Pmass P : ℝ) ^ (δ / 6) * (M : ℝ) ^ (δ / 2))) ^ 2
                = 4 * Cτ ^ 2 * (((4 * Pmass P : ℝ) ^ (δ / 6)) ^ 2
                  * (((M : ℝ) ^ (δ / 2)) ^ 2)) := by ring
            rw [hstep, hX, hY]
            ring
  · -- `ℓ = 0`
    have h := Qcard_zero_le P hdeg A
    have h' : (Qcard P A 0 : ℝ) ≤ 3 * (A.card : ℝ) ^ 2 := by exact_mod_cast h
    have h2 : (0 : ℝ) ≤ 3 * (A.card : ℝ) ^ 2 := by positivity
    calc (Qcard P A 0 : ℝ) ≤ 3 * (A.card : ℝ) ^ 2 := h'
      _ = 3 * 1 * (A.card : ℝ) ^ 2 := by ring
      _ ≤ 3 * (M : ℝ) ^ δ * (A.card : ℝ) ^ 2 := by gcongr

/-- **无条件主定理**（任务书逐字形式）：
`E₄ ≤ C·M^ε·|A|⁴·|A+A|`，不再依赖任何算术输入。 -/
theorem E4_le_card_add_mul (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((E4set P A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 * ((A + A).card : ℝ) :=
  E4_le_card_add_mul_of_div_bound P hdeg ε hε
    (divBound_unconditional P hdeg (δ := ε / 2) (by linarith))

/-- **推论（无条件）**：`|A+A| ≤ M^{ε/2}·|A|` 时母题得 `C·M^ε·|A|⁵`。 -/
theorem mother_of_small_doubling (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      (((A + A).card : ℝ) ≤ (M : ℝ) ^ (ε / 2) * ((A.card : ℝ))) →
      ((MSet P M A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, hE4⟩ := E4_le_card_add_mul P hdeg (ε / 2) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro M hM A hA hS
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hCsq : (0 : ℝ) ≤ C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4 := by positivity
  have hstep : C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4 * ((A + A).card : ℝ)
      ≤ C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4
        * ((M : ℝ) ^ (ε / 2) * (A.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hS hCsq
  have hpow2 : (M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) = (M : ℝ) ^ ε := by
    rw [← Real.rpow_add hMpos]
    ring_nf
  have heq : C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4
      * ((M : ℝ) ^ (ε / 2) * (A.card : ℝ)) = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    rw [← hpow2]
    ring
  calc ((MSet P M A).card : ℝ)
      ≤ ((E4set P A).card : ℝ) := MSet_card_le_E4set_card P M A
    _ ≤ C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4 * ((A + A).card : ℝ) := hE4 M hM A hA
    _ ≤ C * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4
          * ((M : ℝ) ^ (ε / 2) * (A.card : ℝ)) := hstep
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := heq
/-! ## §14 分级（诚实记录）

### 已证（全部无条件，均在本文件内）
1. `card_divisors_le_rpow`：除数函数界 `τ(m) ≤ C_δ·m^δ`（小素数/大素数分段，§10）。
2. `Dcard_zero_le_rpow`：`D(0) ≤ C·M^δ·|A|²`（§11）。
3. `Qcard_le_divisors`：`ℓ ≠ 0` 时 `q(ℓ) ≤ (2τ(|ℓ|))²`（三因子差分注入，§12）。
4. `Qcard_zero_le`：`q(0) ≤ 3|A|²`（碰撞形式 + 非退化层≤2/退化层≤|A|，§12）。
5. `divBound_unconditional`：`DivBound P δ` 对任意 `δ > 0` 成立（§13）。
6. `E4_le_card_add_mul`：**无条件主定理** `E₄ ≤ C·M^ε·|A|⁴·|A+A|`（§13）。
7. `mother_of_small_doubling`：推论 `|A+A| ≤ M^{ε/2}|A| ⟹ 母题 ≤ C·M^ε·|A|⁵`（§13）。

### 条件式 / 未成
无。本文件给出的结论均为无条件（类型中不含任何未证假设）。
-/

/-! ## §15 三次加性能量 `E₃ ≤ C·M^η·|A|²`

本节把 §11 的 `D(0)` 界翻译回任务书里 `E₃` 的原始写法，并显式核对
**纤维类型**这个关键点。

* `E₃` 是「`P`-**和**」的碰撞：`#{(e,f,g,h) ∈ A⁴ : P(e)+P(f) = P(g)+P(h)}`，
  纤维是 `r₂(t) = #{(a,b) : P(a)+P(b) = t}`。
* §11 的 `subPDiff` 纤维是「`P`-**差**」计数：`D(λ) = #{(a,b) : P(a)−P(b) = λ}`。
* 两者是不同的量，但 `Σ_t r₂(t)² = Σ_λ D(λ)²` 仍成立：加性能量在反射 `b ↦ −b`
  下不变。显式双射见 `e3swap`（`(a,b,c,d) ↦ (a,d,c,b)`）与
  `e3swap_sum_to_diff`、`e3swap_diff_to_sum`；恒等式本身是 `E3_eq_sum_Dpair_sq`。
* `E3_eq_Dcard_zero` 说明 `E₃` 恰是 §11 的 `D(0)`，于是 §11 的
  `Dcard_zero_le_rpow` 直接给出主定理 `E3_le_rpow`。

`λ = 0` 的例外项在 §11 里由 `subPDiff_zero_fiber_card_le`（`D(0) ≤ 3|A|`）处理，
落到本节的界里就是可被 `M^η·|A|²` 吸收的 `9|A|²`。
-/

/-- 点对的 `P`-和 `P(a) + P(b)`：**和纤维**的自变量。 -/
def ppSum (P : Polynomial ℤ) (p : ℕ × ℕ) : ℤ :=
  Polynomial.eval ((p.1 : ℕ) : ℤ) P + Polynomial.eval ((p.2 : ℕ) : ℤ) P

/-- 和碰撞集合：`A⁴` 中 `P`-和相等的四元组（写成两层点对）。 -/
def sumCollSet (P : Polynomial ℤ) (A : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun z => ppSum P z.1 = ppSum P z.2)

/-- 差碰撞集合：`A⁴` 中 `P`-差相等的四元组（`D(λ)` 的碰撞形式）。 -/
def diffCollSet (P : Polynomial ℤ) (A : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun z => subPDiff P z.1 = subPDiff P z.2)

/-- **`E₃`**（任务书定义）：`#{(e,f,g,h) ∈ A⁴ : P(e)+P(f) = P(g)+P(h)}`。 -/
def E3 (P : Polynomial ℤ) (A : Finset ℕ) : ℕ := (sumCollSet P A).card

/-- **和**纤维：`r₂(t) = #{(a,b) ∈ A² : P(a)+P(b) = t}`。 -/
def r2 (P : Polynomial ℤ) (A : Finset ℕ) (t : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p => ppSum P p = t)).card

/-- **差**纤维：`D(λ) = #{(a,b) ∈ A² : P(a)−P(b) = λ}`（即 `subPDiff` 的纤维）。 -/
def Dpair (P : Polynomial ℤ) (A : Finset ℕ) (l : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p => subPDiff P p = l)).card

/-! ### 和纤维与差纤维的显式双射 -/

/-- 反射换位 `(a,b,c,d) ↦ (a,d,c,b)`，写成点对即 `((a,b),(c,d)) ↦ ((a,d),(c,b))`。 -/
def e3swap (z : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((z.1.1, z.2.2), (z.2.1, z.1.2))

/-- `e3swap` 是对合，特别地是双射。 -/
lemma e3swap_invol (z : (ℕ × ℕ) × (ℕ × ℕ)) : e3swap (e3swap z) = z := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := z
  rfl

lemma e3swap_mem {A : Finset ℕ} {z : (ℕ × ℕ) × (ℕ × ℕ)}
    (hz : z ∈ (A ×ˢ A) ×ˢ (A ×ˢ A)) : e3swap z ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := z
  simp only [e3swap, Finset.mem_product] at hz ⊢
  exact ⟨⟨hz.1.1, hz.2.2⟩, ⟨hz.2.1, hz.1.2⟩⟩

/-- **和 ⟹ 差**：`P(a)+P(b) = P(c)+P(d) ⟹ P(a)−P(d) = P(c)−P(b)`。 -/
lemma e3swap_sum_to_diff (P : Polynomial ℤ) (z : (ℕ × ℕ) × (ℕ × ℕ))
    (h : ppSum P z.1 = ppSum P z.2) :
    subPDiff P (e3swap z).1 = subPDiff P (e3swap z).2 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := z
  simp only [e3swap, ppSum, subPDiff] at h ⊢
  linarith

/-- **差 ⟹ 和**：`P(a)−P(b) = P(c)−P(d) ⟹ P(a)+P(d) = P(c)+P(b)`。 -/
lemma e3swap_diff_to_sum (P : Polynomial ℤ) (z : (ℕ × ℕ) × (ℕ × ℕ))
    (h : subPDiff P z.1 = subPDiff P z.2) :
    ppSum P (e3swap z).1 = ppSum P (e3swap z).2 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := z
  simp only [e3swap, ppSum, subPDiff] at h ⊢
  linarith

/-! ### 两种纤维分解 -/

/-- **和侧分解**：`E₃ = Σ_t r₂(t)²`（碰撞平方和，对点对集合 `A²` 直接实例化）。 -/
theorem E3_eq_sum_r2_sq (P : Polynomial ℤ) (A : Finset ℕ) :
    E3 P A = ∑ t ∈ (A ×ˢ A).image (ppSum P), (r2 P A t) ^ 2 := by
  simp only [E3, sumCollSet, r2]
  exact collisionCard_eq_sum_fiber_sq (A ×ˢ A) (ppSum P)

/-- **差侧分解**：`#{P-差碰撞} = Σ_λ D(λ)²`。 -/
theorem diffCollSet_card_eq_sum_Dpair_sq (P : Polynomial ℤ) (A : Finset ℕ) :
    (diffCollSet P A).card = ∑ l ∈ (A ×ˢ A).image (subPDiff P), (Dpair P A l) ^ 2 := by
  simp only [diffCollSet, Dpair]
  exact collisionCard_eq_sum_fiber_sq (A ×ˢ A) (subPDiff P)

/-- **关键恒等式**：`E₃ = Σ_λ D(λ)²`。

和纤维与差纤维是不同的量，但两个平方和相等：`e3swap` 把和碰撞集双射到差碰撞集。 -/
theorem E3_eq_sum_Dpair_sq (P : Polynomial ℤ) (A : Finset ℕ) :
    E3 P A = ∑ l ∈ (A ×ˢ A).image (subPDiff P), (Dpair P A l) ^ 2 := by
  classical
  rw [E3, ← diffCollSet_card_eq_sum_Dpair_sq]
  refine Finset.card_bij (fun z _ => e3swap z) ?_ ?_ ?_
  · intro z hz
    simp only [sumCollSet, diffCollSet, Finset.mem_filter] at hz ⊢
    exact ⟨e3swap_mem hz.1, e3swap_sum_to_diff P z hz.2⟩
  · intro z hz z' hz' heq
    have h2 : e3swap (e3swap z) = e3swap (e3swap z') := by rw [heq]
    rwa [e3swap_invol, e3swap_invol] at h2
  · intro w hw
    simp only [diffCollSet, Finset.mem_filter] at hw
    exact ⟨e3swap w, by
      simp only [sumCollSet, Finset.mem_filter]
      exact ⟨e3swap_mem hw.1, e3swap_diff_to_sum P w hw.2⟩, e3swap_invol w⟩

/-! ### 与 §11 的接口：`E₃` 就是 `D(0)` -/

/-- **`E₃ = D(0)`**：`(e,f,g,h) ↦ ![e,f,g,h]` 把和碰撞集双射到 `Dset 0`。 -/
theorem E3_eq_Dcard_zero (P : Polynomial ℤ) (A : Finset ℕ) : E3 P A = Dcard P A 0 := by
  classical
  simp only [E3, sumCollSet, Dcard, Dset]
  refine Finset.card_bij (fun z _ => ![z.1.1, z.1.2, z.2.1, z.2.2]) ?_ ?_ ?_
  · intro z hz
    obtain ⟨⟨e, f⟩, ⟨g, h⟩⟩ := z
    obtain ⟨hzP, hc⟩ := Finset.mem_filter.mp hz
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hzP
    obtain ⟨he, hf⟩ := Finset.mem_product.mp h1
    obtain ⟨hg, hh⟩ := Finset.mem_product.mp h2
    refine Finset.mem_filter.mpr ⟨mem_tupleSet.mpr ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [he, hf, hg, hh]
    · have hval : Pdiff P ![e, f, g, h]
          = (P.eval ((e : ℕ) : ℤ) + P.eval ((f : ℕ) : ℤ))
            - (P.eval ((g : ℕ) : ℤ) + P.eval ((h : ℕ) : ℤ)) := by simp [Pdiff]
      rw [hval]
      simp only [ppSum] at hc
      linarith
  · intro z hz z' hz' heq
    obtain ⟨⟨e, f⟩, ⟨g, h⟩⟩ := z
    obtain ⟨⟨e', f'⟩, ⟨g', h'⟩⟩ := z'
    have h0 : e = e' := by simpa using congrFun heq (0 : Fin 4)
    have h1 : f = f' := by simpa using congrFun heq (1 : Fin 4)
    have h2 : g = g' := by simpa using congrFun heq (2 : Fin 4)
    have h3 : h = h' := by simpa using congrFun heq (3 : Fin 4)
    rw [h0, h1, h2, h3]
  · intro u hu
    obtain ⟨hT, hP⟩ := Finset.mem_filter.mp hu
    have hm : ∀ i : Fin 4, u i ∈ A := mem_tupleSet.mp hT
    refine ⟨((u 0, u 1), (u 2, u 3)), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hm 0, hm 1⟩,
          Finset.mem_product.mpr ⟨hm 2, hm 3⟩⟩
      · simp only [ppSum, Pdiff] at hP ⊢
        linarith
    · funext i
      fin_cases i <;> rfl

/-! ### 主定理 -/

/-- **三次加性能量界**（任务书逐字形式）：
对任意三次整系数 `P`、任意 `η > 0`，存在常数 `C = C(P,η) > 0`，使得
`M ≥ 2`、`A ⊆ Icc 1 M` 时 `E₃(P,A) ≤ C·M^η·|A|²`。无条件。 -/
theorem E3_le_rpow (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      (E3 P A : ℝ) ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := Dcard_zero_le_rpow P hdeg (δ := η) hη
  exact ⟨C, hC0, fun M hM A hA => by
    rw [E3_eq_Dcard_zero]
    exact hC M hM A hA⟩

/-- 同一结论的 `∀ η` 外形（供与任务书逐字比对）。 -/
theorem E3_le_rpow_forall (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
        (E3 P A : ℝ) ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 2 :=
  fun η hη => E3_le_rpow P hdeg hη

/-! ### 依赖审计 -/

#print axioms E3_eq_sum_r2_sq
#print axioms E3_eq_sum_Dpair_sq
#print axioms E3_eq_Dcard_zero
#print axioms E3_le_rpow
#print axioms E3_le_rpow_forall

#print axioms E3_le_rpow
#check E3_le_rpow
#check E3_le_rpow_forall
#check E3_eq_sum_Dpair_sq

end E4Doubling


/-! # 桥接：两种 `E₃` 表示给出同一个基数

`QDS6Root.QDS3.E3` 把四元组看成函数 `Fin 4 → ℕ`（取自 `quadSet A = Fintype.piFinset`），
`E4Doubling.E3` 把四元组看成嵌套点对（取自 `(A ×ˢ A) ×ˢ (A ×ˢ A)`）。
显式双射：`fwd u = ((u 0, u 1), (u 2, u 3))`，逆为 `bwd z = ![z.1.1, z.1.2, z.2.1, z.2.2]`。
-/

namespace E3Bridge

open Finset

open scoped Pointwise

/-- 正向映射 `u ↦ ((u 0, u 1), (u 2, u 3))`：函数表示 ⟶ 嵌套点对表示。 -/
def fwd (u : Fin 4 → ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := ((u 0, u 1), (u 2, u 3))

/-- 逆映射 `((a, b), (c, d)) ↦ ![a, b, c, d]`：嵌套点对表示 ⟶ 函数表示。 -/
def bwd (z : (ℕ × ℕ) × (ℕ × ℕ)) : Fin 4 → ℕ := ![z.1.1, z.1.2, z.2.1, z.2.2]

/-- 左逆：`bwd ∘ fwd = id`。 -/
lemma bwd_fwd (u : Fin 4 → ℕ) : bwd (fwd u) = u := by
  funext i
  fin_cases i <;> rfl

/-- 右逆：`fwd ∘ bwd = id`。 -/
lemma fwd_bwd (z : (ℕ × ℕ) × (ℕ × ℕ)) : fwd (bwd z) = z := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := z
  rfl

/-- `fwd` 是单射（它有左逆）。 -/
lemma fwd_injective : Function.Injective fwd := fun u v h => by
  rw [← bwd_fwd u, ← bwd_fwd v, h]

/-- `A⁴` 的分量刻画。 -/
lemma mem_quadSet {A : Finset ℕ} {u : Fin 4 → ℕ} :
    u ∈ QDS6Root.QDS3.quadSet A ↔ u 0 ∈ A ∧ u 1 ∈ A ∧ u 2 ∈ A ∧ u 3 ∈ A := by
  rw [QDS6Root.QDS3.quadSet, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3

/-- `fwd` 把 `A⁴`（函数版）送到 `(A ×ˢ A) ×ˢ (A ×ˢ A)`（点对版）。 -/
lemma fwd_mem_prod {A : Finset ℕ} {u : Fin 4 → ℕ} :
    fwd u ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) ↔ u ∈ QDS6Root.QDS3.quadSet A := by
  rw [mem_quadSet, Finset.mem_product, Finset.mem_product, Finset.mem_product]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨h0, h1⟩, h2, h3⟩

/-- 与 `QDS6Root.QDS3.E3` 的定义体逐字一致的过滤集。 -/
abbrev sumEqSet (P : Polynomial ℤ) (A : Finset ℕ) : Finset (Fin 4 → ℕ) :=
  (QDS6Root.QDS3.quadSet A).filter (fun u =>
    Polynomial.eval ((u 0 : ℕ) : ℤ) P + Polynomial.eval ((u 1 : ℕ) : ℤ) P
      = Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P)

/-- 两个和碰撞集在 `fwd` 下逐点对应。 -/
lemma fwd_mem_iff (P : Polynomial ℤ) (A : Finset ℕ) (u : Fin 4 → ℕ) :
    fwd u ∈ E4Doubling.sumCollSet P A ↔ u ∈ sumEqSet P A := by
  rw [E4Doubling.sumCollSet, sumEqSet, Finset.mem_filter, Finset.mem_filter, fwd_mem_prod]
  exact Iff.rfl

/-- 点对版的和碰撞集就是函数版和碰撞集在 `fwd` 下的像。 -/
lemma sumCollSet_eq_image (P : Polynomial ℤ) (A : Finset ℕ) :
    E4Doubling.sumCollSet P A = (sumEqSet P A).image fwd := by
  ext z
  constructor
  · intro hz
    refine Finset.mem_image.mpr ⟨bwd z, ?_, fwd_bwd z⟩
    rw [← fwd_bwd z] at hz
    exact (fwd_mem_iff P A (bwd z)).mp hz
  · intro hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    exact (fwd_mem_iff P A u).mpr hu

/-- **两种表示的 `E₃` 相等**。 -/
theorem E3_QDS3_eq_E4Doubling (P : Polynomial ℤ) (A : Finset ℕ) :
    QDS6Root.QDS3.E3 P A = E4Doubling.E3 P A := by
  have h1 : QDS6Root.QDS3.E3 P A = (sumEqSet P A).card := rfl
  have h2 : E4Doubling.E3 P A = (sumEqSet P A).card := by
    rw [show E4Doubling.E3 P A = (E4Doubling.sumCollSet P A).card from rfl,
      sumCollSet_eq_image, Finset.card_image_of_injective _ fwd_injective]
  rw [h1, h2]

/-- 桥接的直接产物：`E4Doubling` 侧的多项式界就是 `E3Hyp`。 -/
theorem E3Hyp_of_E4Doubling (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    ∀ (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
      A ⊆ Finset.Icc 1 M →
        ((QDS6Root.QDS3.E3 P A : ℝ) ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 2)) := by
  intro η hη
  obtain ⟨C, hCpos, hC⟩ := E4Doubling.E3_le_rpow P hdeg hη
  refine ⟨C, hCpos, fun M hM A hA => ?_⟩
  rw [E3_QDS3_eq_E4Doubling]
  exact hC M hM A hA

end E3Bridge

/-! # 定理 (1)：无条件版本 -/

/-- **定理 (1) 的无条件机器验证版本**：不再需要 `E3Hyp`，`E3Hyp` 由
`E4Doubling.E3_le_rpow`（`v3/e3/E3Main.lean`，无条件）经 `E3Bridge.E3_QDS3_eq_E4Doubling`
搬运而来。 -/
theorem E4_le_of_diffLayer_unconditional (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    ∀ (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
      A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
        ((_root_.B1.E4set P A).card : ℝ)
          ≤ C * (M : ℝ) ^ ε
              * ((1 + (U.card : ℝ)) * ((A.card : ℝ) ^ 4) + ((_root_.DiffLayer.dU A U : ℝ) ^ 3)) :=
  E4_le_of_diffLayer_final P hdeg (E3Bridge.E3Hyp_of_E4Doubling P hdeg)

/-! # 依赖审计 -/

#check @E4_le_of_diffLayer_unconditional
#check @E3Bridge.E3_QDS3_eq_E4Doubling
#check @E3Bridge.E3Hyp_of_E4Doubling
#print axioms E3Bridge.E3_QDS3_eq_E4Doubling
#print axioms E3Bridge.E3Hyp_of_E4Doubling
#print axioms E4_le_of_diffLayer_unconditional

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

import Mathlib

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

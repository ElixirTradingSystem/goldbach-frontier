/-
B1W2：B1 上界（B1avg 的平均上界）的有限加权和形式化。

分层（沿用 `v3/b1/`、`v3/b1w/` 的体例：每个文件只 `import Mathlib`、自包含、
把前面各层的全部内容原样带上，因此每个文件都能单独 `lake env lean` 通过）：

* 层 1 `B1W2_Mu`      —— 加权恒等式（`prod_moment` 等）＋ 槽位核心 ＋ `abs_mu_le`；
* 层 2 `B1W2_Expand8` —— 8 重和求和装配（`Σ_c |mu c| ≤ 8^8 Σ_{#V≤4} p^{#V}`）；
* 层 3 `B1W2_Mean`    —— `‖Tξ‖⁸` 的相位展开 ＋ 均值项 ＋ A1 接口；
* 层 4 `B1W2_Assemble`—— `ρ_j ≤ p^j` 与最终装配。

所有"期望"都是 `Finset.sum`，所有"概率"都是有限权重，完全不触碰测度论。
-/

import Mathlib

namespace B1W

open Finset

noncomputable section

/-! ## §1.1 定义 -/

/-- 有限权重：`wgt p q N B = p^{#B} · q^{N-#B}`。 -/
def wgt (p q : ℝ) (N : ℕ) (B : Finset ℕ) : ℝ := p ^ B.card * q ^ (N - B.card)

/-- 中心化指示变量：`xi p x B = 1_B(x) - p`。 -/
def xi (p : ℝ) (x : ℕ) (B : Finset ℕ) : ℝ := (if x ∈ B then (1 : ℝ) else 0) - p

@[simp] lemma xi_notMem {p : ℝ} {x : ℕ} {B : Finset ℕ} (h : x ∉ B) : xi p x B = -p := by
  simp [xi, h]

@[simp] lemma xi_mem {p : ℝ} {x : ℕ} {B : Finset ℕ} (h : x ∈ B) : xi p x B = 1 - p := by
  simp [xi, h]

@[simp] lemma xi_insert_self (p : ℝ) (x : ℕ) (B : Finset ℕ) : xi p x (insert x B) = 1 - p := by
  simp [xi]

lemma xi_insert_of_ne {p : ℝ} {x y : ℕ} (h : y ≠ x) (B : Finset ℕ) :
    xi p y (insert x B) = xi p y B := by
  have hmem : (y ∈ insert x B) ↔ (y ∈ B) := by
    rw [Finset.mem_insert]
    exact ⟨fun h' => h'.resolve_left h, fun h' => Or.inr h'⟩
  simp only [xi]
  simp only [hmem]

/-- `x ∉ S` 与 `B ⊆ S` 推出 `x ∉ B`。 -/
lemma notMem_of_subset {x : ℕ} {B S : Finset ℕ} (hB : B ⊆ S) (hx : x ∉ S) : x ∉ B :=
  fun h => hx (hB h)

/-- 纯代数整理。 -/
lemma prod_moment_alg (w q p A C P : ℝ) :
    w * (q * (A * P) + p * (C * P)) = (q * A + p * C) * (w * P) := by ring

/-! ## §1.2 归一化：二项式定理的 `Finset` 版 -/

lemma powerset_insert_disjoint {S : Finset ℕ} {x : ℕ} (hx : x ∉ S) :
    Disjoint S.powerset (S.powerset.image (insert x)) := by
  rw [Finset.disjoint_left]
  intro B hB hB'
  rw [Finset.mem_powerset] at hB
  rw [Finset.mem_image] at hB'
  obtain ⟨B', _, hEq⟩ := hB'
  rw [← hEq] at hB
  exact hx (hB (Finset.mem_insert_self x B'))

lemma powerset_insert_injOn {S : Finset ℕ} {x : ℕ} (hx : x ∉ S) :
    Set.InjOn (insert x) (S.powerset : Set (Finset ℕ)) := by
  intro B hB C hC hBC
  simp only [Finset.mem_coe, Finset.mem_powerset] at hB hC
  have hBx : x ∉ B := notMem_of_subset hB hx
  have hCx : x ∉ C := notMem_of_subset hC hx
  have h2 : (insert x B).erase x = (insert x C).erase x := by rw [hBC]
  rwa [Finset.erase_insert hBx, Finset.erase_insert hCx] at h2

/-- **归一化恒等式（一般 `p q`）**：`Σ_{B ⊆ S} p^{#B} q^{#S-#B} = (p+q)^{#S}`。 -/
theorem sum_wgt_powerset (p q : ℝ) (S : Finset ℕ) :
    ∑ B ∈ S.powerset, wgt p q S.card B = (p + q) ^ S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp [wgt]
  | insert x S' hx ih =>
      have hcard : (insert x S').card = S'.card + 1 := Finset.card_insert_of_notMem hx
      have h1 : ∀ B ∈ S'.powerset,
          wgt p q (insert x S').card B = q * wgt p q S'.card B := by
        intro B hB
        rw [Finset.mem_powerset] at hB
        have hle : B.card ≤ S'.card := Finset.card_le_card hB
        unfold wgt
        rw [hcard, show S'.card + 1 - B.card = (S'.card - B.card) + 1 from by omega, pow_succ]
        ring
      have h2 : ∀ B ∈ S'.powerset,
          wgt p q (insert x S').card (insert x B) = p * wgt p q S'.card B := by
        intro B hB
        rw [Finset.mem_powerset] at hB
        have hxB : x ∉ B := notMem_of_subset hB hx
        have hBcard : (insert x B).card = B.card + 1 := Finset.card_insert_of_notMem hxB
        unfold wgt
        rw [hcard, hBcard, show S'.card + 1 - (B.card + 1) = S'.card - B.card from by omega,
          pow_succ]
        ring
      have hfirst : ∑ B ∈ S'.powerset, wgt p q (insert x S').card B
          = ∑ B ∈ S'.powerset, q * wgt p q S'.card B := Finset.sum_congr rfl h1
      have himg : ∑ B ∈ S'.powerset.image (insert x), wgt p q (insert x S').card B
          = ∑ B' ∈ S'.powerset, p * wgt p q S'.card B' := by
        rw [Finset.sum_image (powerset_insert_injOn hx)]
        exact Finset.sum_congr rfl h2
      rw [Finset.powerset_insert, Finset.sum_union (powerset_insert_disjoint hx),
        hfirst, himg, ← Finset.sum_add_distrib]
      have hstep : ∀ B ∈ S'.powerset,
          q * wgt p q S'.card B + p * wgt p q S'.card B
            = (p + q) * wgt p q S'.card B := by
        intro B _
        ring
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih, hcard, pow_succ]
      ring

/-- **恒等式 1（归一，`q = 1-p`）**：`Σ_{B ⊆ S} wgt p (1-p) #S B = 1`。 -/
theorem sum_wgt_one (p : ℝ) (S : Finset ℕ) :
    ∑ B ∈ S.powerset, wgt p (1 - p) S.card B = 1 := by
  rw [sum_wgt_powerset]
  have h : p + (1 - p) = (1 : ℝ) := by ring
  rw [h, one_pow]

/-! ## §1.3 剥坐标递推（"对每个 `x` 分离求和"） -/

/-- **剥坐标递推**：把 `x` 从 `S` 中剥出，`B ⊆ insert x S` 分成 `B` 与 `insert x B` 两支。 -/
theorem sum_wgt_insert (p q : ℝ) {S : Finset ℕ} {x : ℕ} (hx : x ∉ S) (φ : Finset ℕ → ℝ) :
    ∑ B ∈ (insert x S).powerset, wgt p q (insert x S).card B * φ B
      = ∑ B' ∈ S.powerset, wgt p q S.card B' * (q * φ B' + p * φ (insert x B')) := by
  classical
  have hcard : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hx
  have h1 : ∀ B ∈ S.powerset,
      wgt p q (insert x S).card B = q * wgt p q S.card B := by
    intro B hB
    rw [Finset.mem_powerset] at hB
    unfold wgt
    rw [hcard, show S.card + 1 - B.card = (S.card - B.card) + 1 from by
      have := Finset.card_le_card hB; omega, pow_succ]
    ring
  have h2 : ∀ B ∈ S.powerset,
      wgt p q (insert x S).card (insert x B) = p * wgt p q S.card B := by
    intro B hB
    rw [Finset.mem_powerset] at hB
    have hxB : x ∉ B := notMem_of_subset hB hx
    have hBcard : (insert x B).card = B.card + 1 := Finset.card_insert_of_notMem hxB
    unfold wgt
    rw [hcard, hBcard, show S.card + 1 - (B.card + 1) = S.card - B.card from by omega, pow_succ]
    ring
  have hmain : ∑ B ∈ S.powerset, wgt p q (insert x S).card B * φ B
      = ∑ B' ∈ S.powerset, q * (wgt p q S.card B' * φ B') := by
    rw [Finset.sum_congr rfl (fun B hB => by rw [h1 B hB])]
    refine Finset.sum_congr rfl ?_
    intro B _
    ring
  have himg : ∑ B ∈ S.powerset.image (insert x), wgt p q (insert x S).card B * φ B
      = ∑ B' ∈ S.powerset, p * (wgt p q S.card B' * φ (insert x B')) := by
    rw [Finset.sum_image (powerset_insert_injOn hx)]
    refine Finset.sum_congr rfl ?_
    intro B' hB'
    rw [h2 B' hB']
    ring
  rw [Finset.powerset_insert, Finset.sum_union (powerset_insert_disjoint hx), hmain, himg,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro B' _
  ring

/-! ## §1.4 乘积矩恒等式（恒等式 1–4 的统一形式） -/

/-- 剥坐标 + 乘积结构：一次剥净 `x`，得 `c(m x)` 因子乘回。 -/
theorem prod_moment_step (p q : ℝ) {S T : Finset ℕ} {x : ℕ} (hxS : x ∉ S) (hxT : x ∉ T)
    (m : ℕ → ℕ) :
    ∑ B ∈ (insert x S).powerset,
        wgt p q (insert x S).card B * ∏ z ∈ insert x T, xi p z B ^ (m z)
      = (q * (-p) ^ (m x) + p * (1 - p) ^ (m x))
        * ∑ B' ∈ S.powerset, wgt p q S.card B' * ∏ z ∈ T, xi p z B' ^ (m z) := by
  classical
  rw [sum_wgt_insert (p := p) (q := q) (S := S) (x := x) hxS
    (fun B => ∏ z ∈ insert x T, xi p z B ^ (m z))]
  have h1 : ∀ B' : Finset ℕ, (∏ z ∈ insert x T, xi p z B' ^ (m z))
      = xi p x B' ^ (m x) * ∏ z ∈ T, xi p z B' ^ (m z) := by
    intro B'
    rw [Finset.prod_insert hxT]
  have h2 : ∀ B' : Finset ℕ, (∏ z ∈ T, xi p z (insert x B') ^ (m z))
      = ∏ z ∈ T, xi p z B' ^ (m z) := by
    intro B'
    exact Finset.prod_congr rfl (fun z hz => by
      rw [xi_insert_of_ne (show z ≠ x from by rintro rfl; exact hxT hz)])
  have h3 : ∀ B' : Finset ℕ, xi p x (insert x B') = 1 - p := fun B' => xi_insert_self p x B'
  simp only [h1, h2, h3]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro B' hB'
  rw [Finset.mem_powerset] at hB'
  have hxB' : x ∉ B' := notMem_of_subset hB' hxS
  rw [xi_notMem hxB', prod_moment_alg]

/-- **乘积矩恒等式**：对 `T ⊆ S` 与重数 `m`，
`Σ_{B ⊆ S} p^{#B} q^{#S-#B} Π_{x∈T} ξ_x(B)^{m x} = (p+q)^{#S-#T} Π_{x∈T}(q(-p)^{m x} + p q^{m x})`。

取 `p+q = 1` 即得：
* `T = ∅` ⟹ 恒等式 1（归一）；
* `m x = 1` 的单项 ⟹ 恒等式 2（零均值）与恒等式 4（独立性）；
* `m x = 2` 的单项 ⟹ `p(1-p) = pq`（恒等式 3）。
-/
theorem prod_moment (p q : ℝ) (hpq : p + q = 1) :
    ∀ (T : Finset ℕ) (S : Finset ℕ), T ⊆ S → ∀ m : ℕ → ℕ,
      ∑ B ∈ S.powerset, wgt p q S.card B * ∏ x ∈ T, xi p x B ^ (m x)
        = (p + q) ^ (S.card - T.card) * ∏ x ∈ T, (q * (-p) ^ (m x) + p * q ^ (m x)) := by
  intro T
  induction T using Finset.induction with
  | empty =>
      intro S _ m
      have h1 : (∑ B ∈ S.powerset, wgt p q S.card B * ∏ x ∈ (∅ : Finset ℕ), xi p x B ^ (m x))
          = ∑ B ∈ S.powerset, wgt p q S.card B :=
        Finset.sum_congr rfl (fun B _ => by rw [Finset.prod_empty, mul_one])
      rw [h1, sum_wgt_powerset]
      simp
  | insert y T' hy ih =>
      intro S hS m
      have hyS : y ∈ S := hS (Finset.mem_insert_self y T')
      have hT'S : T' ⊆ S := fun z hz => hS (Finset.mem_insert_of_mem hz)
      have hyS' : y ∉ S.erase y := Finset.notMem_erase y S
      have hSins : insert y (S.erase y) = S := Finset.insert_erase hyS
      have hT'S' : T' ⊆ S.erase y := by
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun h => hy (h ▸ hz), hT'S hz⟩
      have hq : q = 1 - p := by linarith
      rw [← hSins]
      rw [prod_moment_step (p := p) (q := q) (S := S.erase y) (T := T') (x := y) hyS' hy m]
      rw [show q * (-p) ^ (m y) + p * (1 - p) ^ (m y)
            = q * (-p) ^ (m y) + p * q ^ (m y) from by rw [hq]]
      rw [ih (S.erase y) hT'S' m, Finset.prod_insert hy]
      have hcardS : (insert y (S.erase y)).card = (S.erase y).card + 1 :=
        Finset.card_insert_of_notMem hyS'
      have hcardT : (insert y T').card = T'.card + 1 := Finset.card_insert_of_notMem hy
      rw [hcardS, hcardT,
        show (S.erase y).card + 1 - (T'.card + 1) = (S.erase y).card - T'.card from by omega]
      simp only [hpq, one_pow, one_mul, mul_one]
      try ring

/-! ## §1.5 恒等式 1–4 的显式形式 -/

/-- **恒等式 1（归一，显式）**：`Σ_{B ⊆ S} wgt p q #S B = 1`。 -/
theorem moment_one_weight {p q : ℝ} (hpq : p + q = 1) (S : Finset ℕ) :
    ∑ B ∈ S.powerset, wgt p q S.card B = 1 := by
  have := prod_moment p q hpq ∅ S (by simp) (fun _ => 0)
  simpa [hpq] using this

/-- **恒等式 2（零均值）**：`x ∈ S` 时 `Σ_B wgt B · ξ_x(B) = 0`。 -/
theorem moment_zero_mean {p q : ℝ} (hpq : p + q = 1) {S : Finset ℕ} (x : ℕ) (hx : x ∈ S) :
    ∑ B ∈ S.powerset, wgt p q S.card B * xi p x B = 0 := by
  classical
  have hsingle : ({x} : Finset ℕ) ⊆ S := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    exact hz ▸ hx
  have hmain := prod_moment p q hpq ({x} : Finset ℕ) S hsingle
    (fun y => if y = x then 1 else 0)
  have hL : ∀ B : Finset ℕ,
      (∏ y ∈ ({x} : Finset ℕ), xi p y B ^ (if y = x then 1 else 0)) = xi p x B := by
    intro B
    rw [Finset.prod_singleton]
    simp
  have hR : (∏ y ∈ ({x} : Finset ℕ),
      (q * (-p) ^ (if y = x then 1 else 0) + p * q ^ (if y = x then 1 else 0))) = 0 := by
    rw [Finset.prod_singleton]
    simp
    ring
  simp only [hL, hR, Finset.card_singleton, hpq, one_pow, one_mul, mul_one] at hmain
  exact hmain

/-- **恒等式 3（二阶矩）**：`x ∈ S` 时 `Σ_B wgt B · ξ_x(B)² = p·q = p(1-p)`。 -/
theorem moment_second {p q : ℝ} (hpq : p + q = 1) {S : Finset ℕ} (x : ℕ) (hx : x ∈ S) :
    ∑ B ∈ S.powerset, wgt p q S.card B * xi p x B ^ 2 = p * q := by
  classical
  have hsingle : ({x} : Finset ℕ) ⊆ S := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    exact hz ▸ hx
  have hmain := prod_moment p q hpq ({x} : Finset ℕ) S hsingle
    (fun y => if y = x then 2 else 0)
  have hL : ∀ B : Finset ℕ,
      (∏ y ∈ ({x} : Finset ℕ), xi p y B ^ (if y = x then 2 else 0)) = xi p x B ^ 2 := by
    intro B
    rw [Finset.prod_singleton]
    simp
  have hR : (∏ y ∈ ({x} : Finset ℕ),
      (q * (-p) ^ (if y = x then 2 else 0) + p * q ^ (if y = x then 2 else 0))) = p * q := by
    rw [Finset.prod_singleton]
    simp
    have hq : q = 1 - p := by linarith
    rw [hq]; ring
  simp only [hL, hR, Finset.card_singleton, hpq, one_pow, one_mul, mul_one] at hmain
  exact hmain

/-- **恒等式 4（独立性）**：若 `T ⊆ S` 上某个 `x` 的重数为 `1`，则乘积矩为 `0`。 -/
theorem moment_indep {p q : ℝ} (hpq : p + q = 1) {S T : Finset ℕ} (hTS : T ⊆ S)
    (m : ℕ → ℕ) (x : ℕ) (hxT : x ∈ T) (hx1 : m x = 1) :
    ∑ B ∈ S.powerset, wgt p q S.card B * ∏ y ∈ T, xi p y B ^ (m y) = 0 := by
  classical
  rw [prod_moment p q hpq T S hTS m, hpq, one_pow, one_mul]
  refine Finset.prod_eq_zero_iff.mpr ⟨x, hxT, ?_⟩
  rw [hx1]
  ring

/-- **存活项界（恒等式 4 的定量版）**：若 `T` 上每个重数都 `≥ 2`，则乘积矩模长 `≤ p^{#T}`。 -/
theorem moment_survivor_bound {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S T : Finset ℕ} (hTS : T ⊆ S) (m : ℕ → ℕ) (hm : ∀ x ∈ T, 2 ≤ m x) :
    |∑ B ∈ S.powerset, wgt p q S.card B * ∏ y ∈ T, xi p y B ^ (m y)| ≤ p ^ T.card := by
  classical
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  rw [prod_moment p q hpq T S hTS m, hpq, one_pow, one_mul]
  have hterm : ∀ y ∈ T, |q * (-p) ^ (m y) + p * q ^ (m y)| ≤ p := by
    intro y hy
    have h2 : 2 ≤ m y := hm y hy
    have hpowy : p ^ (m y) ≤ p ^ 2 := pow_le_pow_of_le_one hp0 hp1 h2
    have hpowq : q ^ (m y) ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1 h2
    set X : ℝ := q * (-p) ^ (m y) with hX
    set Y : ℝ := p * q ^ (m y) with hY
    have hXa : |X| = q * p ^ (m y) := by
      rw [hX, abs_mul, abs_pow, abs_neg, abs_of_nonneg hp0, abs_of_nonneg hq0]
    have hYa : |Y| = p * q ^ (m y) := by
      rw [hY, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (pow_nonneg hq0 _)]
    have hXi : -(|X| + |Y|) ≤ X + Y := by
      have h1 := (abs_le.mp (le_refl |X|)).1
      have h2' := (abs_le.mp (le_refl |Y|)).1
      linarith
    have hXu : X + Y ≤ |X| + |Y| := by
      have h1 := (abs_le.mp (le_refl |X|)).2
      have h2' := (abs_le.mp (le_refl |Y|)).2
      linarith
    have htri : |X + Y| ≤ q * p ^ (m y) + p * q ^ (m y) := by
      have h0 := abs_le.mpr ⟨hXi, hXu⟩
      rwa [hXa, hYa] at h0
    have hb : q * p ^ (m y) + p * q ^ (m y) ≤ q * p ^ 2 + p * q ^ 2 := by
      have hh1 := mul_le_mul_of_nonneg_left hpowy hq0
      have hh2 := mul_le_mul_of_nonneg_left hpowq hp0
      linarith
    have hsum : q * p ^ 2 + p * q ^ 2 = p * q := by
      have hq' : q = 1 - p := by linarith
      rw [hq']; ring
    have hle : p * q ≤ p := by nlinarith
    linarith
  have hbound : ∀ (U : Finset ℕ), (∀ y ∈ U, |q * (-p) ^ (m y) + p * q ^ (m y)| ≤ p) →
      |∏ y ∈ U, (q * (-p) ^ (m y) + p * q ^ (m y))| ≤ p ^ U.card := by
    intro U hU
    induction U using Finset.induction with
    | empty => simp
    | insert a U' ha ih =>
        rw [Finset.prod_insert ha, abs_mul, Finset.card_insert_of_notMem ha, pow_succ']
        exact mul_le_mul (hU a (Finset.mem_insert_self a U'))
          (ih (fun y hy => hU y (Finset.mem_insert_of_mem hy))) (abs_nonneg _) hp0
  exact hbound T hterm

/-! ## §1.6 超集求和（"漂亮的恒等式"） -/

/-- **超集求和**：`U ⊆ S` 时 `Σ_{B ⊇ U, B ⊆ S} p^{#B} q^{#S-#B} = p^{#U} (p+q)^{#(S\U)}`。 -/
theorem sum_wgt_supset (p q : ℝ) (U : Finset ℕ) :
    ∀ S : Finset ℕ, U ⊆ S →
      ∑ B ∈ S.powerset, (if U ⊆ B then wgt p q S.card B else 0)
        = p ^ U.card * (p + q) ^ (S \ U).card := by
  classical
  induction U using Finset.induction with
  | empty =>
      intro S _
      rw [Finset.sdiff_empty, Finset.card_empty, pow_zero, one_mul]
      rw [show (∑ B ∈ S.powerset, (if (∅ : Finset ℕ) ⊆ B then wgt p q S.card B else 0))
            = ∑ B ∈ S.powerset, wgt p q S.card B from
        Finset.sum_congr rfl (fun B _ => by simp)]
      exact sum_wgt_powerset p q S
  | insert y U' hy ih =>
      intro S hS
      have hyS : y ∈ S := hS (Finset.mem_insert_self y U')
      have hU'S : U' ⊆ S := fun z hz => hS (Finset.mem_insert_of_mem hz)
      have hyS' : y ∉ S.erase y := Finset.notMem_erase y S
      have hSins : insert y (S.erase y) = S := Finset.insert_erase hyS
      have hU'S' : U' ⊆ S.erase y := by
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun h => hy (h ▸ hz), hU'S hz⟩
      rw [← hSins]
      have hstep : (∑ B ∈ (insert y (S.erase y)).powerset,
            (if insert y U' ⊆ B then wgt p q (insert y (S.erase y)).card B else 0))
          = ∑ B ∈ (insert y (S.erase y)).powerset,
              wgt p q (insert y (S.erase y)).card B
                * (if insert y U' ⊆ B then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro B _
        split_ifs with hh
        · rw [mul_one]
        · rw [mul_zero]
      rw [hstep]
      rw [sum_wgt_insert (p := p) (q := q) (S := S.erase y) (x := y) hyS'
        (fun B => if insert y U' ⊆ B then (1 : ℝ) else 0)]
      have hsub : ∀ B' : Finset ℕ, (insert y U' ⊆ insert y B') ↔ (U' ⊆ B') := by
        intro B'
        constructor
        · intro hcon z hz
          have h1 : z ∈ insert y B' := hcon (Finset.mem_insert_of_mem hz)
          rcases Finset.mem_insert.mp h1 with h | h
          · exact absurd h (fun he => hy (he ▸ hz))
          · exact h
        · intro hcon z hz
          rcases Finset.mem_insert.mp hz with h | h
          · exact h ▸ Finset.mem_insert_self y B'
          · exact Finset.mem_insert_of_mem (hcon h)
      have hpt : ∀ B' ∈ (S.erase y).powerset,
          wgt p q (S.erase y).card B'
              * (q * (if insert y U' ⊆ B' then (1 : ℝ) else 0)
                 + p * (if insert y U' ⊆ insert y B' then (1 : ℝ) else 0))
            = p * (if U' ⊆ B' then wgt p q (S.erase y).card B' else 0) := by
        intro B' hB'
        rw [Finset.mem_powerset] at hB'
        have hyB' : y ∉ B' := fun h => hyS' (hB' h)
        have hf1 : (if insert y U' ⊆ B' then (1 : ℝ) else 0) = 0 := by
          have hc : ¬ (insert y U' ⊆ B') :=
            fun hcon => hyB' (hcon (Finset.mem_insert_self y U'))
          rw [if_neg hc]
        have hf2 : (if insert y U' ⊆ insert y B' then (1 : ℝ) else 0)
            = (if U' ⊆ B' then (1 : ℝ) else 0) := by
          by_cases hc : U' ⊆ B'
          · rw [if_pos ((hsub B').mpr hc), if_pos hc]
          · rw [if_neg (fun hh => hc ((hsub B').mp hh)), if_neg hc]
        rw [hf1, hf2]
        split_ifs with hc <;> ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, ih (S.erase y) hU'S']
      have hcardU : (insert y U').card = U'.card + 1 := Finset.card_insert_of_notMem hy
      have hsd : insert y (S.erase y) \ insert y U' = S.erase y \ U' := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hz1, hz2⟩
          rcases hz1 with rfl | hz1
          · exact absurd (Or.inl rfl) hz2
          · exact ⟨hz1, fun h => hz2 (Or.inr h)⟩
        · rintro ⟨hz1, hz2⟩
          exact ⟨Or.inr hz1, fun h => by
            rcases h with rfl | h
            · exact hyS' hz1
            · exact hz2 h⟩
      rw [hcardU, hsd, pow_succ]
      ring

/-! ## §2 槽位核心（`Fin 8` 槽位；`abs_mu_le` 的廉价写法）

`B1W_Expand` 里的 `cRange := univ.image c` 一旦被 `prod_subset` 展开就会打满
heartbeats。这里的做法是：

1. **先把乘积留在整块 `S` 上**（`prod_xi_slots`，只用
   `Finset.prod_fiberwise_of_maps_to'`，与 `B1W` 一样开销极小）；
2. 再做一次 `Finset.prod_subset` 收缩到值域 `rngOf c`；
3. 收缩的待证式 `f v = 1` 由**独立小引理** `multOf_eq_zero_of_notMem` 直接给出，
   `image` 从不需要在主证明项里被展开；
4. 主结论先用 `mu8_eq_V`（单独陈述的 `lemma`）换成
   `moment_survivor_bound` 的形状，再 `exact`——避免 `whnf` 展开完整证明项。

这一节同时给出任务书 ① 的 `abs_mu_le`（`Fin 8`）与 ③ 所需的**双族**版本
（`x y : Fin 4 → ℕ`，来自 `‖Tξ‖⁸ = (normSq Tξ)⁴` 的 4+4 槽位分解）。
-/

/-- 槽位族 `x : Fin n → ℕ` 中取值 `v` 的重数。 -/
def multOf {n : ℕ} (x : Fin n → ℕ) (v : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => x i = v)).card

/-- 槽位族的值域。 -/
def rngOf {n : ℕ} (x : Fin n → ℕ) : Finset ℕ := (Finset.univ : Finset (Fin n)).image x

/-- 双族合起来的值域。 -/
def Vpair (x y : Fin 4 → ℕ) : Finset ℕ := rngOf x ∪ rngOf y

lemma multOf_eq_zero {n : ℕ} {x : Fin n → ℕ} {v : ℕ} (h : ∀ i, x i ≠ v) : multOf x v = 0 := by
  classical
  rw [multOf, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ he
  exact h i he

lemma multOf_eq_zero_of_notMem {n : ℕ} {x : Fin n → ℕ} {v : ℕ} (h : v ∉ rngOf x) :
    multOf x v = 0 :=
  multOf_eq_zero (fun _ he => h (he ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))

lemma multOf_eq_zero_of_notMem_union {x y : Fin 4 → ℕ} {v : ℕ} (h : v ∉ Vpair x y) :
    multOf x v + multOf y v = 0 := by
  rw [Vpair, Finset.mem_union, not_or] at h
  rw [multOf_eq_zero_of_notMem h.1, multOf_eq_zero_of_notMem h.2]

lemma rngOf_subset {n : ℕ} {x : Fin n → ℕ} {S : Finset ℕ} (hx : ∀ i, x i ∈ S) :
    rngOf x ⊆ S := by
  intro v hv
  rw [rngOf, Finset.mem_image] at hv
  obtain ⟨i, -, rfl⟩ := hv
  exact hx i

lemma Vpair_subset {S : Finset ℕ} {x y : Fin 4 → ℕ} (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    Vpair x y ⊆ S :=
  Finset.union_subset (rngOf_subset hx) (rngOf_subset hy)

/-- **槽位乘积按重数重排**（`Fin n` 版）：`Π_{i} ξ_{x i}(B) = Π_{v ∈ S} ξ_v(B)^{multOf x v}`。 -/
theorem prod_xi_slots {n : ℕ} (p : ℝ) (x : Fin n → ℕ) (B : Finset ℕ) {S : Finset ℕ}
    (hx : ∀ i, x i ∈ S) :
    ∏ i : Fin n, xi p (x i) B = ∏ v ∈ S, xi p v B ^ (multOf x v) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Fin n))) (t := S)
    (g := x) (f := fun v => xi p v B) (fun i _ => hx i)]
  refine Finset.prod_congr rfl ?_
  intro v _
  rw [Finset.prod_const]
  rfl

/-- **重数之和等于槽位数**。 -/
theorem sum_multOf {n : ℕ} {x : Fin n → ℕ} {S : Finset ℕ} (hx : ∀ i, x i ∈ S) :
    ∑ v ∈ S, multOf x v = n := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := S) (f := x) (fun i _ => hx i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- 槽位的取值落在自己的值域里。 -/
theorem mem_rngOf {n : ℕ} (x : Fin n → ℕ) (i : Fin n) : x i ∈ rngOf x :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- 把求和指标集从值域放大到超集（值域外重数为 `0`）。 -/
theorem sum_multOf_of_subset {n : ℕ} {x : Fin n → ℕ} {T : Finset ℕ} (hT : rngOf x ⊆ T) :
    ∑ v ∈ T, multOf x v = n := by
  classical
  have h1 : ∑ v ∈ rngOf x, multOf x v = n := sum_multOf (fun i => mem_rngOf x i)
  have h2 : ∑ v ∈ rngOf x, multOf x v = ∑ v ∈ T, multOf x v :=
    Finset.sum_subset hT (f := fun v => multOf x v)
      (fun v _ hv => multOf_eq_zero_of_notMem hv)
  rw [← h2]
  exact h1

/-- 双族的重数总和为 `8`。 -/
theorem sum_mult_pair {x y : Fin 4 → ℕ} :
    ∑ v ∈ Vpair x y, (multOf x v + multOf y v) = 8 := by
  classical
  have h1 : ∑ v ∈ Vpair x y, multOf x v = 4 :=
    sum_multOf_of_subset (x := x) (T := Vpair x y)
      (by rw [Vpair]; exact Finset.subset_union_left)
  have h2 : ∑ v ∈ Vpair x y, multOf y v = 4 :=
    sum_multOf_of_subset (x := y) (T := Vpair x y)
      (by rw [Vpair]; exact Finset.subset_union_right)
  rw [Finset.sum_add_distrib, h1, h2]

/-- 双族乘积的合并形式：`(Πξ_x)·(Πξ_y) = Π_v ξ_v^{mult x v + mult y v}`。 -/
theorem prod_pair_eq {p : ℝ} {S : Finset ℕ} {x y : Fin 4 → ℕ} (hx : ∀ i, x i ∈ S)
    (hy : ∀ i, y i ∈ S) (B : Finset ℕ) :
    (∏ i : Fin 4, xi p (x i) B) * (∏ i : Fin 4, xi p (y i) B)
      = ∏ v ∈ S, xi p v B ^ (multOf x v + multOf y v) := by
  rw [prod_xi_slots p x B hx, prod_xi_slots p y B hy, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun v _ => by rw [pow_add])

/-- **双族槽位加权和**（来自 `‖Tξ‖⁸` 的 4+4 分解）。 -/
def muPair (p q : ℝ) (S : Finset ℕ) (x y : Fin 4 → ℕ) : ℝ :=
  ∑ B ∈ S.powerset, wgt p q S.card B * ((∏ i : Fin 4, xi p (x i) B) * (∏ i : Fin 4, xi p (y i) B))

/-- 把 `muPair` 的指标集收缩到值域 `Vpair`。 -/
theorem muPair_eq_V {p q : ℝ} {S : Finset ℕ} {x y : Fin 4 → ℕ} (hx : ∀ i, x i ∈ S)
    (hy : ∀ i, y i ∈ S) :
    muPair p q S x y
      = ∑ B ∈ S.powerset,
          wgt p q S.card B * ∏ v ∈ Vpair x y, xi p v B ^ (multOf x v + multOf y v) := by
  classical
  rw [muPair]
  refine Finset.sum_congr rfl ?_
  intro B _
  rw [prod_pair_eq hx hy B,
    ← Finset.prod_subset (Vpair_subset hx hy)
      (fun v _ hv => by rw [multOf_eq_zero_of_notMem_union hv, pow_zero])]

/-- **存活项界（双族）**：重数全 `≥ 2` 时模长 `≤ p^{#Vpair}`。 -/
theorem abs_muPair_le_surv {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset ℕ} {x y : Fin 4 → ℕ} (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S)
    (hsurv : ∀ v ∈ Vpair x y, 2 ≤ multOf x v + multOf y v) :
    |muPair p q S x y| ≤ p ^ (Vpair x y).card := by
  rw [muPair_eq_V hx hy]
  exact moment_survivor_bound hpq hp0 hp1 (Vpair_subset hx hy)
    (fun v => multOf x v + multOf y v) hsurv

/-- **消去（双族）**：某个取值重数为 `1` ⟹ 加权和为 `0`。 -/
theorem muPair_eq_zero_of_one {p q : ℝ} (hpq : p + q = 1) {S : Finset ℕ} {x y : Fin 4 → ℕ}
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) {v : ℕ} (hv : v ∈ Vpair x y)
    (hv1 : multOf x v + multOf y v = 1) : muPair p q S x y = 0 := by
  rw [muPair_eq_V hx hy]
  exact moment_indep hpq (Vpair_subset hx hy)
    (fun v => multOf x v + multOf y v) v hv hv1

/-- **存活 ⟹ 值域大小 `≤ 4`**（8 个槽位、每个取值至少两次）。 -/
theorem card_Vpair_le_four {S : Finset ℕ} {x y : Fin 4 → ℕ} (_hx : ∀ i, x i ∈ S)
    (_hy : ∀ i, y i ∈ S) (hsurv : ∀ v ∈ Vpair x y, 2 ≤ multOf x v + multOf y v) :
    (Vpair x y).card ≤ 4 := by
  classical
  have h2 : ∀ (u : Finset ℕ), (∀ v ∈ u, 2 ≤ multOf x v + multOf y v) →
      2 * u.card ≤ ∑ v ∈ u, (multOf x v + multOf y v) := by
    intro u hu
    induction u using Finset.induction with
    | empty => simp
    | insert a u' ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have h1 : 2 ≤ multOf x a + multOf y a := hu a (Finset.mem_insert_self a u')
        have h2' : 2 * u'.card ≤ ∑ v ∈ u', (multOf x v + multOf y v) :=
          ih (fun v hv => hu v (Finset.mem_insert_of_mem hv))
        linarith
  have h3 := h2 (Vpair x y) hsurv
  rw [sum_mult_pair] at h3
  omega

/-- **双族的存活界（无条件）**：`|muPair| ≤ p^{#Vpair} · 1_{#Vpair ≤ 4}`。

非存活项（某重数为 `1`）本身为 `0`，故该指示函数形式在两种情形下同时成立。 -/
theorem abs_muPair_le {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset ℕ} {x y : Fin 4 → ℕ} (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    |muPair p q S x y|
      ≤ p ^ (Vpair x y).card * (if (Vpair x y).card ≤ 4 then 1 else 0) := by
  classical
  have hposx : ∀ {v : ℕ}, v ∈ rngOf x → 0 < multOf x v := by
    intro v hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hv
    refine Finset.card_pos.mpr ⟨i, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i, hi⟩
  have hposy : ∀ {v : ℕ}, v ∈ rngOf y → 0 < multOf y v := by
    intro v hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hv
    refine Finset.card_pos.mpr ⟨i, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i, hi⟩
  by_cases hsurv : ∀ v ∈ Vpair x y, 2 ≤ multOf x v + multOf y v
  · have hc4 : (Vpair x y).card ≤ 4 := card_Vpair_le_four hx hy hsurv
    rw [if_pos hc4, mul_one]
    exact abs_muPair_le_surv hpq hp0 hp1 hx hy hsurv
  · push_neg at hsurv
    obtain ⟨v, hv, hvlt⟩ := hsurv
    have hpos : 0 < multOf x v + multOf y v := by
      rw [Vpair, Finset.mem_union] at hv
      rcases hv with hv | hv
      · have := hposx hv; omega
      · have := hposy hv; omega
    have hv1 : multOf x v + multOf y v = 1 := by omega
    rw [muPair_eq_zero_of_one hpq hx hy hv hv1, abs_zero]
    exact mul_nonneg (pow_nonneg hp0 _) (by split_ifs <;> norm_num)

/-! ### 任务书 ① 要求的单体（`Fin 8`）版本：`abs_mu_le` -/

/-- 8 槽位加权和（与 `B1W.mu` 相同）。 -/
def mu8 (p q : ℝ) (S : Finset ℕ) (c : Fin 8 → ℕ) : ℝ :=
  ∑ B ∈ S.powerset, wgt p q S.card B * ∏ i : Fin 8, xi p (c i) B

/-- **结论的单独陈述**：把 `mu8` 换成 `moment_survivor_bound` 的形状。
这一步单独成为 `lemma` 是 `abs_mu_le` 不再 `whnf` 超时的关键。 -/
theorem mu8_eq_V {p q : ℝ} {S : Finset ℕ} {c : Fin 8 → ℕ} (hc : ∀ i, c i ∈ S) :
    mu8 p q S c
      = ∑ B ∈ S.powerset, wgt p q S.card B * ∏ v ∈ rngOf c, xi p v B ^ (multOf c v) := by
  classical
  rw [mu8]
  refine Finset.sum_congr rfl ?_
  intro B _
  rw [prod_xi_slots p c B hc,
    ← Finset.prod_subset (rngOf_subset hc)
      (fun v _ hv => by rw [multOf_eq_zero_of_notMem hv, pow_zero])]

/-- **`abs_mu_le`（①，无条件成立）**：
`|Σ_{B ⊆ S} wgt B · Π_{i : Fin 8} ξ_{c i}(B)| ≤ p^{#(值域 c)}`。

做法（相对上一版失败的改动）：
1. 乘积先留在整块 `S` 上（`prod_xi_slots`，只用 `prod_fiberwise_of_maps_to'`）；
2. 收缩到值域只调用一次 `Finset.prod_subset`，其待证式 `f v = 1` 由独立小引理
   `multOf_eq_zero_of_notMem` 提供，`image` 不在主证明项里被展开；
3. 结论先经 `mu8_eq_V` 换成 `moment_survivor_bound` 的形状再 `exact`，
   不让 `whnf` 展开后者的完整证明项。 -/
theorem abs_mu_le {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset ℕ} {c : Fin 8 → ℕ} (hc : ∀ i, c i ∈ S) :
    |mu8 p q S c| ≤ p ^ (rngOf c).card := by
  classical
  have hposc : ∀ {v : ℕ}, v ∈ rngOf c → 0 < multOf c v := by
    intro v hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hv
    refine Finset.card_pos.mpr ⟨i, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i, hi⟩
  rw [mu8_eq_V hc]
  by_cases hsurv : ∀ v ∈ rngOf c, 2 ≤ multOf c v
  · exact moment_survivor_bound hpq hp0 hp1 (rngOf_subset hc) (multOf c) hsurv
  · push_neg at hsurv
    obtain ⟨v, hv, hvlt⟩ := hsurv
    have hpos : 0 < multOf c v := hposc hv
    have hv1 : multOf c v = 1 := by omega
    rw [moment_indep hpq (rngOf_subset hc) (multOf c) v hv hv1, abs_zero]
    exact pow_nonneg hp0 _

/-! ## §3 求和装配（任务书 ②）

目标：

```
Σ_{c : Fin 8 → S} |mu8 c|  ≤  8^8 · Σ_{j=1}^{4} (p·M)^j  ≤  4·8^8 · m^4     (m := p·M ≥ 1)
```

分解：

* `§3.1` 存活判据：重数全 `≥ 2` ⟹ 值域大小 `≤ 4`；某重数 `= 1` ⟹ 该项为 `0`。
* `§3.2` 逐项界 `|mu8 c| ≤ H8 p (值域 c)`，其中
  `H8 p V = if 1 ≤ #V ∧ #V ≤ 4 then p^{#V} else 0`。
  出现 `1 ≤ #V` 是因为 `Fin 8` 上的值域从不空：把 `j = 0` 那一项省掉之后，
  常数正好是任务书要的 `4` 而不是 `5`。
* `§3.3` 按值域 `V` 分纤维换序（`Finset.sum_fiberwise_of_maps_to'`），
  每条纤维的槽位个数 `≤ 8^8`（`count_fiber_le`）。
* `§3.4` 值域大小 `= j` 的子集个数 `= C(M,j) ≤ M^j`（`card_powersetCard` +
  `Nat.choose_le_pow`）。
* `§3.5` `Σ_{j=1}^{4} m^j ≤ 4 m^4`（`m ≥ 1`）。
-/

/-! ### §3.1 存活判据 -/

/-- `Fin 8` 槽位、每个槽位取值都落在 `S` 里的所有族。 -/
def pi8 (S : Finset ℕ) : Finset (Fin 8 → ℕ) := Fintype.piFinset (fun _ => S)

lemma mem_pi8 {S : Finset ℕ} {c : Fin 8 → ℕ} : c ∈ pi8 S ↔ ∀ i, c i ∈ S := by
  rw [pi8, Fintype.mem_piFinset]

/-- 值域非空（`Fin 8` 非空）。 -/
theorem rngOf_ne_empty (c : Fin 8 → ℕ) : 1 ≤ (rngOf c).card :=
  Finset.card_pos.mpr ⟨c 0, mem_rngOf c 0⟩

/-- **存活 ⟹ 值域大小 `≤ 4`**（8 个槽位、每个取值至少两次）。 -/
theorem card_rngOf_le_four {c : Fin 8 → ℕ} (h : ∀ v ∈ rngOf c, 2 ≤ multOf c v) :
    (rngOf c).card ≤ 4 := by
  classical
  have key : ∀ u : Finset ℕ, (∀ v ∈ u, 2 ≤ multOf c v) → 2 * u.card ≤ ∑ v ∈ u, multOf c v := by
    intro u hu
    induction u using Finset.induction with
    | empty => simp
    | insert a u' ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have h1 : 2 ≤ multOf c a := hu a (Finset.mem_insert_self a u')
        have h2' : 2 * u'.card ≤ ∑ v ∈ u', multOf c v :=
          ih (fun v hv => hu v (Finset.mem_insert_of_mem hv))
        linarith
  have hsum : ∑ v ∈ rngOf c, multOf c v = 8 := sum_multOf (fun i => mem_rngOf c i)
  have h3 := key (rngOf c) h
  rw [hsum] at h3
  omega

/-- **消去**：某取值重数为 `1` ⟹ `mu8 = 0`。 -/
theorem mu8_eq_zero_of_one {p q : ℝ} (hpq : p + q = 1) {S : Finset ℕ} {c : Fin 8 → ℕ}
    (hc : ∀ i, c i ∈ S) {v : ℕ} (hv : v ∈ rngOf c) (hv1 : multOf c v = 1) :
    mu8 p q S c = 0 := by
  rw [mu8_eq_V hc]
  exact moment_indep hpq (rngOf_subset hc) (multOf c) v hv hv1

/-! ### §3.2 逐项界 `|mu8 c| ≤ H8 p (值域 c)` -/

/-- 存活项的形状函数：`1 ≤ #V ≤ 4` 时取 `p^{#V}`，否则 `0`。 -/
def H8 (p : ℝ) (V : Finset ℕ) : ℝ := if 1 ≤ V.card ∧ V.card ≤ 4 then p ^ V.card else 0

lemma H8_nonneg {p : ℝ} (hp0 : 0 ≤ p) (V : Finset ℕ) : 0 ≤ H8 p V := by
  rw [H8]
  split_ifs with h
  · exact pow_nonneg hp0 _
  · exact le_refl 0

/-- **逐项界**：`|mu8 c| ≤ H8 p (值域 c)`。 -/
theorem abs_mu8_le_H8 {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset ℕ} {c : Fin 8 → ℕ} (hc : ∀ i, c i ∈ S) :
    |mu8 p q S c| ≤ H8 p (rngOf c) := by
  classical
  have hne : 1 ≤ (rngOf c).card := rngOf_ne_empty c
  have hind : |mu8 p q S c|
      ≤ p ^ (rngOf c).card * (if (rngOf c).card ≤ 4 then 1 else 0) := by
    by_cases hsurv : ∀ v ∈ rngOf c, 2 ≤ multOf c v
    · have hc4 : (rngOf c).card ≤ 4 := card_rngOf_le_four hsurv
      rw [if_pos hc4, mul_one]
      exact abs_mu_le hpq hp0 hp1 hc
    · push_neg at hsurv
      obtain ⟨v, hv, hvlt⟩ := hsurv
      have hpos : 0 < multOf c v := by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hv
        refine Finset.card_pos.mpr ⟨i, ?_⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ i, hi⟩
      have hv1 : multOf c v = 1 := by omega
      rw [mu8_eq_zero_of_one hpq hc hv hv1, abs_zero]
      exact mul_nonneg (pow_nonneg hp0 _) (by split_ifs <;> norm_num)
  rw [H8]
  by_cases h4 : (rngOf c).card ≤ 4
  · rw [if_pos ⟨hne, h4⟩]
    rw [if_pos h4, mul_one] at hind
    exact hind
  · rw [if_neg (fun hh : 1 ≤ (rngOf c).card ∧ (rngOf c).card ≤ 4 => h4 hh.2)]
    rw [if_neg h4, mul_zero] at hind
    exact hind

/-! ### §3.3 纤维计数与换序 -/

/-- **模式计数**：值域恰为 `V` 的槽位 `c : Fin 8 → S` 至多 `8^8` 个。 -/
theorem count_fiber_le (S V : Finset ℕ) :
    ((pi8 S).filter (fun c => rngOf c = V)).card ≤ 8 ^ 8 := by
  classical
  by_cases hVs : V.card ≤ 8
  · have hsubs : (pi8 S).filter (fun c => rngOf c = V) ⊆ pi8 V := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [mem_pi8]
      intro i
      have hi : c i ∈ rngOf c := mem_rngOf c i
      rw [hc.2] at hi
      exact hi
    calc ((pi8 S).filter (fun c => rngOf c = V)).card
        ≤ (pi8 V).card := Finset.card_le_card hsubs
      _ = V.card ^ 8 := by
            rw [pi8, Fintype.card_piFinset, Finset.prod_const]
            simp
      _ ≤ 8 ^ 8 := Nat.pow_le_pow_left hVs 8
  · push_neg at hVs
    have hempty : (pi8 S).filter (fun c => rngOf c = V) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c _ hcv
      have hle8 : (rngOf c).card ≤ 8 := by
        rw [rngOf]
        calc ((Finset.univ : Finset (Fin 8)).image c).card
            ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_image_le
          _ = 8 := by simp
      rw [hcv] at hle8
      omega
    rw [hempty]
    exact Nat.zero_le _

/-- **②核心换序**：`Σ_c |mu8 c| ≤ 8^8 · Σ_V H8 p V`。 -/
theorem sum_abs_mu_le {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ℕ) :
    ∑ c ∈ pi8 S, |mu8 p q S c| ≤ 8 ^ 8 * ∑ V ∈ S.powerset, H8 p V := by
  classical
  have hmem : ∀ c ∈ pi8 S, ∀ i, c i ∈ S := fun c hc => mem_pi8.mp hc
  have hrng : ∀ c ∈ pi8 S, rngOf c ∈ S.powerset := by
    intro c hc
    rw [Finset.mem_powerset]
    exact rngOf_subset (hmem c hc)
  have hA : ∑ c ∈ pi8 S, |mu8 p q S c| ≤ ∑ c ∈ pi8 S, H8 p (rngOf c) :=
    Finset.sum_le_sum (fun c hc => abs_mu8_le_H8 hpq hp0 hp1 (hmem c hc))
  have hB : ∑ c ∈ pi8 S, H8 p (rngOf c)
      = ∑ V ∈ S.powerset, ∑ c ∈ (pi8 S).filter (fun c => rngOf c = V), H8 p V :=
    (Finset.sum_fiberwise_of_maps_to' hrng (f := H8 p)).symm
  have hC : ∀ V ∈ S.powerset,
      (∑ c ∈ (pi8 S).filter (fun c => rngOf c = V), H8 p V) ≤ 8 ^ 8 * H8 p V := by
    intro V _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((pi8 S).filter (fun c => rngOf c = V)).card ≤ 8 ^ 8 := count_fiber_le S V
    have h8 : ((8 ^ 8 : ℕ) : ℝ) = (8 : ℝ) ^ 8 := by norm_num
    have hcast : ((((pi8 S).filter (fun c => rngOf c = V)).card : ℕ) : ℝ) ≤ (8 : ℝ) ^ 8 := by
      rw [← h8]
      exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right hcast (H8_nonneg hp0 V)
  calc ∑ c ∈ pi8 S, |mu8 p q S c|
      ≤ ∑ c ∈ pi8 S, H8 p (rngOf c) := hA
    _ = ∑ V ∈ S.powerset, ∑ c ∈ (pi8 S).filter (fun c => rngOf c = V), H8 p V := hB
    _ ≤ ∑ V ∈ S.powerset, 8 ^ 8 * H8 p V := Finset.sum_le_sum hC
    _ = 8 ^ 8 * ∑ V ∈ S.powerset, H8 p V := by rw [Finset.mul_sum]

/-! ### §3.4 `Σ_V H8 p V ≤ Σ_{j=1}^{4} M^j p^j` -/

/-- 值域大小 `j` 的子集个数 `= C(M,j) ≤ M^j`。 -/
theorem count_card_eq_le (S : Finset ℕ) (j : ℕ) :
    (S.powerset.filter (fun V => V.card = j)).card ≤ S.card ^ j := by
  classical
  have h1 : (S.powerset.filter (fun V => V.card = j)).card = (S.powersetCard j).card := by
    rw [Finset.powersetCard_eq_filter]
  rw [h1, Finset.card_powersetCard]
  exact Nat.choose_le_pow S.card j

/-- **§3.4**：`Σ_V H8 p V ≤ Σ_{j ∈ [1,4]} M^j · p^j`（`M = #S`）。 -/
theorem sum_H8_le {p : ℝ} (hp0 : 0 ≤ p) (S : Finset ℕ) :
    ∑ V ∈ S.powerset, H8 p V
      ≤ ∑ j ∈ Finset.Icc 1 4, (S.card : ℝ) ^ j * p ^ j := by
  classical
  have h1 : ∑ V ∈ S.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ 4), p ^ V.card
      = ∑ V ∈ S.powerset, H8 p V := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro V _
    rw [H8]
  rw [← h1]
  have hmem : ∀ V ∈ S.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ 4),
      V.card ∈ Finset.Icc 1 4 := by
    intro V hV
    rw [Finset.mem_filter] at hV
    exact Finset.mem_Icc.mpr hV.2
  have h2 : ∑ j ∈ Finset.Icc 1 4,
        ∑ V ∈ (S.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ 4)).filter
                (fun V => V.card = j), p ^ j
      = ∑ V ∈ S.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ 4), p ^ V.card :=
    Finset.sum_fiberwise_of_maps_to' hmem (f := fun j => p ^ j)
  rw [← h2]
  refine Finset.sum_le_sum ?_
  intro j _
  rw [Finset.sum_const, nsmul_eq_mul]
  have hsub : (S.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ 4)).filter
        (fun V => V.card = j) ⊆ S.powerset.filter (fun V => V.card = j) := by
    intro V hV
    rw [Finset.mem_filter] at hV ⊢
    exact ⟨(Finset.mem_filter.mp hV.1).1, hV.2⟩
  have hcard : ((S.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ 4)).filter
        (fun V => V.card = j)).card ≤ S.card ^ j :=
    le_trans (Finset.card_le_card hsub) (count_card_eq_le S j)
  have hcast : ((((S.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ 4)).filter
        (fun V => V.card = j)).card : ℕ) : ℝ) ≤ (S.card : ℝ) ^ j := by
    push_cast
    exact_mod_cast hcard
  exact mul_le_mul_of_nonneg_right hcast (pow_nonneg hp0 j)

/-! ### §3.5 `Σ_{j=1}^{4} m^j ≤ 4 m^4`（`m ≥ 1`） -/

/-- **§3.5**。 -/
theorem sum_Icc_pow_le (m : ℝ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 4, m ^ j ≤ 4 * m ^ 4 := by
  have hterm : ∀ j ∈ Finset.Icc 1 4, m ^ j ≤ m ^ 4 := by
    intro j hj
    have hj4 : j ≤ 4 := (Finset.mem_Icc.mp hj).2
    have hm1 : (0 : ℝ) ≤ m := by linarith
    have hsplit : j + (4 - j) = 4 := by omega
    have hone : (1 : ℝ) ≤ m ^ (4 - j) := one_le_pow₀ hm
    calc m ^ j = m ^ j * 1 := by ring
      _ ≤ m ^ j * m ^ (4 - j) := mul_le_mul_of_nonneg_left hone (pow_nonneg hm1 j)
      _ = m ^ (j + (4 - j)) := by rw [pow_add]
      _ = m ^ 4 := by rw [hsplit]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  have hc : (Finset.Icc 1 4 : Finset ℕ).card = 4 := by
    have hset : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hset]
    norm_num
  rw [Finset.sum_const, hc, nsmul_eq_mul]
  norm_num

/-- **②汇总（带 `m = p·M ≥ 1`）**：
`Σ_c |mu8 c| ≤ 8^8 · Σ_{j=1}^{4} m^j ≤ 4·8^8 · m^4`。 -/
theorem sum_abs_mu_le_pow {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ℕ) (hm : 1 ≤ p * (S.card : ℝ)) :
    ∑ c ∈ pi8 S, |mu8 p q S c| ≤ 4 * 8 ^ 8 * (p * (S.card : ℝ)) ^ 4 := by
  classical
  have h1 : ∑ c ∈ pi8 S, |mu8 p q S c| ≤ 8 ^ 8 * ∑ V ∈ S.powerset, H8 p V :=
    sum_abs_mu_le hpq hp0 hp1 S
  have h2 : ∑ V ∈ S.powerset, H8 p V ≤ ∑ j ∈ Finset.Icc 1 4, (S.card : ℝ) ^ j * p ^ j :=
    sum_H8_le hp0 S
  have h3 : ∑ j ∈ Finset.Icc 1 4, (S.card : ℝ) ^ j * p ^ j
      = ∑ j ∈ Finset.Icc 1 4, (p * (S.card : ℝ)) ^ j := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_pow]
    ring
  have h4 : ∑ j ∈ Finset.Icc 1 4, (p * (S.card : ℝ)) ^ j ≤ 4 * (p * (S.card : ℝ)) ^ 4 :=
    sum_Icc_pow_le _ hm
  have h6 : ∑ V ∈ S.powerset, H8 p V ≤ 4 * (p * (S.card : ℝ)) ^ 4 := by
    rw [h3] at h2
    linarith
  have h7 : 8 ^ 8 * ∑ V ∈ S.powerset, H8 p V ≤ 8 ^ 8 * (4 * (p * (S.card : ℝ)) ^ 4) :=
    mul_le_mul_of_nonneg_left h6 (by norm_num)
  nlinarith [h1, h7]

/-! ## §4 `‖Tξ‖⁸` 的相位展开基础（任务书 ③ 的核心恒等式）

* `§4.1` `‖z‖⁸ = ((z z̄)⁴).re`（把实 8 次幂化成复代数式；搬自 `v3/b1/B1_Integral.lean`）；
* `§4.2` `normSq(Σ_x c_x) = Σ_{x,y} (c_x c̄_y).re`（**两次 `Finset.sum_mul_sum`**）；
* `§4.3` `(Σ_x f x)⁴ = Σ_{u ∈ Fin 4 → s} ∏_i f(u i)`（`Finset.sum_pow'`）；
* `§4.4` 相位对的模长 ≤ 1（`‖e x‖ = ‖e y‖ = 1`）；
* `§4.5` **双族（`Fin 4 × Fin 4`）的求和装配**：
  `Σ_{u,v} |muPair u v| ≤ 8^8 Σ_V H8 p V ≤ 4·8^8 m⁴`。

`§4.5` 是把层 2（`Fin 8` 槽位）搬到 `Fin 4 × Fin 4` 槽位：这里的计数不用
`Fin 4 × Fin 4 ≃ Fin 8` 的重索引，而是**直接**数"值域恰为 `V` 的对"：
它必落在 `(Fin 4 → V) × (Fin 4 → V)` 里，故至多 `(#V)^4 · (#V)^4 = (#V)^8 ≤ 8^8` 个。
-/

open scoped ComplexConjugate

/-! ### §4.1 `‖z‖⁸ = ((z z̄)⁴).re` -/

/-- `‖z‖⁸`（作为复数）等于 `(z z̄)⁴`。 -/
theorem ofReal_norm_pow_eight (z : ℂ) : (((‖z‖ : ℝ) ^ 8 : ℝ) : ℂ) = (z * conj z) ^ 4 := by
  have h2 : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_pow]
  rw [show ((‖z‖ : ℝ) : ℂ) ^ 8 = (((‖z‖ : ℝ) : ℂ) ^ 2) ^ 4 from by ring]
  rw [h2]

/-- **`‖z‖⁸ = ((z z̄)⁴).re`**。 -/
theorem norm_pow_eight_eq (z : ℂ) : ‖z‖ ^ 8 = ((z * conj z) ^ 4).re := by
  rw [← Complex.ofReal_re (‖z‖ ^ 8)]
  exact congrArg Complex.re (ofReal_norm_pow_eight z)

/-! ### §4.2 两次 `Finset.sum_mul_sum` -/

/-- **`normSq` 的二重展开**：`normSq (Σ_x c_x) = Σ_{x,y} c_x c̄_y`（提升到 `ℂ`）。
两个方向各用一次 `Finset.sum_mul_sum`（一次展开乘积，一次展开共轭和）。 -/
theorem normSq_sum_expand {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    ((Complex.normSq (∑ x ∈ s, c x) : ℝ) : ℂ) = ∑ x ∈ s, ∑ y ∈ s, c x * conj (c y) := by
  classical
  rw [← Complex.mul_conj (∑ x ∈ s, c x), map_sum, Finset.sum_mul_sum]

/-! ### §4.3 四次幂的 `Fin 4` 展开 -/

/-- **`(Σ_x f x)⁴ = Σ_{u} ∏_i f(u i)`**（`Finset.sum_pow'`，`u` 跑遍 `Fin 4 → s`）。 -/
theorem sum_pow_four {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → R) :
    (∑ x ∈ s, f x) ^ 4
      = ∑ u ∈ Fintype.piFinset (fun _ : Fin 4 => s), ∏ i : Fin 4, f (u i) := by
  classical
  rw [Finset.sum_pow']

/-! ### §4.4 相位对的模长 -/

/-- 单位模长复数的**乘积**仍单位模长。 -/
theorem norm_prod_eq_one {ι : Type*} (t : Finset ι) (e : ι → ℂ) (he : ∀ x ∈ t, ‖e x‖ = 1) :
    ‖∏ x ∈ t, e x‖ = 1 := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t' ha ih =>
      rw [Finset.prod_insert ha, norm_mul, he a (Finset.mem_insert_self a t'),
        ih (fun x hx => he x (Finset.mem_insert_of_mem hx)), mul_one]

/-- 单位模长复数的实部（含共轭因子）模长 `≤ 1`。 -/
theorem abs_re_mul_conj_le {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |(a * conj b).re| ≤ 1 := by
  have h : ‖a * conj b‖ = 1 := by
    rw [norm_mul, ha, Complex.norm_conj, hb, one_mul]
  calc |(a * conj b).re| ≤ ‖a * conj b‖ := Complex.abs_re_le_norm _
    _ = 1 := h

/-! ### §4.5 双族（`Fin 4 × Fin 4`）的求和装配 -/

/-- `Fin 4` 元组的取值集合 `A⁴`。 -/
def tupleSet4 (A : Finset ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => A)

lemma mem_tupleSet4 {A : Finset ℕ} {u : Fin 4 → ℕ} : u ∈ tupleSet4 A ↔ ∀ i, u i ∈ A := by
  rw [tupleSet4, Fintype.mem_piFinset]

lemma card_tupleSet4 (A : Finset ℕ) : (tupleSet4 A).card = A.card ^ 4 := by
  rw [tupleSet4, Fintype.card_piFinset, Finset.prod_const]
  simp

lemma card_rngOf_le_four_all (u : Fin 4 → ℕ) : (rngOf u).card ≤ 4 := by
  rw [rngOf]
  calc ((Finset.univ : Finset (Fin 4)).image u).card
      ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
    _ = 4 := by simp

lemma card_Vpair_le_eight (u v : Fin 4 → ℕ) : (Vpair u v).card ≤ 8 := by
  rw [Vpair]
  calc (rngOf u ∪ rngOf v).card ≤ (rngOf u).card + (rngOf v).card := Finset.card_union_le _ _
    _ ≤ 4 + 4 := by
          have := card_rngOf_le_four_all u
          have := card_rngOf_le_four_all v
          omega
    _ = 8 := rfl

/-- **模式计数（双族）**：值域恰为 `V` 的对 `(u,v)` 至多 `8^8` 个。
不用重索引，直接数：这样的对必落在 `(Fin 4 → V)²` 里。 -/
theorem card_pair_fiber_le (S V : Finset ℕ) :
    (((tupleSet4 S) ×ˢ (tupleSet4 S)).filter (fun z => Vpair z.1 z.2 = V)).card ≤ 8 ^ 8 := by
  classical
  by_cases hVs : V.card ≤ 8
  · have hsubs : ((tupleSet4 S) ×ˢ (tupleSet4 S)).filter (fun z => Vpair z.1 z.2 = V)
        ⊆ (tupleSet4 V) ×ˢ (tupleSet4 V) := by
      intro z hz
      have hz1 : z ∈ (tupleSet4 S) ×ˢ (tupleSet4 S) := (Finset.mem_filter.mp hz).1
      have hz2 : Vpair z.1 z.2 = V := (Finset.mem_filter.mp hz).2
      have h1 : z.1 ∈ tupleSet4 S := (Finset.mem_product.mp hz1).1
      have h2 : z.2 ∈ tupleSet4 S := (Finset.mem_product.mp hz1).2
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [mem_tupleSet4] at h1 ⊢
        intro i
        rw [← hz2]
        exact Finset.mem_union_left _ (mem_rngOf z.1 i)
      · rw [mem_tupleSet4] at h2 ⊢
        intro i
        rw [← hz2]
        exact Finset.mem_union_right _ (mem_rngOf z.2 i)
    refine le_trans (Finset.card_le_card hsubs) ?_
    rw [Finset.card_product, card_tupleSet4]
    have h8 : V.card ^ 4 * V.card ^ 4 = V.card ^ 8 := by rw [← pow_add]
    rw [h8]
    exact Nat.pow_le_pow_left hVs 8
  · push_neg at hVs
    have hempty : ((tupleSet4 S) ×ˢ (tupleSet4 S)).filter (fun z => Vpair z.1 z.2 = V) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z _ hz
      have hle := card_Vpair_le_eight z.1 z.2
      rw [hz] at hle
      omega
    rw [hempty]
    exact Nat.zero_le _

/-- **逐项界（双族）**：`|muPair u v| ≤ H8 p (Vpair u v)`。 -/
theorem abs_muPair_le_H8 {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset ℕ} {u v : Fin 4 → ℕ} (hu : ∀ i, u i ∈ S) (hv : ∀ i, v i ∈ S) :
    |muPair p q S u v| ≤ H8 p (Vpair u v) := by
  classical
  by_cases h4 : (Vpair u v).card ≤ 4
  · have hcond : 1 ≤ (Vpair u v).card ∧ (Vpair u v).card ≤ 4 := by
      have hne : 0 < (Vpair u v).card := by
        rw [Vpair]
        exact Finset.card_pos.mpr ⟨u 0, Finset.mem_union_left _ (mem_rngOf u 0)⟩
      omega
    rw [H8, if_pos hcond]
    have hind := abs_muPair_le hpq hp0 hp1 hu hv
    rw [if_pos h4, mul_one] at hind
    exact hind
  · have hcond : ¬ (1 ≤ (Vpair u v).card ∧ (Vpair u v).card ≤ 4) := fun hh => h4 hh.2
    rw [H8, if_neg hcond]
    have hind := abs_muPair_le hpq hp0 hp1 hu hv
    rw [if_neg h4, mul_zero] at hind
    exact hind

set_option maxHeartbeats 1600000 in
/-- **§4.5 核心**：`Σ_{u,v} |muPair u v| ≤ 8^8 Σ_V H8 p V`。 -/
theorem sum_abs_muPair_le {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ℕ) :
    ∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S, |muPair p q S u v|
      ≤ 8 ^ 8 * ∑ V ∈ S.powerset, H8 p V := by
  classical
  have hmems : ∀ u ∈ tupleSet4 S, ∀ i, u i ∈ S := fun u hu => mem_tupleSet4.mp hu
  have hpair : ∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S, |muPair p q S u v|
      = ∑ z ∈ (tupleSet4 S) ×ˢ (tupleSet4 S), |muPair p q S z.1 z.2| := by
    rw [Finset.sum_product]
  have hVS : ∀ z ∈ (tupleSet4 S) ×ˢ (tupleSet4 S), Vpair z.1 z.2 ∈ S.powerset := by
    intro z hz
    have h1 : z.1 ∈ tupleSet4 S := (Finset.mem_product.mp hz).1
    have h2 : z.2 ∈ tupleSet4 S := (Finset.mem_product.mp hz).2
    rw [Finset.mem_powerset]
    exact Vpair_subset (hmems z.1 h1) (hmems z.2 h2)
  have hA : ∑ z ∈ (tupleSet4 S) ×ˢ (tupleSet4 S), |muPair p q S z.1 z.2|
      ≤ ∑ z ∈ (tupleSet4 S) ×ˢ (tupleSet4 S), H8 p (Vpair z.1 z.2) := by
    refine Finset.sum_le_sum ?_
    intro z hz
    have h1 : z.1 ∈ tupleSet4 S := (Finset.mem_product.mp hz).1
    have h2 : z.2 ∈ tupleSet4 S := (Finset.mem_product.mp hz).2
    exact abs_muPair_le_H8 hpq hp0 hp1 (hmems z.1 h1) (hmems z.2 h2)
  have hB : ∑ z ∈ (tupleSet4 S) ×ˢ (tupleSet4 S), H8 p (Vpair z.1 z.2)
      = ∑ V ∈ S.powerset,
          ∑ z ∈ ((tupleSet4 S) ×ˢ (tupleSet4 S)).filter (fun z => Vpair z.1 z.2 = V),
            H8 p V :=
    (Finset.sum_fiberwise_of_maps_to' hVS (f := H8 p)).symm
  have hC : ∀ V ∈ S.powerset,
      (∑ z ∈ ((tupleSet4 S) ×ˢ (tupleSet4 S)).filter (fun z => Vpair z.1 z.2 = V), H8 p V)
        ≤ 8 ^ 8 * H8 p V := by
    intro V _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := card_pair_fiber_le S V
    have h8 : ((8 ^ 8 : ℕ) : ℝ) = (8 : ℝ) ^ 8 := by norm_num
    have hcast : (((((tupleSet4 S) ×ˢ (tupleSet4 S)).filter
          (fun z => Vpair z.1 z.2 = V)).card : ℕ) : ℝ) ≤ (8 : ℝ) ^ 8 := by
      rw [← h8]
      exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right hcast (H8_nonneg hp0 V)
  calc ∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S, |muPair p q S u v|
      = ∑ z ∈ (tupleSet4 S) ×ˢ (tupleSet4 S), |muPair p q S z.1 z.2| := hpair
    _ ≤ ∑ z ∈ (tupleSet4 S) ×ˢ (tupleSet4 S), H8 p (Vpair z.1 z.2) := hA
    _ = ∑ V ∈ S.powerset,
          ∑ z ∈ ((tupleSet4 S) ×ˢ (tupleSet4 S)).filter (fun z => Vpair z.1 z.2 = V),
            H8 p V := hB
    _ ≤ ∑ V ∈ S.powerset, 8 ^ 8 * H8 p V := Finset.sum_le_sum hC
    _ = 8 ^ 8 * ∑ V ∈ S.powerset, H8 p V := by rw [Finset.mul_sum]

set_option maxHeartbeats 1600000 in
/-- **§4.5 汇总**：`Σ_{u,v} |muPair u v| ≤ 4·8^8 · m⁴`（`m = p·M ≥ 1`）。 -/
theorem sum_abs_muPair_le_pow {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ℕ) (hm : 1 ≤ p * (S.card : ℝ)) :
    ∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S, |muPair p q S u v|
      ≤ 4 * 8 ^ 8 * (p * (S.card : ℝ)) ^ 4 := by
  classical
  have h1 := sum_abs_muPair_le hpq hp0 hp1 S
  have h2 : ∑ V ∈ S.powerset, H8 p V ≤ ∑ j ∈ Finset.Icc 1 4, (S.card : ℝ) ^ j * p ^ j :=
    sum_H8_le hp0 S
  have h3 : ∑ j ∈ Finset.Icc 1 4, (S.card : ℝ) ^ j * p ^ j
      = ∑ j ∈ Finset.Icc 1 4, (p * (S.card : ℝ)) ^ j := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_pow]
    ring
  have h4 : ∑ j ∈ Finset.Icc 1 4, (p * (S.card : ℝ)) ^ j ≤ 4 * (p * (S.card : ℝ)) ^ 4 :=
    sum_Icc_pow_le _ hm
  have h6 : ∑ V ∈ S.powerset, H8 p V ≤ 4 * (p * (S.card : ℝ)) ^ 4 := by
    rw [h3] at h2
    linarith
  have h7 : 8 ^ 8 * ∑ V ∈ S.powerset, H8 p V ≤ 8 ^ 8 * (4 * (p * (S.card : ℝ)) ^ 4) :=
    mul_le_mul_of_nonneg_left h6 (by norm_num)
  nlinarith [h1, h7]

/-! ## §5 `‖Tξ‖⁸` 的完整 8 槽位相位展开与加权装配（任务书 ③ 的正面结果）

设 `e : ℕ → ℂ` 是**相位族**（`‖e x‖ = 1`），
`Tξ(B) = Σ_{x∈S} ξ_x(B) · e x`（`ξ_x(B) = 1_B(x) − p` 为实）。

本节的链条（与 `v3/b1/B1_Integral.lean` 的 `key_expansion` 同构）：

```
‖Tξ‖⁸ = ((Tξ·T̄ξ)⁴).re                         (§4.1)
Tξ⁴    = Σ_{u∈S⁴} (Π_i ξ_{u i}) · (Π_i e_{u i})          (§5.2, sum_pow_four)
T̄ξ⁴   = Σ_{v∈S⁴} (Π_j ξ_{v j}) · (Π_j ē_{v j})          (§5.2, ξ 实 ⟹ conj ξ = ξ)
⟹ ‖Tξ‖⁸ = Σ_{u,v} (Πξ_u)(Πξ_v) · Re((Πe_u)(Πē_v))        (§5.3)
⟹ Σ_B W B ‖Tξ(B)‖⁸ = Σ_{u,v} Re((Πe_u)(Πē_v)) · muPair(u,v)
⟹ |Σ_B W B ‖Tξ(B)‖⁸| ≤ Σ_{u,v} |muPair(u,v)| ≤ 4·8⁸ m⁴   (§5.4 + §4.5)
```

关键的"相位与 `B` 无关"：`Re((Πe_u)(Πē_v))` 不含 `B`，模长 `≤ 1`，
所以可以整块提到 `Σ_B` 外面，而 `Σ_B` 那一侧恰好就是 `muPair`。
-/

/-! ### §5.1 引入 `Tξ`、相位积与 `ξ` 积 -/

/-- 相位族下的指数和 `Tξ(B) = Σ_{x∈S} ξ_x(B)·e_x`。 -/
def Txi (S : Finset ℕ) (p : ℝ) (B : Finset ℕ) (e : ℕ → ℂ) : ℂ :=
  ∑ x ∈ S, ((xi p x B : ℝ) : ℂ) * e x

/-- `Fin 4` 槽位的相位积。 -/
def phProd (e : ℕ → ℂ) (u : Fin 4 → ℕ) : ℂ := ∏ i : Fin 4, e (u i)

/-- `Fin 4` 槽位的 `ξ` 积（实）。 -/
def xiProd (p : ℝ) (B : Finset ℕ) (u : Fin 4 → ℕ) : ℝ := ∏ i : Fin 4, xi p (u i) B

/-! ### §5.2 实/复乘积与共轭的交换（搬 `↑` 进/出乘积、和） -/

theorem ofReal_prod_finset {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ((∏ i ∈ t, f i : ℝ) : ℂ) = ∏ i ∈ t, ((f i : ℝ) : ℂ) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.ofReal_mul, ih]

theorem conj_prod_finset {ι : Type*} (t : Finset ι) (f : ι → ℂ) :
    conj (∏ i ∈ t, f i) = ∏ i ∈ t, conj (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, ih]

theorem conj_sum_finset {ι : Type*} (t : Finset ι) (f : ι → ℂ) :
    conj (∑ i ∈ t, f i) = ∑ i ∈ t, conj (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

theorem re_sum {ι : Type*} (t : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

/-! ### §5.3 `Tξ⁴`、`(T̄ξ)⁴` 与乘积的展开 -/

/-- **`Tξ⁴` 的 4 槽位展开**。 -/
theorem Txi_pow_four (S : Finset ℕ) (p : ℝ) (B : Finset ℕ) (e : ℕ → ℂ) :
    (Txi S p B e) ^ 4
      = ∑ u ∈ tupleSet4 S, ((xiProd p B u : ℝ) : ℂ) * phProd e u := by
  classical
  rw [Txi, sum_pow_four]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [xiProd, phProd, ofReal_prod_finset, ← Finset.prod_mul_distrib]

/-- 共轭的 `Tξ`（`ξ` 实 ⟹ 只有相位被共轭）。 -/
theorem conj_Txi (S : Finset ℕ) (p : ℝ) (B : Finset ℕ) (e : ℕ → ℂ) :
    conj (Txi S p B e) = ∑ x ∈ S, ((xi p x B : ℝ) : ℂ) * conj (e x) := by
  classical
  rw [Txi, conj_sum_finset]
  exact Finset.sum_congr rfl (fun x _ => by rw [map_mul, Complex.conj_ofReal])

/-- **`(T̄ξ)⁴` 的 4 槽位展开**。 -/
theorem conj_Txi_pow_four (S : Finset ℕ) (p : ℝ) (B : Finset ℕ) (e : ℕ → ℂ) :
    (conj (Txi S p B e)) ^ 4
      = ∑ v ∈ tupleSet4 S, ((xiProd p B v : ℝ) : ℂ) * conj (phProd e v) := by
  classical
  rw [conj_Txi, sum_pow_four]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [xiProd, phProd, conj_prod_finset, ofReal_prod_finset, ← Finset.prod_mul_distrib]

/-- **`(Tξ·T̄ξ)⁴` 的 8 槽位展开**。 -/
theorem Txi_mul_conj_pow_four (S : Finset ℕ) (p : ℝ) (B : Finset ℕ) (e : ℕ → ℂ) :
    (Txi S p B e * conj (Txi S p B e)) ^ 4
      = ∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S,
          ((xiProd p B u * xiProd p B v : ℝ) : ℂ) * (phProd e u * conj (phProd e v)) := by
  classical
  rw [mul_pow, Txi_pow_four, conj_Txi_pow_four, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  rw [Complex.ofReal_mul]
  ring

/-- **`‖Tξ‖⁸` 的 8 槽位展开（任务书 ③ 的核心恒等式）**。 -/
theorem norm_pow_eight_Txi (S : Finset ℕ) (p : ℝ) (B : Finset ℕ) (e : ℕ → ℂ) :
    ‖Txi S p B e‖ ^ 8
      = ∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S,
          (xiProd p B u * xiProd p B v) * (phProd e u * conj (phProd e v)).re := by
  classical
  rw [norm_pow_eight_eq, Txi_mul_conj_pow_four, re_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [re_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### §5.4 加权装配：`Σ_B W B ‖Tξ(B)‖⁸ = Σ_{u,v} φ(u,v) · muPair(u,v)` -/

/-- 相位因子（与 `B` 无关，模长 `≤ 1`）。 -/
def phi (e : ℕ → ℂ) (u v : Fin 4 → ℕ) : ℝ := (phProd e u * conj (phProd e v)).re

set_option maxHeartbeats 1600000 in
/-- **加权恒等式**：`Σ_B W B ‖Tξ(B)‖⁸ = Σ_{u,v} φ(u,v)·muPair(u,v)`。 -/
theorem weighted_norm_pow_eight {p q : ℝ} (hpq : p + q = 1) (S : Finset ℕ) (e : ℕ → ℂ) :
    ∑ B ∈ S.powerset, wgt p q S.card B * ‖Txi S p B e‖ ^ 8
      = ∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S, phi e u v * muPair p q S u v := by
  classical
  have hstep : ∀ B : Finset ℕ, wgt p q S.card B * ‖Txi S p B e‖ ^ 8
      = ∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S,
          wgt p q S.card B * (xiProd p B u * xiProd p B v) * phi e u v := by
    intro B
    rw [norm_pow_eight_Txi, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [phi]
    ring
  calc ∑ B ∈ S.powerset, wgt p q S.card B * ‖Txi S p B e‖ ^ 8
      = ∑ B ∈ S.powerset, ∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S,
          wgt p q S.card B * (xiProd p B u * xiProd p B v) * phi e u v :=
        Finset.sum_congr rfl (fun B _ => hstep B)
    _ = ∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S, ∑ B ∈ S.powerset,
          wgt p q S.card B * (xiProd p B u * xiProd p B v) * phi e u v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        exact Finset.sum_comm
    _ = ∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S, phi e u v * muPair p q S u v := by
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
        rw [muPair, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun B _ => ?_)
        simp only [xiProd]
        ring

/-! ### §5.5 均值项界：`|Σ_B W B‖Tξ‖⁸| ≤ 4·8⁸ m⁴` -/

theorem norm_phProd_eq_one {e : ℕ → ℂ} (he : ∀ x, ‖e x‖ = 1) (u : Fin 4 → ℕ) :
    ‖phProd e u‖ = 1 := by
  rw [phProd]
  exact norm_prod_eq_one _ (fun i => e (u i)) (fun i _ => he (u i))

theorem abs_phi_le_one {e : ℕ → ℂ} (he : ∀ x, ‖e x‖ = 1) (u v : Fin 4 → ℕ) :
    |phi e u v| ≤ 1 := by
  rw [phi]
  exact abs_re_mul_conj_le (norm_phProd_eq_one he u) (norm_phProd_eq_one he v)

set_option maxHeartbeats 1600000 in
/-- **均值项界（任务书 ③④ 的第二项）**：
`|Σ_B W B ‖Tξ(B)‖⁸| ≤ Σ_{u,v}|muPair(u,v)| ≤ 4·8⁸ m⁴`。 -/
theorem weighted_norm_pow_eight_le {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ℕ) (e : ℕ → ℂ) (he : ∀ x, ‖e x‖ = 1)
    (hm : 1 ≤ p * (S.card : ℝ)) :
    |∑ B ∈ S.powerset, wgt p q S.card B * ‖Txi S p B e‖ ^ 8|
      ≤ 4 * 8 ^ 8 * (p * (S.card : ℝ)) ^ 4 := by
  classical
  have hstep : |∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S, phi e u v * muPair p q S u v|
      ≤ ∑ u ∈ tupleSet4 S, ∑ v ∈ tupleSet4 S, |muPair p q S u v| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum (fun u _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum (fun v _ => ?_)
    rw [abs_mul]
    calc |phi e u v| * |muPair p q S u v| ≤ 1 * |muPair p q S u v| :=
          mul_le_mul_of_nonneg_right (abs_phi_le_one he u v) (abs_nonneg _)
      _ = |muPair p q S u v| := by ring
  rw [weighted_norm_pow_eight hpq S e]
  exact le_trans hstep (sum_abs_muPair_le_pow hpq hp0 hp1 S hm)

/-! ## §6 `ρ_j ≤ p^j` 与最终装配（任务书 ④⑤）

`§6.1` 超几何抽样率 `ρ_j = Π_{i<j} (n−i)/(M−i)`：
* 单因子界 `(n−i)/(M−i) ≤ 2n/M`（`i ≤ 7`、`M ≥ 14`、`n ≤ M`）；
* `ρ_j ≥ 0`；
* `ρ_j ≤ (2n/M)^j`。

`§6.2` 由 `ρ_j ≤ p^j` 得 `B1avg(n) = Σ_j N_j ρ_j ≤ Σ_j N_j p^j`（**不需要任何截断**）。

`§6.3` A1 型均值界作为**显式假设** `A1Hyp`，并给出它的算术推论
`E₄([1,M]) ≤ C·M^δ·M^5`（这正好是最后 `n⁸/M³` 那一支需要的形状）。
-/

/-! ### §6.1 超几何抽样率 `ρ_j` -/

/-- `ρ_j = Π_{i<j} (n−i)/(M−i)`（从 `M` 元集里抽 `n` 元、命中 `j` 个固定元的概率）。 -/
def rho (n M j : ℕ) : ℝ := ∏ i ∈ Finset.range j, (((n : ℝ) - i) / ((M : ℝ) - i))

/-- **单因子界**：`M ≥ 14`、`n ≤ M`、`i ≤ 7` 时 `(n−i)/(M−i) ≤ 2n/M`。 -/
theorem ratio_le (n M i : ℕ) (hnM : n ≤ M) (hM : 14 ≤ M) (hi : i ≤ 7) :
    (((n : ℝ) - i) / ((M : ℝ) - i)) ≤ 2 * (n : ℝ) / (M : ℝ) := by
  have hi7 : (i : ℝ) ≤ 7 := by exact_mod_cast hi
  have hM14 : (14 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hnM' : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hMi : (0 : ℝ) < (M : ℝ) - i := by linarith
  have hM0 : (0 : ℝ) < (M : ℝ) := by linarith
  rw [div_le_div_iff₀ hMi hM0]
  have hkey : (0 : ℝ) ≤ (M : ℝ) - 2 * i := by linarith
  have h1 : (0 : ℝ) ≤ (n : ℝ) * ((M : ℝ) - 2 * i) := mul_nonneg hn0 hkey
  have h2 : (0 : ℝ) ≤ (i : ℝ) * (M : ℝ) := mul_nonneg hi0 (le_of_lt hM0)
  nlinarith [h1, h2]

/-- **`ρ_j ≥ 0`**（`j ≤ 8`）。当 `j > n` 时第 `i = n` 个因子为 `0`，故乘积为 `0`。 -/
theorem rho_nonneg (n M : ℕ) (hnM : n ≤ M) (hM : 14 ≤ M) {j : ℕ} (hj : j ≤ 8) :
    0 ≤ rho n M j := by
  classical
  rw [rho]
  by_cases hnj : n < j
  · have hnmem : n ∈ Finset.range j := Finset.mem_range.mpr hnj
    rw [Finset.prod_eq_zero hnmem]
    simp
  · push_neg at hnj
    refine Finset.prod_nonneg (fun i hi => ?_)
    have hij : i < j := Finset.mem_range.mp hi
    have hin : i ≤ n := by omega
    have hi7 : i ≤ 7 := by omega
    have hi7' : (i : ℝ) ≤ 7 := by exact_mod_cast hi7
    have hM14 : (14 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hin' : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
    exact div_nonneg (by linarith) (by linarith)

/-- **`ρ_j ≤ (2n/M)^j`**（`j ≤ 8`、`M ≥ 14`）。 -/
theorem rho_le_pow (n M : ℕ) (hnM : n ≤ M) (hM : 14 ≤ M) :
    ∀ j ≤ 8, rho n M j ≤ (2 * (n : ℝ) / (M : ℝ)) ^ j := by
  have hM14 : (14 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < (M : ℝ) := by linarith
  have hp0 : (0 : ℝ) ≤ 2 * (n : ℝ) / (M : ℝ) :=
    div_nonneg (by positivity) (le_of_lt hM0)
  intro j hj
  induction j with
  | zero => simp [rho]
  | succ k ih =>
      have hk8 : k ≤ 8 := by omega
      have hsplit : rho n M (k + 1)
          = rho n M k * (((n : ℝ) - k) / ((M : ℝ) - k)) := by
        simp only [rho]
        rw [Finset.prod_range_succ]
      have h1 : rho n M k ≤ (2 * (n : ℝ) / (M : ℝ)) ^ k := ih hk8
      have h2 : 0 ≤ rho n M k := rho_nonneg n M hnM hM hk8
      have h3 : (((n : ℝ) - k) / ((M : ℝ) - k)) ≤ 2 * (n : ℝ) / (M : ℝ) :=
        ratio_le n M k hnM hM (by omega)
      calc rho n M (k + 1)
          = rho n M k * (((n : ℝ) - k) / ((M : ℝ) - k)) := hsplit
        _ ≤ rho n M k * (2 * (n : ℝ) / (M : ℝ)) :=
              mul_le_mul_of_nonneg_left h3 h2
        _ ≤ (2 * (n : ℝ) / (M : ℝ)) ^ k * (2 * (n : ℝ) / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 hp0
        _ = (2 * (n : ℝ) / (M : ℝ)) ^ (k + 1) := by rw [pow_succ]

/-! ### §6.2 `B1avg(n) ≤ Σ_j N_j p^j`（**不需要截断**） -/

/-- **⑤ 的核心**：若 `ρ_j ≤ p^j`（`j ≤ 8`），则 `Σ_j N_j ρ_j ≤ Σ_j N_j p^j`。 -/
theorem b1avg_le_weighted (N : ℕ → ℝ) (rho' : ℕ → ℝ) (p : ℝ)
    (hN : ∀ j, 0 ≤ N j) (hp : 0 ≤ p) (hρ : ∀ j ≤ 8, rho' j ≤ p ^ j) :
    ∑ j ∈ Finset.range 9, N j * rho' j ≤ ∑ j ∈ Finset.range 9, N j * p ^ j := by
  refine Finset.sum_le_sum ?_
  intro j hj
  have hj8 : j ≤ 8 := by
    rw [Finset.mem_range] at hj
    omega
  exact mul_le_mul_of_nonneg_left (hρ j hj8) (hN j)

/-- **⑤（具体形式）**：`M ≥ 14`、`n ≤ M` 时
`Σ_j N_j ρ_j ≤ Σ_j N_j (2n/M)^j`。 -/
theorem b1avg_le_weighted_pow (n M : ℕ) (hn1 : 1 ≤ n) (hnM : n ≤ M) (hM : 14 ≤ M)
    (N : ℕ → ℝ) (hN : ∀ j, 0 ≤ N j) :
    ∑ j ∈ Finset.range 9, N j * rho n M j
      ≤ ∑ j ∈ Finset.range 9, N j * (2 * (n : ℝ) / (M : ℝ)) ^ j := by
  have hM14 : (14 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < (M : ℝ) := by linarith
  have hp : (0 : ℝ) ≤ 2 * (n : ℝ) / (M : ℝ) :=
    div_nonneg (by positivity) (le_of_lt hM0)
  exact b1avg_le_weighted N (rho n M) _ hN hp (fun j hj => rho_le_pow n M hnM hM j hj)

/-! ### §6.3 A1 型均值界（**显式假设**）与其算术推论 -/

/-- **A1 型均值界**（任务书 ④ 的显式假设；`E4` 在此是未解释的常数，
其具体定义见 `v3/b1/B1_Integral.lean` 的 `B1.E4`）。

`∀ δ>0, ∃ C, ∀ M ≥ 2,  E₄([1,M]) ≤ C·M^δ·M⁴·(2M−1)`。 -/
def A1Hyp (E4 : Finset ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 2 ≤ M →
    E4 (Finset.Icc 1 M) ≤ C * (M : ℝ) ^ δ * (M : ℝ) ^ 4 * (2 * (M : ℝ) - 1)

/-- **A1 的算术推论**：`M⁴(2M−1) ≤ M⁴·(2M) = 2M⁵`，
故 `A1Hyp` 给出 `E₄([1,M]) ≤ C'·M^δ·M⁵`——这正是最后 `n⁸/M³` 一支所需的形状。 -/
theorem A1_consequence (E4 : Finset ℕ → ℝ) (hA1 : A1Hyp E4) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ M : ℕ, 2 ≤ M →
      E4 (Finset.Icc 1 M) ≤ C' * (M : ℝ) ^ δ * (M : ℝ) ^ 5 := by
  obtain ⟨C, hC, hbound⟩ := hA1 δ hδ
  refine ⟨2 * C, by positivity, ?_⟩
  intro M hM
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := by linarith
  have hbase : (0 : ℝ) ≤ C * (M : ℝ) ^ δ * (M : ℝ) ^ 4 := by positivity
  have hchain : (2 * (M : ℝ) - 1) ≤ 2 * (M : ℝ) := by linarith
  have hstep : C * (M : ℝ) ^ δ * (M : ℝ) ^ 4 * (2 * (M : ℝ) - 1)
      ≤ C * (M : ℝ) ^ δ * (M : ℝ) ^ 4 * (2 * (M : ℝ)) :=
    mul_le_mul_of_nonneg_left hchain hbase
  have hfin : C * (M : ℝ) ^ δ * (M : ℝ) ^ 4 * (2 * (M : ℝ))
      = 2 * C * (M : ℝ) ^ δ * (M : ℝ) ^ 5 := by ring
  calc E4 (Finset.Icc 1 M)
      ≤ C * (M : ℝ) ^ δ * (M : ℝ) ^ 4 * (2 * (M : ℝ) - 1) := hbound M hM
    _ ≤ C * (M : ℝ) ^ δ * (M : ℝ) ^ 4 * (2 * (M : ℝ)) := hstep
    _ = 2 * C * (M : ℝ) ^ δ * (M : ℝ) ^ 5 := hfin


/-! ## §7 相位函数 `efun`、指数和 `E₄` 与逐点恒等式（任务书 ②）

本段把 §5 里抽象的"相位族 `e : ℕ → ℂ`（`‖e x‖ = 1`）"落到真正的
`e x = e(α·P(x))`，并把 `E₄(P,A) = ∫₀¹‖Σ_{a∈A}e(αP(a))‖⁸dα` 定义出来。

核心逐点恒等式（`T1_B = p·T1_[M] + Tξ_B`）：

  `(p : ℂ) * Ssum P S α + Txi S p B (ePha P α) = Ssum P B α`  （`B ⊆ S`）

由 `1_B(x) = ξ_x(B) + p` 直接得到。
-/

/-- 相位 `e(kα) = exp(2πi·k·α)`。 -/
def efun (k : ℤ) (α : ℝ) : ℂ :=
  Complex.exp ((α : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)))

/-- 相位的指数参数实部为零。 -/
theorem efun_arg_re (k : ℤ) (α : ℝ) :
    ((α : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))).re = 0 := by
  simp [Complex.mul_re, Complex.mul_im]

/-- 相位落在单位圆上。 -/
theorem efun_norm (k : ℤ) (α : ℝ) : ‖efun k α‖ = 1 := by
  rw [efun, Complex.norm_exp, efun_arg_re, Real.exp_zero]

/-- 相位对 `α` 连续。 -/
theorem continuous_efun (k : ℤ) : Continuous (efun k) := by
  unfold efun
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

/-- 指数和 `S_{P,A}(α) = Σ_{a∈A} e(α·P(a))`。 -/
def Ssum (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) : ℂ :=
  ∑ a ∈ A, efun (P.eval (a : ℤ)) α

/-- 相位族 `x ↦ e(α·P(x))`（模长恒为 1）。 -/
def ePha (P : Polynomial ℤ) (α : ℝ) : ℕ → ℂ := fun x => efun (P.eval (x : ℤ)) α

/-- 相位族的模长恒为 1。 -/
theorem ePha_norm (P : Polynomial ℤ) (α : ℝ) (x : ℕ) : ‖ePha P α x‖ = 1 :=
  efun_norm (P.eval (x : ℤ)) α

/-- **B1 的 `E₄`**：`∫₀¹‖S_{P,A}(α)‖⁸ dα`。 -/
def E4 (P : Polynomial ℤ) (A : Finset ℕ) : ℝ :=
  ∫ α in (0 : ℝ)..1, ‖Ssum P A α‖ ^ 8

/-- 有限和的连续性（本环境没有现成的 `continuous_finset_sum`）。 -/
theorem continuous_finset_sum_aux {ι : Type*} (t : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun α : ℝ => ∑ i ∈ t, f i α) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  | insert a s ha ih =>
      have h2 : Continuous (fun α : ℝ => f a α + ∑ i ∈ s, f i α) := (hf a).add ih
      simpa only [Finset.sum_insert ha] using h2

/-- `Ssum` 对 `α` 连续。 -/
theorem continuous_Ssum (P : Polynomial ℤ) (A : Finset ℕ) : Continuous (Ssum P A) := by
  classical
  change Continuous (fun α : ℝ => ∑ x ∈ A, ePha P α x)
  induction A using Finset.induction with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
  | insert a s ha ih =>
      have h1 : Continuous (fun α : ℝ => ePha P α a) := continuous_efun _
      have h2 : Continuous (fun α : ℝ => ePha P α a + ∑ x ∈ s, ePha P α x) := h1.add ih
      simpa only [Finset.sum_insert ha] using h2

/-- `Txi` 作为 `α` 的函数连续。 -/
theorem continuous_Txi_pha (P : Polynomial ℤ) (S : Finset ℕ) (p : ℝ) (B : Finset ℕ) :
    Continuous (fun α : ℝ => Txi S p B (ePha P α)) := by
  classical
  change Continuous (fun α : ℝ => ∑ x ∈ S, ((xi p x B : ℝ) : ℂ) * ePha P α x)
  induction S using Finset.induction with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
  | insert a s ha ih =>
      have h1 : Continuous (fun α : ℝ => ((xi p a B : ℝ) : ℂ) * ePha P α a) :=
        (continuous_efun (P.eval (a : ℤ))).const_mul (((xi p a B : ℝ)) : ℂ)
      have h2 : Continuous (fun α : ℝ => ((xi p a B : ℝ) : ℂ) * ePha P α a
          + ∑ x ∈ s, ((xi p x B : ℝ) : ℂ) * ePha P α x) := h1.add ih
      simpa only [Finset.sum_insert ha] using h2

/-- **逐点恒等式** `T1_B = p·T1_S + Tξ_B`（`B ⊆ S`）。 -/
theorem T1_eq (P : Polynomial ℤ) (p : ℝ) {S B : Finset ℕ} (hBS : B ⊆ S) (α : ℝ) :
    (p : ℂ) * Ssum P S α + Txi S p B (ePha P α) = Ssum P B α := by
  classical
  have hpt : ∀ x : ℕ, (p : ℂ) * ePha P α x + ((xi p x B : ℝ) : ℂ) * ePha P α x
      = (((if x ∈ B then (1 : ℝ) else 0) : ℝ) : ℂ) * ePha P α x := by
    intro x
    by_cases hx : x ∈ B <;> simp [xi, hx] <;> ring
  calc (p : ℂ) * Ssum P S α + Txi S p B (ePha P α)
      = ∑ x ∈ S, ((p : ℂ) * ePha P α x + ((xi p x B : ℝ) : ℂ) * ePha P α x) := by
        rw [show Ssum P S α = ∑ x ∈ S, ePha P α x from rfl,
          show Txi S p B (ePha P α)
            = ∑ x ∈ S, ((xi p x B : ℝ) : ℂ) * ePha P α x from rfl,
          Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ x ∈ S, (((if x ∈ B then (1 : ℝ) else 0) : ℝ) : ℂ) * ePha P α x :=
        Finset.sum_congr rfl (fun x _ => hpt x)
    _ = ∑ x ∈ B, (((if x ∈ B then (1 : ℝ) else 0) : ℝ) : ℂ) * ePha P α x :=
        (Finset.sum_subset hBS (fun x _ hx => by simp only [hx, if_false]; simp)).symm
    _ = Ssum P B α := by
        rw [show Ssum P B α = ∑ x ∈ B, ePha P α x from rfl]
        exact Finset.sum_congr rfl (fun x hx => by simp only [hx, if_true]; simp)

/-- **八次方的二项式界**：`(a+b)⁸ ≤ 2⁷(a⁸+b⁸)`（`a,b ≥ 0`）。

链条：`(a+b)² ≤ 2(a²+b²)` 反复平方：
`(a+b)⁸ ≤ 16(a²+b²)⁴ ≤ 64(a⁴+b⁴)² ≤ 128(a⁸+b⁸) = 2⁷(a⁸+b⁸)`。 -/
theorem pow_eight_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 8 ≤ 2 ^ 7 * (a ^ 8 + b ^ 8) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h2' : ((a ^ 2 + b ^ 2) ^ 2) ^ 2 ≤ (2 * (a ^ 4 + b ^ 4)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h3 : 2 * ((a ^ 4 + b ^ 4) ^ 2) ≤ 2 * (2 * (a ^ 8 + b ^ 8)) := by
    nlinarith [sq_nonneg (a ^ 4 - b ^ 4)]
  calc (a + b) ^ 8 = ((a + b) ^ 2) ^ 4 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
    _ = 16 * ((a ^ 2 + b ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ 16 * (2 * (a ^ 4 + b ^ 4)) ^ 2 := by nlinarith [h2']
    _ = 64 * (a ^ 4 + b ^ 4) ^ 2 := by ring
    _ ≤ 64 * (2 * (a ^ 8 + b ^ 8)) := by nlinarith [h3]
    _ = 2 ^ 7 * (a ^ 8 + b ^ 8) := by ring

/-- 逐点的模长界（`T1_B = p·T1_S + Tξ_B` 与二项式界）。 -/
theorem norm_Ssum_pow_le {p : ℝ} (hp0 : 0 ≤ p) (P : Polynomial ℤ)
    {S B : Finset ℕ} (hBS : B ⊆ S) (α : ℝ) :
    ‖Ssum P B α‖ ^ 8 ≤ 2 ^ 7 * (p ^ 8 * ‖Ssum P S α‖ ^ 8 + ‖Txi S p B (ePha P α)‖ ^ 8) := by
  have hT := T1_eq P p hBS α
  have hnp : ‖((p : ℝ) : ℂ) * Ssum P S α‖ = p * ‖Ssum P S α‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0]
  have hnorm : ‖Ssum P B α‖ ≤ p * ‖Ssum P S α‖ + ‖Txi S p B (ePha P α)‖ := by
    rw [← hT]
    refine le_trans (norm_add_le _ _) (le_of_eq ?_)
    rw [hnp]
  calc ‖Ssum P B α‖ ^ 8 ≤ (p * ‖Ssum P S α‖ + ‖Txi S p B (ePha P α)‖) ^ 8 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 8
    _ ≤ 2 ^ 7 * ((p * ‖Ssum P S α‖) ^ 8 + ‖Txi S p B (ePha P α)‖ ^ 8) :=
        pow_eight_add_le (by positivity) (norm_nonneg _)
    _ = 2 ^ 7 * (p ^ 8 * ‖Ssum P S α‖ ^ 8 + ‖Txi S p B (ePha P α)‖ ^ 8) := by ring

/-! ## §8 对角项装配（任务书 ①）

目标：`Σ_B W B·E₄(P,B) ≤ 2⁷(p⁸·E₄(P,S) + 4·8⁸m⁴)`，其中 `m = p·#S`。
-/

/-- 逐点加权八次范数和 `Σ_B W B·‖S_{P,B}(α)‖⁸`。 -/
def WN (p q : ℝ) (S : Finset ℕ) (P : Polynomial ℤ) (α : ℝ) : ℝ :=
  ∑ B ∈ S.powerset, wgt p q S.card B * ‖Ssum P B α‖ ^ 8

/-- 逐点中心化加权八次范数和 `Σ_B W B·‖Tξ(B)‖⁸`。 -/
def WNxi (p q : ℝ) (S : Finset ℕ) (P : Polynomial ℤ) (α : ℝ) : ℝ :=
  ∑ B ∈ S.powerset, wgt p q S.card B * ‖Txi S p B (ePha P α)‖ ^ 8

/-- `WN` 对 `α` 连续。 -/
theorem continuous_WN (p q : ℝ) (S : Finset ℕ) (P : Polynomial ℤ) :
    Continuous (WN p q S P) := by
  change Continuous
    (fun α : ℝ => ∑ B ∈ S.powerset, wgt p q S.card B * ‖Ssum P B α‖ ^ 8)
  exact continuous_finset_sum_aux _
    (fun B α => wgt p q S.card B * ‖Ssum P B α‖ ^ 8)
    (fun B => (((continuous_Ssum P B).norm).pow 8).const_mul (wgt p q S.card B))

/-- `WNxi` 对 `α` 连续。 -/
theorem continuous_WNxi (p q : ℝ) (S : Finset ℕ) (P : Polynomial ℤ) :
    Continuous (WNxi p q S P) := by
  change Continuous
    (fun α : ℝ => ∑ B ∈ S.powerset, wgt p q S.card B * ‖Txi S p B (ePha P α)‖ ^ 8)
  exact continuous_finset_sum_aux _
    (fun B α => wgt p q S.card B * ‖Txi S p B (ePha P α)‖ ^ 8)
    (fun B => (((continuous_Txi_pha P S p B).norm).pow 8).const_mul (wgt p q S.card B))

/-- 有限加权和与积分交换（同时给出可积性）。 -/
theorem sum_mul_integral_aux {ι : Type*} (t : Finset ι) (c : ι → ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    IntervalIntegrable (fun α : ℝ => ∑ i ∈ t, c i * f i α) MeasureTheory.volume (0 : ℝ) 1 ∧
      ∑ i ∈ t, c i * (∫ α in (0 : ℝ)..1, f i α)
        = ∫ α in (0 : ℝ)..1, ∑ i ∈ t, c i * f i α := by
  classical
  induction t using Finset.induction with
  | empty =>
      constructor
      · simpa using
          (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).intervalIntegrable (0 : ℝ) 1
      · simp
  | insert a s ha ih =>
      have hia : IntervalIntegrable (fun α : ℝ => c a * f a α) MeasureTheory.volume (0 : ℝ) 1 :=
        ((hf a).const_mul (c a)).intervalIntegrable 0 1
      constructor
      · have h := hia.add ih.1
        simpa only [Finset.sum_insert ha] using h
      · have e1 : (∫ α in (0 : ℝ)..1, ∑ i ∈ insert a s, c i * f i α)
            = ∫ α in (0 : ℝ)..1, (c a * f a α + ∑ i ∈ s, c i * f i α) := by
          congr 1
          funext α
          rw [Finset.sum_insert ha]
        rw [Finset.sum_insert ha, ih.2, e1, intervalIntegral.integral_add hia ih.1,
          intervalIntegral.integral_const_mul]

/-- **`Σ_B W B·E₄(P,B) = ∫₀¹ WN`**（积分与有限加权和交换）。 -/
theorem sum_wgt_mul_E4 (p q : ℝ) (S : Finset ℕ) (P : Polynomial ℤ) :
    ∑ B ∈ S.powerset, wgt p q S.card B * E4 P B
      = ∫ α in (0 : ℝ)..1, WN p q S P α := by
  have h := (sum_mul_integral_aux S.powerset (fun B => wgt p q S.card B)
    (fun B α => ‖Ssum P B α‖ ^ 8)
    (fun B => ((continuous_Ssum P B).norm).pow 8)).2
  have hEq : (∫ α in (0 : ℝ)..1, ∑ B ∈ S.powerset, wgt p q S.card B * ‖Ssum P B α‖ ^ 8)
      = ∫ α in (0 : ℝ)..1, WN p q S P α := rfl
  rw [← hEq]
  simpa only [E4] using h

/-- 权重非负。 -/
theorem wgt_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (N : ℕ) (B : Finset ℕ) :
    0 ≤ wgt p q N B := by
  unfold wgt
  positivity

/-- 归一化（`p + q = 1` 形式）。 -/
theorem sum_wgt_one' {p q : ℝ} (hpq : p + q = 1) (S : Finset ℕ) :
    ∑ B ∈ S.powerset, wgt p q S.card B = 1 := by
  have h : q = 1 - p := by linarith
  rw [h]
  exact sum_wgt_one p S

/-- 常数因子与 `Σ_B W B` 的合并（`Σ_B W B = 1`）。 -/
theorem wgt_sum_smul {p q : ℝ} (hpq : p + q = 1) (S : Finset ℕ) (c X : ℝ)
    (Y : Finset ℕ → ℝ) :
    ∑ B ∈ S.powerset, wgt p q S.card B * (c * (X + Y B))
      = c * (X + ∑ B ∈ S.powerset, wgt p q S.card B * Y B) := by
  have h1 : ∑ B ∈ S.powerset, wgt p q S.card B * (c * (X + Y B))
      = c * ∑ B ∈ S.powerset, wgt p q S.card B * (X + Y B) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun B _ => by ring)
  have h2 : ∑ B ∈ S.powerset, wgt p q S.card B * (X + Y B)
      = (∑ B ∈ S.powerset, wgt p q S.card B) * X
        + ∑ B ∈ S.powerset, wgt p q S.card B * Y B := by
    simp only [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  rw [h1, h2, sum_wgt_one' hpq S]
  ring

/-- **逐点加权界**：`WN ≤ 2⁷(p⁸‖T1_S‖⁸ + WNxi)`。 -/
theorem sum_wgt_norm_le {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ℕ) (P : Polynomial ℤ) (α : ℝ) :
    WN p q S P α ≤ 2 ^ 7 * (p ^ 8 * ‖Ssum P S α‖ ^ 8 + WNxi p q S P α) := by
  classical
  have hq0 : 0 ≤ q := by linarith
  have hpt : ∀ B ∈ S.powerset, wgt p q S.card B * ‖Ssum P B α‖ ^ 8
      ≤ wgt p q S.card B
        * (2 ^ 7 * (p ^ 8 * ‖Ssum P S α‖ ^ 8 + ‖Txi S p B (ePha P α)‖ ^ 8)) := by
    intro B hB
    have hBS : B ⊆ S := Finset.mem_powerset.mp hB
    exact mul_le_mul_of_nonneg_left (norm_Ssum_pow_le hp0 P hBS α) (wgt_nonneg hp0 hq0 _ _)
  refine le_trans (Finset.sum_le_sum hpt) (le_of_eq ?_)
  exact wgt_sum_smul hpq S (2 ^ 7) (p ^ 8 * ‖Ssum P S α‖ ^ 8)
    (fun B => ‖Txi S p B (ePha P α)‖ ^ 8)

set_option maxHeartbeats 1600000 in
/-- **① 本体**：`Σ_B W B·E₄(P,B) ≤ 2⁷(p⁸·E₄(P,S) + 4·8⁸·(p·#S)⁴)`。 -/
theorem weighted_E4_le {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ℕ) (P : Polynomial ℤ) (hm : 1 ≤ p * (S.card : ℝ)) :
    ∑ B ∈ S.powerset, wgt p q S.card B * E4 P B
      ≤ 2 ^ 7 * (p ^ 8 * E4 P S + 4 * 8 ^ 8 * (p * (S.card : ℝ)) ^ 4) := by
  classical
  have hXint : IntervalIntegrable (fun α : ℝ => ‖Ssum P S α‖ ^ 8) MeasureTheory.volume (0 : ℝ) 1 :=
    (((continuous_Ssum P S).norm).pow 8).intervalIntegrable 0 1
  have hWNint : IntervalIntegrable (WN p q S P) MeasureTheory.volume (0 : ℝ) 1 :=
    (continuous_WN p q S P).intervalIntegrable 0 1
  have hWNxiint : IntervalIntegrable (WNxi p q S P) MeasureTheory.volume (0 : ℝ) 1 :=
    (continuous_WNxi p q S P).intervalIntegrable 0 1
  have hGint : IntervalIntegrable
      (fun α : ℝ => 2 ^ 7 * (p ^ 8 * ‖Ssum P S α‖ ^ 8 + WNxi p q S P α))
      MeasureTheory.volume (0 : ℝ) 1 :=
    (((hXint.const_mul (p ^ 8)).add hWNxiint).const_mul (2 ^ 7))
  have hstep1 : (∫ α in (0 : ℝ)..1, WN p q S P α)
      ≤ ∫ α in (0 : ℝ)..1, 2 ^ 7 * (p ^ 8 * ‖Ssum P S α‖ ^ 8 + WNxi p q S P α) :=
    intervalIntegral.integral_mono_on (by norm_num) hWNint hGint
      (fun α _ => sum_wgt_norm_le hpq hp0 hp1 S P α)
  have hGval : (∫ α in (0 : ℝ)..1, 2 ^ 7 * (p ^ 8 * ‖Ssum P S α‖ ^ 8 + WNxi p q S P α))
      = 2 ^ 7 * (p ^ 8 * E4 P S + ∫ α in (0 : ℝ)..1, WNxi p q S P α) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_add (hXint.const_mul (p ^ 8)) hWNxiint,
      intervalIntegral.integral_const_mul]
    simp only [E4]
  have hconst : (∫ α in (0 : ℝ)..1, (4 * 8 ^ 8 * (p * (S.card : ℝ)) ^ 4))
      = 4 * 8 ^ 8 * (p * (S.card : ℝ)) ^ 4 := by
    rw [intervalIntegral.integral_const]
    simp
  have hBs : (∫ α in (0 : ℝ)..1, WNxi p q S P α) ≤ 4 * 8 ^ 8 * (p * (S.card : ℝ)) ^ 4 := by
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) hWNxiint
      (continuous_const.intervalIntegrable 0 1) (fun α _ => ?_)
    exact le_trans (le_abs_self _)
      (weighted_norm_pow_eight_le hpq hp0 hp1 S (ePha P α) (ePha_norm P α) hm)
  rw [sum_wgt_mul_E4]
  refine le_trans hstep1 ?_
  rw [hGval]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  linarith [hBs]

/-! ## §9 `M ≤ 13` 分支与最终 `M^ε` 装配（任务书 ③）

定义 `p = min (2n/M) 1`（保证 `p ≤ 1`，使 `q = 1 − p ≥ 0` 而权重非负），
`B1avg` 为加权和 `Σ_B wgt p q M B · E₄(P,B)`，然后：

* `M ≤ 13`：`E₄(P,B) ≤ #B⁸ ≤ M⁸ ≤ 13⁸`，取 `C ≥ 13⁸` 吃掉；
* `M ≥ 14`：`weighted_E4_le` + `A1_consequence`，
  `p⁸E₄([M]) ≤ (2n/M)⁸·C₁M^εM⁵ = 2⁸C₁n⁸M^ε/M³`，
  `4·8⁸(pM)⁴ ≤ 4·8⁸(2n)⁴ = 64·8⁸n⁴`，
  最后用 `M^ε ≥ 1` 把两块都乘上 `M^ε` 收成 `M^ε(n⁴ + n⁸/M³)`。
-/

/-- `p = min (2n/M) 1`。 -/
def pB1 (M n : ℕ) : ℝ := min (2 * (n : ℝ) / (M : ℝ)) 1

/-- `q = 1 - p`。 -/
def qB1 (M n : ℕ) : ℝ := 1 - pB1 M n

/-- **B1 的加权平均量** `Σ_{B⊆[1,M]} wgt p q M B · E₄(P,B)`。 -/
def B1avg (P : Polynomial ℤ) (M n : ℕ) : ℝ :=
  ∑ B ∈ (Finset.Icc 1 M).powerset,
    wgt (pB1 M n) (qB1 M n) ((Finset.Icc 1 M).card) B * E4 P B

/-- `(Finset.Icc 1 M).card = M`。 -/
theorem card_Icc_one (M : ℕ) : (Finset.Icc 1 M).card = M := by
  rw [Nat.card_Icc]
  omega

theorem pB1_nonneg (M n : ℕ) : 0 ≤ pB1 M n := by
  unfold pB1
  exact le_min (div_nonneg (by positivity) (Nat.cast_nonneg M)) (by norm_num)

theorem pB1_le_one (M n : ℕ) : pB1 M n ≤ 1 := min_le_right _ _

theorem pB1_le_ratio (M n : ℕ) : pB1 M n ≤ 2 * (n : ℝ) / (M : ℝ) := min_le_left _ _

theorem pB1_add_qB1 (M n : ℕ) : pB1 M n + qB1 M n = 1 := by
  unfold qB1
  ring

theorem qB1_nonneg (M n : ℕ) : 0 ≤ qB1 M n := by
  have h := pB1_le_one M n
  unfold qB1
  linarith

/-- `E₄(P,A) ≤ #A⁸`（`‖S‖ ≤ #A` 逐点，再对常数积分）。 -/
theorem E4_le_card_pow (P : Polynomial ℤ) (A : Finset ℕ) : E4 P A ≤ (A.card : ℝ) ^ 8 := by
  have hnorm : ∀ α : ℝ, ‖Ssum P A α‖ ≤ (A.card : ℝ) := by
    intro α
    change ‖∑ a ∈ A, efun (P.eval (a : ℤ)) α‖ ≤ (A.card : ℝ)
    refine le_trans (norm_sum_le A (fun a => efun (P.eval (a : ℤ)) α)) ?_
    have h1 : (∑ a ∈ A, ‖efun (P.eval (a : ℤ)) α‖) = ∑ _a ∈ A, (1 : ℝ) :=
      Finset.sum_congr rfl (fun a _ => efun_norm _ _)
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpt : ∀ α : ℝ, ‖Ssum P A α‖ ^ 8 ≤ (A.card : ℝ) ^ 8 := by
    intro α
    exact pow_le_pow_left₀ (norm_nonneg _) (hnorm α) 8
  have hconst : (∫ α in (0 : ℝ)..1, ((A.card : ℝ) ^ 8)) = (A.card : ℝ) ^ 8 := by
    rw [intervalIntegral.integral_const]
    simp
  rw [E4, ← hconst]
  exact intervalIntegral.integral_mono_on (by norm_num)
    ((((continuous_Ssum P A).norm).pow 8).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) (fun α _ => hpt α)

/-- **小 `M` 分支**：`B1avg ≤ M⁸`（`M ≥ 2`）。 -/
theorem B1avg_le_pow (P : Polynomial ℤ) (M n : ℕ) (hM : 2 ≤ M) :
    B1avg P M n ≤ (M : ℝ) ^ 8 := by
  unfold B1avg
  have hstep : ∀ B ∈ (Finset.Icc 1 M).powerset,
      wgt (pB1 M n) (qB1 M n) ((Finset.Icc 1 M).card) B * E4 P B
        ≤ wgt (pB1 M n) (qB1 M n) ((Finset.Icc 1 M).card) B * (M : ℝ) ^ 8 := by
    intro B hB
    have hBS : B ⊆ Finset.Icc 1 M := Finset.mem_powerset.mp hB
    have hcard : B.card ≤ M := by
      have h1 := Finset.card_le_card hBS
      rwa [card_Icc_one] at h1
    have h1 : E4 P B ≤ (B.card : ℝ) ^ 8 := E4_le_card_pow P B
    have h2 : (B.card : ℝ) ^ 8 ≤ (M : ℝ) ^ 8 := by
      have h3 : (B.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
      exact pow_le_pow_left₀ (Nat.cast_nonneg B.card) h3 8
    exact mul_le_mul_of_nonneg_left (le_trans h1 h2)
      (wgt_nonneg (pB1_nonneg M n) (qB1_nonneg M n) _ _)
  refine le_trans (Finset.sum_le_sum hstep) (le_of_eq ?_)
  rw [← Finset.sum_mul, sum_wgt_one' (pB1_add_qB1 M n), one_mul]

/-- `M^ε ≥ 1`（`M ≥ 1`、`ε ≥ 0`）。 -/
theorem one_le_rpow_nat {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε) :
    1 ≤ (M : ℝ) ^ ε := by
  have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  simpa using Real.one_le_rpow h1 hε

/-- **关键代数恒等式**：`(2c/m)⁸·(D·E·m⁵) = 2⁸·D·c⁸·E/m³`。

`E` 在应用里取 `M^ε`（`rpow` 在这里只是一个原子）。 -/
theorem ratio_ident {c D E m : ℝ} (hm : 0 < m) :
    (2 * c / m) ^ 8 * (D * E * m ^ 5) = 256 * D * c ^ 8 * E / m ^ 3 := by
  have hmne : m ≠ 0 := ne_of_gt hm
  have h1 : (2 * c / m) ^ 8 = (2 * c) ^ 8 / m ^ 8 := by rw [div_pow]
  have h2 : (2 * c) ^ 8 = 256 * c ^ 8 := by
    rw [mul_pow]
    norm_num
  rw [h1, h2]
  field_simp

/-- **`M ≥ 14` 主路**：把 `weighted_E4_le` 的两块分别算到底。 -/
theorem B1avg_bound_main (P : Polynomial ℤ) (M n : ℕ) (hM : 14 ≤ M) (hn1 : 1 ≤ n)
    (hMn : n ≤ M) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) {ε : ℝ} (hε : 0 < ε)
    (hA1 : E4 P (Finset.Icc 1 M) ≤ C₁ * (M : ℝ) ^ ε * (M : ℝ) ^ 5) :
    B1avg P M n
      ≤ 2 ^ 7 * (256 * C₁ * (n : ℝ) ^ 8 * (M : ℝ) ^ ε / (M : ℝ) ^ 3
          + 64 * 8 ^ 8 * (n : ℝ) ^ 4) := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by
    have : (14 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hMne : ((M : ℝ)) ≠ 0 := ne_of_gt hM0
  have hp0 : 0 ≤ pB1 M n := pB1_nonneg M n
  have hp1 : pB1 M n ≤ 1 := pB1_le_one M n
  have hpq : pB1 M n + qB1 M n = 1 := pB1_add_qB1 M n
  have hratio0 : (0 : ℝ) ≤ 2 * (n : ℝ) / (M : ℝ) :=
    div_nonneg (by positivity) (le_of_lt hM0)
  have hE40 : 0 ≤ E4 P (Finset.Icc 1 M) := by
    rw [E4]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun u _ => by positivity)
  -- `1 ≤ p·#S`
  have hm : 1 ≤ pB1 M n * ((Finset.Icc 1 M).card : ℝ) := by
    rw [card_Icc_one]
    rcases le_total (2 * (n : ℝ) / (M : ℝ)) 1 with hle | hge
    · unfold pB1
      rw [min_eq_left hle, div_mul_cancel₀ _ hMne]
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    · unfold pB1
      rw [min_eq_right hge]
      have h14 : (14 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
  have hW := weighted_E4_le (p := pB1 M n) (q := qB1 M n) hpq hp0 hp1
    (Finset.Icc 1 M) P hm
  -- 第一块：`p⁸·E₄([M])`
  have hterm1 : (pB1 M n) ^ 8 * E4 P (Finset.Icc 1 M)
      ≤ 256 * C₁ * (n : ℝ) ^ 8 * (M : ℝ) ^ ε / (M : ℝ) ^ 3 := by
    have hp8 : (pB1 M n) ^ 8 ≤ (2 * (n : ℝ) / (M : ℝ)) ^ 8 :=
      pow_le_pow_left₀ hp0 (pB1_le_ratio M n) 8
    have hstep : (pB1 M n) ^ 8 * E4 P (Finset.Icc 1 M)
        ≤ (2 * (n : ℝ) / (M : ℝ)) ^ 8 * (C₁ * (M : ℝ) ^ ε * (M : ℝ) ^ 5) :=
      mul_le_mul hp8 hA1 hE40 (by positivity)
    refine le_trans hstep (le_of_eq ?_)
    rw [ratio_ident hM0]
  -- 第二块：`4·8⁸·(p·#S)⁴`
  have hterm2 : 4 * 8 ^ 8 * (pB1 M n * ((Finset.Icc 1 M).card : ℝ)) ^ 4
      ≤ 64 * 8 ^ 8 * (n : ℝ) ^ 4 := by
    rw [card_Icc_one]
    have hpm : pB1 M n * (M : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : pB1 M n * (M : ℝ) ≤ (2 * (n : ℝ) / (M : ℝ)) * (M : ℝ) :=
        mul_le_mul_of_nonneg_right (pB1_le_ratio M n) (le_of_lt hM0)
      rwa [div_mul_cancel₀ _ hMne] at h1
    have hpm0 : 0 ≤ pB1 M n * (M : ℝ) := mul_nonneg hp0 (le_of_lt hM0)
    have hp4 : (pB1 M n * (M : ℝ)) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hpm0 hpm 4
    have h2n : (2 * (n : ℝ)) ^ 4 = 16 * (n : ℝ) ^ 4 := by
      rw [mul_pow]
      norm_num
    have hfin : 4 * 8 ^ 8 * (pB1 M n * (M : ℝ)) ^ 4 ≤ 4 * 8 ^ 8 * (16 * (n : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left (by rw [← h2n]; exact hp4) (by norm_num)
    calc 4 * 8 ^ 8 * (pB1 M n * (M : ℝ)) ^ 4 ≤ 4 * 8 ^ 8 * (16 * (n : ℝ) ^ 4) := hfin
      _ = 64 * 8 ^ 8 * (n : ℝ) ^ 4 := by ring
  refine le_trans hW ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact add_le_add hterm1 hterm2

/-- 把 `2⁷(A + B)` 收成 `C·M^ε·(n⁴ + n⁸/M³)`（`M ≥ 2`、`n ≥ 1`）。 -/
theorem tail_reshape (M n : ℕ) (hM : 2 ≤ M) (hn1 : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) {C : ℝ}
    (hC : 2 ^ 7 * max (256 * C₁) (64 * 8 ^ 8) ≤ C) (hC0 : 0 ≤ C) :
    2 ^ 7 * (256 * C₁ * (n : ℝ) ^ 8 * (M : ℝ) ^ ε / (M : ℝ) ^ 3
        + 64 * 8 ^ 8 * (n : ℝ) ^ 4)
      ≤ C * (M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) := by
  have hM1 : 1 ≤ M := by omega
  have hMe : 1 ≤ (M : ℝ) ^ ε := one_le_rpow_nat hM1 (le_of_lt hε)
  have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    simpa using one_le_pow₀ h (n := 4)
  have hn40 : (0 : ℝ) ≤ (n : ℝ) ^ 4 := le_trans (by norm_num) hn4
  have hMe0 : (0 : ℝ) ≤ (M : ℝ) ^ ε := le_trans (by norm_num) hMe
  have hK1 : 256 * C₁ ≤ max (256 * C₁) (64 * 8 ^ 8) := le_max_left _ _
  have hK2 : 64 * 8 ^ 8 ≤ max (256 * C₁) (64 * 8 ^ 8) := le_max_right _ _
  have htermA : 256 * C₁ * (n : ℝ) ^ 8 * (M : ℝ) ^ ε / (M : ℝ) ^ 3
      ≤ max (256 * C₁) (64 * 8 ^ 8) * ((M : ℝ) ^ ε * ((n : ℝ) ^ 8 / (M : ℝ) ^ 3)) := by
    have heq : 256 * C₁ * (n : ℝ) ^ 8 * (M : ℝ) ^ ε / (M : ℝ) ^ 3
        = (256 * C₁) * ((M : ℝ) ^ ε * ((n : ℝ) ^ 8 / (M : ℝ) ^ 3)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hK1 (by positivity)
  have htermB : 64 * 8 ^ 8 * (n : ℝ) ^ 4
      ≤ max (256 * C₁) (64 * 8 ^ 8) * ((M : ℝ) ^ ε * (n : ℝ) ^ 4) := by
    have h1 : (n : ℝ) ^ 4 ≤ (M : ℝ) ^ ε * (n : ℝ) ^ 4 := by
      simpa using mul_le_mul_of_nonneg_right hMe hn40
    have h2 : 64 * 8 ^ 8 * (n : ℝ) ^ 4 ≤ 64 * 8 ^ 8 * ((M : ℝ) ^ ε * (n : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3 : 64 * 8 ^ 8 * ((M : ℝ) ^ ε * (n : ℝ) ^ 4)
        ≤ max (256 * C₁) (64 * 8 ^ 8) * ((M : ℝ) ^ ε * (n : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_right hK2 (by positivity)
    linarith
  have hadd : 256 * C₁ * (n : ℝ) ^ 8 * (M : ℝ) ^ ε / (M : ℝ) ^ 3
        + 64 * 8 ^ 8 * (n : ℝ) ^ 4
      ≤ max (256 * C₁) (64 * 8 ^ 8) * ((M : ℝ) ^ ε * ((n : ℝ) ^ 8 / (M : ℝ) ^ 3))
        + max (256 * C₁) (64 * 8 ^ 8) * ((M : ℝ) ^ ε * (n : ℝ) ^ 4) :=
    add_le_add htermA htermB
  refine le_trans (mul_le_mul_of_nonneg_left hadd (by norm_num)) ?_
  have hKR : (0 : ℝ) ≤ max (256 * C₁) (64 * 8 ^ 8) := by positivity
  calc 2 ^ 7 * (max (256 * C₁) (64 * 8 ^ 8) * ((M : ℝ) ^ ε * ((n : ℝ) ^ 8 / (M : ℝ) ^ 3))
        + max (256 * C₁) (64 * 8 ^ 8) * ((M : ℝ) ^ ε * (n : ℝ) ^ 4))
      = (2 ^ 7 * max (256 * C₁) (64 * 8 ^ 8)) * ((M : ℝ) ^ ε
          * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3)) := by ring
    _ ≤ C * ((M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3)) := by
        refine mul_le_mul_of_nonneg_right hC (by positivity)
    _ = C * (M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) := by ring

/-- **B1 上界（以 A1 型均值界为显式假设）** —— 任务书的最终目标。 -/
theorem B1_upper_of_A1 (P : Polynomial ℤ) (hA1hyp : A1Hyp (E4 P)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      ∀ n : ℕ, 1 ≤ n → n ≤ M →
        B1avg P M n
          ≤ C * (M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hbound⟩ := A1_consequence (E4 P) hA1hyp hε
  refine ⟨max (2 ^ 7 * max (256 * C₁) (64 * 8 ^ 8)) (13 ^ 8), ?_, ?_⟩
  · refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 13 ^ 8) (le_max_right _ _)
  · intro M hM n hn1 hnM
    have hC0 : (0 : ℝ) ≤ max (2 ^ 7 * max (256 * C₁) (64 * 8 ^ 8)) (13 ^ 8) := by positivity
    by_cases hM14 : 14 ≤ M
    · exact le_trans
        (B1avg_bound_main P M n hM14 hn1 hnM hC₁ hε (hbound M (by omega)))
        (tail_reshape M n hM hn1 hε hC₁ (le_max_left _ _) hC0)
    · have hMle : M ≤ 13 := by omega
      have hb : B1avg P M n ≤ (M : ℝ) ^ 8 := B1avg_le_pow P M n hM
      have hM18 : (M : ℝ) ^ 8 ≤ 13 ^ 8 := by
        have h3 : (M : ℝ) ≤ 13 := by exact_mod_cast hMle
        calc (M : ℝ) ^ 8 ≤ (13 : ℝ) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg M) h3 8
          _ = 13 ^ 8 := by norm_num
      have hMe : 1 ≤ (M : ℝ) ^ ε := one_le_rpow_nat (by omega) (le_of_lt hε)
      have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
        have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        simpa using one_le_pow₀ h (n := 4)
      have hfac : 1 ≤ (M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) := by
        have hA : (1 : ℝ) ≤ (n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3 := by
          have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 8 / (M : ℝ) ^ 3 := by positivity
          linarith
        simpa using mul_le_mul hMe hA (by norm_num) (le_trans (by norm_num) hMe)
      calc B1avg P M n ≤ (M : ℝ) ^ 8 := hb
        _ ≤ 13 ^ 8 := hM18
        _ ≤ max (2 ^ 7 * max (256 * C₁) (64 * 8 ^ 8)) (13 ^ 8) := le_max_right _ _
        _ = max (2 ^ 7 * max (256 * C₁) (64 * 8 ^ 8)) (13 ^ 8) * 1 := by ring
        _ ≤ max (2 ^ 7 * max (256 * C₁) (64 * 8 ^ 8)) (13 ^ 8)
              * ((M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left hfac hC0
        _ = max (2 ^ 7 * max (256 * C₁) (64 * 8 ^ 8)) (13 ^ 8) * (M : ℝ) ^ ε
              * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) := by ring

/-! ## §10 碰撞计数（搬自 `v3/b1/B1_Integral.lean` §2，`tupleSet` 换成 `tupleSet4`） -/

/-- 4 元组的 `P`-和。 -/
abbrev sval4 (P : Polynomial ℤ) (u : Fin 4 → ℕ) : ℤ :=
  ∑ i : Fin 4, Polynomial.eval ((u i : ℕ) : ℤ) P

/-- **碰撞集**：`A⁴ × A⁴` 中 `P`-和相等的对。 -/
abbrev E4set (P : Polynomial ℤ) (A : Finset ℕ) : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  ((tupleSet4 A) ×ˢ (tupleSet4 A)).filter (fun z => sval4 P z.1 = sval4 P z.2)

/-! ### 相位的代数性质（`B1W3_Final.lean` 未收录的部分） -/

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

/-! ### 模长的八次方化为复代数式 -/

/-- `S⁴` 展开为 `tupleSet4` 上的和。 -/
lemma pow_four_eq (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) :
    (Ssum P A α) ^ 4 = ∑ u ∈ tupleSet4 A, efun (sval4 P u) α := by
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
    (conj (Ssum P A α)) ^ 4 = ∑ v ∈ tupleSet4 A, efun (-(sval4 P v)) α := by
  rw [conj_Ssum, Finset.sum_pow']
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← efun_sum]
  congr 1
  simp only [sval4, Finset.sum_neg_distrib]

/-- **关键展开**：`(S S̄)⁴ = Σ_{u,v} e((sval u - sval v)α)`。 -/
lemma key_expansion (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) :
    (Ssum P A α * conj (Ssum P A α)) ^ 4
      = ∑ u ∈ tupleSet4 A, ∑ v ∈ tupleSet4 A, efun (sval4 P u - sval4 P v) α := by
  rw [mul_pow, pow_four_eq, conj_pow_four_eq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  rw [← efun_add, sub_eq_add_neg]

/-! ### 逐项积分 -/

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
      = ∑ u ∈ tupleSet4 A, ∑ v ∈ tupleSet4 A, (if sval4 P u = sval4 P v then (1 : R) else 0) := by
  simp only [E4set]
  rw [Finset.natCast_card_filter, Finset.sum_product]

/-- **积分恒等式**：`∫₀¹ (S S̄)⁴ = #(E4set)`。 -/
theorem integral_key (P : Polynomial ℤ) (A : Finset ℕ) :
    ∫ α in (0 : ℝ)..1, (Ssum P A α * conj (Ssum P A α)) ^ 4 = ((E4set P A).card : ℂ) := by
  have hexp : (∫ α in (0 : ℝ)..1, (Ssum P A α * conj (Ssum P A α)) ^ 4)
      = ∑ u ∈ tupleSet4 A, ∑ v ∈ tupleSet4 A,
          ∫ α in (0 : ℝ)..1, efun (sval4 P u - sval4 P v) α := by
    simp_rw [key_expansion]
    exact integral_sum_sum_efun (0 : ℝ) 1 (tupleSet4 A) (tupleSet4 A)
      (fun u v => sval4 P u - sval4 P v)
  have hsimp : (∑ u ∈ tupleSet4 A, ∑ v ∈ tupleSet4 A,
        ∫ α in (0 : ℝ)..1, efun (sval4 P u - sval4 P v) α)
      = ∑ u ∈ tupleSet4 A, ∑ v ∈ tupleSet4 A,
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

/-! ## §11 配对空间：支撑集与碰撞对 -/

/-- 底集 `S` 上的全部 `4+4` 配对。 -/
def pairSpace (S : Finset ℕ) : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := tupleSet4 S ×ˢ tupleSet4 S

/-- 底集 `S` 上 `P`-和相等的配对（碰撞对）。 -/
def collSpace (P : Polynomial ℤ) (S : Finset ℕ) : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  (pairSpace S).filter (fun z => sval4 P z.1 = sval4 P z.2)

/-- 支撑集（用到的不同元素个数）恰为 `j` 的碰撞对个数。 -/
def pairCnt (P : Polynomial ℤ) (S : Finset ℕ) (j : ℕ) : ℕ :=
  ((collSpace P S).filter (fun z => (Vpair z.1 z.2).card = j)).card

lemma mem_pairSpace {S : Finset ℕ} {z : (Fin 4 → ℕ) × (Fin 4 → ℕ)} :
    z ∈ pairSpace S ↔ z.1 ∈ tupleSet4 S ∧ z.2 ∈ tupleSet4 S := by
  rw [pairSpace, Finset.mem_product]

/-- 碰撞对的刻画：`P`-和相等，且支撑集落在底集里。 -/
lemma mem_collSpace {P : Polynomial ℤ} {S : Finset ℕ} {z : (Fin 4 → ℕ) × (Fin 4 → ℕ)} :
    z ∈ collSpace P S ↔ (sval4 P z.1 = sval4 P z.2 ∧ Vpair z.1 z.2 ⊆ S) := by
  rw [collSpace, Finset.mem_filter, mem_pairSpace]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h3, Vpair_subset (mem_tupleSet4.mp h1) (mem_tupleSet4.mp h2)⟩
  · rintro ⟨h3, h4⟩
    have h1 : z.1 ∈ tupleSet4 S := by
      rw [mem_tupleSet4]
      intro i
      exact h4 (Finset.mem_union_left _ (mem_rngOf z.1 i))
    have h2 : z.2 ∈ tupleSet4 S := by
      rw [mem_tupleSet4]
      intro i
      exact h4 (Finset.mem_union_right _ (mem_rngOf z.2 i))
    exact ⟨⟨h1, h2⟩, h3⟩

/-- 碰撞对的支撑集大小不超过 `8`。 -/
lemma card_Vpair_le_eight_of_mem {P : Polynomial ℤ} {S : Finset ℕ}
    {z : (Fin 4 → ℕ) × (Fin 4 → ℕ)} (hz : z ∈ collSpace P S) :
    (Vpair z.1 z.2).card ≤ 8 :=
  card_Vpair_le_eight z.1 z.2

/-- **碰撞集的两种写法**：`E4set P A` 等于「底集 `S` 上的碰撞对再限制支撑集 ⊂ `A`」。 -/
lemma E4set_eq_filter (P : Polynomial ℤ) {A S : Finset ℕ} (hA : A ⊆ S) :
    E4set P A = (collSpace P S).filter (fun z => Vpair z.1 z.2 ⊆ A) := by
  ext z
  simp only [E4set, collSpace, pairSpace, Finset.mem_filter, Finset.mem_product, mem_tupleSet4]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨fun i => hA (h1 i), fun i => hA (h2 i)⟩, h3⟩,
      Finset.union_subset (rngOf_subset h1) (rngOf_subset h2)⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨fun i => h4 (Finset.mem_union_left _ (mem_rngOf z.1 i)),
            fun i => h4 (Finset.mem_union_right _ (mem_rngOf z.2 i))⟩, h3⟩

/-- **`E₄` 的计数形式**（底集版）：`A ⊆ S` 时 `E₄(P,A)` 数的是碰撞对中支撑集 ⊂ `A` 的那些。 -/
theorem E4_eq_count (P : Polynomial ℤ) {A S : Finset ℕ} (hA : A ⊆ S) :
    E4 P A = (((collSpace P S).filter (fun z => Vpair z.1 z.2 ⊆ A)).card : ℝ) := by
  rw [E4_eq_card, E4set_eq_filter P hA]

/-! ## §12 组合计数：`n` 元子集包含固定 `j` 元集的个数 -/

/-- 包含 `V` 的 `n` 元子集个数（`#V = j ≤ n`）：`C(M−j, n−j)`。 -/
theorem card_filter_powersetCard {n : ℕ} {V S : Finset ℕ} (hVS : V ⊆ S) (hVn : V.card ≤ n) :
    ((S.powersetCard n).filter (fun A => V ⊆ A)).card
      = (S.card - V.card).choose (n - V.card) :=
  Finset.card_filter_powersetCard_subset V S n hVS hVn

/-- `j > n` 时超几何抽样率为 `0`（乘积里第 `i = n` 个因子为零）。 -/
theorem rho_eq_zero_of_lt {n M j : ℕ} (h : n < j) : rho n M j = 0 := by
  classical
  rw [rho]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr h) ?_
  simp

/-- **二项式系数的一步递推**：`C(a,b)·b = C(a−1,b−1)·a`（`1 ≤ b ≤ a`）。 -/
theorem choose_mul_self (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) :
    a.choose b * b = (a - 1).choose (b - 1) * a := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hsub : a - 1 - b' = a - (b' + 1) := by omega
  have ha1 : 1 ≤ a := by omega
  have hmain : (a - 1 + 1).choose (b' + 1) * (b' + 1) = (a - 1).choose b' * (a - 1 + 1) := by
    rw [Nat.choose_succ_succ, Nat.add_mul, Nat.choose_succ_right_eq, hsub, ← Nat.mul_add]
    congr 1
    omega
  rwa [Nat.sub_add_cancel ha1] at hmain

/-- **超几何抽样率的二项式形式**：`C(M−j, n−j) = C(M,n)·ρ_j`（`j ≤ n ≤ M`）。 -/
theorem choose_eq_choose_mul_rho (n M j : ℕ) (hj : j ≤ n) (hnM : n ≤ M) :
    ((M - j).choose (n - j) : ℝ) = (M.choose n : ℝ) * rho n M j := by
  induction j with
  | zero => simp [rho]
  | succ k ih =>
      have hk : k ≤ n := by omega
      have hkM : k < M := by omega
      have ih' := ih hk
      have hrho : rho n M (k + 1) = rho n M k * (((n : ℝ) - k) / ((M : ℝ) - k)) := by
        simp only [rho]
        rw [Finset.prod_range_succ]
      have hMk : ((M : ℝ) - k) ≠ 0 := by
        have h1 : (k : ℝ) < (M : ℝ) := by exact_mod_cast hkM
        have h2 : (0 : ℝ) < (M : ℝ) - k := by linarith
        exact ne_of_gt h2
      have hnk : (((n - k : ℕ)) : ℝ) = (n : ℝ) - k := by
        rw [Nat.cast_sub hk]
      have hMkc : (((M - k : ℕ)) : ℝ) = (M : ℝ) - k := by
        rw [Nat.cast_sub (le_of_lt hkM)]
      have hkey : (M - k).choose (n - k) * (n - k) = (M - k - 1).choose (n - k - 1) * (M - k) :=
        choose_mul_self (M - k) (n - k) (by omega) (by omega)
      have hcast : (((M - k).choose (n - k) : ℕ) : ℝ) * (((n - k : ℕ)) : ℝ)
          = (((M - k - 1).choose (n - k - 1) : ℕ) : ℝ) * (((M - k : ℕ)) : ℝ) := by
        exact_mod_cast hkey
      have hrec : (((M - k).choose (n - k) : ℕ) : ℝ) * (((n : ℝ) - k) / ((M : ℝ) - k))
          = (((M - k - 1).choose (n - k - 1) : ℕ) : ℝ) := by
        have h2 : (((M - k).choose (n - k) : ℕ) : ℝ) * ((n : ℝ) - k)
            = (((M - k - 1).choose (n - k - 1) : ℕ) : ℝ) * ((M : ℝ) - k) := by
          simpa only [← hnk, ← hMkc] using hcast
        rw [mul_div_assoc', h2]
        exact mul_div_cancel_right₀ _ hMk
      calc ((M - (k + 1)).choose (n - (k + 1)) : ℝ)
          = (((M - k - 1).choose (n - k - 1) : ℕ) : ℝ) := by
            rw [show M - (k + 1) = M - k - 1 from by omega,
              show n - (k + 1) = n - k - 1 from by omega]
        _ = (((M - k).choose (n - k) : ℕ) : ℝ) * (((n : ℝ) - k) / ((M : ℝ) - k)) := hrec.symm
        _ = ((M.choose n : ℝ) * rho n M k) * (((n : ℝ) - k) / ((M : ℝ) - k)) := by rw [ih']
        _ = (M.choose n : ℝ) * rho n M (k + 1) := by
            rw [hrho]
            ring

/-- **核心计数恒等式**：包含 `j` 元集 `V` 的 `n` 元子集个数 = `C(M,n)·ρ_j`。 -/
theorem count_A_eq (n : ℕ) {V S : Finset ℕ} (hVS : V ⊆ S) (hnM : n ≤ S.card) :
    ((((S.powersetCard n).filter (fun A => V ⊆ A)).card : ℕ) : ℝ)
      = (S.card.choose n : ℝ) * rho n S.card V.card := by
  by_cases hVn : V.card ≤ n
  · rw [card_filter_powersetCard hVS hVn, choose_eq_choose_mul_rho n S.card V.card hVn hnM]
  · push_neg at hVn
    have hempty : (S.powersetCard n).filter (fun A => V ⊆ A) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A hA hVA
      have h1 : V.card ≤ A.card := Finset.card_le_card hVA
      have h2 : A.card = n := (Finset.mem_powersetCard.mp hA).2
      omega
    rw [hempty, Finset.card_empty, rho_eq_zero_of_lt hVn, Nat.cast_zero, mul_zero]

/-! ## §13 按支撑集大小重新分组 -/

/-- 把碰撞对上的求和按「支撑集大小」分组。 -/
theorem sum_by_card (P : Polynomial ℤ) (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range 9, (pairCnt P S j : ℝ) * f j
      = ∑ z ∈ collSpace P S, f ((Vpair z.1 z.2).card) := by
  classical
  have hbound : ∀ z ∈ collSpace P S, (Vpair z.1 z.2).card ∈ Finset.range 9 := by
    intro z hz
    rw [Finset.mem_range]
    exact Nat.lt_succ_iff.mpr (card_Vpair_le_eight_of_mem hz)
  rw [← Finset.sum_fiberwise_of_maps_to' (s := collSpace P S) (t := Finset.range 9)
    (g := fun z => (Vpair z.1 z.2).card) hbound f]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [pairCnt]

/-! ## §14 `n` 元子集平均的显式公式 -/

/-- **`n` 元子集平均**：`(1/C(M,n))·Σ_{#A=n} E₄(P,A)`。 -/
def B1trueAvg (P : Polynomial ℤ) (M n : ℕ) : ℝ :=
  (∑ A ∈ (Finset.Icc 1 M).powersetCard n, E4 P A) / ((M.choose n : ℝ))

/-- 把 `Σ_{#A=n} E₄(P,A)` 换成碰撞对求和（支撑集 ⊂ `A` 的计数）。 -/
theorem sum_E4_eq_sum_count (P : Polynomial ℤ) {S : Finset ℕ} {n : ℕ} (hnM : n ≤ S.card) :
    ∑ A ∈ S.powersetCard n, E4 P A
      = ∑ z ∈ collSpace P S,
          (((S.powersetCard n).filter (fun A => Vpair z.1 z.2 ⊆ A)).card : ℝ) := by
  classical
  have hstep1 : ∀ A ∈ S.powersetCard n,
      E4 P A = ∑ z ∈ collSpace P S, (if Vpair z.1 z.2 ⊆ A then (1 : ℝ) else 0) := by
    intro A hA
    rw [E4_eq_count P (Finset.mem_powersetCard.mp hA).1, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    split_ifs <;> simp
  calc ∑ A ∈ S.powersetCard n, E4 P A
      = ∑ A ∈ S.powersetCard n,
          ∑ z ∈ collSpace P S, (if Vpair z.1 z.2 ⊆ A then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl hstep1
    _ = ∑ z ∈ collSpace P S,
          ∑ A ∈ S.powersetCard n, (if Vpair z.1 z.2 ⊆ A then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ z ∈ collSpace P S,
          (((S.powersetCard n).filter (fun A => Vpair z.1 z.2 ⊆ A)).card : ℝ) := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun A _ => ?_)
        split_ifs <;> simp

/-- **`B1trueAvg` 的显式公式**：`B1trueAvg = Σ_j N_j·ρ_j`。 -/
theorem B1trueAvg_eq (P : Polynomial ℤ) {M n : ℕ} (hnM : n ≤ M) :
    B1trueAvg P M n
      = ∑ j ∈ Finset.range 9, (pairCnt P (Finset.Icc 1 M) j : ℝ) * rho n M j := by
  have hnM' : n ≤ (Finset.Icc 1 M).card := by
    rw [card_Icc_one]
    exact hnM
  have hpos : (0 : ℝ) < (M.choose n : ℝ) := by
    have h1 : 0 < M.choose n := Nat.choose_pos hnM
    exact_mod_cast h1
  have hne : ((M.choose n : ℝ)) ≠ 0 := ne_of_gt hpos
  have hmain : ∑ A ∈ (Finset.Icc 1 M).powersetCard n, E4 P A
      = (M.choose n : ℝ) * ∑ j ∈ Finset.range 9, (pairCnt P (Finset.Icc 1 M) j : ℝ) * rho n M j := by
    rw [sum_E4_eq_sum_count P hnM']
    have h1 : ∀ z ∈ collSpace P (Finset.Icc 1 M),
        ((((Finset.Icc 1 M).powersetCard n).filter (fun A => Vpair z.1 z.2 ⊆ A)).card : ℝ)
          = ((Finset.Icc 1 M).card.choose n : ℝ) * rho n ((Finset.Icc 1 M).card) (Vpair z.1 z.2).card :=
      fun z hz => count_A_eq n (mem_collSpace.mp hz).2 hnM'
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, card_Icc_one, ← sum_by_card]
  rw [B1trueAvg, hmain, div_eq_iff hne]
  ring

/-! ## §15 加权侧的显式公式：`B1avg = Σ_j N_j p^j` -/

/-- **加权侧的展开**：`Σ_{B ⊆ S} wgt p q #S B · E₄(P,B) = Σ_j N_j p^j`（`p + q = 1`）。

按对 `(u,v)` 双重计数：一对支撑集为 `V`（`#V = j`）的碰撞对被 `B` 计入当且仅当 `V ⊆ B`，
而 `Σ_{B ⊇ V, B ⊆ S} p^{#B} q^{#S−#B} = p^j (p+q)^{#(S\V)} = p^j`。 -/
theorem sum_wgt_mul_E4_eq (P : Polynomial ℤ) (S : Finset ℕ) (p q : ℝ) (hpq : p + q = 1) :
    ∑ B ∈ S.powerset, wgt p q S.card B * E4 P B
      = ∑ j ∈ Finset.range 9, (pairCnt P S j : ℝ) * p ^ j := by
  classical
  have hstep1 : ∀ B ∈ S.powerset,
      wgt p q S.card B * E4 P B
        = ∑ z ∈ collSpace P S,
            wgt p q S.card B * (if Vpair z.1 z.2 ⊆ B then (1 : ℝ) else 0) := by
    intro B hB
    have hBS : B ⊆ S := Finset.mem_powerset.mp hB
    rw [E4_eq_count P hBS, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    split_ifs <;> simp
  calc ∑ B ∈ S.powerset, wgt p q S.card B * E4 P B
      = ∑ B ∈ S.powerset, ∑ z ∈ collSpace P S,
          wgt p q S.card B * (if Vpair z.1 z.2 ⊆ B then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl hstep1
    _ = ∑ z ∈ collSpace P S, ∑ B ∈ S.powerset,
          wgt p q S.card B * (if Vpair z.1 z.2 ⊆ B then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ z ∈ collSpace P S, ∑ B ∈ S.powerset,
          (if Vpair z.1 z.2 ⊆ B then wgt p q S.card B else 0) := by
        refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun B _ => ?_))
        rw [mul_ite, mul_one, mul_zero]
    _ = ∑ z ∈ collSpace P S,
          p ^ (Vpair z.1 z.2).card * (p + q) ^ (S \ Vpair z.1 z.2).card := by
        refine Finset.sum_congr rfl (fun z hz => ?_)
        exact sum_wgt_supset p q (Vpair z.1 z.2) S (mem_collSpace.mp hz).2
    _ = ∑ z ∈ collSpace P S, p ^ (Vpair z.1 z.2).card := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [hpq, one_pow, mul_one]
    _ = ∑ j ∈ Finset.range 9, (pairCnt P S j : ℝ) * p ^ j :=
        (sum_by_card P S (fun j => p ^ j)).symm

/-- **`B1avg` 的显式公式**：`B1avg = Σ_j N_j p^j`。 -/
theorem B1avg_eq_card (P : Polynomial ℤ) (M n : ℕ) :
    B1avg P M n
      = ∑ j ∈ Finset.range 9, (pairCnt P (Finset.Icc 1 M) j : ℝ) * (pB1 M n) ^ j := by
  unfold B1avg
  exact sum_wgt_mul_E4_eq P (Finset.Icc 1 M) (pB1 M n) (qB1 M n) (pB1_add_qB1 M n)

/-! ## §16 `ρ_j ≤ p^j`（`p = min (2n/M) 1`） -/

/-- **`ρ_j ≤ 1`**。`j ≤ n` 时每个因子 `(n−i)/(M−i) ∈ [0,1]`；`j > n` 时 `ρ_j = 0`。 -/
theorem rho_le_one (n M : ℕ) (hnM : n ≤ M) (j : ℕ) : rho n M j ≤ 1 := by
  classical
  by_cases hjn : j ≤ n
  · rw [rho]
    refine Finset.prod_le_one₀ (fun i hi => ?_) (fun i hi => ?_)
    · have hij : i < j := Finset.mem_range.mp hi
      have hiM : i < M := by omega
      have h1 : (0 : ℝ) ≤ (n : ℝ) - i := by
        have h2 : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt (lt_of_lt_of_le hij hjn))
        linarith
      have h2 : (0 : ℝ) ≤ (M : ℝ) - i := by
        have h3 : (i : ℝ) < (M : ℝ) := by exact_mod_cast hiM
        linarith
      exact div_nonneg h1 h2
    · have hij : i < j := Finset.mem_range.mp hi
      have hiM : i < M := by omega
      have hpos : (0 : ℝ) < (M : ℝ) - i := by
        have h3 : (i : ℝ) < (M : ℝ) := by exact_mod_cast hiM
        linarith
      have hle : (n : ℝ) - i ≤ (M : ℝ) - i := by
        have h3 : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
        linarith
      exact (div_le_one hpos).mpr hle
  · have h : n < j := by omega
    rw [rho_eq_zero_of_lt h]
    norm_num

/-- **`ρ_j ≤ p^j`**（`p = min (2n/M) 1`、`j ≤ 8`、`M ≥ 14`）。 -/
theorem rho_le_pB1_pow (n M j : ℕ) (hnM : n ≤ M) (hM : 14 ≤ M) (hj : j ≤ 8) :
    rho n M j ≤ (pB1 M n) ^ j := by
  rcases le_total (2 * (n : ℝ) / (M : ℝ)) 1 with hle | hge
  · have hp : pB1 M n = 2 * (n : ℝ) / (M : ℝ) := min_eq_left hle
    rw [hp]
    exact rho_le_pow n M hnM hM j hj
  · have hp : pB1 M n = 1 := min_eq_right hge
    rw [hp, one_pow]
    exact rho_le_one n M hnM j

/-! ## §17 桥：`n` 元子集平均 ≤ 加权和 -/

/-- **桥（主定理）**：`B1trueAvg ≤ B1avg`（`M ≥ 14`、`n ≤ M`）。**不带任何常数因子**。 -/
theorem B1trueAvg_le_B1avg (P : Polynomial ℤ) {M n : ℕ} (hnM : n ≤ M) (hM : 14 ≤ M) :
    B1trueAvg P M n ≤ B1avg P M n := by
  rw [B1trueAvg_eq P hnM, B1avg_eq_card P M n]
  exact b1avg_le_weighted (fun j => (pairCnt P (Finset.Icc 1 M) j : ℝ)) (rho n M)
    (pB1 M n) (fun j => Nat.cast_nonneg _) (pB1_nonneg M n)
    (fun j hj => rho_le_pB1_pow n M j hnM hM hj)

/-! ## §18 小 `M` 分支：`B1trueAvg ≤ M⁸`（不需要桥） -/

/-- **小 `M` 分支**：`B1trueAvg ≤ M⁸`（任意 `n ≤ M`）。

由 §14 与 `ρ_j ≤ 1` 得 `B1trueAvg ≤ Σ_j N_j = #(碰撞对) ≤ #(S⁴×S⁴) = M⁸`。 -/
theorem B1trueAvg_le_pow (P : Polynomial ℤ) {M n : ℕ} (hnM : n ≤ M) :
    B1trueAvg P M n ≤ (M : ℝ) ^ 8 := by
  have h1 : B1trueAvg P M n ≤ ∑ j ∈ Finset.range 9, (pairCnt P (Finset.Icc 1 M) j : ℝ) := by
    rw [B1trueAvg_eq P hnM]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hρ := rho_le_one n M hnM j
    have h0 : (0 : ℝ) ≤ (pairCnt P (Finset.Icc 1 M) j : ℝ) := Nat.cast_nonneg _
    calc (pairCnt P (Finset.Icc 1 M) j : ℝ) * rho n M j
        ≤ (pairCnt P (Finset.Icc 1 M) j : ℝ) * 1 := mul_le_mul_of_nonneg_left hρ h0
      _ = (pairCnt P (Finset.Icc 1 M) j : ℝ) := mul_one _
  have h2 : ∑ j ∈ Finset.range 9, (pairCnt P (Finset.Icc 1 M) j : ℝ)
      = ((collSpace P (Finset.Icc 1 M)).card : ℝ) := by
    have hconst : ∑ j ∈ Finset.range 9, (pairCnt P (Finset.Icc 1 M) j : ℝ) * (1 : ℝ)
        = ∑ z ∈ collSpace P (Finset.Icc 1 M), (1 : ℝ) :=
      sum_by_card P (Finset.Icc 1 M) (fun _ : ℕ => (1 : ℝ))
    simpa using hconst
  have h3 : ((collSpace P (Finset.Icc 1 M)).card : ℝ) ≤ (M : ℝ) ^ 8 := by
    have hle : (collSpace P (Finset.Icc 1 M)).card ≤ (Finset.Icc 1 M).card ^ 8 := by
      calc (collSpace P (Finset.Icc 1 M)).card ≤ (pairSpace (Finset.Icc 1 M)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = (Finset.Icc 1 M).card ^ 8 := by
            rw [pairSpace, Finset.card_product, card_tupleSet4]
            ring
    rw [card_Icc_one] at hle
    exact_mod_cast hle
  exact le_trans h1 (le_trans (le_of_eq h2) h3)

/-! ## §19 最终定理：`n` 元子集平均版 B1 上界 -/

/-- **B1 上界（`n` 元子集平均版）** —— §17 的桥 + 已有的加权和版 `B1_upper_of_A1`。

对任意 `ε > 0` 存在常数 `C > 0`，使得所有 `M ≥ 2`、`1 ≤ n ≤ M` 都有

  `B1trueAvg P M n ≤ C·M^ε·(n⁴ + n⁸/M³)`。 -/
theorem B1_upper_of_A1_true (P : Polynomial ℤ) (hA1hyp : A1Hyp (E4 P)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      ∀ n : ℕ, 1 ≤ n → n ≤ M →
        B1trueAvg P M n
          ≤ C * (M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) := by
  intro ε hε
  obtain ⟨C, hCpos, hC⟩ := B1_upper_of_A1 P hA1hyp ε hε
  refine ⟨max C (13 ^ 8), ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  · intro M hM n hn1 hnM
    have hM1 : 1 ≤ M := by omega
    have hMe : 1 ≤ (M : ℝ) ^ ε := one_le_rpow_nat hM1 (le_of_lt hε)
    have hMe0 : (0 : ℝ) ≤ (M : ℝ) ^ ε := le_trans (by norm_num) hMe
    have hfac0 : (0 : ℝ) ≤ (M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) := by
      have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3 := by positivity
      exact mul_nonneg hMe0 h0
    by_cases hM14 : 14 ≤ M
    · have hbridge : B1trueAvg P M n ≤ B1avg P M n := B1trueAvg_le_B1avg P hnM hM14
      have havg : B1avg P M n
          ≤ C * ((M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3)) := by
        have h := hC M hM n hn1 hnM
        rwa [mul_assoc] at h
      have hstep : C * ((M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3))
          ≤ max C (13 ^ 8)
              * ((M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hfac0
      have hfin : max C (13 ^ 8)
            * ((M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3))
          = max C (13 ^ 8) * (M : ℝ) ^ ε
              * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) := by ring
      calc B1trueAvg P M n ≤ B1avg P M n := hbridge
        _ ≤ C * ((M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3)) := havg
        _ ≤ max C (13 ^ 8)
              * ((M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3)) := hstep
        _ = max C (13 ^ 8) * (M : ℝ) ^ ε
              * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) := hfin
    · have hMle : M ≤ 13 := by omega
      have hb : B1trueAvg P M n ≤ (M : ℝ) ^ 8 := B1trueAvg_le_pow P hnM
      have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        simpa using one_le_pow₀ h1 (n := 4)
      have hfac : 1 ≤ (M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) := by
        have hA : (1 : ℝ) ≤ (n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3 := by
          have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 8 / (M : ℝ) ^ 3 := by positivity
          linarith
        simpa using mul_le_mul hMe hA (by norm_num) (le_trans (by norm_num) hMe)
      have h13 : (M : ℝ) ^ 8 ≤ 13 ^ 8 := by
        have h3 : (M : ℝ) ≤ 13 := by exact_mod_cast hMle
        calc (M : ℝ) ^ 8 ≤ (13 : ℝ) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg M) h3 8
          _ = 13 ^ 8 := by norm_num
      have hK0 : (0 : ℝ) ≤ max C (13 ^ 8) := by positivity
      calc B1trueAvg P M n ≤ (M : ℝ) ^ 8 := hb
        _ ≤ 13 ^ 8 := h13
        _ ≤ max C (13 ^ 8) := le_max_right _ _
        _ = max C (13 ^ 8) * 1 := by ring
        _ ≤ max C (13 ^ 8)
              * ((M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left hfac hK0
        _ = max C (13 ^ 8) * (M : ℝ) ^ ε
              * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) := by ring

end

end B1W
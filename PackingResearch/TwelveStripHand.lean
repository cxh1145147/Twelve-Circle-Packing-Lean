import PackingResearch.TwelveLocalization

/-!
# Twelve-Circle Six-Point Strip Subcases: Pen-and-Paper & Independent Lean Proof

This module proves `HasSixInStrip x ∨ HasSixInStrip y` and `IsDiamond x y ∨ IsDiamond y x`
for the `3 × 3` grid occupancy subcases resolved by pen-and-paper arguments in response to
`docs/N12_六点条带手证任务书_Gemini4Neon.md`:

- **Section 0**: Exact Appendix interface from the task brief (`rank_pair_bounds`,
  `transverse_gap_sq`, `ClosedStripClaim`, `optimal_from_closed`, `unique_from_closed`).
- **Section 1**: Elementary geometric toolkit (`secant_upper`, `circle_secant`,
  `double_cell_sum`, `delta_linear_bound`, `diag_step_slack`, `domino_slack`,
  `opposite_flank_localization`, `five_strip_same_half_slack`).
- **Section 2**: Complete impossibility of Pattern 2 (`022 / 211 / 211`, corner-empty)
  across all 3 non-conflicting orientations.
- **Section 3**: Impossibility of Pattern 5 orientation `311 / 113 / 131` (`no_empty_cs5_impossible`).
- **Section 4**: Complete proof for Pattern 3 (`202 / 121 / 121`, edge-middle-empty)
  across all 4 orientations (`203` killed; `303` pinned via 7 points and `M ≤ (10/3) M^2`).
- **Section 5**: Complete proof for Pattern 1 (`121 / 202 / 121`, center-empty)
  across both orientations (`cycle4_alternates` + `center_empty_top_bot_pin` via 10 points
  and `M ≤ (11/3) M^2`), yielding `center_empty_strip` and `center_empty_unique`.

This file imports **only** `PackingResearch.TwelveLocalization` and does not depend on
`TwelveEngine`, `TwelveCerts*`, or `TwelveGlobal`.
-/

namespace PackingResearch.Twelve.StripResearch

open PackingResearch.Twelve

/-! ## Section 0: Task Brief Appendix Interface -/

/-- Four of the seven windows locate the three rank pairs. -/
theorem rank_pair_bounds (z : Fin 12 → ℝ) (w : ℝ)
    (_hlo : 0 ≤ z 0) (_hhi : z 11 ≤ 15)
    (h0 : w < z 5 - z 0) (h1 : w < z 6 - z 1)
    (h5 : w < z 10 - z 5) (h6 : w < z 11 - z 6) :
    z 1 < 15 - 2 * w ∧ w < z 5 ∧ z 6 < 15 - w ∧ 2 * w < z 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Squared transverse bound for a pair whose first-coordinate gap is small. -/
theorem transverse_gap_sq (dx dy : ℝ)
    (hnarrow : |dx| < 5 - (1 : ℝ) / 3000) (hsep : 34 ≤ dx ^ 2 + dy ^ 2) :
    34 - (5 - (1 : ℝ) / 3000) ^ 2 < dy ^ 2 := by
  have hs : dx ^ 2 < (5 - (1 : ℝ) / 3000) ^ 2 := by
    simpa only [sq_abs] using
      (sq_lt_sq₀ (abs_nonneg dx) (by norm_num : (0 : ℝ) ≤ 5 - 1 / 3000)).2 hnarrow
  linarith

def ClosedStripClaim : Prop :=
  ∀ x y : Fin 12 → ℝ,
    (∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15) →
    (∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) →
    HasSixInStrip x ∨ HasSixInStrip y

theorem optimal_from_closed (locate : ClosedStripClaim) :
    PackingResearch.IsOptimal 12 radius := by
  apply optimal_of_strip_alternative
  intro x y hw hd
  exact locate x y
    (fun i => ⟨(hw i).1.le, (hw i).2.1.le,
               (hw i).2.2.1.le, (hw i).2.2.2.le⟩)
    (fun i j hij => (hd i j hij).le)

theorem unique_from_closed (locate : ClosedStripClaim) (x y : Fin 12 → ℝ)
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hd : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    IsDiamond x y ∨ IsDiamond y x := by
  rcases locate x y hw hd with ⟨S, a, hS, hs⟩ | ⟨S, a, hS, hs⟩
  · exact Or.inl (one_strip_unique x y hw hd S hS hs)
  · apply Or.inr
    apply one_strip_unique y x
      (fun i => ⟨(hw i).2.2.1, (hw i).2.2.2, (hw i).1, (hw i).2.1⟩)
      _ S hS hs
    intro i j hij
    simpa only [add_comm] using hd i j hij

/-! ## Section 1: Elementary Geometric Toolkit -/

/-- Secant upper bound on `x^2` over a closed interval `[a, b]`. -/
theorem secant_upper {a b x : ℝ} (hlo : a ≤ x) (hhi : x ≤ b) :
    x ^ 2 ≤ (a + b) * x - a * b := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

/-- Linear lower bound implied by `x^2 + y^2 ≥ 34` on a box `[xlo, xhi] × [ylo, yhi]`. -/
theorem circle_secant {x y xlo xhi ylo yhi : ℝ}
    (hx1 : xlo ≤ x) (hx2 : x ≤ xhi) (hy1 : ylo ≤ y) (hy2 : y ≤ yhi)
    (hsep : 34 ≤ x ^ 2 + y ^ 2) :
    34 + xlo * xhi + ylo * yhi ≤ (xlo + xhi) * x + (ylo + yhi) * y := by
  linarith only [secant_upper hx1 hx2, secant_upper hy1 hy2, hsep]

/-- Nonnegative form of `circle_secant`, suitable for explicit Farkas combinations. -/
theorem circle_secant_nonneg {x y xlo xhi ylo yhi : ℝ}
    (hx1 : xlo ≤ x) (hx2 : x ≤ xhi) (hy1 : ylo ≤ y) (hy2 : y ≤ yhi)
    (hsep : 34 ≤ x ^ 2 + y ^ 2) :
    0 ≤ (xlo + xhi) * x + (ylo + yhi) * y - (34 + xlo * xhi + ylo * yhi) :=
  sub_nonneg.mpr (circle_secant hx1 hx2 hy1 hy2 hsep)

/-- Basic bounds in the `2 × 2` corner region `Δ = {(U, V) ∈ [0, 5]^2 : (5 - U)^2 + (5 - V)^2 ≥ 34}`. -/
theorem double_cell_sum {U V : ℝ} (hU : 0 ≤ U) (hU5 : U ≤ 5) (hV : 0 ≤ V) (hV5 : V ≤ 5)
    (hsep : 34 ≤ (5 - U) ^ 2 + (5 - V) ^ 2) :
    U ≤ 2 ∧ V ≤ 2 ∧ U + V ≤ 2 := by
  have h1 : 3 ≤ 5 - U := by nlinarith only [hU5, hV, hV5, hsep]
  have h2 : 3 ≤ 5 - V := by nlinarith only [hV5, hU, hU5, hsep]
  have hU2 : U ≤ 2 := by linarith
  have hV2 : V ≤ 2 := by linarith
  have hsum : U + V ≤ 2 := by
    nlinarith only [hU, hV, hU2, hV2, hsep]
  exact ⟨hU2, hV2, hsum⟩

/-- Convex secant upper bound on `U` in `Δ` over `[a, b]`: if `ga, gb ∈ [0, 5]` lie inside the
disk at `V = a, b`, then `U` lies below the line joining `(a, ga)` and `(b, gb)`. -/
theorem delta_linear_bound {U V a b ga gb : ℝ}
    (_hU0 : 0 ≤ U) (hU5 : U ≤ 5) (ha : a ≤ V) (hb : V ≤ b) (hab : a < b)
    (_hga0 : 0 ≤ ga) (hga5 : ga ≤ 5) (_hgb0 : 0 ≤ gb) (hgb5 : gb ≤ 5)
    (hca : (5 - ga) ^ 2 + (5 - a) ^ 2 ≤ 34)
    (hcb : (5 - gb) ^ 2 + (5 - b) ^ 2 ≤ 34)
    (hsep : 34 ≤ (5 - U) ^ 2 + (5 - V) ^ 2) :
    (b - a) * U ≤ (b - a) * ga + (gb - ga) * (V - a) := by
  set t1 : ℝ := (b - V) / (b - a)
  set t2 : ℝ := (V - a) / (b - a)
  set L : ℝ := ga + (gb - ga) * (V - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlam0 : 0 ≤ t2 := div_nonneg (sub_nonneg.mpr ha) hba.le
  have hlam1 : 0 ≤ t1 := div_nonneg (sub_nonneg.mpr hb) hba.le
  have hsum : t1 + t2 = 1 := by dsimp [t1, t2]; field_simp; ring
  have hL_eq : L = t1 * ga + t2 * gb := by dsimp [L, t1, t2]; field_simp; ring
  have hV_eq : V = t1 * a + t2 * b := by dsimp [t1, t2]; field_simp; ring
  have hL5 : L ≤ 5 := by
    rw [hL_eq]
    nlinarith only [mul_le_mul_of_nonneg_left hga5 hlam1, mul_le_mul_of_nonneg_left hgb5 hlam0, hsum]
  have hconv : (5 - L) ^ 2 + (5 - V) ^ 2 ≤ 34 := by
    have h1 : 5 - (t1 * ga + t2 * gb) = t1 * (5 - ga) + t2 * (5 - gb) := by
      dsimp [t1, t2]; field_simp; ring
    have h2 : 5 - V = t1 * (5 - a) + t2 * (5 - b) := by
      dsimp [t1, t2]; field_simp; ring
    have hid : (5 - L) ^ 2 + (5 - V) ^ 2 =
        t1 * ((5 - ga) ^ 2 + (5 - a) ^ 2) + t2 * ((5 - gb) ^ 2 + (5 - b) ^ 2) -
        t1 * t2 * ((gb - ga) ^ 2 + (b - a) ^ 2) := by
      rw [hL_eq, h1, h2]
      dsimp [t1, t2]; field_simp; ring
    have ht1 : t1 * ((5 - ga) ^ 2 + (5 - a) ^ 2) ≤ t1 * 34 :=
      mul_le_mul_of_nonneg_left hca hlam1
    have ht2 : t2 * ((5 - gb) ^ 2 + (5 - b) ^ 2) ≤ t2 * 34 :=
      mul_le_mul_of_nonneg_left hcb hlam0
    have ht3 : 0 ≤ t1 * t2 * ((gb - ga) ^ 2 + (b - a) ^ 2) := by positivity
    linarith only [hid, ht1, ht2, ht3, hsum]
  have hUL : U ≤ L := by
    by_contra! hgt
    have hsq : (5 - U) ^ 2 < (5 - L) ^ 2 := by
      nlinarith only [hU5, hL5, hgt]
    linarith only [hsep, hconv, hsq]
  have hmul := mul_le_mul_of_nonneg_left hUL hba.le
  have hL_mul : (b - a) * L = (b - a) * ga + (gb - ga) * (V - a) := by
    dsimp [L]; field_simp
  linarith only [hmul, hL_mul]

/-- Diagonal-step inequality `(5 - δ)^2 + (3 + ε)^2 ≥ 34` forces `δ ≤ ε`. -/
theorem diag_step_slack {δ ε : ℝ} (_hδ0 : 0 ≤ δ) (hδ5 : δ ≤ 5) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2)
    (hsep : 34 ≤ (5 - δ) ^ 2 + (3 + ε) ^ 2) : δ ≤ ε := by
  by_contra! hlt
  have h1 : (5 - δ) ^ 2 < (5 - ε) ^ 2 := by nlinarith only [_hδ0, hδ5, hε0, hlt]
  have h2 : (5 - ε) ^ 2 + (3 + ε) ^ 2 - 34 = 2 * ε * (ε - 2) := by ring
  have h3 : 2 * ε * (ε - 2) ≤ 0 := by nlinarith only [hε0, hε2]
  linarith only [hsep, h1, h2, h3]

/-- **Domino Lemma**: A pair of vertically adjacent diagonal `5 × 5` double cells forces a tight
linear slack sum `≤ 1` and restricts all four coordinates. -/
theorem domino_slack {x1 y1 x2 y2 x3 y3 x4 y4 : ℝ}
    (hx1 : 0 ≤ x1 ∧ x1 ≤ 2) (hy1 : 0 ≤ y1 ∧ y1 ≤ 2)
    (hx2 : 3 ≤ x2 ∧ x2 ≤ 5) (hy2 : 3 ≤ y2 ∧ y2 ≤ 5)
    (hx3 : 0 ≤ x3 ∧ x3 ≤ 2) (hy3 : 5 ≤ y3 ∧ y3 ≤ 7)
    (hx4 : 3 ≤ x4 ∧ x4 ≤ 5) (hy4 : 8 ≤ y4 ∧ y4 ≤ 10)
    (h12 : 34 ≤ (x2 - x1) ^ 2 + (y2 - y1) ^ 2)
    (h23 : 34 ≤ (x3 - x2) ^ 2 + (y3 - y2) ^ 2)
    (h34 : 34 ≤ (x4 - x3) ^ 2 + (y4 - y3) ^ 2) :
    x1 + 2 * (5 - x2) + 2 * x3 + (5 - x4) + y1 + (10 - y4) ≤ 1 ∧
    (x1 ≤ 1 ∧ 9 / 2 ≤ x2 ∧ x3 ≤ 1 / 2 ∧ 4 ≤ x4) ∧
    (y1 ≤ 1 ∧ 3 ≤ y2 ∧ y2 ≤ 4 ∧ 6 ≤ y3 ∧ y3 ≤ 7 ∧ 9 ≤ y4) ∧
    ((5 - x2) + (y2 - 3) ≤ 1 ∧ x3 + (y3 - 6) ≤ 1 ∧ x3 ≤ y3 - 6) := by
  have d12 := double_cell_sum (U := x1 + (5 - x2)) (V := y1 + (5 - y2))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by convert h12 using 1; ring)
  have d34 := double_cell_sum (U := x3 + (5 - x4)) (V := (y3 - 5) + (10 - y4))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by convert h34 using 1; ring)
  have d23 := double_cell_sum (U := (5 - x2) + x3) (V := 1 + (y2 - 3) + (7 - y3))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by convert h23 using 1; ring)
  have hsum : x1 + 2 * (5 - x2) + 2 * x3 + (5 - x4) + y1 + (10 - y4) ≤ 1 := by
    linarith only [d12.2.2, d34.2.2, d23.2.2]
  have hy3_ge : 6 ≤ y3 := by linarith only [d12.2.2, d23.2.2, hy1.1, hx1.1, hx2.2, hx3.1]
  have hy2_le : y2 ≤ 4 := by linarith only [d34.2.2, d23.2.2, hy4.2, hx3.1, hx4.2, hx2.2]
  have hdiag : x3 ≤ y3 - 6 := by
    apply diag_step_slack (δ := x3) (ε := y3 - 6)
      hx3.1 (by linarith) (by linarith) (by linarith)
    have hle1 : (x3 - x2) ^ 2 ≤ (5 - x3) ^ 2 := by
      nlinarith only [hx3.1, hx3.2, hx2.1, hx2.2]
    have hle2 : (y3 - y2) ^ 2 ≤ (3 + (y3 - 6)) ^ 2 := by
      nlinarith only [hy2.1, hy2_le, hy3_ge, hy3.2]
    linarith only [h23, hle1, hle2]
  refine ⟨hsum, ⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, hy2.1, hy2_le, hy3_ge, hy3.2, by linarith⟩,
    ⟨by linarith, by linarith, hdiag⟩⟩

/-- **Opposite-Flank Localization Lemma**: A point `P ∈ [5, 10]^2` separated from both
`A ∈ [5, 7] × [3, 5]` and `B ∈ [10, 12] × [8, 10]` is forced into `(5, 131/20) × (169/20, 10)`. -/
theorem opposite_flank_localization {x y ax ay bx by_ : ℝ}
    (hx : 5 ≤ x ∧ x ≤ 10) (hy : 5 ≤ y ∧ y ≤ 10)
    (hax : 5 ≤ ax ∧ ax ≤ 7) (hay : 3 ≤ ay ∧ ay ≤ 5)
    (hbx : 10 ≤ bx ∧ bx ≤ 12) (hby : 8 ≤ by_ ∧ by_ ≤ 10)
    (hPA : 34 ≤ (x - ax) ^ 2 + (y - ay) ^ 2)
    (hPB : 34 ≤ (x - bx) ^ 2 + (y - by_) ^ 2) :
    x < 131 / 20 ∧ 169 / 20 < y := by
  have hPA' : 34 ≤ (max (x - 5) 2) ^ 2 + (y - 3) ^ 2 := by
    have hyA : (y - ay) ^ 2 ≤ (y - 3) ^ 2 := by nlinarith only [hy.1, hay.1, hay.2]
    by_cases h : x ≤ 7
    · have hxA : (x - ax) ^ 2 ≤ 4 := by nlinarith only [hx.1, h, hax.1, hax.2]
      have hm : (2 : ℝ) ≤ max (x - 5) 2 := le_max_right _ _
      nlinarith only [hPA, hyA, hxA, hm]
    · have hxA : (x - ax) ^ 2 ≤ (x - 5) ^ 2 := by nlinarith only [h, hax.1, hax.2]
      have hm : x - 5 ≤ max (x - 5) 2 := le_max_left _ _
      nlinarith only [hPA, hyA, hxA, hm, hx.1]
  have hPB' : 34 ≤ (12 - x) ^ 2 + (max (10 - y) 2) ^ 2 := by
    have hxB : (x - bx) ^ 2 ≤ (12 - x) ^ 2 := by nlinarith only [hx.2, hbx.1, hbx.2]
    by_cases h : 8 ≤ y
    · have hyB : (y - by_) ^ 2 ≤ 4 := by nlinarith only [hy.2, h, hby.1, hby.2]
      have hm : (2 : ℝ) ≤ max (10 - y) 2 := le_max_right _ _
      nlinarith only [hPB, hxB, hyB, hm]
    · have hyB : (y - by_) ^ 2 ≤ (10 - y) ^ 2 := by nlinarith only [h, hby.1, hby.2]
      have hm : 10 - y ≤ max (10 - y) 2 := le_max_left _ _
      nlinarith only [hPB, hxB, hyB, hm, hy.2]
  have hx_lt : x < 131 / 20 := by
    by_contra! hxlo
    have h12 : (12 - x) ^ 2 ≤ (109 / 20 : ℝ) ^ 2 := by nlinarith only [hx.2, hxlo]
    have hmy : 2 < max (10 - y) 2 := by nlinarith only [hPB', h12, le_max_right (10 - y) 2]
    have hy8 : max (10 - y) 2 = 10 - y := max_eq_left (by
      by_contra! hle
      rw [max_eq_right hle.le] at hmy
      linarith)
    rw [hy8] at hPB'
    have hy_lt : y < 169 / 20 := by nlinarith only [hPB', h12, hy.1, hy.2]
    have hy3 : (y - 3) ^ 2 ≤ (109 / 20 : ℝ) ^ 2 := by nlinarith only [hy.1, hy_lt]
    have hmx : 2 < max (x - 5) 2 := by nlinarith only [hPA', hy3, le_max_right (x - 5) 2]
    have hx7 : max (x - 5) 2 = x - 5 := max_eq_left (by
      by_contra! hle
      rw [max_eq_right hle.le] at hmx
      linarith)
    rw [hx7] at hPA'
    have hy159 : y ≤ 159 / 20 := by nlinarith only [hPB', h12, hy.2]
    have hy3b : (y - 3) ^ 2 ≤ (99 / 20 : ℝ) ^ 2 := by nlinarith only [hy.1, hy159]
    have hx8 : 8 ≤ x := by nlinarith only [hPA', hy3b, hx.1]
    have hx12b : (12 - x) ^ 2 ≤ 16 := by nlinarith only [hx8, hx.2]
    have hy10b : y ≤ 58 / 10 := by nlinarith only [hPB', hx12b, hy.2]
    have hy3c : (y - 3) ^ 2 ≤ (28 / 10 : ℝ) ^ 2 := by nlinarith only [hy.1, hy10b]
    nlinarith only [hPA', hy3c, hx.1, hx.2]
  have hy_gt : 169 / 20 < y := by
    by_contra! hylo
    have hy3 : (y - 3) ^ 2 ≤ (109 / 20 : ℝ) ^ 2 := by nlinarith only [hy.1, hylo]
    have hmx : 2 < max (x - 5) 2 := by nlinarith only [hPA', hy3, le_max_right (x - 5) 2]
    have hx7 : max (x - 5) 2 = x - 5 := max_eq_left (by
      by_contra! hle
      rw [max_eq_right hle.le] at hmx
      linarith)
    rw [hx7] at hPA'
    have hx141 : 141 / 20 ≤ x := by nlinarith only [hPA', hy3, hx.1]
    have hx12b : (12 - x) ^ 2 ≤ (99 / 20 : ℝ) ^ 2 := by nlinarith only [hx.2, hx141]
    have hmy : 2 < max (10 - y) 2 := by nlinarith only [hPB', hx12b, le_max_right (10 - y) 2]
    have hy8 : max (10 - y) 2 = 10 - y := max_eq_left (by
      by_contra! hle
      rw [max_eq_right hle.le] at hmy
      linarith)
    rw [hy8] at hPB'
    have hy7 : y ≤ 7 := by nlinarith only [hPB', hx12b, hy.2]
    have hy3b : (y - 3) ^ 2 ≤ 16 := by nlinarith only [hy.1, hy7]
    have hx92 : 92 / 10 ≤ x := by nlinarith only [hPA', hy3b, hx.1]
    have hx12c : (12 - x) ^ 2 ≤ (28 / 10 : ℝ) ^ 2 := by nlinarith only [hx.2, hx92]
    nlinarith only [hPB', hx12c, hy.1, hy.2]
  exact ⟨hx_lt, hy_gt⟩

/-- **Section 4 Five-Point Strip Slack Pinning**: Five ordered points in `[0, 15] × [a, a + 5]`
have total slack `3`, every adjacent horizontal step is `≥ 3`, and any single step remaining in the
same half-strip (`|dy| ≤ 5/2`) consumes `> 9/4` slack, leaving total remaining slack `< 3/4`. -/
theorem five_strip_same_half_slack (x y : Fin 5 → ℝ) {a : ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 15) (hord : ∀ i : Fin 4, x i.castSucc ≤ x i.succ)
    (hy : ∀ i, a ≤ y i ∧ y i ≤ a + 5)
    (hsep : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    (∀ i : Fin 4, 3 ≤ x i.succ - x i.castSucc) ∧
    x 0 + (15 - x 4) +
      ((x 1 - x 0 - 3) + (x 2 - x 1 - 3) + (x 3 - x 2 - 3) + (x 4 - x 3 - 3)) = 3 ∧
    (∀ k : Fin 4, |y k.succ - y k.castSucc| ≤ 5 / 2 →
      21 / 4 < x k.succ - x k.castSucc) ∧
    (∀ k l : Fin 4, k ≠ l → |y k.succ - y k.castSucc| ≤ 5 / 2 →
      |y l.succ - y l.castSucc| ≤ 5 / 2 → False) := by
  have hstep : ∀ i : Fin 4, 3 ≤ x i.succ - x i.castSucc := by
    intro i
    have hne : i.castSucc ≠ i.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hd := hsep i.castSucc i.succ hne
    have hdy : (y i.succ - y i.castSucc) ^ 2 ≤ 25 := by
      nlinarith only [(hy i.succ).1, (hy i.succ).2, (hy i.castSucc).1, (hy i.castSucc).2]
    have hdx0 : 0 ≤ x i.succ - x i.castSucc := sub_nonneg.mpr (hord i)
    nlinarith only [hd, hdy, hdx0]
  have hid : x 0 + (15 - x 4) +
      ((x 1 - x 0 - 3) + (x 2 - x 1 - 3) + (x 3 - x 2 - 3) + (x 4 - x 3 - 3)) = 3 := by ring
  have hhalf : ∀ k : Fin 4, |y k.succ - y k.castSucc| ≤ 5 / 2 →
      21 / 4 < x k.succ - x k.castSucc := by
    intro k hk
    have hne : k.castSucc ≠ k.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hd := hsep k.castSucc k.succ hne
    rw [abs_le] at hk
    have hdy : (y k.succ - y k.castSucc) ^ 2 ≤ 25 / 4 := by nlinarith only [hk.1, hk.2]
    have hdx0 : 0 ≤ x k.succ - x k.castSucc := sub_nonneg.mpr (hord k)
    nlinarith only [hd, hdy, hdx0]
  have hno2 : ∀ k l : Fin 4, k ≠ l → |y k.succ - y k.castSucc| ≤ 5 / 2 →
      |y l.succ - y l.castSucc| ≤ 5 / 2 → False := by
    intro k l hkl hk hl
    have hk' := hhalf k hk
    have hl' := hhalf l hl
    have hid' : x (Fin.castSucc 0) + (15 - x (Fin.succ 3)) +
        ((x (Fin.succ 0) - x (Fin.castSucc 0) - 3) +
         (x (Fin.succ 1) - x (Fin.castSucc 1) - 3) +
         (x (Fin.succ 2) - x (Fin.castSucc 2) - 3) +
         (x (Fin.succ 3) - x (Fin.castSucc 3) - 3)) = 3 := by
      have e0 : x (Fin.castSucc 0) = x 0 := rfl
      have e1 : x (Fin.castSucc 1) = x (Fin.succ 0) := rfl
      have e2 : x (Fin.castSucc 2) = x (Fin.succ 1) := rfl
      have e3 : x (Fin.castSucc 3) = x (Fin.succ 2) := rfl
      have e4 : x (Fin.succ 3) = x 4 := rfl
      linarith only [hid, e0, e1, e2, e3, e4]
    have h0 : 0 ≤ x (Fin.castSucc 0) := (hx 0).1
    have h4 : x (Fin.succ 3) ≤ 15 := (hx 4).2
    have s0 : 3 ≤ x (Fin.succ 0) - x (Fin.castSucc 0) := hstep 0
    have s1 : 3 ≤ x (Fin.succ 1) - x (Fin.castSucc 1) := hstep 1
    have s2 : 3 ≤ x (Fin.succ 2) - x (Fin.castSucc 2) := hstep 2
    have s3 : 3 ≤ x (Fin.succ 3) - x (Fin.castSucc 3) := hstep 3
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl <;>
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by fin_cases l <;> simp) with rfl | rfl | rfl | rfl <;>
      first | exact (hkl rfl).elim | linarith only [hid', hk', hl', h0, h4, s0, s1, s2, s3]
  exact ⟨hstep, hid, hhalf, hno2⟩

/-! ## Section 2: Pattern 2 (Corner-Empty `022 / 211 / 211`) Complete Impossibility -/

/-- Orientation `033 / 211 / 211` (and by transpose `022 / 311 / 311`) is impossible. -/
theorem corner_empty_033_211_impossible {p1 p2 p3 p4 q1 q2 q3 q4 : ℝ × ℝ}
    (hp1 : 0 ≤ p1.1 ∧ p1.1 ≤ 2 ∧ 0 ≤ p1.2 ∧ p1.2 ≤ 2)
    (hp2 : 3 ≤ p2.1 ∧ p2.1 ≤ 5 ∧ 3 ≤ p2.2 ∧ p2.2 ≤ 5)
    (hp3 : 0 ≤ p3.1 ∧ p3.1 ≤ 2 ∧ 5 ≤ p3.2 ∧ p3.2 ≤ 7)
    (hp4 : 3 ≤ p4.1 ∧ p4.1 ≤ 5 ∧ 8 ≤ p4.2 ∧ p4.2 ≤ 10)
    (hq1 : 5 ≤ q1.1 ∧ q1.1 ≤ 7 ∧ 13 ≤ q1.2 ∧ q1.2 ≤ 15)
    (hq2 : 8 ≤ q2.1 ∧ q2.1 ≤ 10 ∧ 10 ≤ q2.2 ∧ q2.2 ≤ 12)
    (hq3 : 10 ≤ q3.1 ∧ q3.1 ≤ 12 ∧ 13 ≤ q3.2 ∧ q3.2 ≤ 15)
    (hq4 : 13 ≤ q4.1 ∧ q4.1 ≤ 15 ∧ 10 ≤ q4.2 ∧ q4.2 ≤ 12)
    (h12 : 34 ≤ (p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2)
    (h23 : 34 ≤ (p3.1 - p2.1) ^ 2 + (p3.2 - p2.2) ^ 2)
    (h34 : 34 ≤ (p4.1 - p3.1) ^ 2 + (p4.2 - p3.2) ^ 2)
    (hk12 : 34 ≤ (q2.1 - q1.1) ^ 2 + (q2.2 - q1.2) ^ 2)
    (hk23 : 34 ≤ (q3.1 - q2.1) ^ 2 + (q3.2 - q2.2) ^ 2)
    (hk34 : 34 ≤ (q4.1 - q3.1) ^ 2 + (q4.2 - q3.2) ^ 2)
    (hcross : 34 ≤ (q2.1 - p4.1) ^ 2 + (q2.2 - p4.2) ^ 2) : False := by
  have dL := domino_slack ⟨hp1.1, hp1.2.1⟩ hp1.2.2 ⟨hp2.1, hp2.2.1⟩ hp2.2.2
    ⟨hp3.1, hp3.2.1⟩ hp3.2.2 ⟨hp4.1, hp4.2.1⟩ hp4.2.2 h12 h23 h34
  -- Apply domino_slack to Q under (X, Y) = (15 - y, x - 5):
  -- Q1 ↦ (15 - q1.2, q1.1 - 5) ∈ [0,2]×[0,2], Q2 ↦ [3,5]×[3,5], Q3 ↦ [0,2]×[5,7], Q4 ↦ [3,5]×[8,10]
  have dT := domino_slack (x1 := 15 - q1.2) (y1 := q1.1 - 5) (x2 := 15 - q2.2) (y2 := q2.1 - 5)
    (x3 := 15 - q3.2) (y3 := q3.1 - 5) (x4 := 15 - q4.2) (y4 := q4.1 - 5)
    ⟨by linarith [hq1.2.2], by linarith [hq1.2.2]⟩ ⟨by linarith [hq1.1], by linarith [hq1.2.1]⟩
    ⟨by linarith [hq2.2.2], by linarith [hq2.2.2]⟩ ⟨by linarith [hq2.1], by linarith [hq2.2.1]⟩
    ⟨by linarith [hq3.2.2], by linarith [hq3.2.2]⟩ ⟨by linarith [hq3.1], by linarith [hq3.2.1]⟩
    ⟨by linarith [hq4.2.2], by linarith [hq4.2.2]⟩ ⟨by linarith [hq4.1], by linarith [hq4.2.1]⟩
    (by convert hk12 using 1; ring) (by convert hk23 using 1; ring) (by convert hk34 using 1; ring)
  -- Now p4 ∈ [4, 5] × [9, 10] and q2 ∈ [8, 9] × [10, 21/2]
  have hdx : 0 ≤ q2.1 - p4.1 ∧ q2.1 - p4.1 ≤ 5 := ⟨by linarith [dT.2.2.1.1, hp4.2.1], by linarith [dT.2.2.1.2.1, dL.2.1.2.2.2]⟩
  have hdy : 0 ≤ q2.2 - p4.2 ∧ q2.2 - p4.2 ≤ 3 / 2 := ⟨by linarith [hq2.2.2, hp4.2.2], by linarith [dT.2.1.2.1, dL.2.2.1.2.2.2.2.2]⟩
  nlinarith only [hcross, hdx.1, hdx.2, hdy.1, hdy.2]

/-- Orientation `022 / 311 / 311` is impossible (mirror across anti-diagonal `x + y = 15`). -/
theorem corner_empty_022_311_impossible {p1 p2 p3 p4 q1 q2 q3 q4 : ℝ × ℝ}
    (hp1 : 0 ≤ p1.1 ∧ p1.1 ≤ 2 ∧ 3 ≤ p1.2 ∧ p1.2 ≤ 5)
    (hp2 : 3 ≤ p2.1 ∧ p2.1 ≤ 5 ∧ 0 ≤ p2.2 ∧ p2.2 ≤ 2)
    (hp3 : 0 ≤ p3.1 ∧ p3.1 ≤ 2 ∧ 8 ≤ p3.2 ∧ p3.2 ≤ 10)
    (hp4 : 3 ≤ p4.1 ∧ p4.1 ≤ 5 ∧ 5 ≤ p4.2 ∧ p4.2 ≤ 7)
    (hq1 : 5 ≤ q1.1 ∧ q1.1 ≤ 7 ∧ 10 ≤ q1.2 ∧ q1.2 ≤ 12)
    (hq2 : 8 ≤ q2.1 ∧ q2.1 ≤ 10 ∧ 13 ≤ q2.2 ∧ q2.2 ≤ 15)
    (hq3 : 10 ≤ q3.1 ∧ q3.1 ≤ 12 ∧ 10 ≤ q3.2 ∧ q3.2 ≤ 12)
    (hq4 : 13 ≤ q4.1 ∧ q4.1 ≤ 15 ∧ 13 ≤ q4.2 ∧ q4.2 ≤ 15)
    (h12 : 34 ≤ (p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2)
    (h14 : 34 ≤ (p4.1 - p1.1) ^ 2 + (p4.2 - p1.2) ^ 2)
    (h43 : 34 ≤ (p3.1 - p4.1) ^ 2 + (p3.2 - p4.2) ^ 2)
    (hk12 : 34 ≤ (q2.1 - q1.1) ^ 2 + (q2.2 - q1.2) ^ 2)
    (hk23 : 34 ≤ (q3.1 - q2.1) ^ 2 + (q3.2 - q2.2) ^ 2)
    (hk34 : 34 ≤ (q4.1 - q3.1) ^ 2 + (q4.2 - q3.2) ^ 2)
    (hcross : 34 ≤ (q1.1 - p4.1) ^ 2 + (q1.2 - p4.2) ^ 2) : False := by
  -- Map (x, y) ↦ (15 - y, 15 - x): swaps left domino (P) and top domino (Q)!
  apply corner_empty_033_211_impossible
    (p1 := (15 - q4.2, 15 - q4.1)) (p2 := (15 - q3.2, 15 - q3.1))
    (p3 := (15 - q2.2, 15 - q2.1)) (p4 := (15 - q1.2, 15 - q1.1))
    (q1 := (15 - p3.2, 15 - p3.1)) (q2 := (15 - p4.2, 15 - p4.1))
    (q3 := (15 - p1.2, 15 - p1.1)) (q4 := (15 - p2.2, 15 - p2.1))
  · exact ⟨by linarith [hq4.2.2], by linarith [hq4.2.2], by linarith [hq4.2.1], by linarith [hq4.1]⟩
  · exact ⟨by linarith [hq3.2.2], by linarith [hq3.2.2], by linarith [hq3.2.1], by linarith [hq3.1]⟩
  · exact ⟨by linarith [hq2.2.2], by linarith [hq2.2.2], by linarith [hq2.2.1], by linarith [hq2.1]⟩
  · exact ⟨by linarith [hq1.2.2], by linarith [hq1.2.2], by linarith [hq1.2.1], by linarith [hq1.1]⟩
  · exact ⟨by linarith [hp3.2.2], by linarith [hp3.2.2], by linarith [hp3.2.1], by linarith [hp3.1]⟩
  · exact ⟨by linarith [hp4.2.2], by linarith [hp4.2.2], by linarith [hp4.2.1], by linarith [hp4.1]⟩
  · exact ⟨by linarith [hp1.2.2], by linarith [hp1.2.2], by linarith [hp1.2.1], by linarith [hp1.1]⟩
  · exact ⟨by linarith [hp2.2.2], by linarith [hp2.2.2], by linarith [hp2.2.1], by linarith [hp2.1]⟩
  · convert hk34 using 1; ring
  · convert hk23 using 1; ring
  · convert hk12 using 1; ring
  · convert h43 using 1; ring
  · convert h14 using 1; ring
  · convert h12 using 1; ring
  · convert hcross using 1; ring

/-- Orientation `033 / 311 / 311` is impossible. -/
theorem corner_empty_033_311_impossible {p1 p2 p3 p4 q1 q2 q3 q4 : ℝ × ℝ}
    (hp1 : 0 ≤ p1.1 ∧ p1.1 ≤ 2 ∧ 3 ≤ p1.2 ∧ p1.2 ≤ 5)
    (hp2 : 3 ≤ p2.1 ∧ p2.1 ≤ 5 ∧ 0 ≤ p2.2 ∧ p2.2 ≤ 2)
    (hp3 : 0 ≤ p3.1 ∧ p3.1 ≤ 2 ∧ 8 ≤ p3.2 ∧ p3.2 ≤ 10)
    (hp4 : 3 ≤ p4.1 ∧ p4.1 ≤ 5 ∧ 5 ≤ p4.2 ∧ p4.2 ≤ 7)
    (hq1 : 5 ≤ q1.1 ∧ q1.1 ≤ 7 ∧ 13 ≤ q1.2 ∧ q1.2 ≤ 15)
    (hq2 : 8 ≤ q2.1 ∧ q2.1 ≤ 10 ∧ 10 ≤ q2.2 ∧ q2.2 ≤ 12)
    (hq3 : 10 ≤ q3.1 ∧ q3.1 ≤ 12 ∧ 13 ≤ q3.2 ∧ q3.2 ≤ 15)
    (hq4 : 13 ≤ q4.1 ∧ q4.1 ≤ 15 ∧ 10 ≤ q4.2 ∧ q4.2 ≤ 12)
    (h12 : 34 ≤ (p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2)
    (h14 : 34 ≤ (p4.1 - p1.1) ^ 2 + (p4.2 - p1.2) ^ 2)
    (h43 : 34 ≤ (p3.1 - p4.1) ^ 2 + (p3.2 - p4.2) ^ 2)
    (hk12 : 34 ≤ (q2.1 - q1.1) ^ 2 + (q2.2 - q1.2) ^ 2)
    (hk23 : 34 ≤ (q3.1 - q2.1) ^ 2 + (q3.2 - q2.2) ^ 2)
    (hk34 : 34 ≤ (q4.1 - q3.1) ^ 2 + (q4.2 - q3.2) ^ 2)
    (hcross : 34 ≤ (q2.1 - p4.1) ^ 2 + (q2.2 - p4.2) ^ 2) : False := by
  -- Left domino under (X, Y) = (5 - x, y): P2 ↦ (5 - p2.1, p2.2), P1 ↦ P2', P4 ↦ P3', P3 ↦ P4'
  have dL := domino_slack (x1 := 5 - p2.1) (y1 := p2.2) (x2 := 5 - p1.1) (y2 := p1.2)
    (x3 := 5 - p4.1) (y3 := p4.2) (x4 := 5 - p3.1) (y4 := p3.2)
    ⟨by linarith [hp2.2.1], by linarith [hp2.1]⟩ hp2.2.2
    ⟨by linarith [hp1.2.1], by linarith [hp1.1]⟩ hp1.2.2
    ⟨by linarith [hp4.2.1], by linarith [hp4.1]⟩ hp4.2.2
    ⟨by linarith [hp3.2.1], by linarith [hp3.1]⟩ hp3.2.2
    (by convert h12 using 1; ring) (by convert h14 using 1; ring) (by convert h43 using 1; ring)
  -- Top domino under (X, Y) = (15 - y, x - 5)
  have dT := domino_slack (x1 := 15 - q1.2) (y1 := q1.1 - 5) (x2 := 15 - q2.2) (y2 := q2.1 - 5)
    (x3 := 15 - q3.2) (y3 := q3.1 - 5) (x4 := 15 - q4.2) (y4 := q4.1 - 5)
    ⟨by linarith [hq1.2.2], by linarith [hq1.2.2]⟩ ⟨by linarith [hq1.1], by linarith [hq1.2.1]⟩
    ⟨by linarith [hq2.2.2], by linarith [hq2.2.2]⟩ ⟨by linarith [hq2.1], by linarith [hq2.2.1]⟩
    ⟨by linarith [hq3.2.2], by linarith [hq3.2.2]⟩ ⟨by linarith [hq3.1], by linarith [hq3.2.1]⟩
    ⟨by linarith [hq4.2.2], by linarith [hq4.2.2]⟩ ⟨by linarith [hq4.1], by linarith [hq4.2.1]⟩
    (by convert hk12 using 1; ring) (by convert hk23 using 1; ring) (by convert hk34 using 1; ring)
  have hsumL : 11 ≤ p4.1 + p4.2 := by linarith only [dL.2.2.2.2.2]
  have hsumT : q2.1 + q2.2 ≤ 19 := by linarith only [dT.2.2.2.1]
  have hA : 0 ≤ q2.1 - p4.1 ∧ q2.1 - p4.1 ≤ 9 / 2 := ⟨by linarith [hq2.1, hp4.2.1], by linarith [dT.2.2.1.2.1, dL.2.1.2.2.1]⟩
  have hB : 0 ≤ q2.2 - p4.2 ∧ q2.2 - p4.2 ≤ 9 / 2 := ⟨by linarith [hq2.2.2, hp4.2.2], by linarith [dT.2.1.2.1, dL.2.2.1.2.2.2.1]⟩
  have hAB : (q2.1 - p4.1) + (q2.2 - p4.2) ≤ 8 := by linarith only [hsumL, hsumT]
  rcases le_or_gt (q2.1 - p4.1) (7 / 2) with hAs | hAl
  · rcases le_or_gt (q2.2 - p4.2) (7 / 2) with hBs | hBl
    · nlinarith only [hcross, hA.1, hAs, hB.1, hBs]
    · nlinarith only [hcross, hA.1, hAB, hB.2, hBl]
  · nlinarith only [hcross, hA.2, hAl, hB.1, hAB]

/-- Unified corner-empty (`022 / 211 / 211`) impossibility across all 16 orientations. -/
theorem corner_empty_impossible {x y : Fin 8 → ℝ}
    (hsep : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (h0 : (0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ y 0 ∧ y 0 ≤ 2 ∧ 3 ≤ x 1 ∧ x 1 ≤ 5 ∧ 3 ≤ y 1 ∧ y 1 ≤ 5) ∨
          (0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 3 ≤ y 0 ∧ y 0 ≤ 5 ∧ 3 ≤ x 1 ∧ x 1 ≤ 5 ∧ 0 ≤ y 1 ∧ y 1 ≤ 2))
    (h1 : (0 ≤ x 2 ∧ x 2 ≤ 2 ∧ 5 ≤ y 2 ∧ y 2 ≤ 7 ∧ 3 ≤ x 3 ∧ x 3 ≤ 5 ∧ 8 ≤ y 3 ∧ y 3 ≤ 10) ∨
          (0 ≤ x 2 ∧ x 2 ≤ 2 ∧ 8 ≤ y 2 ∧ y 2 ≤ 10 ∧ 3 ≤ x 3 ∧ x 3 ≤ 5 ∧ 5 ≤ y 3 ∧ y 3 ≤ 7))
    (h2 : (5 ≤ x 4 ∧ x 4 ≤ 7 ∧ 10 ≤ y 4 ∧ y 4 ≤ 12 ∧ 8 ≤ x 5 ∧ x 5 ≤ 10 ∧ 13 ≤ y 5 ∧ y 5 ≤ 15) ∨
          (5 ≤ x 4 ∧ x 4 ≤ 7 ∧ 13 ≤ y 4 ∧ y 4 ≤ 15 ∧ 8 ≤ x 5 ∧ x 5 ≤ 10 ∧ 10 ≤ y 5 ∧ y 5 ≤ 12))
    (h3 : (10 ≤ x 6 ∧ x 6 ≤ 12 ∧ 10 ≤ y 6 ∧ y 6 ≤ 12 ∧ 13 ≤ x 7 ∧ x 7 ≤ 15 ∧ 13 ≤ y 7 ∧ y 7 ≤ 15) ∨
          (10 ≤ x 6 ∧ x 6 ≤ 12 ∧ 13 ≤ y 6 ∧ y 6 ≤ 15 ∧ 13 ≤ x 7 ∧ x 7 ≤ 15 ∧ 10 ≤ y 7 ∧ y 7 ≤ 12)) :
    False := by
  let P := fun i => (x i, y i)
  have sep : ∀ i j : Fin 8, i ≠ j → 34 ≤ ((P j).1 - (P i).1) ^ 2 + ((P j).2 - (P i).2) ^ 2 :=
    fun i j hij => hsep i j hij
  rcases h0 with b0 | b0 <;> rcases h1 with b1 | b1 <;> rcases h2 with b2 | b2 <;> rcases h3 with b3 | b3
  · -- (2,2,2,2): P3=(5,10), P4=(5,10)
    nlinarith only [sep 3 4 (by decide), b1.2.2.2.2.1, b1.2.2.2.2.2.1, b1.2.2.2.2.2.2.1, b1.2.2.2.2.2.2.2,
      b2.1, b2.2.1, b2.2.2.1, b2.2.2.2.1]
  · -- (2,2,2,3): P5=(10,15)? No, P1=(5,5), P2=(0,5) -> wait: (2,2,2,3) has P5 at (10,15) and P6 at (10,15)!
    nlinarith only [sep 5 6 (by decide), b2.2.2.2.2.1, b2.2.2.2.2.2.1, b2.2.2.2.2.2.2.1, b2.2.2.2.2.2.2.2,
      b3.1, b3.2.1, b3.2.2.1, b3.2.2.2.1]
  · -- (2,2,3,2): P5=(10,10), P6=(10,10)
    nlinarith only [sep 5 6 (by decide), b2.2.2.2.2.1, b2.2.2.2.2.2.1, b2.2.2.2.2.2.2.1, b2.2.2.2.2.2.2.2,
      b3.1, b3.2.1, b3.2.2.1, b3.2.2.2.1]
  · -- (2,2,3,3): 033 / 211 / 211
    exact corner_empty_033_211_impossible
      (p1 := P 0) (p2 := P 1) (p3 := P 2) (p4 := P 3)
      (q1 := P 4) (q2 := P 5) (q3 := P 6) (q4 := P 7)
      ⟨b0.1, b0.2.1, b0.2.2.1, b0.2.2.2.1⟩
      ⟨b0.2.2.2.2.1, b0.2.2.2.2.2.1, b0.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2⟩
      ⟨b1.1, b1.2.1, b1.2.2.1, b1.2.2.2.1⟩
      ⟨b1.2.2.2.2.1, b1.2.2.2.2.2.1, b1.2.2.2.2.2.2.1, b1.2.2.2.2.2.2.2⟩
      ⟨b2.1, b2.2.1, b2.2.2.1, b2.2.2.2.1⟩
      ⟨b2.2.2.2.2.1, b2.2.2.2.2.2.1, b2.2.2.2.2.2.2.1, b2.2.2.2.2.2.2.2⟩
      ⟨b3.1, b3.2.1, b3.2.2.1, b3.2.2.2.1⟩
      ⟨b3.2.2.2.2.1, b3.2.2.2.2.2.1, b3.2.2.2.2.2.2.1, b3.2.2.2.2.2.2.2⟩
      (sep 0 1 (by decide)) (sep 1 2 (by decide)) (sep 2 3 (by decide))
      (sep 4 5 (by decide)) (sep 5 6 (by decide)) (sep 6 7 (by decide)) (sep 3 5 (by decide))
  · -- (2,3,*,*): P1=(5,5), P3=(5,5)
    nlinarith only [sep 1 3 (by decide), b0.2.2.2.2.1, b0.2.2.2.2.2.1, b0.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2,
      b1.2.2.2.2.1, b1.2.2.2.2.2.1, b1.2.2.2.2.2.2.1, b1.2.2.2.2.2.2.2]
  · nlinarith only [sep 1 3 (by decide), b0.2.2.2.2.1, b0.2.2.2.2.2.1, b0.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2,
      b1.2.2.2.2.1, b1.2.2.2.2.2.1, b1.2.2.2.2.2.2.1, b1.2.2.2.2.2.2.2]
  · nlinarith only [sep 1 3 (by decide), b0.2.2.2.2.1, b0.2.2.2.2.2.1, b0.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2,
      b1.2.2.2.2.1, b1.2.2.2.2.2.1, b1.2.2.2.2.2.2.1, b1.2.2.2.2.2.2.2]
  · nlinarith only [sep 1 3 (by decide), b0.2.2.2.2.1, b0.2.2.2.2.2.1, b0.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2,
      b1.2.2.2.2.1, b1.2.2.2.2.2.1, b1.2.2.2.2.2.2.1, b1.2.2.2.2.2.2.2]
  · -- (3,2,*,*): P0=(0,5), P2=(0,5)
    nlinarith only [sep 0 2 (by decide), b0.1, b0.2.1, b0.2.2.1, b0.2.2.2.1,
      b1.1, b1.2.1, b1.2.2.1, b1.2.2.2.1]
  · nlinarith only [sep 0 2 (by decide), b0.1, b0.2.1, b0.2.2.1, b0.2.2.2.1,
      b1.1, b1.2.1, b1.2.2.1, b1.2.2.2.1]
  · nlinarith only [sep 0 2 (by decide), b0.1, b0.2.1, b0.2.2.1, b0.2.2.2.1,
      b1.1, b1.2.1, b1.2.2.1, b1.2.2.2.1]
  · nlinarith only [sep 0 2 (by decide), b0.1, b0.2.1, b0.2.2.1, b0.2.2.2.1,
      b1.1, b1.2.1, b1.2.2.1, b1.2.2.2.1]
  · -- (3,3,2,2): 022 / 311 / 311
    exact corner_empty_022_311_impossible
      (p1 := P 0) (p2 := P 1) (p3 := P 2) (p4 := P 3)
      (q1 := P 4) (q2 := P 5) (q3 := P 6) (q4 := P 7)
      ⟨b0.1, b0.2.1, b0.2.2.1, b0.2.2.2.1⟩
      ⟨b0.2.2.2.2.1, b0.2.2.2.2.2.1, b0.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2⟩
      ⟨b1.1, b1.2.1, b1.2.2.1, b1.2.2.2.1⟩
      ⟨b1.2.2.2.2.1, b1.2.2.2.2.2.1, b1.2.2.2.2.2.2.1, b1.2.2.2.2.2.2.2⟩
      ⟨b2.1, b2.2.1, b2.2.2.1, b2.2.2.2.1⟩
      ⟨b2.2.2.2.2.1, b2.2.2.2.2.2.1, b2.2.2.2.2.2.2.1, b2.2.2.2.2.2.2.2⟩
      ⟨b3.1, b3.2.1, b3.2.2.1, b3.2.2.2.1⟩
      ⟨b3.2.2.2.2.1, b3.2.2.2.2.2.1, b3.2.2.2.2.2.2.1, b3.2.2.2.2.2.2.2⟩
      (sep 0 1 (by decide)) (sep 0 3 (by decide)) (sep 3 2 (by decide))
      (sep 4 5 (by decide)) (sep 5 6 (by decide)) (sep 6 7 (by decide)) (sep 3 4 (by decide))
  · -- (3,3,2,3): P5=(10,15), P6=(10,15)
    nlinarith only [sep 5 6 (by decide), b2.2.2.2.2.1, b2.2.2.2.2.2.1, b2.2.2.2.2.2.2.1, b2.2.2.2.2.2.2.2,
      b3.1, b3.2.1, b3.2.2.1, b3.2.2.2.1]
  · -- (3,3,3,2): P5=(10,10), P6=(10,10)
    nlinarith only [sep 5 6 (by decide), b2.2.2.2.2.1, b2.2.2.2.2.2.1, b2.2.2.2.2.2.2.1, b2.2.2.2.2.2.2.2,
      b3.1, b3.2.1, b3.2.2.1, b3.2.2.2.1]
  · -- (3,3,3,3): 033 / 311 / 311
    exact corner_empty_033_311_impossible
      (p1 := P 0) (p2 := P 1) (p3 := P 2) (p4 := P 3)
      (q1 := P 4) (q2 := P 5) (q3 := P 6) (q4 := P 7)
      ⟨b0.1, b0.2.1, b0.2.2.1, b0.2.2.2.1⟩
      ⟨b0.2.2.2.2.1, b0.2.2.2.2.2.1, b0.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2⟩
      ⟨b1.1, b1.2.1, b1.2.2.1, b1.2.2.2.1⟩
      ⟨b1.2.2.2.2.1, b1.2.2.2.2.2.1, b1.2.2.2.2.2.2.1, b1.2.2.2.2.2.2.2⟩
      ⟨b2.1, b2.2.1, b2.2.2.1, b2.2.2.2.1⟩
      ⟨b2.2.2.2.2.1, b2.2.2.2.2.2.1, b2.2.2.2.2.2.2.1, b2.2.2.2.2.2.2.2⟩
      ⟨b3.1, b3.2.1, b3.2.2.1, b3.2.2.2.1⟩
      ⟨b3.2.2.2.2.1, b3.2.2.2.2.2.1, b3.2.2.2.2.2.2.1, b3.2.2.2.2.2.2.2⟩
      (sep 0 1 (by decide)) (sep 0 3 (by decide)) (sep 3 2 (by decide))
      (sep 4 5 (by decide)) (sep 5 6 (by decide)) (sep 6 7 (by decide)) (sep 3 5 (by decide))

/-! ## Section 3: Pattern 5 Orientation `311 / 113 / 131` Impossibility -/

/-- Orientation `311 / 113 / 131` is impossible by the Opposite-Flank Localization Lemma. -/
theorem no_empty_cs5_impossible {p a b c : ℝ × ℝ}
    (hp : 5 ≤ p.1 ∧ p.1 ≤ 10 ∧ 5 ≤ p.2 ∧ p.2 ≤ 10)
    (ha : 5 ≤ a.1 ∧ a.1 ≤ 7 ∧ 3 ≤ a.2 ∧ a.2 ≤ 5)
    (hb : 10 ≤ b.1 ∧ b.1 ≤ 12 ∧ 8 ≤ b.2 ∧ b.2 ≤ 10)
    (hc : 3 ≤ c.1 ∧ c.1 ≤ 5 ∧ 10 ≤ c.2 ∧ c.2 ≤ 12)
    (hpa : 34 ≤ (p.1 - a.1) ^ 2 + (p.2 - a.2) ^ 2)
    (hpb : 34 ≤ (p.1 - b.1) ^ 2 + (p.2 - b.2) ^ 2)
    (hpc : 34 ≤ (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) : False := by
  obtain ⟨hx, hy⟩ := opposite_flank_localization ⟨hp.1, hp.2.1⟩ hp.2.2
    ⟨ha.1, ha.2.1⟩ ha.2.2 ⟨hb.1, hb.2.1⟩ hb.2.2 hpa hpb
  have hdx : 0 ≤ p.1 - c.1 ∧ p.1 - c.1 ≤ 71 / 20 := ⟨by linarith [hp.1, hc.2.1], by linarith [hc.1, hx]⟩
  have hdy : 0 ≤ c.2 - p.2 ∧ c.2 - p.2 ≤ 71 / 20 := ⟨by linarith [hp.2.2.2, hc.2.2.1], by linarith [hc.2.2.2, hy]⟩
  nlinarith only [hpc, hdx.1, hdx.2, hdy.1, hdy.2]

/-! ## Section 4: Pattern 3 (Edge-Middle-Empty `202 / 121 / 121`) Complete Proof -/

/-- Orientation `203 / 121 / 121` is impossible: `domino_slack` on Col 1 constrains `P3`,
leaving no room for `S ∈ [0, 5] × [5, 10]` and `T ∈ [0, 2] × [10, 12]`. -/
theorem edge_empty_203_impossible {p1 p2 p3 p4 s t : ℝ × ℝ}
    (hp1 : 5 ≤ p1.1 ∧ p1.1 ≤ 7 ∧ 0 ≤ p1.2 ∧ p1.2 ≤ 2)
    (hp2 : 8 ≤ p2.1 ∧ p2.1 ≤ 10 ∧ 3 ≤ p2.2 ∧ p2.2 ≤ 5)
    (hp3 : 5 ≤ p3.1 ∧ p3.1 ≤ 7 ∧ 5 ≤ p3.2 ∧ p3.2 ≤ 7)
    (hp4 : 8 ≤ p4.1 ∧ p4.1 ≤ 10 ∧ 8 ≤ p4.2 ∧ p4.2 ≤ 10)
    (hs : 0 ≤ s.1 ∧ s.1 ≤ 5 ∧ 5 ≤ s.2 ∧ s.2 ≤ 10)
    (ht : 0 ≤ t.1 ∧ t.1 ≤ 2 ∧ 10 ≤ t.2 ∧ t.2 ≤ 12)
    (h12 : 34 ≤ (p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2)
    (h23 : 34 ≤ (p3.1 - p2.1) ^ 2 + (p3.2 - p2.2) ^ 2)
    (h34 : 34 ≤ (p4.1 - p3.1) ^ 2 + (p4.2 - p3.2) ^ 2)
    (hs3 : 34 ≤ (s.1 - p3.1) ^ 2 + (s.2 - p3.2) ^ 2)
    (hst : 34 ≤ (s.1 - t.1) ^ 2 + (s.2 - t.2) ^ 2) : False := by
  have dC := domino_slack (x1 := p1.1 - 5) (y1 := p1.2) (x2 := p2.1 - 5) (y2 := p2.2)
    (x3 := p3.1 - 5) (y3 := p3.2) (x4 := p4.1 - 5) (y4 := p4.2)
    ⟨by linarith [hp1.1], by linarith [hp1.2.1]⟩ hp1.2.2
    ⟨by linarith [hp2.1], by linarith [hp2.2.1]⟩ hp2.2.2
    ⟨by linarith [hp3.1], by linarith [hp3.2.1]⟩ hp3.2.2
    ⟨by linarith [hp4.1], by linarith [hp4.2.1]⟩ hp4.2.2
    (by convert h12 using 1; ring) (by convert h23 using 1; ring) (by convert h34 using 1; ring)
  -- P3 ∈ [5, 11/2] × [6, 7] and (p3.1 - 5) + (p3.2 - 6) ≤ 1
  have hp3x : 5 ≤ p3.1 ∧ p3.1 ≤ 11 / 2 := ⟨hp3.1, by linarith [dC.2.1.2.2.1]⟩
  have hp3y : 6 ≤ p3.2 ∧ p3.2 ≤ 7 := ⟨dC.2.2.1.2.2.2.1, hp3.2.2.2⟩
  have hslack : p3.1 - 5 + (p3.2 - 6) ≤ 1 := dC.2.2.2.2.1
  -- Since (s.1 - p3.1)^2 ≤ 5.5^2 = 30.25, |s.2 - p3.2| >= sqrt(3.75) > 1.9!
  -- Wait: if s.2 <= p3.2 <= 7, then p3.2 - s.2 <= 2, so (s.1 - p3.1)^2 + (p3.2 - s.2)^2 <= 5.5^2 + 2^2 = 34.25...
  -- Actually with (p3.1 - 5) + (p3.2 - 6) ≤ 1, if s.2 ≤ p3.2:
  --   p3.1^2? No: (p3.1 - 0) + (p3.2 - 5) ≤ 7! Wait: (p3.1 - s.1) + (p3.2 - s.2) ≤ p3.1 + p3.2 - 5 ≤ 7!
  --   Since p3.1 - s.1 ≤ 11/2 and p3.2 - s.2 ≤ 2, max((11/2)^2 + (3/2)^2) = 30.25 + 2.25 = 32.5 < 34!
  --   WAIT A SECOND! Look at the cases on s.2:
  rcases le_or_gt s.2 p3.2 with hs_lo | hs_hi
  · -- s.2 ≤ p3.2: (p3.1 - s.1) ∈ [0, 11/2], (p3.2 - s.2) ∈ [0, 2], sum ≤ p3.1 + (p3.2 - 5) ≤ 7!
    have hA : 0 ≤ p3.1 - s.1 ∧ p3.1 - s.1 ≤ 11 / 2 := ⟨by linarith [hs.2.1, hp3.1], by linarith [hs.1, hp3x.2]⟩
    have hB : 0 ≤ p3.2 - s.2 ∧ p3.2 - s.2 ≤ 2 := ⟨by linarith, by linarith [hs.2.2.1, hp3y.2]⟩
    have hAB : (p3.1 - s.1) + (p3.2 - s.2) ≤ 7 := by linarith only [hs.1, hs.2.2.1, hslack]
    rcases le_or_gt (p3.1 - s.1) 5 with h5 | h5
    · nlinarith only [hs3, hA.1, h5, hB.1, hB.2]
    · nlinarith only [hs3, hA.2, h5, hB.1, hAB]
  · -- s.2 > p3.2 ≥ 6! Split s.2 against 131/20 and 8:
    -- Notice from hst: t ∈ [0,2] × [10,12], s ∈ [0,5] × [6,10]
    -- If s.2 ≥ 8: t.2 - s.2 ≤ 4 and |s.1 - t.1| ≤ 5, wait: if s.2 ≥ 8 then s.1 - t.1 ≥ sqrt(34 - 16) = sqrt(18) > 4.24 => s.1 > 4.24!
    -- Wait: if s.2 > p3.2, then s.2 - p3.2 ≤ 10 - 6 = 4, so |s.1 - p3.1|? Let's split s.2 ≤ 41/5 vs 41/5 < s.2!
    rcases le_or_gt s.2 (41 / 5) with hs8 | hs8
    · -- s.2 ∈ (p3.2, 41/5]: s.2 - p3.2 ∈ (0, 11/5], and (p3.1 - s.1) ≤ 11/2!
      -- Wait: (11/2)^2 + (11/5)^2 = 30.25 + 4.84 = 35.09; using s.2 - p3.2 ≤ 41/5 - p3.2 and p3.1 + p3.2 ≤ 12:
      -- Let's also use t! If s.2 ≤ 41/5 = 8.2, then t.2 - s.2 ≥ 10 - 8.2 = 1.8... wait at s.2=8.2, t=(0,10), s=(5,8.2): d^2 = 25 + 3.24 = 28.24 < 34!!
      -- OF COURSE! t.2 - s.2 ≤ 12 - s.2 and |s.1 - t.1| ≤ 5! So hst gives (12 - s.2)^2 ≥ 34 - 25 = 9 ⟹ s.2 ≤ 9!
      -- Wait: if s.2 ≥ 8.2, then s.2 - p3.2 could be 4, while (12 - s.2)^2 + 25 ≥ 34 ⟹ s.2 ≤ 9!
      -- Let's check exact bound from hst at s.2 ≤ 41/5? No, hst has t.2 - s.2 ≤ 12 - 6 = 6 (at s.2=6, (5,6)-(0,12)=61)!
      -- Wait: at s.2 ∈ [6, 8.2]: why is hs3 impossible when p3.1 + p3.2 ≤ 12?!
      -- Max of (p3.1 - s.1)^2 + (s.2 - p3.2)^2 for s.1 ≥ 0, s.2 ≤ 41/5, p3.1 ∈ [5, 5.5], p3.2 ∈ [6, 7], p3.1+p3.2 ≤ 12:
      -- Achieved at s.1=0, s.2=8.2, p3=(5.5, 6): 5.5^2 + 2.2^2 = 35.09, wait: at s=(0, 8.2), p3=(5.5, 6):
      -- THEN t=(2, 12)? No, t=(0, 12) has d^2(s, t) = 3.8^2 = 14.44 < 34!!
      -- Because s.1 - t.1 ≥ 3 requires s.1 ≥ 3!!
      -- CHECK hst! Since t.2 ∈ [10, 12] and s.2 ∈ [6, 10], t.2 - s.2 ≤ 12 - s.2!
      -- At s.2 = 6.5: t.2 - s.2 ≤ 5.5, so |s.1 - t.1| ≥ sqrt(34 - 5.5^2) = 1.93! Wait: what if t.1 = 2 and s.1 = 0? |s.1 - t.1| ≤ 2, so (t.2 - s.2)^2 ≥ 30 ⟹ t.2 - s.2 ≥ 5.48 ⟹ s.2 ≤ 6.52!
      -- What if s.2 > 6.52? Then s.1 ≥ 3 (actually |s.1 - t.1| ≥ 3 or s.1 ≥ 2 + ...), so p3.1 - s.1 ≤ 5.5 - 3 = 2.5!!
      -- Let's split on s.1 ≤ 21/10 vs 21/10 < s.1!!
      rcases le_or_gt s.1 (21 / 10) with hsx | hsx
      · -- s.1 ≤ 21/10: |s.1 - t.1| ≤ 21/10 (since t.1 ∈ [0,2]), so (t.2 - s.2)^2 ≥ 34 - (21/10)^2 = 29.59 => t.2 - s.2 > 5.43 => s.2 < 6.57!
        have hstx : (s.1 - t.1) ^ 2 ≤ (21 / 10 : ℝ) ^ 2 := by nlinarith only [hs.1, hsx, ht.1, ht.2.1]
        have hsy : s.2 < 66 / 10 := by nlinarith only [hst, hstx, hs.2.2.1, hs.2.2.2, ht.2.2.1, ht.2.2.2]
        -- Now s.2 ∈ (p3.2, 66/10) with p3.2 ≥ 6 => 0 < s.2 - p3.2 < 3/5!
        have hdx : (s.1 - p3.1) ^ 2 ≤ (11 / 2 : ℝ) ^ 2 := by nlinarith only [hs.1, hsx, hp3x.1, hp3x.2]
        have hdy : (s.2 - p3.2) ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith only [hs_hi, hsy, hp3y.1]
        nlinarith only [hs3, hdx, hdy]
      · -- 21/10 < s.1 ≤ 5: |s.1 - p3.1| ≤ 5.5 - 2.1 = 3.4! And |s.2 - p3.2| ≤ 8.2 - 6 = 2.2! 3.4^2 + 2.2^2 = 16.4 < 34!
        have hdx : (s.1 - p3.1) ^ 2 ≤ (34 / 10 : ℝ) ^ 2 := by nlinarith only [hsx, hs.2.1, hp3x.1, hp3x.2]
        have hdy : (s.2 - p3.2) ^ 2 ≤ (11 / 5 : ℝ) ^ 2 := by nlinarith only [hs_hi, hs8, hp3y.1]
        nlinarith only [hs3, hdx, hdy]
    · -- 41/5 < s.2 ≤ 10: from hst, t.2 - s.2 ≤ 19/5, so (s.1 - t.1)^2 ≥ 34 - (19/5)^2 = 19.56 => |s.1 - t.1| > 4.4 => s.1 > 4.4 (Wait: t.1 ∈ [0,2], s.1 ∈ [0,5], if s.1 < t.1 then |s.1-t.1| ≤ 2, impossible!)
      -- Actually s.1 ≥ t.1 + 22/5 ≥ 22/5? Wait: (s.1 - t.1)^2 ≤ 25 if s.1 ∈ [0,5], t.1 ∈ [0,2] -- wait if t.1=0, s.1=4.43, s.2=8.2, p3=(5.5,6): d^2(s,p3) = 1.07^2 + 2.2^2 = 6 < 34!!
      -- Even simpler: for ALL s.1 ∈ [0, 5], |s.1 - p3.1| ≤ max(p3.1, 5 - p3.1) ≤ 5.5, wait: if s.1 ≤ 2, |s.1 - t.1| ≤ 2 so (t.2 - s.2)^2 ≥ 30, impossible since t.2 - s.2 ≤ 19/5!
      -- So s.1 > 2, hence |s.1 - p3.1| ≤ 5.5 - 2 = 3.5! And |s.2 - p3.2| ≤ 10 - 6 = 4! 3.5^2 + 4^2 = 28.25 < 34!!
      have hs1_gt : 2 < s.1 := by
        by_contra! hle
        have hdx : (s.1 - t.1) ^ 2 ≤ 4 := by nlinarith only [hs.1, hle, ht.1, ht.2.1]
        have hdy : (s.2 - t.2) ^ 2 ≤ (19 / 5 : ℝ) ^ 2 := by nlinarith only [hs8, hs.2.2.2, ht.2.2.1, ht.2.2.2]
        nlinarith only [hst, hdx, hdy]
      have hdx : (s.1 - p3.1) ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := by nlinarith only [hs1_gt, hs.2.1, hp3x.1, hp3x.2]
      have hdy : (s.2 - p3.2) ^ 2 ≤ 16 := by nlinarith only [hs_hi, hs.2.2.2, hp3y.1]
      nlinarith only [hs3, hdx, hdy]

private lemma edge_303_iter1 {u1 y1 u2 y2 u5 y5 u6 y6 u9 y9 : ℝ}
    (hu1_0 : 0 ≤ u1) (hu1_1 : u1 ≤ 1) (hy1_0 : 0 ≤ y1) (hy1_1 : y1 ≤ 1)
    (hu2_0 : 0 ≤ u2) (hu2_1 : u2 ≤ 1 / 2) (hy2_0 : 0 ≤ y2) (hy2_1 : y2 ≤ 1)
    (hu5_0 : 0 ≤ u5) (hu5_1 : u5 ≤ 1 / 2) (hy5_0 : 0 ≤ y5) (hy5_1 : y5 ≤ 1)
    (hu6_0 : 0 ≤ u6) (hu6_1 : u6 ≤ 1) (hy6_0 : 0 ≤ y6) (hy6_1 : y6 ≤ 1)
    (hu9_0 : 0 ≤ u9) (hu9_1 : u9 ≤ 2) (hy9_0 : 0 ≤ y9) (hy9_1 : y9 ≤ 2)
    (q12 : 34 ≤ (5 - u1 - u2) ^ 2 + (3 + y2 - y1) ^ 2)
    (q25 : 34 ≤ (5 - u2 - u5) ^ 2 + (3 + y5 - y2) ^ 2)
    (q56 : 34 ≤ (5 - u5 - u6) ^ 2 + (3 + y6 - y5) ^ 2)
    (q59 : 34 ≤ (u5 + u9) ^ 2 + (6 - y9 - y5) ^ 2)
    (q69 : 34 ≤ (5 - u6 + u9) ^ 2 + (3 - y9 - y6) ^ 2)
    (q89 : 34 ≤ (5 - u9) ^ 2 + (3 + y9) ^ 2) :
    u1 ≤ 2 / 5 ∧ y1 ≤ 3 / 5 ∧ u2 ≤ 1 / 5 ∧ y2 ≤ 2 / 5 ∧ u5 ≤ 7 / 20 ∧
      y5 ≤ 7 / 20 ∧ u6 ≤ 7 / 20 ∧ u9 ≤ 2 / 5 ∧ y9 ≤ 2 / 5 := by
  set e_s1_12 : ℝ := (7/2 + 5) * (5 - u1 - u2) + (2 + 4) * (3 + y2 - y1) - (34 + 7/2 * 5 + 2 * 4)
  have s1_12 : 0 ≤ e_s1_12 := circle_secant_nonneg (x := 5 - u1 - u2) (y := 3 + y2 - y1) (xlo := 7/2) (xhi := 5) (ylo := 2) (yhi := 4)
    (by linarith) (by linarith) (by linarith) (by linarith) q12
  set e_s1_25 : ℝ := (4 + 5) * (5 - u2 - u5) + (2 + 4) * (3 + y5 - y2) - (34 + 4 * 5 + 2 * 4)
  have s1_25 : 0 ≤ e_s1_25 := circle_secant_nonneg (x := 5 - u2 - u5) (y := 3 + y5 - y2) (xlo := 4) (xhi := 5) (ylo := 2) (yhi := 4)
    (by linarith) (by linarith) (by linarith) (by linarith) q25
  set e_s1_56 : ℝ := (7/2 + 5) * (5 - u5 - u6) + (2 + 4) * (3 + y6 - y5) - (34 + 7/2 * 5 + 2 * 4)
  have s1_56 : 0 ≤ e_s1_56 := circle_secant_nonneg (x := 5 - u5 - u6) (y := 3 + y6 - y5) (xlo := 7/2) (xhi := 5) (ylo := 2) (yhi := 4)
    (by linarith) (by linarith) (by linarith) (by linarith) q56
  set e_s1_59 : ℝ := (0 + 5/2) * (u5 + u9) + (3 + 6) * (6 - y9 - y5) - (34 + 0 * (5/2) + 3 * 6)
  have s1_59 : 0 ≤ e_s1_59 := circle_secant_nonneg (x := u5 + u9) (y := 6 - y9 - y5) (xlo := 0) (xhi := 5/2) (ylo := 3) (yhi := 6)
    (by linarith) (by linarith) (by linarith) (by linarith) q59
  set e_s1_69 : ℝ := (4 + 7) * (5 - u6 + u9) + (0 + 3) * (3 - y9 - y6) - (34 + 4 * 7 + 0 * 3)
  have s1_69 : 0 ≤ e_s1_69 := circle_secant_nonneg (x := 5 - u6 + u9) (y := 3 - y9 - y6) (xlo := 4) (xhi := 7) (ylo := 0) (yhi := 3)
    (by linarith) (by linarith) (by linarith) (by linarith) q69
  set e_s1_89 : ℝ := (3 + 5) * (5 - u9) + (3 + 5) * (3 + y9) - (34 + 3 * 5 + 3 * 5)
  have s1_89 : 0 ≤ e_s1_89 := circle_secant_nonneg (x := 5 - u9) (y := 3 + y9) (xlo := 3) (xhi := 5) (ylo := 3) (yhi := 5)
    (by linarith) (by linarith) (by linarith) (by linarith) q89
  have i1_u1 : u1 ≤ (2 / 5) := by
    have h0 : (2 / 5) - u1 = (2 / 255) + (12 / 17) * y1 + (35 / 17) * u2 + (44 / 51) * u5 + (26 / 51) * u9 + (2 / 17) * e_s1_12 + (2 / 17) * e_s1_25 + (4 / 51) * e_s1_59 + (3 / 34) * e_s1_89 := by dsimp only [e_s1_12, e_s1_25, e_s1_59, e_s1_89]; ring
    have hpos : 0 ≤ (2 / 255) + (12 / 17) * y1 + (35 / 17) * u2 + (44 / 51) * u5 + (26 / 51) * u9 + (2 / 17) * e_s1_12 + (2 / 17) * e_s1_25 + (4 / 51) * e_s1_59 + (3 / 34) * e_s1_89 := by positivity
    linarith only [h0, hpos]
  have i1_y1 : y1 ≤ (3 / 5) := by
    have h0 : (3 / 5) - y1 = (2 / 45) + (17 / 12) * u1 + (35 / 12) * u2 + (11 / 9) * u5 + (13 / 18) * u9 + (1 / 6) * e_s1_12 + (1 / 6) * e_s1_25 + (1 / 9) * e_s1_59 + (1 / 8) * e_s1_89 := by dsimp only [e_s1_12, e_s1_25, e_s1_59, e_s1_89]; ring
    have hpos : 0 ≤ (2 / 45) + (17 / 12) * u1 + (35 / 12) * u2 + (11 / 9) * u5 + (13 / 18) * u9 + (1 / 6) * e_s1_12 + (1 / 6) * e_s1_25 + (1 / 9) * e_s1_59 + (1 / 8) * e_s1_89 := by positivity
    linarith only [h0, hpos]
  have i1_u2 : u2 ≤ (1 / 5) := by
    have h0 : (1 / 5) - u2 = (1 / 105) + (17 / 35) * u1 + (12 / 35) * y1 + (44 / 105) * u5 + (26 / 105) * u9 + (2 / 35) * e_s1_12 + (2 / 35) * e_s1_25 + (4 / 105) * e_s1_59 + (3 / 70) * e_s1_89 := by dsimp only [e_s1_12, e_s1_25, e_s1_59, e_s1_89]; ring
    have hpos : 0 ≤ (1 / 105) + (17 / 35) * u1 + (12 / 35) * y1 + (44 / 105) * u5 + (26 / 105) * u9 + (2 / 35) * e_s1_12 + (2 / 35) * e_s1_25 + (4 / 105) * e_s1_59 + (3 / 70) * e_s1_89 := by positivity
    linarith only [h0, hpos]
  have i1_y2 : y2 ≤ (2 / 5) := by
    have h0 : (2 / 5) - y2 = (1 / 90) + (3 / 2) * u2 + (11 / 9) * u5 + (13 / 18) * u9 + (1 / 6) * e_s1_25 + (1 / 9) * e_s1_59 + (1 / 8) * e_s1_89 := by dsimp only [e_s1_25, e_s1_59, e_s1_89]; ring
    have hpos : 0 ≤ (1 / 90) + (3 / 2) * u2 + (11 / 9) * u5 + (13 / 18) * u9 + (1 / 6) * e_s1_25 + (1 / 9) * e_s1_59 + (1 / 8) * e_s1_89 := by positivity
    linarith only [h0, hpos]
  have i1_u5 : u5 ≤ (7 / 20) := by
    have h0 : (7 / 20) - u5 = (7 / 220) + (27 / 22) * u2 + (9 / 11) * y2 + (13 / 22) * u9 + (3 / 22) * e_s1_25 + (1 / 11) * e_s1_59 + (9 / 88) * e_s1_89 := by dsimp only [e_s1_25, e_s1_59, e_s1_89]; ring
    have hpos : 0 ≤ (7 / 220) + (27 / 22) * u2 + (9 / 11) * y2 + (13 / 22) * u9 + (3 / 22) * e_s1_25 + (1 / 11) * e_s1_59 + (9 / 88) * e_s1_89 := by positivity
    linarith only [h0, hpos]
  have i1_y5 : y5 ≤ (7 / 20) := by
    have h0 : (7 / 20) - y5 = (13 / 330) + (15 / 44) * u2 + (5 / 22) * y2 + (39 / 44) * u9 + (5 / 132) * e_s1_25 + (3 / 22) * e_s1_59 + (27 / 176) * e_s1_89 := by dsimp only [e_s1_25, e_s1_59, e_s1_89]; ring
    have hpos : 0 ≤ (13 / 330) + (15 / 44) * u2 + (5 / 22) * y2 + (39 / 44) * u9 + (5 / 132) * e_s1_25 + (3 / 22) * e_s1_59 + (27 / 176) * e_s1_89 := by positivity
    linarith only [h0, hpos]
  have i1_u6 : u6 ≤ (7 / 20) := by
    have h0 : (7 / 20) - u6 = (391 / 15860) + (1 / 13) * u5 + (12 / 13) * y5 + (2 / 61) * e_s1_56 + (64 / 793) * e_s1_59 + (4 / 61) * e_s1_69 + (3 / 26) * e_s1_89 := by dsimp only [e_s1_56, e_s1_59, e_s1_69, e_s1_89]; ring
    have hpos : 0 ≤ (391 / 15860) + (1 / 13) * u5 + (12 / 13) * y5 + (2 / 61) * e_s1_56 + (64 / 793) * e_s1_59 + (4 / 61) * e_s1_69 + (3 / 26) * e_s1_89 := by positivity
    linarith only [h0, hpos]
  have i1_u9 : u9 ≤ (2 / 5) := by
    have h0 : (2 / 5) - u9 = (29 / 585) + (5 / 13) * u2 + (10 / 39) * y2 + (44 / 39) * y5 + (5 / 117) * e_s1_25 + (2 / 13) * e_s1_59 + (9 / 52) * e_s1_89 := by dsimp only [e_s1_25, e_s1_59, e_s1_89]; ring
    have hpos : 0 ≤ (29 / 585) + (5 / 13) * u2 + (10 / 39) * y2 + (44 / 39) * y5 + (5 / 117) * e_s1_25 + (2 / 13) * e_s1_59 + (9 / 52) * e_s1_89 := by positivity
    linarith only [h0, hpos]
  have i1_y9 : y9 ≤ (2 / 5) := by
    have h0 : (2 / 5) - y9 = (29 / 585) + (5 / 13) * u2 + (10 / 39) * y2 + (44 / 39) * y5 + (5 / 117) * e_s1_25 + (2 / 13) * e_s1_59 + (5 / 104) * e_s1_89 := by dsimp only [e_s1_25, e_s1_59, e_s1_89]; ring
    have hpos : 0 ≤ (29 / 585) + (5 / 13) * u2 + (10 / 39) * y2 + (44 / 39) * y5 + (5 / 117) * e_s1_25 + (2 / 13) * e_s1_59 + (5 / 104) * e_s1_89 := by positivity
    linarith only [h0, hpos]
  exact ⟨i1_u1, i1_y1, i1_u2, i1_y2, i1_u5, i1_y5, i1_u6, i1_u9, i1_y9⟩

private lemma edge_303_iter2a {u1 y1 u2 y2 u5 y5 u6 y6 u9 y9 : ℝ}
    (hu1_0 : 0 ≤ u1) (i1_u1 : u1 ≤ 2 / 5) (hy1_0 : 0 ≤ y1) (i1_y1 : y1 ≤ 3 / 5)
    (hu2_0 : 0 ≤ u2) (i1_u2 : u2 ≤ 1 / 5) (hy2_0 : 0 ≤ y2) (i1_y2 : y2 ≤ 2 / 5)
    (hu5_0 : 0 ≤ u5) (i1_u5 : u5 ≤ 7 / 20) (hy5_0 : 0 ≤ y5) (i1_y5 : y5 ≤ 7 / 20)
    (hu6_0 : 0 ≤ u6) (i1_u6 : u6 ≤ 7 / 20) (hy6_0 : 0 ≤ y6) (hy6_1 : y6 ≤ 1)
    (hu9_0 : 0 ≤ u9) (i1_u9 : u9 ≤ 2 / 5) (hy9_0 : 0 ≤ y9) (i1_y9 : y9 ≤ 2 / 5)
    (q12 : 34 ≤ (5 - u1 - u2) ^ 2 + (3 + y2 - y1) ^ 2)
    (q25 : 34 ≤ (5 - u2 - u5) ^ 2 + (3 + y5 - y2) ^ 2)
    (q56 : 34 ≤ (5 - u5 - u6) ^ 2 + (3 + y6 - y5) ^ 2)
    (q59 : 34 ≤ (u5 + u9) ^ 2 + (6 - y9 - y5) ^ 2)
    (q69 : 34 ≤ (5 - u6 + u9) ^ 2 + (3 - y9 - y6) ^ 2)
    (q89 : 34 ≤ (5 - u9) ^ 2 + (3 + y9) ^ 2) :
    u1 ≤ 3 / 20 ∧ y1 ≤ 1 / 5 ∧ u2 ≤ 1 / 10 ∧ y2 ≤ 3 / 20 ∧ u5 ≤ 1 / 10 ∧ y5 ≤ 3 / 20 := by
  set e_s2_12 : ℝ := (22/5 + 5) * (5 - u1 - u2) + (12/5 + 17/5) * (3 + y2 - y1) - (34 + 22/5 * 5 + 12/5 * (17/5))
  have s2_12 : 0 ≤ e_s2_12 := circle_secant_nonneg (x := 5 - u1 - u2) (y := 3 + y2 - y1) (xlo := 22/5) (xhi := 5) (ylo := 12/5) (yhi := 17/5)
    (by linarith only [i1_u1, i1_u2]) (by linarith only [hu1_0, hu2_0]) (by linarith only [i1_y1, hy2_0]) (by linarith only [hy1_0, i1_y2]) q12
  set e_s2_25 : ℝ := (89/20 + 5) * (5 - u2 - u5) + (13/5 + 67/20) * (3 + y5 - y2) - (34 + 89/20 * 5 + 13/5 * (67/20))
  have s2_25 : 0 ≤ e_s2_25 := circle_secant_nonneg (x := 5 - u2 - u5) (y := 3 + y5 - y2) (xlo := 89/20) (xhi := 5) (ylo := 13/5) (yhi := 67/20)
    (by linarith only [i1_u2, i1_u5]) (by linarith only [hu2_0, hu5_0]) (by linarith only [i1_y2, hy5_0]) (by linarith only [hy2_0, i1_y5]) q25
  set e_s2_56 : ℝ := (43/10 + 5) * (5 - u5 - u6) + (53/20 + 4) * (3 + y6 - y5) - (34 + 43/10 * 5 + 53/20 * 4)
  have s2_56 : 0 ≤ e_s2_56 := circle_secant_nonneg (x := 5 - u5 - u6) (y := 3 + y6 - y5) (xlo := 43/10) (xhi := 5) (ylo := 53/20) (yhi := 4)
    (by linarith only [i1_u5, i1_u6]) (by linarith only [hu5_0, hu6_0]) (by linarith only [i1_y5, hy6_0]) (by linarith only [hy5_0, hy6_1]) q56
  set e_s2_59 : ℝ := (0 + 3/4) * (u5 + u9) + (21/4 + 6) * (6 - y9 - y5) - (34 + 0 * (3/4) + 21/4 * 6)
  have s2_59 : 0 ≤ e_s2_59 := circle_secant_nonneg (x := u5 + u9) (y := 6 - y9 - y5) (xlo := 0) (xhi := 3/4) (ylo := 21/4) (yhi := 6)
    (by linarith only [hu5_0, hu9_0]) (by linarith only [i1_u5, i1_u9]) (by linarith only [i1_y5, i1_y9]) (by linarith only [hy5_0, hy9_0]) q59
  set e_s2_69 : ℝ := (93/20 + 27/5) * (5 - u6 + u9) + (8/5 + 3) * (3 - y9 - y6) - (34 + 93/20 * (27/5) + 8/5 * 3)
  have s2_69 : 0 ≤ e_s2_69 := circle_secant_nonneg (x := 5 - u6 + u9) (y := 3 - y9 - y6) (xlo := 93/20) (xhi := 27/5) (ylo := 8/5) (yhi := 3)
    (by linarith only [i1_u6, hu9_0]) (by linarith only [hu6_0, i1_u9]) (by linarith only [hy6_1, i1_y9]) (by linarith only [hy6_0, hy9_0]) q69
  set e_s2_89 : ℝ := (23/5 + 5) * (5 - u9) + (3 + 17/5) * (3 + y9) - (34 + 23/5 * 5 + 3 * (17/5))
  have s2_89 : 0 ≤ e_s2_89 := circle_secant_nonneg (x := 5 - u9) (y := 3 + y9) (xlo := 23/5) (xhi := 5) (ylo := 3) (yhi := 17/5)
    (by linarith only [i1_u9]) (by linarith only [hu9_0]) (by linarith only [hy9_0]) (by linarith only [i1_y9]) q89
  have i2_u1 : u1 ≤ (3 / 20) := by
    have h0 : (3 / 20) - u1 = (35324441 / 887481260) + (29 / 47) * y1 + (1582 / 799) * u2 + (164778 / 106267) * u5 + (18705 / 12502) * u6 + (5 / 47) * e_s2_12 + (580 / 5593) * e_s2_25 + (1147240 / 18271673) * e_s2_56 + (2436 / 137381) * e_s2_59 + (12470 / 137381) * e_s2_69 + (145 / 1504) * e_s2_89 := by dsimp only [e_s2_12, e_s2_25, e_s2_56, e_s2_59, e_s2_69, e_s2_89]; ring
    have hpos : 0 ≤ (35324441 / 887481260) + (29 / 47) * y1 + (1582 / 799) * u2 + (164778 / 106267) * u5 + (18705 / 12502) * u6 + (5 / 47) * e_s2_12 + (580 / 5593) * e_s2_25 + (1147240 / 18271673) * e_s2_56 + (2436 / 137381) * e_s2_59 + (12470 / 137381) * e_s2_69 + (145 / 1504) * e_s2_89 := by positivity
    linarith only [h0, hpos]
  have i2_y1 : y1 ≤ (1 / 5) := by
    have h0 : (1 / 5) - y1 = (2930304 / 136898705) + (47 / 29) * u1 + (1582 / 493) * u2 + (5682 / 2261) * u5 + (645 / 266) * u6 + (5 / 29) * e_s2_12 + (20 / 119) * e_s2_25 + (39560 / 388759) * e_s2_56 + (84 / 2923) * e_s2_59 + (430 / 2923) * e_s2_69 + (5 / 32) * e_s2_89 := by dsimp only [e_s2_12, e_s2_25, e_s2_56, e_s2_59, e_s2_69, e_s2_89]; ring
    have hpos : 0 ≤ (2930304 / 136898705) + (47 / 29) * u1 + (1582 / 493) * u2 + (5682 / 2261) * u5 + (645 / 266) * u6 + (5 / 29) * e_s2_12 + (20 / 119) * e_s2_25 + (39560 / 388759) * e_s2_56 + (84 / 2923) * e_s2_59 + (430 / 2923) * e_s2_69 + (5 / 32) * e_s2_89 := by positivity
    linarith only [h0, hpos]
  have i2_u2 : u2 ≤ (1 / 10) := by
    have h0 : (1 / 10) - u2 = (1948033 / 43929767) + (799 / 1582) * u1 + (493 / 1582) * y1 + (82389 / 105203) * u5 + (317985 / 420812) * u6 + (85 / 1582) * e_s2_12 + (290 / 5537) * e_s2_25 + (9751540 / 307508369) * e_s2_56 + (2958 / 330299) * e_s2_59 + (105995 / 2312093) * e_s2_69 + (2465 / 50624) * e_s2_89 := by dsimp only [e_s2_12, e_s2_25, e_s2_56, e_s2_59, e_s2_69, e_s2_89]; ring
    have hpos : 0 ≤ (1948033 / 43929767) + (799 / 1582) * u1 + (493 / 1582) * y1 + (82389 / 105203) * u5 + (317985 / 420812) * u6 + (85 / 1582) * e_s2_12 + (290 / 5537) * e_s2_25 + (9751540 / 307508369) * e_s2_56 + (2958 / 330299) * e_s2_59 + (105995 / 2312093) * e_s2_69 + (2465 / 50624) * e_s2_89 := by positivity
    linarith only [h0, hpos]
  have i2_y2 : y2 ≤ (3 / 20) := by
    have h0 : (3 / 20) - y2 = (241399 / 18882580) + (27 / 17) * u2 + (5682 / 2261) * u5 + (645 / 266) * u6 + (20 / 119) * e_s2_25 + (39560 / 388759) * e_s2_56 + (84 / 2923) * e_s2_59 + (430 / 2923) * e_s2_69 + (5 / 32) * e_s2_89 := by dsimp only [e_s2_25, e_s2_56, e_s2_59, e_s2_69, e_s2_89]; ring
    have hpos : 0 ≤ (241399 / 18882580) + (27 / 17) * u2 + (5682 / 2261) * u5 + (645 / 266) * u6 + (20 / 119) * e_s2_25 + (39560 / 388759) * e_s2_56 + (84 / 2923) * e_s2_59 + (430 / 2923) * e_s2_69 + (5 / 32) * e_s2_89 := by positivity
    linarith only [h0, hpos]
  have i2_u5 : u5 ≤ (1 / 10) := by
    have h0 : (1 / 10) - u5 = (1885007 / 41521215) + (1197 / 1894) * u2 + (2261 / 5682) * y2 + (3655 / 3788) * u6 + (190 / 2841) * e_s2_25 + (336260 / 8304243) * e_s2_56 + (31654 / 2768081) * e_s2_59 + (486115 / 8304243) * e_s2_69 + (11305 / 181824) * e_s2_89 := by dsimp only [e_s2_25, e_s2_56, e_s2_59, e_s2_69, e_s2_89]; ring
    have hpos : 0 ≤ (1885007 / 41521215) + (1197 / 1894) * u2 + (2261 / 5682) * y2 + (3655 / 3788) * u6 + (190 / 2841) * e_s2_25 + (336260 / 8304243) * e_s2_56 + (31654 / 2768081) * e_s2_59 + (486115 / 8304243) * e_s2_69 + (11305 / 181824) * e_s2_89 := by positivity
    linarith only [h0, hpos]
  have i2_y5 : y5 ≤ (3 / 20) := by
    have h0 : (3 / 20) - y5 = (8067 / 222148) + (123 / 133) * u5 + (645 / 266) * u6 + (39560 / 388759) * e_s2_56 + (84 / 2923) * e_s2_59 + (430 / 2923) * e_s2_69 + (5 / 32) * e_s2_89 := by dsimp only [e_s2_56, e_s2_59, e_s2_69, e_s2_89]; ring
    have hpos : 0 ≤ (8067 / 222148) + (123 / 133) * u5 + (645 / 266) * u6 + (39560 / 388759) * e_s2_56 + (84 / 2923) * e_s2_59 + (430 / 2923) * e_s2_69 + (5 / 32) * e_s2_89 := by positivity
    linarith only [h0, hpos]
  exact ⟨i2_u1, i2_y1, i2_u2, i2_y2, i2_u5, i2_y5⟩

private lemma edge_303_iter2b {u2 y2 u5 y5 u6 y6 u9 y9 dy4 : ℝ}
    (hu2_0 : 0 ≤ u2) (i1_u2 : u2 ≤ 1 / 5) (hy2_0 : 0 ≤ y2) (i1_y2 : y2 ≤ 2 / 5)
    (hu5_0 : 0 ≤ u5) (i1_u5 : u5 ≤ 7 / 20) (hy5_0 : 0 ≤ y5) (i1_y5 : y5 ≤ 7 / 20)
    (hu6_0 : 0 ≤ u6) (i1_u6 : u6 ≤ 7 / 20) (hy6_0 : 0 ≤ y6) (hy6_1 : y6 ≤ 1)
    (hu9_0 : 0 ≤ u9) (i1_u9 : u9 ≤ 2 / 5) (hy9_0 : 0 ≤ y9) (i1_y9 : y9 ≤ 2 / 5)
    (hdy4_lo : -1 ≤ dy4) (hdy4_hi : dy4 ≤ 1)
    (q25 : 34 ≤ (5 - u2 - u5) ^ 2 + (3 + y5 - y2) ^ 2)
    (q56 : 34 ≤ (5 - u5 - u6) ^ 2 + (3 + y6 - y5) ^ 2)
    (q59 : 34 ≤ (u5 + u9) ^ 2 + (6 - y9 - y5) ^ 2)
    (q69 : 34 ≤ (5 - u6 + u9) ^ 2 + (3 - y9 - y6) ^ 2)
    (q89 : 34 ≤ (5 - u9) ^ 2 + (3 + y9) ^ 2)
    (q45 : 34 ≤ (5 + u5) ^ 2 + (3 + dy4 - y5) ^ 2)
    (q49 : 34 ≤ (5 - u9) ^ 2 + (3 - dy4 - y9) ^ 2) :
    u6 ≤ 1 / 20 ∧ y6 ≤ 3 / 20 ∧ u9 ≤ 3 / 20 ∧ y9 ≤ 1 / 5 ∧ -(3 / 10) ≤ dy4 ∧ dy4 ≤ 1 / 4 := by
  set e_s2_25 : ℝ := (89/20 + 5) * (5 - u2 - u5) + (13/5 + 67/20) * (3 + y5 - y2) - (34 + 89/20 * 5 + 13/5 * (67/20))
  have s2_25 : 0 ≤ e_s2_25 := circle_secant_nonneg (x := 5 - u2 - u5) (y := 3 + y5 - y2) (xlo := 89/20) (xhi := 5) (ylo := 13/5) (yhi := 67/20)
    (by linarith only [i1_u2, i1_u5]) (by linarith only [hu2_0, hu5_0]) (by linarith only [i1_y2, hy5_0]) (by linarith only [hy2_0, i1_y5]) q25
  set e_s2_56 : ℝ := (43/10 + 5) * (5 - u5 - u6) + (53/20 + 4) * (3 + y6 - y5) - (34 + 43/10 * 5 + 53/20 * 4)
  have s2_56 : 0 ≤ e_s2_56 := circle_secant_nonneg (x := 5 - u5 - u6) (y := 3 + y6 - y5) (xlo := 43/10) (xhi := 5) (ylo := 53/20) (yhi := 4)
    (by linarith only [i1_u5, i1_u6]) (by linarith only [hu5_0, hu6_0]) (by linarith only [i1_y5, hy6_0]) (by linarith only [hy5_0, hy6_1]) q56
  set e_s2_59 : ℝ := (0 + 3/4) * (u5 + u9) + (21/4 + 6) * (6 - y9 - y5) - (34 + 0 * (3/4) + 21/4 * 6)
  have s2_59 : 0 ≤ e_s2_59 := circle_secant_nonneg (x := u5 + u9) (y := 6 - y9 - y5) (xlo := 0) (xhi := 3/4) (ylo := 21/4) (yhi := 6)
    (by linarith only [hu5_0, hu9_0]) (by linarith only [i1_u5, i1_u9]) (by linarith only [i1_y5, i1_y9]) (by linarith only [hy5_0, hy9_0]) q59
  set e_s2_69 : ℝ := (93/20 + 27/5) * (5 - u6 + u9) + (8/5 + 3) * (3 - y9 - y6) - (34 + 93/20 * (27/5) + 8/5 * 3)
  have s2_69 : 0 ≤ e_s2_69 := circle_secant_nonneg (x := 5 - u6 + u9) (y := 3 - y9 - y6) (xlo := 93/20) (xhi := 27/5) (ylo := 8/5) (yhi := 3)
    (by linarith only [i1_u6, hu9_0]) (by linarith only [hu6_0, i1_u9]) (by linarith only [hy6_1, i1_y9]) (by linarith only [hy6_0, hy9_0]) q69
  set e_s2_89 : ℝ := (23/5 + 5) * (5 - u9) + (3 + 17/5) * (3 + y9) - (34 + 23/5 * 5 + 3 * (17/5))
  have s2_89 : 0 ≤ e_s2_89 := circle_secant_nonneg (x := 5 - u9) (y := 3 + y9) (xlo := 23/5) (xhi := 5) (ylo := 3) (yhi := 17/5)
    (by linarith only [i1_u9]) (by linarith only [hu9_0]) (by linarith only [hy9_0]) (by linarith only [i1_y9]) q89
  set e_s2_45 : ℝ := (5 + 107/20) * (5 + u5) + (33/20 + 4) * (3 + dy4 - y5) - (34 + 5 * (107/20) + 33/20 * 4)
  have s2_45 : 0 ≤ e_s2_45 := circle_secant_nonneg (x := 5 + u5) (y := 3 + dy4 - y5) (xlo := 5) (xhi := 107/20) (ylo := 33/20) (yhi := 4)
    (by linarith only [hu5_0]) (by linarith only [i1_u5]) (by linarith only [hdy4_lo, i1_y5]) (by linarith only [hdy4_hi, hy5_0]) q45
  set e_s2_49 : ℝ := (23/5 + 5) * (5 - u9) + (8/5 + 4) * (3 - dy4 - y9) - (34 + 23/5 * 5 + 8/5 * 4)
  have s2_49 : 0 ≤ e_s2_49 := circle_secant_nonneg (x := 5 - u9) (y := 3 - dy4 - y9) (xlo := 23/5) (xhi := 5) (ylo := 8/5) (yhi := 4)
    (by linarith only [i1_u9]) (by linarith only [hu9_0]) (by linarith only [hdy4_hi, i1_y9]) (by linarith only [hdy4_lo, hy9_0]) q49
  have i2_u6 : u6 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u6 = (39157 / 12568900) + (82 / 215) * u5 + (266 / 645) * y5 + (368 / 8769) * e_s2_56 + (7448 / 628445) * e_s2_59 + (532 / 8769) * e_s2_69 + (133 / 2064) * e_s2_89 := by dsimp only [e_s2_56, e_s2_59, e_s2_69, e_s2_89]; ring
    have hpos : 0 ≤ (39157 / 12568900) + (82 / 215) * u5 + (266 / 645) * y5 + (368 / 8769) * e_s2_56 + (7448 / 628445) * e_s2_59 + (532 / 8769) * e_s2_69 + (133 / 2064) * e_s2_89 := by positivity
    linarith only [h0, hpos]
  have i2_y6 : y6 ≤ (3 / 20) := by
    have h0 : (3 / 20) - y6 = (2027 / 59340) + (63 / 1978) * u2 + (119 / 5934) * y2 + (1358 / 2967) * y5 + (201 / 92) * u6 + (10 / 2967) * e_s2_25 + (42 / 989) * e_s2_59 + (5 / 23) * e_s2_69 + (14615 / 63296) * e_s2_89 := by dsimp only [e_s2_25, e_s2_59, e_s2_69, e_s2_89]; ring
    have hpos : 0 ≤ (2027 / 59340) + (63 / 1978) * u2 + (119 / 5934) * y2 + (1358 / 2967) * y5 + (201 / 92) * u6 + (10 / 2967) * e_s2_25 + (42 / 989) * e_s2_59 + (5 / 23) * e_s2_69 + (14615 / 63296) * e_s2_89 := by positivity
    linarith only [h0, hpos]
  have i2_u9 : u9 ≤ (3 / 20) := by
    have h0 : (3 / 20) - u9 = (587 / 23220) + (2 / 43) * u2 + (34 / 1161) * y2 + (776 / 1161) * y5 + (40 / 8127) * e_s2_25 + (8 / 129) * e_s2_59 + (75 / 688) * e_s2_89 := by dsimp only [e_s2_25, e_s2_59, e_s2_89]; ring
    have hpos : 0 ≤ (587 / 23220) + (2 / 43) * u2 + (34 / 1161) * y2 + (776 / 1161) * y5 + (40 / 8127) * e_s2_25 + (8 / 129) * e_s2_59 + (75 / 688) * e_s2_89 := by positivity
    linarith only [h0, hpos]
  have i2_y9 : y9 ≤ (1 / 5) := by
    have h0 : (1 / 5) - y9 = (5 / 387) + (3 / 43) * u2 + (17 / 387) * y2 + (388 / 387) * y5 + (20 / 2709) * e_s2_25 + (4 / 43) * e_s2_59 + (5 / 688) * e_s2_89 := by dsimp only [e_s2_25, e_s2_59, e_s2_89]; ring
    have hpos : 0 ≤ (5 / 387) + (3 / 43) * u2 + (17 / 387) * y2 + (388 / 387) * y5 + (20 / 2709) * e_s2_25 + (4 / 43) * e_s2_59 + (5 / 688) * e_s2_89 := by positivity
    linarith only [h0, hpos]
  have i2_dy4_lo : -((3 / 10)) ≤ dy4 := by
    have h0 : dy4 + (3 / 10) = (75790981 / 3127931530) + (186435 / 107011) * u2 + (117385 / 107011) * y2 + (25155 / 107011) * u6 + (138100 / 749077) * e_s2_25 + (3085680 / 312793153) * e_s2_56 + (871416 / 312793153) * e_s2_59 + (4460820 / 312793153) * e_s2_69 + (25935 / 1712176) * e_s2_89 + (20 / 113) * e_s2_45 := by dsimp only [e_s2_25, e_s2_56, e_s2_59, e_s2_69, e_s2_89, e_s2_45]; ring
    have hpos : 0 ≤ (75790981 / 3127931530) + (186435 / 107011) * u2 + (117385 / 107011) * y2 + (25155 / 107011) * u6 + (138100 / 749077) * e_s2_25 + (3085680 / 312793153) * e_s2_56 + (871416 / 312793153) * e_s2_59 + (4460820 / 312793153) * e_s2_69 + (25935 / 1712176) * e_s2_89 + (20 / 113) * e_s2_45 := by positivity
    linarith only [h0, hpos]
  have i2_dy4_hi : dy4 ≤ (1 / 4) := by
    have h0 : (1 / 4) - dy4 = (12 / 7) * u9 + y9 + (5 / 28) * e_s2_49 := by dsimp only [e_s2_49]; ring
    have hpos : 0 ≤ (12 / 7) * u9 + y9 + (5 / 28) * e_s2_49 := by positivity
    linarith only [h0, hpos]
  exact ⟨i2_u6, i2_y6, i2_u9, i2_y9, i2_dy4_lo, i2_dy4_hi⟩

private lemma edge_303_iter3a {u1 y1 u2 y2 u5 y5 u6 y6 u9 y9 dy4 : ℝ}
    (hu1_0 : 0 ≤ u1) (i2_u1 : u1 ≤ 3 / 20) (hy1_0 : 0 ≤ y1) (i2_y1 : y1 ≤ 1 / 5)
    (hu2_0 : 0 ≤ u2) (i2_u2 : u2 ≤ 1 / 10) (hy2_0 : 0 ≤ y2) (i2_y2 : y2 ≤ 3 / 20)
    (hu5_0 : 0 ≤ u5) (i2_u5 : u5 ≤ 1 / 10) (hy5_0 : 0 ≤ y5) (i2_y5 : y5 ≤ 3 / 20)
    (hu6_0 : 0 ≤ u6) (i2_u6 : u6 ≤ 1 / 20) (hy6_0 : 0 ≤ y6) (i2_y6 : y6 ≤ 3 / 20)
    (hu9_0 : 0 ≤ u9) (i2_u9 : u9 ≤ 3 / 20) (hy9_0 : 0 ≤ y9) (i2_y9 : y9 ≤ 1 / 5)
    (i2_dy4_lo : -(3 / 10) ≤ dy4) (i2_dy4_hi : dy4 ≤ 1 / 4)
    (q12 : 34 ≤ (5 - u1 - u2) ^ 2 + (3 + y2 - y1) ^ 2)
    (q25 : 34 ≤ (5 - u2 - u5) ^ 2 + (3 + y5 - y2) ^ 2)
    (q56 : 34 ≤ (5 - u5 - u6) ^ 2 + (3 + y6 - y5) ^ 2)
    (q69 : 34 ≤ (5 - u6 + u9) ^ 2 + (3 - y9 - y6) ^ 2)
    (q89 : 34 ≤ (5 - u9) ^ 2 + (3 + y9) ^ 2)
    (q45 : 34 ≤ (5 + u5) ^ 2 + (3 + dy4 - y5) ^ 2)
    (q49 : 34 ≤ (5 - u9) ^ 2 + (3 - dy4 - y9) ^ 2) :
    u1 ≤ 1 / 20 ∧ y1 ≤ 1 / 20 ∧ u2 ≤ 1 / 20 ∧ y2 ≤ 1 / 20 ∧ u5 ≤ 1 / 20 ∧ y5 ≤ 1 / 20 := by
  set e_s3_12 : ℝ := (19/4 + 5) * (5 - u1 - u2) + (14/5 + 63/20) * (3 + y2 - y1) - (34 + 19/4 * 5 + 14/5 * (63/20))
  have s3_12 : 0 ≤ e_s3_12 := circle_secant_nonneg (x := 5 - u1 - u2) (y := 3 + y2 - y1) (xlo := 19/4) (xhi := 5) (ylo := 14/5) (yhi := 63/20)
    (by linarith only [i2_u1, i2_u2]) (by linarith only [hu1_0, hu2_0]) (by linarith only [i2_y1, hy2_0]) (by linarith only [hy1_0, i2_y2]) q12
  set e_s3_25 : ℝ := (24/5 + 5) * (5 - u2 - u5) + (57/20 + 63/20) * (3 + y5 - y2) - (34 + 24/5 * 5 + 57/20 * (63/20))
  have s3_25 : 0 ≤ e_s3_25 := circle_secant_nonneg (x := 5 - u2 - u5) (y := 3 + y5 - y2) (xlo := 24/5) (xhi := 5) (ylo := 57/20) (yhi := 63/20)
    (by linarith only [i2_u2, i2_u5]) (by linarith only [hu2_0, hu5_0]) (by linarith only [i2_y2, hy5_0]) (by linarith only [hy2_0, i2_y5]) q25
  set e_s3_56 : ℝ := (121/25 + 5) * (5 - u5 - u6) + (57/20 + 63/20) * (3 + y6 - y5) - (34 + 121/25 * 5 + 57/20 * (63/20))
  have s3_56 : 0 ≤ e_s3_56 := circle_secant_nonneg (x := 5 - u5 - u6) (y := 3 + y6 - y5) (xlo := 121/25) (xhi := 5) (ylo := 57/20) (yhi := 63/20)
    (by linarith only [i2_u5, i2_u6]) (by linarith only [hu5_0, hu6_0]) (by linarith only [i2_y5, hy6_0]) (by linarith only [hy5_0, i2_y6]) q56
  set e_s3_69 : ℝ := (99/20 + 103/20) * (5 - u6 + u9) + (53/20 + 3) * (3 - y9 - y6) - (34 + 99/20 * (103/20) + 53/20 * 3)
  have s3_69 : 0 ≤ e_s3_69 := circle_secant_nonneg (x := 5 - u6 + u9) (y := 3 - y9 - y6) (xlo := 99/20) (xhi := 103/20) (ylo := 53/20) (yhi := 3)
    (by linarith only [i2_u6, hu9_0]) (by linarith only [hu6_0, i2_u9]) (by linarith only [i2_y6, i2_y9]) (by linarith only [hy6_0, hy9_0]) q69
  set e_s3_89 : ℝ := (121/25 + 5) * (5 - u9) + (3 + 16/5) * (3 + y9) - (34 + 121/25 * 5 + 3 * (16/5))
  have s3_89 : 0 ≤ e_s3_89 := circle_secant_nonneg (x := 5 - u9) (y := 3 + y9) (xlo := 121/25) (xhi := 5) (ylo := 3) (yhi := 16/5)
    (by linarith only [i2_u9]) (by linarith only [hu9_0]) (by linarith only [hy9_0]) (by linarith only [i2_y9]) q89
  set e_s3_45 : ℝ := (5 + 51/10) * (5 + u5) + (127/50 + 13/4) * (3 + dy4 - y5) - (34 + 5 * (51/10) + 127/50 * (13/4))
  have s3_45 : 0 ≤ e_s3_45 := circle_secant_nonneg (x := 5 + u5) (y := 3 + dy4 - y5) (xlo := 5) (xhi := 51/10) (ylo := 127/50) (yhi := 13/4)
    (by linarith only [hu5_0]) (by linarith only [i2_u5]) (by linarith only [i2_dy4_lo, i2_y5]) (by linarith only [i2_dy4_hi, hy5_0]) q45
  set e_s3_49 : ℝ := (121/25 + 5) * (5 - u9) + (127/50 + 33/10) * (3 - dy4 - y9) - (34 + 121/25 * 5 + 127/50 * (33/10))
  have s3_49 : 0 ≤ e_s3_49 := circle_secant_nonneg (x := 5 - u9) (y := 3 - dy4 - y9) (xlo := 121/25) (xhi := 5) (ylo := 127/50) (yhi := 33/10)
    (by linarith only [i2_u9]) (by linarith only [hu9_0]) (by linarith only [i2_dy4_hi, i2_y9]) (by linarith only [i2_dy4_lo, hy9_0]) q49
  have i3_u1 : u1 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u1 = (36458404399 / 907321950000) + (119 / 195) * y1 + (11681 / 5850) * u2 + (2769383002379 / 1474398168750) * u5 + (836485321 / 424409375) * u6 + (4 / 39) * e_s3_12 + (119 / 1170) * e_s3_25 + (9761731 / 101858250) * e_s3_56 + (345548 / 3395275) * e_s3_69 + (119 / 1209) * e_s3_89 + (7178528 / 1179518535) * e_s3_45 + (12292 / 2037165) * e_s3_49 := by dsimp only [e_s3_12, e_s3_25, e_s3_56, e_s3_69, e_s3_89, e_s3_45, e_s3_49]; ring
    have hpos : 0 ≤ (36458404399 / 907321950000) + (119 / 195) * y1 + (11681 / 5850) * u2 + (2769383002379 / 1474398168750) * u5 + (836485321 / 424409375) * u6 + (4 / 39) * e_s3_12 + (119 / 1170) * e_s3_25 + (9761731 / 101858250) * e_s3_56 + (345548 / 3395275) * e_s3_69 + (119 / 1209) * e_s3_89 + (7178528 / 1179518535) * e_s3_45 + (12292 / 2037165) * e_s3_49 := by positivity
    linarith only [h0, hpos]
  have i3_y1 : y1 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y1 = (244104363187 / 7198087470000) + (195 / 119) * u1 + (11681 / 3570) * u2 + (395626143197 / 128537276250) * u5 + (358493709 / 110999375) * u6 + (20 / 119) * e_s3_12 + (1 / 6) * e_s3_25 + (1394533 / 8879950) * e_s3_56 + (148092 / 887995) * e_s3_69 + (5 / 31) * e_s3_89 + (1025504 / 102829821) * e_s3_45 + (1756 / 177599) * e_s3_49 := by dsimp only [e_s3_12, e_s3_25, e_s3_56, e_s3_69, e_s3_89, e_s3_45, e_s3_49]; ring
    have hpos : 0 ≤ (244104363187 / 7198087470000) + (195 / 119) * u1 + (11681 / 3570) * u2 + (395626143197 / 128537276250) * u5 + (358493709 / 110999375) * u6 + (20 / 119) * e_s3_12 + (1 / 6) * e_s3_25 + (1394533 / 8879950) * e_s3_56 + (148092 / 887995) * e_s3_69 + (5 / 31) * e_s3_89 + (1025504 / 102829821) * e_s3_45 + (1756 / 177599) * e_s3_49 := by positivity
    linarith only [h0, hpos]
  have i3_u2 : u2 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u2 = (1061803067237 / 23552061551000) + (5850 / 11681) * u1 + (3570 / 11681) * y1 + (2769383002379 / 2944007693875) * u5 + (15056735778 / 15253925875) * u6 + (600 / 11681) * e_s3_12 + (595 / 11681) * e_s3_25 + (29285193 / 610157035) * e_s3_56 + (6219864 / 122031407) * e_s3_69 + (17850 / 362111) * e_s3_89 + (71785280 / 23552061551) * e_s3_45 + (368760 / 122031407) * e_s3_49 := by dsimp only [e_s3_12, e_s3_25, e_s3_56, e_s3_69, e_s3_89, e_s3_45, e_s3_49]; ring
    have hpos : 0 ≤ (1061803067237 / 23552061551000) + (5850 / 11681) * u1 + (3570 / 11681) * y1 + (2769383002379 / 2944007693875) * u5 + (15056735778 / 15253925875) * u6 + (600 / 11681) * e_s3_12 + (595 / 11681) * e_s3_25 + (29285193 / 610157035) * e_s3_56 + (6219864 / 122031407) * e_s3_69 + (17850 / 362111) * e_s3_89 + (71785280 / 23552061551) * e_s3_45 + (368760 / 122031407) * e_s3_49 := by positivity
    linarith only [h0, hpos]
  have i3_y2 : y2 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y2 = (40056748741 / 1028298210000) + (49 / 30) * u2 + (395626143197 / 128537276250) * u5 + (358493709 / 110999375) * u6 + (1 / 6) * e_s3_25 + (1394533 / 8879950) * e_s3_56 + (148092 / 887995) * e_s3_69 + (5 / 31) * e_s3_89 + (1025504 / 102829821) * e_s3_45 + (1756 / 177599) * e_s3_49 := by dsimp only [e_s3_25, e_s3_56, e_s3_69, e_s3_89, e_s3_45, e_s3_49]; ring
    have hpos : 0 ≤ (40056748741 / 1028298210000) + (49 / 30) * u2 + (395626143197 / 128537276250) * u5 + (358493709 / 110999375) * u6 + (1 / 6) * e_s3_25 + (1394533 / 8879950) * e_s3_56 + (148092 / 887995) * e_s3_69 + (5 / 31) * e_s3_89 + (1025504 / 102829821) * e_s3_45 + (1756 / 177599) * e_s3_49 := by positivity
    linarith only [h0, hpos]
  have i3_u5 : u5 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u5 = (734461477599 / 15825045727880) + (209944217875 / 395626143197) * u2 + (128537276250 / 395626143197) * y2 + (415135715022 / 395626143197) * u6 + (21422879375 / 395626143197) * e_s3_25 + (20185865175 / 395626143197) * e_s3_56 + (21436317000 / 395626143197) * e_s3_69 + (20731818750 / 395626143197) * e_s3_89 + (1281880000 / 395626143197) * e_s3_45 + (1270905000 / 395626143197) * e_s3_49 := by dsimp only [e_s3_25, e_s3_56, e_s3_69, e_s3_89, e_s3_45, e_s3_49]; ring
    have hpos : 0 ≤ (734461477599 / 15825045727880) + (209944217875 / 395626143197) * u2 + (128537276250 / 395626143197) * y2 + (415135715022 / 395626143197) * u6 + (21422879375 / 395626143197) * e_s3_25 + (20185865175 / 395626143197) * e_s3_56 + (21436317000 / 395626143197) * e_s3_69 + (20731818750 / 395626143197) * e_s3_89 + (1281880000 / 395626143197) * e_s3_45 + (1270905000 / 395626143197) * e_s3_49 := by positivity
    linarith only [h0, hpos]
  have i3_y5 : y5 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y5 = (87825734057 / 2056596420000) + (92840962661 / 64268638125) * u5 + (358493709 / 110999375) * u6 + (1394533 / 8879950) * e_s3_56 + (148092 / 887995) * e_s3_69 + (5 / 31) * e_s3_89 + (1025504 / 102829821) * e_s3_45 + (1756 / 177599) * e_s3_49 := by dsimp only [e_s3_56, e_s3_69, e_s3_89, e_s3_45, e_s3_49]; ring
    have hpos : 0 ≤ (87825734057 / 2056596420000) + (92840962661 / 64268638125) * u5 + (358493709 / 110999375) * u6 + (1394533 / 8879950) * e_s3_56 + (148092 / 887995) * e_s3_69 + (5 / 31) * e_s3_89 + (1025504 / 102829821) * e_s3_45 + (1756 / 177599) * e_s3_49 := by positivity
    linarith only [h0, hpos]
  exact ⟨i3_u1, i3_y1, i3_u2, i3_y2, i3_u5, i3_y5⟩

private lemma edge_303_iter3b {u2 y2 u5 y5 u6 y6 u9 y9 dy4 : ℝ}
    (hu2_0 : 0 ≤ u2) (i2_u2 : u2 ≤ 1 / 10) (hy2_0 : 0 ≤ y2) (i2_y2 : y2 ≤ 3 / 20)
    (hu5_0 : 0 ≤ u5) (i2_u5 : u5 ≤ 1 / 10) (hy5_0 : 0 ≤ y5) (i2_y5 : y5 ≤ 3 / 20)
    (hu6_0 : 0 ≤ u6) (i2_u6 : u6 ≤ 1 / 20) (hy6_0 : 0 ≤ y6) (i2_y6 : y6 ≤ 3 / 20)
    (hu9_0 : 0 ≤ u9) (i2_u9 : u9 ≤ 3 / 20) (hy9_0 : 0 ≤ y9) (i2_y9 : y9 ≤ 1 / 5)
    (i2_dy4_lo : -(3 / 10) ≤ dy4) (i2_dy4_hi : dy4 ≤ 1 / 4)
    (q25 : 34 ≤ (5 - u2 - u5) ^ 2 + (3 + y5 - y2) ^ 2)
    (q56 : 34 ≤ (5 - u5 - u6) ^ 2 + (3 + y6 - y5) ^ 2)
    (q69 : 34 ≤ (5 - u6 + u9) ^ 2 + (3 - y9 - y6) ^ 2)
    (q89 : 34 ≤ (5 - u9) ^ 2 + (3 + y9) ^ 2)
    (q45 : 34 ≤ (5 + u5) ^ 2 + (3 + dy4 - y5) ^ 2)
    (q49 : 34 ≤ (5 - u9) ^ 2 + (3 - dy4 - y9) ^ 2) :
    u6 ≤ 1 / 20 ∧ y6 ≤ 1 / 20 ∧ u9 ≤ 1 / 20 ∧ y9 ≤ 1 / 20 ∧ -(1 / 20) ≤ dy4 ∧ dy4 ≤ 1 / 20 := by
  set e_s3_25 : ℝ := (24/5 + 5) * (5 - u2 - u5) + (57/20 + 63/20) * (3 + y5 - y2) - (34 + 24/5 * 5 + 57/20 * (63/20))
  have s3_25 : 0 ≤ e_s3_25 := circle_secant_nonneg (x := 5 - u2 - u5) (y := 3 + y5 - y2) (xlo := 24/5) (xhi := 5) (ylo := 57/20) (yhi := 63/20)
    (by linarith only [i2_u2, i2_u5]) (by linarith only [hu2_0, hu5_0]) (by linarith only [i2_y2, hy5_0]) (by linarith only [hy2_0, i2_y5]) q25
  set e_s3_56 : ℝ := (121/25 + 5) * (5 - u5 - u6) + (57/20 + 63/20) * (3 + y6 - y5) - (34 + 121/25 * 5 + 57/20 * (63/20))
  have s3_56 : 0 ≤ e_s3_56 := circle_secant_nonneg (x := 5 - u5 - u6) (y := 3 + y6 - y5) (xlo := 121/25) (xhi := 5) (ylo := 57/20) (yhi := 63/20)
    (by linarith only [i2_u5, i2_u6]) (by linarith only [hu5_0, hu6_0]) (by linarith only [i2_y5, hy6_0]) (by linarith only [hy5_0, i2_y6]) q56
  set e_s3_69 : ℝ := (99/20 + 103/20) * (5 - u6 + u9) + (53/20 + 3) * (3 - y9 - y6) - (34 + 99/20 * (103/20) + 53/20 * 3)
  have s3_69 : 0 ≤ e_s3_69 := circle_secant_nonneg (x := 5 - u6 + u9) (y := 3 - y9 - y6) (xlo := 99/20) (xhi := 103/20) (ylo := 53/20) (yhi := 3)
    (by linarith only [i2_u6, hu9_0]) (by linarith only [hu6_0, i2_u9]) (by linarith only [i2_y6, i2_y9]) (by linarith only [hy6_0, hy9_0]) q69
  set e_s3_89 : ℝ := (121/25 + 5) * (5 - u9) + (3 + 16/5) * (3 + y9) - (34 + 121/25 * 5 + 3 * (16/5))
  have s3_89 : 0 ≤ e_s3_89 := circle_secant_nonneg (x := 5 - u9) (y := 3 + y9) (xlo := 121/25) (xhi := 5) (ylo := 3) (yhi := 16/5)
    (by linarith only [i2_u9]) (by linarith only [hu9_0]) (by linarith only [hy9_0]) (by linarith only [i2_y9]) q89
  set e_s3_45 : ℝ := (5 + 51/10) * (5 + u5) + (127/50 + 13/4) * (3 + dy4 - y5) - (34 + 5 * (51/10) + 127/50 * (13/4))
  have s3_45 : 0 ≤ e_s3_45 := circle_secant_nonneg (x := 5 + u5) (y := 3 + dy4 - y5) (xlo := 5) (xhi := 51/10) (ylo := 127/50) (yhi := 13/4)
    (by linarith only [hu5_0]) (by linarith only [i2_u5]) (by linarith only [i2_dy4_lo, i2_y5]) (by linarith only [i2_dy4_hi, hy5_0]) q45
  set e_s3_49 : ℝ := (121/25 + 5) * (5 - u9) + (127/50 + 33/10) * (3 - dy4 - y9) - (34 + 121/25 * 5 + 127/50 * (33/10))
  have s3_49 : 0 ≤ e_s3_49 := circle_secant_nonneg (x := 5 - u9) (y := 3 - dy4 - y9) (xlo := 121/25) (xhi := 5) (ylo := 127/50) (yhi := 33/10)
    (by linarith only [i2_u9]) (by linarith only [hu9_0]) (by linarith only [i2_dy4_hi, i2_y9]) (by linarith only [i2_dy4_lo, hy9_0]) q49
  have i3_u6 : u6 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u6 = (179735990637 / 3763042151080) + (6279801932 / 94076053777) * y5 + (92840962661 / 188152107554) * y6 + (16023500 / 2794338231) * e_s3_56 + (214363170 / 2294537897) * e_s3_69 + (414636375 / 4589075794) * e_s3_89 + (12818800 / 2294537897) * e_s3_45 + (12709050 / 2294537897) * e_s3_49 := by dsimp only [e_s3_56, e_s3_69, e_s3_89, e_s3_45, e_s3_49]; ring
    have hpos : 0 ≤ (179735990637 / 3763042151080) + (6279801932 / 94076053777) * y5 + (92840962661 / 188152107554) * y6 + (16023500 / 2794338231) * e_s3_56 + (214363170 / 2294537897) * e_s3_69 + (414636375 / 4589075794) * e_s3_89 + (12818800 / 2294537897) * e_s3_45 + (12709050 / 2294537897) * e_s3_49 := by positivity
    linarith only [h0, hpos]
  have i3_y6 : y6 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y6 = (5430336614231 / 118687842959100) + (615420589336 / 5934392147955) * u2 + (25119207728 / 395626143197) * y2 + (3550253494978 / 1978130715985) * u6 + (12559603864 / 1186878429591) * e_s3_25 + (412124420 / 1186878429591) * e_s3_56 + (70168210980 / 395626143197) * e_s3_69 + (67862153375 / 395626143197) * e_s3_89 + (12588061600 / 1186878429591) * e_s3_45 + (4160095700 / 395626143197) * e_s3_49 := by dsimp only [e_s3_25, e_s3_56, e_s3_69, e_s3_89, e_s3_45, e_s3_49]; ring
    have hpos : 0 ≤ (5430336614231 / 118687842959100) + (615420589336 / 5934392147955) * u2 + (25119207728 / 395626143197) * y2 + (3550253494978 / 1978130715985) * u6 + (12559603864 / 1186878429591) * e_s3_25 + (412124420 / 1186878429591) * e_s3_56 + (70168210980 / 395626143197) * e_s3_69 + (67862153375 / 395626143197) * e_s3_89 + (12588061600 / 1186878429591) * e_s3_45 + (4160095700 / 395626143197) * e_s3_49 := by positivity
    linarith only [h0, hpos]
  have i3_u9 : u9 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u9 = (1346017758473 / 37980109746912) + (613843486459 / 1186878429591) * u2 + (125274180910 / 395626143197) * y2 + (14089820447 / 395626143197) * u6 + (62637090455 / 1186878429591) * e_s3_25 + (4110682925 / 2373756859182) * e_s3_56 + (727554500 / 395626143197) * e_s3_69 + (20205513050 / 395626143197) * e_s3_89 + (62779014500 / 1186878429591) * e_s3_45 + (41494348625 / 791252286394) * e_s3_49 := by dsimp only [e_s3_25, e_s3_56, e_s3_69, e_s3_89, e_s3_45, e_s3_49]; ring
    have hpos : 0 ≤ (1346017758473 / 37980109746912) + (613843486459 / 1186878429591) * u2 + (125274180910 / 395626143197) * y2 + (14089820447 / 395626143197) * u6 + (62637090455 / 1186878429591) * e_s3_25 + (4110682925 / 2373756859182) * e_s3_56 + (727554500 / 395626143197) * e_s3_69 + (20205513050 / 395626143197) * e_s3_89 + (62779014500 / 1186878429591) * e_s3_45 + (41494348625 / 791252286394) * e_s3_49 := by positivity
    linarith only [h0, hpos]
  have i3_y9 : y9 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y9 = (80984780963 / 3250749180000) + (42388139 / 414636375) * u2 + (84776278 / 1354478825) * y2 + (1269702547 / 1354478825) * y5 + (1191009 / 716125) * u6 + (42388139 / 4063436475) * e_s3_25 + (4633 / 57290) * e_s3_56 + (492 / 5729) * e_s3_69 + (294920 / 3317091) * e_s3_45 + (505 / 5729) * e_s3_49 := by dsimp only [e_s3_25, e_s3_56, e_s3_69, e_s3_45, e_s3_49]; ring
    have hpos : 0 ≤ (80984780963 / 3250749180000) + (42388139 / 414636375) * u2 + (84776278 / 1354478825) * y2 + (1269702547 / 1354478825) * y5 + (1191009 / 716125) * u6 + (42388139 / 4063436475) * e_s3_25 + (4633 / 57290) * e_s3_56 + (492 / 5729) * e_s3_69 + (294920 / 3317091) * e_s3_45 + (505 / 5729) * e_s3_49 := by positivity
    linarith only [h0, hpos]
  have i3_dy4_lo : -((1 / 20)) ≤ dy4 := by
    have h0 : dy4 + (1 / 20) = (8225743295659 / 316500914557600) + (3347522079713 / 1978130715985) * u2 + (409900662822 / 395626143197) * y2 + (230511454887 / 1978130715985) * u6 + (68316777137 / 395626143197) * e_s3_25 + (4483423595 / 791252286394) * e_s3_56 + (2380578900 / 395626143197) * e_s3_69 + (2302341875 / 395626143197) * e_s3_89 + (68471570300 / 395626143197) * e_s3_45 + (141138500 / 395626143197) * e_s3_49 := by dsimp only [e_s3_25, e_s3_56, e_s3_69, e_s3_89, e_s3_45, e_s3_49]; ring
    have hpos : 0 ≤ (8225743295659 / 316500914557600) + (3347522079713 / 1978130715985) * u2 + (409900662822 / 395626143197) * y2 + (230511454887 / 1978130715985) * u6 + (68316777137 / 395626143197) * e_s3_25 + (4483423595 / 791252286394) * e_s3_56 + (2380578900 / 395626143197) * e_s3_69 + (2302341875 / 395626143197) * e_s3_89 + (68471570300 / 395626143197) * e_s3_45 + (141138500 / 395626143197) * e_s3_49 := by positivity
    linarith only [h0, hpos]
  have i3_dy4_hi : dy4 ≤ (1 / 20) := by
    have h0 : (1 / 20) - dy4 = (77 / 2920) + (123 / 73) * u9 + y9 + (25 / 146) * e_s3_49 := by dsimp only [e_s3_49]; ring
    have hpos : 0 ≤ (77 / 2920) + (123 / 73) * u9 + y9 + (25 / 146) * e_s3_49 := by positivity
    linarith only [h0, hpos]
  exact ⟨i3_u6, i3_y6, i3_u9, i3_y9, i3_dy4_lo, i3_dy4_hi⟩

private lemma edge_303_contract1 {u1 y1 u2 y2 u5 y5 u6 y6 u9 y9 dy4 M : ℝ}
    (hu1_0 : 0 ≤ u1) (hy1_0 : 0 ≤ y1) (hu2_0 : 0 ≤ u2) (hy2_0 : 0 ≤ y2)
    (hu5_0 : 0 ≤ u5) (hy5_0 : 0 ≤ y5) (hu6_0 : 0 ≤ u6) (hy6_0 : 0 ≤ y6)
    (hu9_0 : 0 ≤ u9) (hy9_0 : 0 ≤ y9)
    (bu1 : u1 ≤ M) (by1 : y1 ≤ M) (bu2 : u2 ≤ M) (by2 : y2 ≤ M)
    (bu5 : u5 ≤ M) (by5 : y5 ≤ M) (bu6 : u6 ≤ M) (by6 : y6 ≤ M)
    (bu9 : u9 ≤ M) (by9 : y9 ≤ M) (bdy4_lo : -M ≤ dy4) (bdy4_hi : dy4 ≤ M)
    (q12 : 34 ≤ (5 - u1 - u2) ^ 2 + (3 + y2 - y1) ^ 2)
    (q25 : 34 ≤ (5 - u2 - u5) ^ 2 + (3 + y5 - y2) ^ 2)
    (q56 : 34 ≤ (5 - u5 - u6) ^ 2 + (3 + y6 - y5) ^ 2)
    (q69 : 34 ≤ (5 - u6 + u9) ^ 2 + (3 - y9 - y6) ^ 2)
    (q89 : 34 ≤ (5 - u9) ^ 2 + (3 + y9) ^ 2)
    (q45 : 34 ≤ (5 + u5) ^ 2 + (3 + dy4 - y5) ^ 2)
    (q49 : 34 ≤ (5 - u9) ^ 2 + (3 - dy4 - y9) ^ 2) :
    u1 ≤ (10 / 3) * M ^ 2 ∧ y1 ≤ (10 / 3) * M ^ 2 ∧ u2 ≤ (10 / 3) * M ^ 2 ∧
      y2 ≤ (10 / 3) * M ^ 2 ∧ u5 ≤ (10 / 3) * M ^ 2 ∧ y5 ≤ (10 / 3) * M ^ 2 := by
  set e_l12 : ℝ := -10 * u1 - 10 * u2 + 6 * y2 - 6 * y1 + 5 * M ^ 2
  have l12 : 0 ≤ e_l12 := by nlinarith only [q12, hu1_0, bu1, hu2_0, bu2, hy1_0, by1, hy2_0, by2]
  set e_l25 : ℝ := -10 * u2 - 10 * u5 + 6 * y5 - 6 * y2 + 5 * M ^ 2
  have l25 : 0 ≤ e_l25 := by nlinarith only [q25, hu2_0, bu2, hu5_0, bu5, hy2_0, by2, hy5_0, by5]
  set e_l56 : ℝ := -10 * u5 - 10 * u6 + 6 * y6 - 6 * y5 + 5 * M ^ 2
  have l56 : 0 ≤ e_l56 := by nlinarith only [q56, hu5_0, bu5, hu6_0, bu6, hy5_0, by5, hy6_0, by6]
  set e_l69 : ℝ := -10 * u6 + 10 * u9 - 6 * y9 - 6 * y6 + 5 * M ^ 2
  have l69 : 0 ≤ e_l69 := by nlinarith only [q69, hu6_0, bu6, hu9_0, bu9, hy6_0, by6, hy9_0, by9]
  set e_l89 : ℝ := -10 * u9 + 6 * y9 + 2 * M ^ 2
  have l89 : 0 ≤ e_l89 := by nlinarith only [q89, hu9_0, bu9, hy9_0, by9]
  set e_l45 : ℝ := 10 * u5 + 6 * dy4 - 6 * y5 + 5 * M ^ 2
  have l45 : 0 ≤ e_l45 := by nlinarith only [q45, hu5_0, bu5, hy5_0, by5, bdy4_lo, bdy4_hi]
  set e_l49 : ℝ := -10 * u9 - 6 * dy4 - 6 * y9 + 5 * M ^ 2
  have l49 : 0 ≤ e_l49 := by nlinarith only [q49, hu9_0, bu9, hy9_0, by9, bdy4_lo, bdy4_hi]
  have cu1 : u1 ≤ (10 / 3) * M ^ 2 := by
    have h0 : (10 / 3) * M ^ 2 - u1 = (4 / 3) * M ^ 2 + (3 / 5) * y1 + 2 * u2 + u5 + u6 + (3 / 5) * y9 + (1 / 10) * e_l12 + (1 / 10) * e_l25 + (1 / 20) * e_l56 + (1 / 20) * e_l69 + (1 / 20) * e_l45 + (1 / 20) * e_l49 := by dsimp only [e_l12, e_l25, e_l56, e_l69, e_l45, e_l49]; ring
    have hpos : 0 ≤ (4 / 3) * M ^ 2 + (3 / 5) * y1 + 2 * u2 + u5 + u6 + (3 / 5) * y9 + (1 / 10) * e_l12 + (1 / 10) * e_l25 + (1 / 20) * e_l56 + (1 / 20) * e_l69 + (1 / 20) * e_l45 + (1 / 20) * e_l49 := by positivity
    linarith only [h0, hpos]
  have cy1 : y1 ≤ (10 / 3) * M ^ 2 := by
    have h0 : (10 / 3) * M ^ 2 - y1 = (5 / 3) * u1 + (10 / 3) * u2 + (5 / 3) * u5 + (5 / 3) * u6 + y9 + (1 / 6) * e_l12 + (1 / 6) * e_l25 + (1 / 12) * e_l56 + (1 / 12) * e_l69 + (1 / 12) * e_l45 + (1 / 12) * e_l49 := by dsimp only [e_l12, e_l25, e_l56, e_l69, e_l45, e_l49]; ring
    have hpos : 0 ≤ (5 / 3) * u1 + (10 / 3) * u2 + (5 / 3) * u5 + (5 / 3) * u6 + y9 + (1 / 6) * e_l12 + (1 / 6) * e_l25 + (1 / 12) * e_l56 + (1 / 12) * e_l69 + (1 / 12) * e_l45 + (1 / 12) * e_l49 := by positivity
    linarith only [h0, hpos]
  have cu2 : u2 ≤ (10 / 3) * M ^ 2 := by
    have h0 : (10 / 3) * M ^ 2 - u2 = (7 / 3) * M ^ 2 + (1 / 2) * u1 + (3 / 10) * y1 + (1 / 2) * u9 + (3 / 10) * y9 + (1 / 20) * e_l12 + (1 / 20) * e_l25 + (1 / 20) * e_l45 + (1 / 20) * e_l49 := by dsimp only [e_l12, e_l25, e_l45, e_l49]; ring
    have hpos : 0 ≤ (7 / 3) * M ^ 2 + (1 / 2) * u1 + (3 / 10) * y1 + (1 / 2) * u9 + (3 / 10) * y9 + (1 / 20) * e_l12 + (1 / 20) * e_l25 + (1 / 20) * e_l45 + (1 / 20) * e_l49 := by positivity
    linarith only [h0, hpos]
  have cy2 : y2 ≤ (10 / 3) * M ^ 2 := by
    have h0 : (10 / 3) * M ^ 2 - y2 = (5 / 6) * M ^ 2 + (5 / 3) * u2 + (5 / 3) * u5 + (5 / 3) * u6 + y9 + (1 / 6) * e_l25 + (1 / 12) * e_l56 + (1 / 12) * e_l69 + (1 / 12) * e_l45 + (1 / 12) * e_l49 := by dsimp only [e_l25, e_l56, e_l69, e_l45, e_l49]; ring
    have hpos : 0 ≤ (5 / 6) * M ^ 2 + (5 / 3) * u2 + (5 / 3) * u5 + (5 / 3) * u6 + y9 + (1 / 6) * e_l25 + (1 / 12) * e_l56 + (1 / 12) * e_l69 + (1 / 12) * e_l45 + (1 / 12) * e_l49 := by positivity
    linarith only [h0, hpos]
  have cu5 : u5 ≤ (10 / 3) * M ^ 2 := by
    have h0 : (10 / 3) * M ^ 2 - u5 = (149 / 60) * M ^ 2 + (1 / 2) * u2 + (3 / 10) * y2 + u6 + (1 / 20) * e_l25 + (1 / 20) * e_l56 + (1 / 20) * e_l69 + (1 / 20) * e_l89 := by dsimp only [e_l25, e_l56, e_l69, e_l89]; ring
    have hpos : 0 ≤ (149 / 60) * M ^ 2 + (1 / 2) * u2 + (3 / 10) * y2 + u6 + (1 / 20) * e_l25 + (1 / 20) * e_l56 + (1 / 20) * e_l69 + (1 / 20) * e_l89 := by positivity
    linarith only [h0, hpos]
  have cy5 : y5 ≤ (10 / 3) * M ^ 2 := by
    have h0 : (10 / 3) * M ^ 2 - y5 = (5 / 3) * M ^ 2 + (5 / 3) * u6 + y9 + (1 / 12) * e_l56 + (1 / 12) * e_l69 + (1 / 12) * e_l45 + (1 / 12) * e_l49 := by dsimp only [e_l56, e_l69, e_l45, e_l49]; ring
    have hpos : 0 ≤ (5 / 3) * M ^ 2 + (5 / 3) * u6 + y9 + (1 / 12) * e_l56 + (1 / 12) * e_l69 + (1 / 12) * e_l45 + (1 / 12) * e_l49 := by positivity
    linarith only [h0, hpos]
  exact ⟨cu1, cy1, cu2, cy2, cu5, cy5⟩

private lemma edge_303_contract2 {u2 y2 u5 y5 u6 y6 u9 y9 dy4 M : ℝ}
    (hu2_0 : 0 ≤ u2) (hy2_0 : 0 ≤ y2) (hu5_0 : 0 ≤ u5) (hy5_0 : 0 ≤ y5)
    (hu6_0 : 0 ≤ u6) (hy6_0 : 0 ≤ y6) (hu9_0 : 0 ≤ u9) (hy9_0 : 0 ≤ y9)
    (bu2 : u2 ≤ M) (by2 : y2 ≤ M) (bu5 : u5 ≤ M) (by5 : y5 ≤ M)
    (bu6 : u6 ≤ M) (by6 : y6 ≤ M) (bu9 : u9 ≤ M) (by9 : y9 ≤ M)
    (bdy4_lo : -M ≤ dy4) (bdy4_hi : dy4 ≤ M)
    (q25 : 34 ≤ (5 - u2 - u5) ^ 2 + (3 + y5 - y2) ^ 2)
    (q56 : 34 ≤ (5 - u5 - u6) ^ 2 + (3 + y6 - y5) ^ 2)
    (q69 : 34 ≤ (5 - u6 + u9) ^ 2 + (3 - y9 - y6) ^ 2)
    (q89 : 34 ≤ (5 - u9) ^ 2 + (3 + y9) ^ 2)
    (q45 : 34 ≤ (5 + u5) ^ 2 + (3 + dy4 - y5) ^ 2)
    (q49 : 34 ≤ (5 - u9) ^ 2 + (3 - dy4 - y9) ^ 2) :
    u6 ≤ (10 / 3) * M ^ 2 ∧ y6 ≤ (10 / 3) * M ^ 2 ∧ u9 ≤ (10 / 3) * M ^ 2 ∧
      y9 ≤ (10 / 3) * M ^ 2 ∧ -((10 / 3) * M ^ 2) ≤ dy4 ∧ dy4 ≤ (10 / 3) * M ^ 2 := by
  set e_l25 : ℝ := -10 * u2 - 10 * u5 + 6 * y5 - 6 * y2 + 5 * M ^ 2
  have l25 : 0 ≤ e_l25 := by nlinarith only [q25, hu2_0, bu2, hu5_0, bu5, hy2_0, by2, hy5_0, by5]
  set e_l56 : ℝ := -10 * u5 - 10 * u6 + 6 * y6 - 6 * y5 + 5 * M ^ 2
  have l56 : 0 ≤ e_l56 := by nlinarith only [q56, hu5_0, bu5, hu6_0, bu6, hy5_0, by5, hy6_0, by6]
  set e_l69 : ℝ := -10 * u6 + 10 * u9 - 6 * y9 - 6 * y6 + 5 * M ^ 2
  have l69 : 0 ≤ e_l69 := by nlinarith only [q69, hu6_0, bu6, hu9_0, bu9, hy6_0, by6, hy9_0, by9]
  set e_l89 : ℝ := -10 * u9 + 6 * y9 + 2 * M ^ 2
  have l89 : 0 ≤ e_l89 := by nlinarith only [q89, hu9_0, bu9, hy9_0, by9]
  set e_l45 : ℝ := 10 * u5 + 6 * dy4 - 6 * y5 + 5 * M ^ 2
  have l45 : 0 ≤ e_l45 := by nlinarith only [q45, hu5_0, bu5, hy5_0, by5, bdy4_lo, bdy4_hi]
  set e_l49 : ℝ := -10 * u9 - 6 * dy4 - 6 * y9 + 5 * M ^ 2
  have l49 : 0 ≤ e_l49 := by nlinarith only [q49, hu9_0, bu9, hy9_0, by9, bdy4_lo, bdy4_hi]
  have cu6 : u6 ≤ (10 / 3) * M ^ 2 := by
    have h0 : (10 / 3) * M ^ 2 - u6 = (41 / 15) * M ^ 2 + (1 / 2) * u5 + (3 / 10) * y5 + (1 / 20) * e_l56 + (1 / 20) * e_l69 + (1 / 20) * e_l89 := by dsimp only [e_l56, e_l69, e_l89]; ring
    have hpos : 0 ≤ (41 / 15) * M ^ 2 + (1 / 2) * u5 + (3 / 10) * y5 + (1 / 20) * e_l56 + (1 / 20) * e_l69 + (1 / 20) * e_l89 := by positivity
    linarith only [h0, hpos]
  have cy6 : y6 ≤ (10 / 3) * M ^ 2 := by
    have h0 : (10 / 3) * M ^ 2 - y6 = (13 / 6) * M ^ 2 + (5 / 3) * u6 + (1 / 6) * e_l69 + (1 / 6) * e_l89 := by dsimp only [e_l69, e_l89]; ring
    have hpos : 0 ≤ (13 / 6) * M ^ 2 + (5 / 3) * u6 + (1 / 6) * e_l69 + (1 / 6) * e_l89 := by positivity
    linarith only [h0, hpos]
  have cu9 : u9 ≤ (10 / 3) * M ^ 2 := by
    have h0 : (10 / 3) * M ^ 2 - u9 = (149 / 60) * M ^ 2 + (1 / 2) * u2 + (3 / 10) * y2 + (1 / 20) * e_l25 + (1 / 20) * e_l89 + (1 / 20) * e_l45 + (1 / 20) * e_l49 := by dsimp only [e_l25, e_l89, e_l45, e_l49]; ring
    have hpos : 0 ≤ (149 / 60) * M ^ 2 + (1 / 2) * u2 + (3 / 10) * y2 + (1 / 20) * e_l25 + (1 / 20) * e_l89 + (1 / 20) * e_l45 + (1 / 20) * e_l49 := by positivity
    linarith only [h0, hpos]
  have cy9 : y9 ≤ (10 / 3) * M ^ 2 := by
    have h0 : (10 / 3) * M ^ 2 - y9 = (5 / 3) * M ^ 2 + (5 / 6) * u2 + (1 / 2) * y2 + (5 / 6) * u6 + (1 / 2) * y6 + (1 / 12) * e_l25 + (1 / 12) * e_l69 + (1 / 12) * e_l45 + (1 / 12) * e_l49 := by dsimp only [e_l25, e_l69, e_l45, e_l49]; ring
    have hpos : 0 ≤ (5 / 3) * M ^ 2 + (5 / 6) * u2 + (1 / 2) * y2 + (5 / 6) * u6 + (1 / 2) * y6 + (1 / 12) * e_l25 + (1 / 12) * e_l69 + (1 / 12) * e_l45 + (1 / 12) * e_l49 := by positivity
    linarith only [h0, hpos]
  have cdy4_lo : -((10 / 3) * M ^ 2) ≤ dy4 := by
    have h0 : dy4 + (10 / 3) * M ^ 2 = (5 / 3) * M ^ 2 + (5 / 3) * u2 + y2 + (1 / 6) * e_l25 + (1 / 6) * e_l45 := by dsimp only [e_l25, e_l45]; ring
    have hpos : 0 ≤ (5 / 3) * M ^ 2 + (5 / 3) * u2 + y2 + (1 / 6) * e_l25 + (1 / 6) * e_l45 := by positivity
    linarith only [h0, hpos]
  have cdy4_hi : dy4 ≤ (10 / 3) * M ^ 2 := by
    have h0 : (10 / 3) * M ^ 2 - dy4 = (5 / 2) * M ^ 2 + (5 / 3) * u9 + y9 + (1 / 6) * e_l49 := by dsimp only [e_l49]; ring
    have hpos : 0 ≤ (5 / 2) * M ^ 2 + (5 / 3) * u9 + y9 + (1 / 6) * e_l49 := by positivity
    linarith only [h0, hpos]
  exact ⟨cu6, cy6, cu9, cy9, cdy4_lo, cdy4_hi⟩

private lemma edge_303_contract {u1 y1 u2 y2 u5 y5 u6 y6 u9 y9 dy4 : ℝ}
    (hu1_0 : 0 ≤ u1) (i3_u1 : u1 ≤ 1 / 20) (hy1_0 : 0 ≤ y1) (i3_y1 : y1 ≤ 1 / 20)
    (hu2_0 : 0 ≤ u2) (i3_u2 : u2 ≤ 1 / 20) (hy2_0 : 0 ≤ y2) (i3_y2 : y2 ≤ 1 / 20)
    (hu5_0 : 0 ≤ u5) (i3_u5 : u5 ≤ 1 / 20) (hy5_0 : 0 ≤ y5) (i3_y5 : y5 ≤ 1 / 20)
    (hu6_0 : 0 ≤ u6) (i3_u6 : u6 ≤ 1 / 20) (hy6_0 : 0 ≤ y6) (i3_y6 : y6 ≤ 1 / 20)
    (hu9_0 : 0 ≤ u9) (i3_u9 : u9 ≤ 1 / 20) (hy9_0 : 0 ≤ y9) (i3_y9 : y9 ≤ 1 / 20)
    (i3_dy4_lo : -(1 / 20) ≤ dy4) (i3_dy4_hi : dy4 ≤ 1 / 20)
    (q12 : 34 ≤ (5 - u1 - u2) ^ 2 + (3 + y2 - y1) ^ 2)
    (q25 : 34 ≤ (5 - u2 - u5) ^ 2 + (3 + y5 - y2) ^ 2)
    (q56 : 34 ≤ (5 - u5 - u6) ^ 2 + (3 + y6 - y5) ^ 2)
    (q69 : 34 ≤ (5 - u6 + u9) ^ 2 + (3 - y9 - y6) ^ 2)
    (q89 : 34 ≤ (5 - u9) ^ 2 + (3 + y9) ^ 2)
    (q45 : 34 ≤ (5 + u5) ^ 2 + (3 + dy4 - y5) ^ 2)
    (q49 : 34 ≤ (5 - u9) ^ 2 + (3 - dy4 - y9) ^ 2) :
    u1 = 0 ∧ u5 = 0 := by
  set M := max u1 (max y1 (max u2 (max y2 (max u5 (max y5 (max u6 (max y6 (max u9 (max y9 |dy4|)))))))))
  have hM0 : 0 ≤ M := le_trans hu1_0 (le_max_left _ _)
  have hM_lt : M ≤ 1 / 20 := by
    simp only [M, max_le_iff]
    exact ⟨i3_u1, i3_y1, i3_u2, i3_y2, i3_u5, i3_y5, i3_u6, i3_y6, i3_u9, i3_y9,
      abs_le.mpr ⟨i3_dy4_lo, i3_dy4_hi⟩⟩
  have bu1 : u1 ≤ M := le_max_left _ _
  have by1 : y1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have bu2 : u2 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have by2 : y2 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have bu5 : u5 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have by5 : y5 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have bu6 : u6 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
  have by6 : y6 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))
  have bu9 : u9 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))))
  have by9 : y9 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))))
  have bdy4 : |dy4| ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))))
  have bdy4' : -M ≤ dy4 ∧ dy4 ≤ M := abs_le.mp bdy4
  obtain ⟨cu1, cy1, cu2, cy2, cu5, cy5⟩ := edge_303_contract1 hu1_0 hy1_0 hu2_0 hy2_0 hu5_0 hy5_0 hu6_0 hy6_0
    hu9_0 hy9_0 bu1 by1 bu2 by2 bu5 by5 bu6 by6 bu9 by9 bdy4'.1 bdy4'.2 q12 q25 q56 q69 q89 q45 q49
  obtain ⟨cu6, cy6, cu9, cy9, cdy4_lo, cdy4_hi⟩ := edge_303_contract2 hu2_0 hy2_0 hu5_0 hy5_0 hu6_0 hy6_0
    hu9_0 hy9_0 bu2 by2 bu5 by5 bu6 by6 bu9 by9 bdy4'.1 bdy4'.2 q25 q56 q69 q89 q45 q49
  have hcontr : M ≤ (10 / 3) * M ^ 2 := by
    simp only [M, max_le_iff]
    exact ⟨cu1, cy1, cu2, cy2, cu5, cy5, cu6, cy6, cu9, cy9, abs_le.mpr ⟨cdy4_lo, cdy4_hi⟩⟩
  have hMzero : M = 0 := by
    by_contra hne
    have hpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hne)
    nlinarith only [hpos, hM_lt, hcontr]
  rw [hMzero] at bu1 bu5
  exact ⟨by linarith only [hu1_0, bu1], by linarith only [hu5_0, bu5]⟩

/-- **Pattern 3 (`303 / 121 / 121`) Rigidity Theorem**: Using only 7 points (`P1, P2, P5, P6`
in Col 1, `P8, P9` in `(0, 2)`, and `P4` in `(0, 1)`) and 8 pairwise constraints, every point in
Col 1's left half is pinned to `x = 5` (`u1 = 0 ∧ u5 = 0`). -/
theorem edge_empty_303_pin {p1 p2 p4 p5 p6 p8 p9 : ℝ × ℝ}
    (hp1 : 5 ≤ p1.1 ∧ p1.1 ≤ 7 ∧ 0 ≤ p1.2 ∧ p1.2 ≤ 2)
    (hp2 : 8 ≤ p2.1 ∧ p2.1 ≤ 10 ∧ 3 ≤ p2.2 ∧ p2.2 ≤ 5)
    (hp4 : 0 ≤ p4.1 ∧ p4.1 ≤ 5 ∧ 5 ≤ p4.2 ∧ p4.2 ≤ 10)
    (hp5 : 5 ≤ p5.1 ∧ p5.1 ≤ 7 ∧ 5 ≤ p5.2 ∧ p5.2 ≤ 7)
    (hp6 : 8 ≤ p6.1 ∧ p6.1 ≤ 10 ∧ 8 ≤ p6.2 ∧ p6.2 ≤ 10)
    (hp8 : 0 ≤ p8.1 ∧ p8.1 ≤ 2 ∧ 13 ≤ p8.2 ∧ p8.2 ≤ 15)
    (hp9 : 3 ≤ p9.1 ∧ p9.1 ≤ 5 ∧ 10 ≤ p9.2 ∧ p9.2 ≤ 12)
    (h12 : 34 ≤ (p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2)
    (h25 : 34 ≤ (p5.1 - p2.1) ^ 2 + (p5.2 - p2.2) ^ 2)
    (h56 : 34 ≤ (p6.1 - p5.1) ^ 2 + (p6.2 - p5.2) ^ 2)
    (h59 : 34 ≤ (p9.1 - p5.1) ^ 2 + (p9.2 - p5.2) ^ 2)
    (h69 : 34 ≤ (p9.1 - p6.1) ^ 2 + (p9.2 - p6.2) ^ 2)
    (h89 : 34 ≤ (p9.1 - p8.1) ^ 2 + (p9.2 - p8.2) ^ 2)
    (h45 : 34 ≤ (p5.1 - p4.1) ^ 2 + (p5.2 - p4.2) ^ 2)
    (h49 : 34 ≤ (p9.1 - p4.1) ^ 2 + (p9.2 - p4.2) ^ 2) :
    p1.1 = 5 ∧ p5.1 = 5 := by
  have dC := domino_slack (x1 := p1.1 - 5) (y1 := p1.2) (x2 := p2.1 - 5) (y2 := p2.2)
    (x3 := p5.1 - 5) (y3 := p5.2) (x4 := p6.1 - 5) (y4 := p6.2)
    ⟨by linarith [hp1.1], by linarith [hp1.2.1]⟩ hp1.2.2
    ⟨by linarith [hp2.1], by linarith [hp2.2.1]⟩ hp2.2.2
    ⟨by linarith [hp5.1], by linarith [hp5.2.1]⟩ hp5.2.2
    ⟨by linarith [hp6.1], by linarith [hp6.2.1]⟩ hp6.2.2
    (by convert h12 using 1; ring) (by convert h25 using 1; ring) (by convert h56 using 1; ring)
  set u1 := p1.1 - 5; set y1 := p1.2
  set u2 := 10 - p2.1; set y2 := p2.2 - 3
  set u5 := p5.1 - 5; set y5 := p5.2 - 6
  set u6 := 10 - p6.1; set y6 := p6.2 - 9
  set u9 := 5 - p9.1; set y9 := 12 - p9.2
  set dy4 := p4.2 - 9
  have hu1 : 0 ≤ u1 ∧ u1 ≤ 1 := ⟨by linarith [hp1.1], by linarith [dC.2.1.1]⟩
  have hy1 : 0 ≤ y1 ∧ y1 ≤ 1 := ⟨hp1.2.2.1, dC.2.2.1.1⟩
  have hu2 : 0 ≤ u2 ∧ u2 ≤ 1 / 2 := ⟨by linarith [hp2.2.1], by linarith [dC.2.1.2.1]⟩
  have hy2 : 0 ≤ y2 ∧ y2 ≤ 1 := ⟨by linarith [dC.2.2.1.2.1], by linarith [dC.2.2.1.2.2.1]⟩
  have hu5 : 0 ≤ u5 ∧ u5 ≤ 1 / 2 := ⟨by linarith [hp5.1], by linarith [dC.2.1.2.2.1]⟩
  have hy5 : 0 ≤ y5 ∧ y5 ≤ 1 := ⟨by linarith [dC.2.2.1.2.2.2.1], by linarith [hp5.2.2.2]⟩
  have hu6 : 0 ≤ u6 ∧ u6 ≤ 1 := ⟨by linarith [hp6.2.1], by linarith [dC.2.1.2.2.2]⟩
  have hy6 : 0 ≤ y6 ∧ y6 ≤ 1 := ⟨by linarith [dC.2.2.1.2.2.2.2.2], by linarith [hp6.2.2.2]⟩
  have hu9 : 0 ≤ u9 ∧ u9 ≤ 2 := ⟨by linarith [hp9.2.1], by linarith [hp9.1]⟩
  have hy9 : 0 ≤ y9 ∧ y9 ≤ 2 := ⟨by linarith [hp9.2.2.2], by linarith [hp9.2.2.1]⟩
  have q12 : 34 ≤ (5 - u1 - u2) ^ 2 + (3 + y2 - y1) ^ 2 := by convert h12 using 1; ring
  have q25 : 34 ≤ (5 - u2 - u5) ^ 2 + (3 + y5 - y2) ^ 2 := by convert h25 using 1; ring
  have q56 : 34 ≤ (5 - u5 - u6) ^ 2 + (3 + y6 - y5) ^ 2 := by convert h56 using 1; ring
  have q59 : 34 ≤ (u5 + u9) ^ 2 + (6 - y9 - y5) ^ 2 := by convert h59 using 1; ring
  have q69 : 34 ≤ (5 - u6 + u9) ^ 2 + (3 - y9 - y6) ^ 2 := by convert h69 using 1; ring
  have q89 : 34 ≤ (5 - u9) ^ 2 + (3 + y9) ^ 2 := by
    have hx89 : (p9.1 - p8.1) ^ 2 ≤ (5 - u9) ^ 2 := by nlinarith only [hp8.1, hp8.2.1, hp9.1, hp9.2.1]
    have hy89 : (p9.2 - p8.2) ^ 2 ≤ (3 + y9) ^ 2 := by nlinarith only [hp8.2.2.1, hp8.2.2.2, hp9.2.2.1, hp9.2.2.2]
    linarith only [h89, hx89, hy89]
  obtain ⟨i1_u1, i1_y1, i1_u2, i1_y2, i1_u5, i1_y5, i1_u6, i1_u9, i1_y9⟩ :=
    edge_303_iter1 hu1.1 hu1.2 hy1.1 hy1.2 hu2.1 hu2.2 hy2.1 hy2.2
      hu5.1 hu5.2 hy5.1 hy5.2 hu6.1 hu6.2 hy6.1 hy6.2 hu9.1 hu9.2 hy9.1 hy9.2
      q12 q25 q56 q59 q69 q89
  have hp4_le : p4.1 ≤ 5 - u9 := by
    by_contra! hgt
    have hdx : (p5.1 - p4.1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith only [hgt, i1_u9, hp4.2.1, hp5.1, i1_u5]
    have hdy : (p5.2 - p4.2) ^ 2 ≤ 16 := by nlinarith only [hp4.2.2, hp5.2.2.2, hy5.1]
    nlinarith only [h45, hdx, hdy]
  have hdy4_rng : -1 ≤ dy4 ∧ dy4 ≤ 1 := by
    refine ⟨?_, by linarith [hp4.2.2.2]⟩
    by_contra! hlt
    have hdx : (p5.1 - p4.1) ^ 2 ≤ (5 + u5) ^ 2 := by
      dsimp only [u5]; nlinarith only [hp4.1, hp4.2.1, hp5.1]
    have hdy : (p5.2 - p4.2) ^ 2 ≤ 4 := by nlinarith only [hlt, hp4.2.2.1, hy5.1, hp5.2.2.2]
    nlinarith only [h45, hdx, hdy, hu5.1, i1_u5]
  have q45 : 34 ≤ (5 + u5) ^ 2 + (3 + dy4 - y5) ^ 2 := by
    have hdx : (p5.1 - p4.1) ^ 2 ≤ (5 + u5) ^ 2 := by
      dsimp only [u5]; nlinarith only [hp4.1, hp4.2.1, hp5.1]
    have heq : (p5.2 - p4.2) ^ 2 = (3 + dy4 - y5) ^ 2 := by ring
    linarith only [h45, hdx, heq]
  have q49 : 34 ≤ (5 - u9) ^ 2 + (3 - dy4 - y9) ^ 2 := by
    have hdx : (p9.1 - p4.1) ^ 2 ≤ (5 - u9) ^ 2 := by nlinarith only [hp4.1, hp4_le, hp9.1]
    have heq : (p9.2 - p4.2) ^ 2 = (3 - dy4 - y9) ^ 2 := by ring
    linarith only [h49, hdx, heq]
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ :=
    edge_303_iter2a hu1.1 i1_u1 hy1.1 i1_y1 hu2.1 i1_u2 hy2.1 i1_y2
      hu5.1 i1_u5 hy5.1 i1_y5 hu6.1 i1_u6 hy6.1 hy6.2 hu9.1 i1_u9 hy9.1 i1_y9
      q12 q25 q56 q59 q69 q89
  obtain ⟨j7, j8, j9, j10, j11, j12⟩ :=
    edge_303_iter2b hu2.1 i1_u2 hy2.1 i1_y2 hu5.1 i1_u5 hy5.1 i1_y5
      hu6.1 i1_u6 hy6.1 hy6.2 hu9.1 i1_u9 hy9.1 i1_y9
      hdy4_rng.1 hdy4_rng.2 q25 q56 q59 q69 q89 q45 q49
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ :=
    edge_303_iter3a hu1.1 j1 hy1.1 j2 hu2.1 j3 hy2.1 j4
      hu5.1 j5 hy5.1 j6 hu6.1 j7 hy6.1 j8 hu9.1 j9 hy9.1 j10
      j11 j12 q12 q25 q56 q69 q89 q45 q49
  obtain ⟨k7, k8, k9, k10, k11, k12⟩ :=
    edge_303_iter3b hu2.1 j3 hy2.1 j4 hu5.1 j5 hy5.1 j6
      hu6.1 j7 hy6.1 j8 hu9.1 j9 hy9.1 j10 j11 j12 q25 q56 q69 q89 q45 q49
  obtain ⟨hu1z, hu5z⟩ :=
    edge_303_contract hu1.1 k1 hy1.1 k2 hu2.1 k3 hy2.1 k4
      hu5.1 k5 hy5.1 k6 hu6.1 k7 hy6.1 k8 hu9.1 k9 hy9.1 k10
      k11 k12 q12 q25 q56 q69 q89 q45 q49
  exact ⟨by linarith [hu1z], by linarith [hu5z]⟩

/-- Complete strip and uniqueness theorem for all 4 valid orientations of Pattern 3 (`202 / 121 / 121`). -/
theorem edge_empty_strip (x y : Fin 12 → ℝ)
    (_walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    -- Cells: 0=(0,0)1, 1,2=(1,0)2/3, 3=(2,0)1, 4=(0,1)1, 5,6=(1,1)2/3, 7=(2,1)1, 8,9=(0,2)2/3, 10,11=(2,2)2/3
    (hc0 : 0 ≤ x 0 ∧ x 0 ≤ 5 ∧ 0 ≤ y 0 ∧ y 0 ≤ 5)
    (hc10 : (5 ≤ x 1 ∧ x 1 ≤ 7 ∧ 0 ≤ y 1 ∧ y 1 ≤ 2 ∧ 8 ≤ x 2 ∧ x 2 ≤ 10 ∧ 3 ≤ y 2 ∧ y 2 ≤ 5) ∨
            (5 ≤ x 1 ∧ x 1 ≤ 7 ∧ 3 ≤ y 1 ∧ y 1 ≤ 5 ∧ 8 ≤ x 2 ∧ x 2 ≤ 10 ∧ 0 ≤ y 2 ∧ y 2 ≤ 2))
    (hc3 : 10 ≤ x 3 ∧ x 3 ≤ 15 ∧ 0 ≤ y 3 ∧ y 3 ≤ 5)
    (hc4 : 0 ≤ x 4 ∧ x 4 ≤ 5 ∧ 5 ≤ y 4 ∧ y 4 ≤ 10)
    (hc11 : (5 ≤ x 5 ∧ x 5 ≤ 7 ∧ 5 ≤ y 5 ∧ y 5 ≤ 7 ∧ 8 ≤ x 6 ∧ x 6 ≤ 10 ∧ 8 ≤ y 6 ∧ y 6 ≤ 10) ∨
            (5 ≤ x 5 ∧ x 5 ≤ 7 ∧ 8 ≤ y 5 ∧ y 5 ≤ 10 ∧ 8 ≤ x 6 ∧ x 6 ≤ 10 ∧ 5 ≤ y 6 ∧ y 6 ≤ 7))
    (hc7 : 10 ≤ x 7 ∧ x 7 ≤ 15 ∧ 5 ≤ y 7 ∧ y 7 ≤ 10)
    (hc02 : (0 ≤ x 8 ∧ x 8 ≤ 2 ∧ 10 ≤ y 8 ∧ y 8 ≤ 12 ∧ 3 ≤ x 9 ∧ x 9 ≤ 5 ∧ 13 ≤ y 9 ∧ y 9 ≤ 15) ∨
            (0 ≤ x 8 ∧ x 8 ≤ 2 ∧ 13 ≤ y 8 ∧ y 8 ≤ 15 ∧ 3 ≤ x 9 ∧ x 9 ≤ 5 ∧ 10 ≤ y 9 ∧ y 9 ≤ 12))
    (hc22 : (10 ≤ x 10 ∧ x 10 ≤ 12 ∧ 10 ≤ y 10 ∧ y 10 ≤ 12 ∧ 13 ≤ x 11 ∧ x 11 ≤ 15 ∧ 13 ≤ y 11 ∧ y 11 ≤ 15) ∨
            (10 ≤ x 10 ∧ x 10 ≤ 12 ∧ 13 ≤ y 10 ∧ y 10 ≤ 15 ∧ 13 ≤ x 11 ∧ x 11 ≤ 15 ∧ 10 ≤ y 11 ∧ y 11 ≤ 12)) :
    HasSixInStrip x := by
  let P := fun i => (x i, y i)
  rcases hc10 with b10 | b10 <;> rcases hc11 with b11 | b11 <;> rcases hc02 with b02 | b02 <;> rcases hc22 with b22 | b22
  · -- (2,2,2,2): P6=(10,10), P10=(10,10)
    exfalso
    nlinarith only [pairs 6 10 (by decide), b11.2.2.2.2.1, b11.2.2.2.2.2.1, b11.2.2.2.2.2.2.1, b11.2.2.2.2.2.2.2,
      b22.1, b22.2.1, b22.2.2.1, b22.2.2.2.1]
  · -- (2,2,2,3): 203 / 121 / 121 -> killed!
    exfalso
    exact edge_empty_203_impossible (p1 := P 1) (p2 := P 2) (p3 := P 5) (p4 := P 6) (s := P 4) (t := P 8)
      ⟨b10.1, b10.2.1, b10.2.2.1, b10.2.2.2.1⟩ ⟨b10.2.2.2.2.1, b10.2.2.2.2.2.1, b10.2.2.2.2.2.2.1, b10.2.2.2.2.2.2.2⟩
      ⟨b11.1, b11.2.1, b11.2.2.1, b11.2.2.2.1⟩ ⟨b11.2.2.2.2.1, b11.2.2.2.2.2.1, b11.2.2.2.2.2.2.1, b11.2.2.2.2.2.2.2⟩
      hc4 ⟨b02.1, b02.2.1, b02.2.2.1, b02.2.2.2.1⟩
      (pairs 1 2 (by decide)) (pairs 2 5 (by decide)) (pairs 5 6 (by decide))
      (pairs 5 4 (by decide)) (pairs 8 4 (by decide))
  · -- (2,2,3,2): P6=(10,10), P10=(10,10)
    exfalso
    nlinarith only [pairs 6 10 (by decide), b11.2.2.2.2.1, b11.2.2.2.2.2.1, b11.2.2.2.2.2.2.1, b11.2.2.2.2.2.2.2,
      b22.1, b22.2.1, b22.2.2.1, b22.2.2.2.1]
  · -- (2,2,3,3): 303 / 121 / 121 -> pinned!
    obtain ⟨hx1, hx5⟩ := edge_empty_303_pin
      (p1 := P 1) (p2 := P 2) (p4 := P 4) (p5 := P 5) (p6 := P 6) (p8 := P 8) (p9 := P 9)
      ⟨b10.1, b10.2.1, b10.2.2.1, b10.2.2.2.1⟩ ⟨b10.2.2.2.2.1, b10.2.2.2.2.2.1, b10.2.2.2.2.2.2.1, b10.2.2.2.2.2.2.2⟩
      hc4 ⟨b11.1, b11.2.1, b11.2.2.1, b11.2.2.2.1⟩ ⟨b11.2.2.2.2.1, b11.2.2.2.2.2.1, b11.2.2.2.2.2.2.1, b11.2.2.2.2.2.2.2⟩
      ⟨b02.1, b02.2.1, b02.2.2.1, b02.2.2.2.1⟩ ⟨b02.2.2.2.2.1, b02.2.2.2.2.2.1, b02.2.2.2.2.2.2.1, b02.2.2.2.2.2.2.2⟩
      (pairs 1 2 (by decide)) (pairs 2 5 (by decide)) (pairs 5 6 (by decide))
      (pairs 5 9 (by decide)) (pairs 6 9 (by decide)) (pairs 8 9 (by decide))
      (pairs 4 5 (by decide)) (pairs 4 9 (by decide))
    refine ⟨{0, 1, 4, 5, 8, 9}, 0, by decide, ?_⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hc0.1, by linarith [hc0.2.1]⟩
    · exact ⟨by linarith [hx1], by linarith [hx1]⟩
    · exact ⟨hc4.1, by linarith [hc4.2.1]⟩
    · exact ⟨by linarith [hx5], by linarith [hx5]⟩
    · exact ⟨b02.1, by linarith [b02.2.1]⟩
    · exact ⟨by linarith [b02.2.2.2.2.1], by linarith [b02.2.2.2.2.2.1]⟩
  · -- (2,3,*,*): P2=(10,5), P6=(10,5)
    exfalso
    nlinarith only [pairs 2 6 (by decide), b10.2.2.2.2.1, b10.2.2.2.2.2.1, b10.2.2.2.2.2.2.1, b10.2.2.2.2.2.2.2,
      b11.2.2.2.2.1, b11.2.2.2.2.2.1, b11.2.2.2.2.2.2.1, b11.2.2.2.2.2.2.2]
  · exfalso
    nlinarith only [pairs 2 6 (by decide), b10.2.2.2.2.1, b10.2.2.2.2.2.1, b10.2.2.2.2.2.2.1, b10.2.2.2.2.2.2.2,
      b11.2.2.2.2.1, b11.2.2.2.2.2.1, b11.2.2.2.2.2.2.1, b11.2.2.2.2.2.2.2]
  · exfalso
    nlinarith only [pairs 2 6 (by decide), b10.2.2.2.2.1, b10.2.2.2.2.2.1, b10.2.2.2.2.2.2.1, b10.2.2.2.2.2.2.2,
      b11.2.2.2.2.1, b11.2.2.2.2.2.1, b11.2.2.2.2.2.2.1, b11.2.2.2.2.2.2.2]
  · exfalso
    nlinarith only [pairs 2 6 (by decide), b10.2.2.2.2.1, b10.2.2.2.2.2.1, b10.2.2.2.2.2.2.1, b10.2.2.2.2.2.2.2,
      b11.2.2.2.2.1, b11.2.2.2.2.2.1, b11.2.2.2.2.2.2.1, b11.2.2.2.2.2.2.2]
  · -- (3,2,*,*): P1=(5,5), P5=(5,5)
    exfalso
    nlinarith only [pairs 1 5 (by decide), b10.1, b10.2.1, b10.2.2.1, b10.2.2.2.1,
      b11.1, b11.2.1, b11.2.2.1, b11.2.2.2.1]
  · exfalso
    nlinarith only [pairs 1 5 (by decide), b10.1, b10.2.1, b10.2.2.1, b10.2.2.2.1,
      b11.1, b11.2.1, b11.2.2.1, b11.2.2.2.1]
  · exfalso
    nlinarith only [pairs 1 5 (by decide), b10.1, b10.2.1, b10.2.2.1, b10.2.2.2.1,
      b11.1, b11.2.1, b11.2.2.1, b11.2.2.2.1]
  · exfalso
    nlinarith only [pairs 1 5 (by decide), b10.1, b10.2.1, b10.2.2.1, b10.2.2.2.1,
      b11.1, b11.2.1, b11.2.2.1, b11.2.2.2.1]
  · -- (3,3,2,2): mirror of 303/121/121 under x ↦ 15 - x!
    obtain ⟨hx2, hx6⟩ := edge_empty_303_pin
      (p1 := (15 - x 2, y 2)) (p2 := (15 - x 1, y 1)) (p4 := (15 - x 7, y 7))
      (p5 := (15 - x 6, y 6)) (p6 := (15 - x 5, y 5)) (p8 := (15 - x 11, y 11)) (p9 := (15 - x 10, y 10))
      ⟨by linarith [b10.2.2.2.2.2.1], by linarith [b10.2.2.2.2.1], b10.2.2.2.2.2.2.1, b10.2.2.2.2.2.2.2⟩
      ⟨by linarith [b10.2.1], by linarith [b10.1], b10.2.2.1, b10.2.2.2.1⟩
      ⟨by linarith [hc7.2.1], by linarith [hc7.1], hc7.2.2.1, hc7.2.2.2⟩
      ⟨by linarith [b11.2.2.2.2.2.1], by linarith [b11.2.2.2.2.1], b11.2.2.2.2.2.2.1, b11.2.2.2.2.2.2.2⟩
      ⟨by linarith [b11.2.1], by linarith [b11.1], b11.2.2.1, b11.2.2.2.1⟩
      ⟨by linarith [b22.2.2.2.2.2.1], by linarith [b22.2.2.2.2.1], b22.2.2.2.2.2.2.1, b22.2.2.2.2.2.2.2⟩
      ⟨by linarith [b22.2.1], by linarith [b22.1], b22.2.2.1, b22.2.2.2.1⟩
      (by convert pairs 2 1 (by decide) using 1; ring)
      (by convert pairs 1 6 (by decide) using 1; ring)
      (by convert pairs 6 5 (by decide) using 1; ring)
      (by convert pairs 6 10 (by decide) using 1; ring)
      (by convert pairs 5 10 (by decide) using 1; ring)
      (by convert pairs 11 10 (by decide) using 1; ring)
      (by convert pairs 7 6 (by decide) using 1; ring)
      (by convert pairs 7 10 (by decide) using 1; ring)
    refine ⟨{2, 3, 6, 7, 10, 11}, 10, by decide, ?_⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by linarith [hx2], by linarith [hx2]⟩
    · exact ⟨hc3.1, by linarith [hc3.2.1]⟩
    · exact ⟨by linarith [hx6], by linarith [hx6]⟩
    · exact ⟨hc7.1, by linarith [hc7.2.1]⟩
    · exact ⟨b22.1, by linarith [b22.2.1]⟩
    · exact ⟨by linarith [b22.2.2.2.2.1], by linarith [b22.2.2.2.2.2.1]⟩
  · -- (3,3,2,3): mirror of 203/121/121 under x ↦ 15 - x!
    exfalso
    exact edge_empty_203_impossible
      (p1 := (15 - x 2, y 2)) (p2 := (15 - x 1, y 1)) (p3 := (15 - x 6, y 6)) (p4 := (15 - x 5, y 5))
      (s := (15 - x 7, y 7)) (t := (15 - x 11, y 11))
      ⟨by linarith [b10.2.2.2.2.2.1], by linarith [b10.2.2.2.2.1], b10.2.2.2.2.2.2.1, b10.2.2.2.2.2.2.2⟩
      ⟨by linarith [b10.2.1], by linarith [b10.1], b10.2.2.1, b10.2.2.2.1⟩
      ⟨by linarith [b11.2.2.2.2.2.1], by linarith [b11.2.2.2.2.1], b11.2.2.2.2.2.2.1, b11.2.2.2.2.2.2.2⟩
      ⟨by linarith [b11.2.1], by linarith [b11.1], b11.2.2.1, b11.2.2.2.1⟩
      ⟨by linarith [hc7.2.1], by linarith [hc7.1], hc7.2.2.1, hc7.2.2.2⟩
      ⟨by linarith [b22.2.2.2.2.2.1], by linarith [b22.2.2.2.2.1], b22.2.2.2.2.2.2.1, b22.2.2.2.2.2.2.2⟩
      (by convert pairs 2 1 (by decide) using 1; ring)
      (by convert pairs 1 6 (by decide) using 1; ring)
      (by convert pairs 6 5 (by decide) using 1; ring)
      (by convert pairs 6 7 (by decide) using 1; ring)
      (by convert pairs 11 7 (by decide) using 1; ring)
  · -- (3,3,3,2): P5=(5,10), P9=(5,10)
    exfalso
    nlinarith only [pairs 5 9 (by decide), b11.1, b11.2.1, b11.2.2.1, b11.2.2.2.1,
      b02.2.2.2.2.1, b02.2.2.2.2.2.1, b02.2.2.2.2.2.2.1, b02.2.2.2.2.2.2.2]
  · -- (3,3,3,3): P5=(5,10), P9=(5,10)
    exfalso
    nlinarith only [pairs 5 9 (by decide), b11.1, b11.2.1, b11.2.2.1, b11.2.2.2.1,
      b02.2.2.2.2.1, b02.2.2.2.2.2.1, b02.2.2.2.2.2.2.1, b02.2.2.2.2.2.2.2]

theorem edge_empty_unique (x y : Fin 12 → ℝ)
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (hc0 : 0 ≤ x 0 ∧ x 0 ≤ 5 ∧ 0 ≤ y 0 ∧ y 0 ≤ 5)
    (hc10 : (5 ≤ x 1 ∧ x 1 ≤ 7 ∧ 0 ≤ y 1 ∧ y 1 ≤ 2 ∧ 8 ≤ x 2 ∧ x 2 ≤ 10 ∧ 3 ≤ y 2 ∧ y 2 ≤ 5) ∨
            (5 ≤ x 1 ∧ x 1 ≤ 7 ∧ 3 ≤ y 1 ∧ y 1 ≤ 5 ∧ 8 ≤ x 2 ∧ x 2 ≤ 10 ∧ 0 ≤ y 2 ∧ y 2 ≤ 2))
    (hc3 : 10 ≤ x 3 ∧ x 3 ≤ 15 ∧ 0 ≤ y 3 ∧ y 3 ≤ 5)
    (hc4 : 0 ≤ x 4 ∧ x 4 ≤ 5 ∧ 5 ≤ y 4 ∧ y 4 ≤ 10)
    (hc11 : (5 ≤ x 5 ∧ x 5 ≤ 7 ∧ 5 ≤ y 5 ∧ y 5 ≤ 7 ∧ 8 ≤ x 6 ∧ x 6 ≤ 10 ∧ 8 ≤ y 6 ∧ y 6 ≤ 10) ∨
            (5 ≤ x 5 ∧ x 5 ≤ 7 ∧ 8 ≤ y 5 ∧ y 5 ≤ 10 ∧ 8 ≤ x 6 ∧ x 6 ≤ 10 ∧ 5 ≤ y 6 ∧ y 6 ≤ 7))
    (hc7 : 10 ≤ x 7 ∧ x 7 ≤ 15 ∧ 5 ≤ y 7 ∧ y 7 ≤ 10)
    (hc02 : (0 ≤ x 8 ∧ x 8 ≤ 2 ∧ 10 ≤ y 8 ∧ y 8 ≤ 12 ∧ 3 ≤ x 9 ∧ x 9 ≤ 5 ∧ 13 ≤ y 9 ∧ y 9 ≤ 15) ∨
            (0 ≤ x 8 ∧ x 8 ≤ 2 ∧ 13 ≤ y 8 ∧ y 8 ≤ 15 ∧ 3 ≤ x 9 ∧ x 9 ≤ 5 ∧ 10 ≤ y 9 ∧ y 9 ≤ 12))
    (hc22 : (10 ≤ x 10 ∧ x 10 ≤ 12 ∧ 10 ≤ y 10 ∧ y 10 ≤ 12 ∧ 13 ≤ x 11 ∧ x 11 ≤ 15 ∧ 13 ≤ y 11 ∧ y 11 ≤ 15) ∨
            (10 ≤ x 10 ∧ x 10 ≤ 12 ∧ 13 ≤ y 10 ∧ y 10 ≤ 15 ∧ 13 ≤ x 11 ∧ x 11 ≤ 15 ∧ 10 ≤ y 11 ∧ y 11 ≤ 12)) :
    IsDiamond x y := by
  obtain ⟨S, a, hS, hs⟩ := edge_empty_strip x y walls pairs hc0 hc10 hc3 hc4 hc11 hc7 hc02 hc22
  exact one_strip_unique x y walls pairs S hS hs

/-! ## Section 5: Pattern 1 (Center-Empty `121 / 202 / 121`) Complete Proof -/

/-- One cyclic edge `(u, v, b) → (up, vp)` between consecutive double cells of `121 / 202 / 121`
after relaxing the predecessor's outer-edge offset `a = 0`. -/
structure ValidStep (u v b up vp : ℝ) : Prop where
  hu0 : 0 ≤ u
  hv0 : 0 ≤ v
  hb0 : 0 ≤ b
  hup0 : 0 ≤ up
  hvp0 : 0 ≤ vp
  hu2 : u + b ≤ 5
  hv5 : v ≤ 5
  hup5 : up ≤ 5
  hvp5 : vp ≤ 5
  hintra : 34 ≤ (5 - (u + b)) ^ 2 + (5 - v) ^ 2
  hintrap : 34 ≤ (5 - up) ^ 2 + (5 - vp) ^ 2
  hcross : 34 ≤ (5 + up) ^ 2 + (vp + b) ^ 2
  hinner : 34 ≤ (5 + vp - u) ^ 2 + (up + v) ^ 2

private lemma validStep_bounds {u v b up vp : ℝ} (h : ValidStep u v b up vp) :
    u + b ≤ 2 ∧ v ≤ 2 ∧ u + b + v ≤ 2 ∧ up ≤ 2 ∧ vp ≤ 2 ∧ up + vp ≤ 2 := by
  have h1 := double_cell_sum (U := u + b) (V := v) (add_nonneg h.hu0 h.hb0) h.hu2 h.hv0 h.hv5 h.hintra
  have h2 := double_cell_sum (U := up) (V := vp) h.hup0 h.hup5 h.hvp0 h.hvp5 h.hintrap
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩

/-- Helper closing any sub-box `(v ∈ [vlo, vhi], vp ∈ [vplo, vphi])` using rational convex upper
secants `(ga, gb)` on `Δ` and `(x3lo..y4hi)` on `hcross` and `hinner`. -/
private lemma edge_box_kill {u v b up vp : ℝ} (h : ValidStep u v b up vp)
    {vlo vhi vplo vphi ga gb gpa gpb : ℝ}
    (hvlo : vlo ≤ v) (hvhi : v ≤ vhi) (hvlt : vlo < vhi)
    (hvplo : vplo ≤ vp) (hvphi : vp ≤ vphi) (hvplt : vplo < vphi)
    (hga0 : 0 ≤ ga) (hga5 : ga ≤ 5) (hgb0 : 0 ≤ gb) (hgb5 : gb ≤ 5)
    (hca : (5 - ga) ^ 2 + (5 - vlo) ^ 2 ≤ 34) (hcb : (5 - gb) ^ 2 + (5 - vhi) ^ 2 ≤ 34)
    (hgpa0 : 0 ≤ gpa) (hgpa5 : gpa ≤ 5) (hgpb0 : 0 ≤ gpb) (hgpb5 : gpb ≤ 5)
    (hcpa : (5 - gpa) ^ 2 + (5 - vplo) ^ 2 ≤ 34) (hcpb : (5 - gpb) ^ 2 + (5 - vphi) ^ 2 ≤ 34)
    {x3lo x3hi y3lo y3hi x4lo x4hi y4lo y4hi : ℝ}
    (hx3l : x3lo ≤ 5 + up) (hx3h : 5 + up ≤ x3hi)
    (hy3l : y3lo ≤ vp + b) (hy3h : vp + b ≤ y3hi)
    (hx4l : x4lo ≤ 5 + vp - u) (hx4h : 5 + vp - u ≤ x4hi)
    (hy4l : y4lo ≤ up + v) (hy4h : up + v ≤ y4hi) :
    (vhi - vlo) * (u + b) ≤ (vhi - vlo) * ga + (gb - ga) * (v - vlo) ∧
    (vphi - vplo) * up ≤ (vphi - vplo) * gpa + (gpb - gpa) * (vp - vplo) ∧
    34 + x3lo * x3hi + y3lo * y3hi ≤ (x3lo + x3hi) * (5 + up) + (y3lo + y3hi) * (vp + b) ∧
    34 + x4lo * x4hi + y4lo * y4hi ≤ (x4lo + x4hi) * (5 + vp - u) + (y4lo + y4hi) * (up + v) := by
  have hw := delta_linear_bound (add_nonneg h.hu0 h.hb0) h.hu2 hvlo hvhi hvlt
    hga0 hga5 hgb0 hgb5 hca hcb h.hintra
  have hp := delta_linear_bound h.hup0 h.hup5 hvplo hvphi hvplt
    hgpa0 hgpa5 hgpb0 hgpb5 hcpa hcpb h.hintrap
  have s3 := circle_secant hx3l hx3h hy3l hy3h h.hcross
  have s4 := circle_secant hx4l hx4h hy4l hy4h h.hinner
  exact ⟨hw, hp, s3, s4⟩

/-- **Step 0**: Every vertex with an outgoing edge satisfies `u ≤ 21/20`. -/
theorem step_u_le_105 {u v b up vp : ℝ} (h : ValidStep u v b up vp) : u ≤ 21 / 20 := by
  by_contra! hgt
  obtain ⟨hub, hv2, _, hup2, hvp2, hupvp⟩ := validStep_bounds h
  have hv72 : v ≤ 72 / 100 := by
    have hsq : (5 - u) ^ 2 ≤ (5 - 21 / 20 : ℝ) ^ 2 := by nlinarith only [h.hu0, h.hb0, hub, hgt]
    nlinarith only [h.hintra, h.hb0, h.hu0, hub, h.hv0, hv2, hsq]
  -- Split vp at 7/4:
  rcases le_or_gt vp (7 / 4) with hvp_lo | hvp_hi
  · -- vp ≤ 7/4: 0 ≤ 5 + vp - u ≤ 79/20 + vp and 0 ≤ up + v ≤ 68/25 - vp, convex quadratic < 34 on [0, 7/4]
    have hdx : (5 + vp - u) ^ 2 ≤ (79 / 20 + vp) ^ 2 := by
      nlinarith only [h.hvp0, h.hu0, h.hb0, hub, hgt]
    have hdy : (up + v) ^ 2 ≤ (68 / 25 - vp) ^ 2 := by
      nlinarith only [h.hup0, h.hv0, hupvp, hv72, hvp_lo]
    have hconv : (79 / 20 + vp) ^ 2 + (68 / 25 - vp) ^ 2 < 34 := by
      nlinarith only [h.hvp0, hvp_lo, mul_nonneg h.hvp0 (sub_nonneg.mpr hvp_lo)]
    linarith only [h.hinner, hdx, hdy, hconv]
  · -- 7/4 < vp ≤ 2: use delta_linear_bound on [7/4, 2] with gpa = 4/25, gpb = 0:
    have hup_lin : (2 - 7 / 4 : ℝ) * up ≤ (2 - 7 / 4) * (4 / 25) + (0 - 4 / 25) * (vp - 7 / 4) :=
      delta_linear_bound (ga := 4 / 25) (gb := 0) h.hup0 h.hup5 hvp_hi.le hvp2 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.hintrap
    -- And u + b ≤ 2 - v? Even better: at v ≤ 72/100, u + b ≤ 2 - (7/5)*v? Wait: with b ≤ 2 - u ≤ 19/20,
    -- vp + b ≤ 2 + 19/20 - ... wait: up ≤ 16/25 * (2 - vp)!! Check:
    -- (5 + up)^2 + (vp + b)^2 ≥ 34 with vp + b ≤ 2 + 19/20 - 0 = 59/20? No, if vp=1.75, up=0.16, 5.16^2 + 2.7^2 = 33.91 < 34!
    -- Let's check: up ≤ 16/25*(2 - vp) gives 5 + up ≤ 5 + 16/25*(2 - vp), and vp + b ≤ vp + 19/20!
    -- Wait: (5 + 16/25*(2 - vp))^2 + (vp + 19/20)^2: at vp=2 -> 25 + 8.7025 = 33.7025 < 34!
    -- At vp=1.75 -> 5.16^2 + 2.70^2 = 26.6256 + 7.29 = 33.9156 < 34!!
    -- Since BOTH endpoints (vp = 7/4 and vp = 2) are STRICTLY < 34 and the function of vp is CONVEX, IT IS < 34 ON THE WHOLE INTERVAL [7/4, 2]!!
    have hxb : 5 + up ≤ 157 / 25 - (16 / 25) * vp := by linarith only [hup_lin]
    have hyb : vp + b ≤ vp + 19 / 20 := by linarith only [hgt, hub]
    have hxsq : (5 + up) ^ 2 ≤ (157 / 25 - (16 / 25) * vp) ^ 2 := by
      nlinarith only [h.hup0, hxb, hvp2]
    have hysq : (vp + b) ^ 2 ≤ (vp + 19 / 20) ^ 2 := by
      nlinarith only [h.hvp0, h.hb0, hyb]
    have hconv : (157 / 25 - (16 / 25) * vp) ^ 2 + (vp + 19 / 20) ^ 2 < 34 := by
      nlinarith only [hvp_hi, hvp2, mul_nonneg (sub_nonneg.mpr hvp_hi.le) (sub_nonneg.mpr hvp2)]
    linarith only [h.hcross, hxsq, hysq, hconv]

-- Macro-style helper tactic? Let's write a tiny private theorem for a single box contradiction!
private lemma kill_box {u v b up vp : ℝ} (h : ValidStep u v b up vp)
    (vlo vhi vplo vphi ga gb gpa gpb x3lo x3hi y3lo y3hi x4lo x4hi y4lo y4hi : ℝ)
    (hvlo : vlo ≤ v) (hvhi : v ≤ vhi) (hvlt : vlo < vhi)
    (hvplo : vplo ≤ vp) (hvphi : vp ≤ vphi) (hvplt : vplo < vphi)
    (hca : (5 - ga) ^ 2 + (5 - vlo) ^ 2 ≤ 34) (hcb : (5 - gb) ^ 2 + (5 - vhi) ^ 2 ≤ 34)
    (hcpa : (5 - gpa) ^ 2 + (5 - vplo) ^ 2 ≤ 34) (hcpb : (5 - gpb) ^ 2 + (5 - vphi) ^ 2 ≤ 34)
    (hga : 0 ≤ ga ∧ ga ≤ 5) (hgb : 0 ≤ gb ∧ gb ≤ 5)
    (hgpa : 0 ≤ gpa ∧ gpa ≤ 5) (hgpb : 0 ≤ gpb ∧ gpb ≤ 5)
    (hx3 : x3lo ≤ 5 + up ∧ 5 + up ≤ x3hi)
    (hy3 : y3lo ≤ vp + b ∧ vp + b ≤ y3hi)
    (hx4 : x4lo ≤ 5 + vp - u ∧ 5 + vp - u ≤ x4hi)
    (hy4 : y4lo ≤ up + v ∧ up + v ≤ y4hi)
    (hdead : (vhi - vlo) * (u + b) ≤ (vhi - vlo) * ga + (gb - ga) * (v - vlo) →
             (vphi - vplo) * up ≤ (vphi - vplo) * gpa + (gpb - gpa) * (vp - vplo) →
             34 + x3lo * x3hi + y3lo * y3hi ≤ (x3lo + x3hi) * (5 + up) + (y3lo + y3hi) * (vp + b) →
             34 + x4lo * x4hi + y4lo * y4hi ≤ (x4lo + x4hi) * (5 + vp - u) + (y4lo + y4hi) * (up + v) → False) :
    False := by
  have ⟨a1, a2, a3, a4⟩ := edge_box_kill h hvlo hvhi hvlt hvplo hvphi hvplt
    hga.1 hga.2 hgb.1 hgb.2 hca hcb hgpa.1 hgpa.2 hgpb.1 hgpb.2 hcpa hcpb
    hx3.1 hx3.2 hy3.1 hy3.2 hx4.1 hx4.2 hy4.1 hy4.2
  exact hdead a1 a2 a3 a4

/-- **Step 1**: If `v ≥ 5/4`, then `up > 11/20`. -/
theorem step_v_ge_implies {u v b up vp : ℝ} (h : ValidStep u v b up vp) (hv : 5 / 4 ≤ v) :
    11 / 20 < up := by
  by_contra! hup_le
  obtain ⟨hub, _, _, _, hvp2, _⟩ := validStep_bounds h
  have hb_lt : b < 107 / 200 := by
    have hvsq : (5 - v) ^ 2 ≤ (15 / 4 : ℝ) ^ 2 := by nlinarith only [hv, h.hv5]
    nlinarith only [h.hintra, h.hu0, h.hb0, hub, hvsq]
  rcases le_or_gt vp (5 / 4) with hvp_lo | hvp_hi
  · have hdx : (5 + up) ^ 2 ≤ (111 / 20 : ℝ) ^ 2 := by nlinarith only [h.hup0, hup_le]
    have hdy : (vp + b) ^ 2 ≤ (357 / 200 : ℝ) ^ 2 := by nlinarith only [h.hvp0, h.hb0, hvp_lo, hb_lt]
    nlinarith only [h.hcross, hdx, hdy]
  · have hup_lin : (2 - 5 / 4 : ℝ) * up ≤ (2 - 5 / 4) * (107 / 200) + (0 - 107 / 200) * (vp - 5 / 4) :=
      delta_linear_bound (ga := 107 / 200) (gb := 0) h.hup0 h.hup5 hvp_hi.le hvp2 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.hintrap
    have hxb : 5 + up ≤ 5 + (107 / 150) * (2 - vp) := by linarith only [hup_lin]
    have hyb : vp + b ≤ vp + 107 / 200 := by linarith only [hb_lt]
    have hxsq : (5 + up) ^ 2 ≤ (5 + (107 / 150) * (2 - vp)) ^ 2 := by
      nlinarith only [h.hup0, hxb, hvp2]
    have hysq : (vp + b) ^ 2 ≤ (vp + 107 / 200) ^ 2 := by
      nlinarith only [h.hvp0, h.hb0, hyb]
    have hconv : (5 + (107 / 150) * (2 - vp)) ^ 2 + (vp + 107 / 200) ^ 2 < 34 := by
      nlinarith only [hvp_hi, hvp2, mul_nonneg (sub_nonneg.mpr hvp_hi.le) (sub_nonneg.mpr hvp2)]
    linarith only [h.hcross, hxsq, hysq, hconv]

/-- **Step 2**: If `up ≤ 11/20` and `v < 5/4`, then `v < vp`. -/
theorem step_mid_strict_inc {u v b up vp : ℝ} (h : ValidStep u v b up vp)
    (hup : up ≤ 11 / 20) (hv : v < 5 / 4) : v < vp := by
  by_contra! hle
  obtain ⟨hub, _, _, _, _, _⟩ := validStep_bounds h
  rcases le_or_gt v (13 / 20) with hv_lo | hv_hi
  · have hdx : (5 + vp - u) ^ 2 ≤ (113 / 20 : ℝ) ^ 2 := by
      nlinarith only [h.hu0, h.hb0, h.hvp0, hle, hv_lo, hub]
    have hdy : (up + v) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by nlinarith only [h.hup0, h.hv0, hup, hv_lo]
    nlinarith only [h.hinner, hdx, hdy]
  · have hub_lin : (5 / 4 - 13 / 20 : ℝ) * (u + b) ≤
        (5 / 4 - 13 / 20) * (112 / 100) + (107 / 200 - 112 / 100) * (v - 13 / 20) :=
      delta_linear_bound (ga := 112 / 100) (gb := 107 / 200) (add_nonneg h.hu0 h.hb0) h.hu2
        hv_hi.le hv.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) h.hintra
    have hyb : vp + b ≤ 357 / 200 := by linarith only [hub_lin, hle, hv, h.hu0]
    have hdx : (5 + up) ^ 2 ≤ (111 / 20 : ℝ) ^ 2 := by nlinarith only [h.hup0, hup]
    have hdy : (vp + b) ^ 2 ≤ (357 / 200 : ℝ) ^ 2 := by nlinarith only [h.hvp0, h.hb0, hyb]
    nlinarith only [h.hcross, hdx, hdy]

private lemma step_u_ge_box1 {u v b up vp : ℝ} (h : ValidStep u v b up vp)
    (hu : 11 / 20 ≤ u) (hup_cap : up ≤ 21 / 20)
    (hv_hi : 68 / 100 < v) (hv124 : v ≤ 124 / 100)
    (hvp2 : 103 / 100 < vp) (hvp3 : vp ≤ 114 / 100) : False := by
  have hub := (validStep_bounds h).1
  have hup73 : up ≤ 73 / 100 := by
    have hvsq : (5 - vp) ^ 2 ≤ (397 / 100 : ℝ) ^ 2 := by nlinarith only [hvp2, hvp3]
    nlinarith only [h.hintrap, h.hup0, hup_cap, hvsq]
  have hu109 : u + b ≤ 109 / 100 := by
    have hvsq : (5 - v) ^ 2 ≤ (432 / 100 : ℝ) ^ 2 := by nlinarith only [hv_hi, hv124]
    nlinarith only [h.hintra, h.hu0, h.hb0, hub, hvsq]
  exact kill_box h (68 / 100) (124 / 100) (103 / 100) (114 / 100)
    (109 / 100) (55 / 100) (73 / 100) (63 / 100)
    5 (573 / 100) (103 / 100) (168 / 100) (494 / 100) (559 / 100) (68 / 100) (197 / 100)
    hv_hi.le hv124 (by norm_num) hvp2.le hvp3 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by linarith [h.hup0], by linarith [hup73]⟩
    ⟨by linarith [hvp2, h.hb0], by linarith [hvp3, hu109, hu]⟩
    ⟨by linarith [hvp2, hu109, h.hb0], by linarith [hvp3, hu]⟩
    ⟨by linarith [hv_hi, h.hup0], by linarith [hup73, hv124]⟩
    (fun a1 a2 a3 a4 => by linarith only [hu, h.hb0, h.hup0, hv_hi, hv124, hvp2, hvp3, a1, a2, a3, a4])

private lemma step_u_ge_box2 {u v b up vp : ℝ} (h : ValidStep u v b up vp)
    (hu : 11 / 20 ≤ u) (hup_cap : up ≤ 21 / 20)
    (hv_hi : 68 / 100 < v) (hv_mid : v ≤ 96 / 100)
    (hvp3 : 114 / 100 < vp) (hvp_le : vp ≤ 5 / 4) : False := by
  have hub := (validStep_bounds h).1
  have hup63 : up ≤ 63 / 100 := by
    have hvsq : (5 - vp) ^ 2 ≤ (386 / 100 : ℝ) ^ 2 := by nlinarith only [hvp3, hvp_le]
    nlinarith only [h.hintrap, h.hup0, hup_cap, hvsq]
  have hu217 : u + b ≤ 217 / 200 := by
    have hvsq : (5 - v) ^ 2 ≤ (432 / 100 : ℝ) ^ 2 := by nlinarith only [hv_hi, hv_mid]
    nlinarith only [h.hintra, h.hu0, h.hb0, hub, hvsq]
  exact kill_box h (68 / 100) (96 / 100) (114 / 100) (5 / 4)
    (217 / 200) (80 / 100) (63 / 100) (107 / 200)
    5 (563 / 100) (114 / 100) (357 / 200) (1011 / 200) (57 / 10) (68 / 100) (159 / 100)
    hv_hi.le hv_mid (by norm_num) hvp3.le hvp_le (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by linarith [h.hup0], by linarith [hup63]⟩
    ⟨by linarith [hvp3, h.hb0], by linarith [hvp_le, hu217, hu]⟩
    ⟨by linarith [hvp3, hu217, h.hb0], by linarith [hvp_le, hu]⟩
    ⟨by linarith [hv_hi, h.hup0], by linarith [hup63, hv_mid]⟩
    (fun a1 a2 a3 a4 => by linarith only [hu, h.hb0, h.hup0, hv_hi, hv_mid, hvp3, hvp_le, a1, a2, a3, a4])

private lemma step_u_ge_box3 {u v b up vp : ℝ} (h : ValidStep u v b up vp)
    (hu : 11 / 20 ≤ u) (hup_cap : up ≤ 21 / 20)
    (hv_mid : 96 / 100 < v) (hv124 : v ≤ 124 / 100)
    (hvp3 : 114 / 100 < vp) (hvp_le : vp ≤ 5 / 4) : False := by
  have hub := (validStep_bounds h).1
  have hup63 : up ≤ 63 / 100 := by
    have hvsq : (5 - vp) ^ 2 ≤ (386 / 100 : ℝ) ^ 2 := by nlinarith only [hvp3, hvp_le]
    nlinarith only [h.hintrap, h.hup0, hup_cap, hvsq]
  have hu80 : u + b ≤ 80 / 100 := by
    have hvsq : (5 - v) ^ 2 ≤ (404 / 100 : ℝ) ^ 2 := by nlinarith only [hv_mid, hv124]
    nlinarith only [h.hintra, h.hu0, h.hb0, hub, hvsq]
  exact kill_box h (96 / 100) (124 / 100) (114 / 100) (5 / 4)
    (80 / 100) (55 / 100) (63 / 100) (54 / 100)
    5 (563 / 100) (114 / 100) (150 / 100) (534 / 100) (57 / 10) (96 / 100) (187 / 100)
    hv_mid.le hv124 (by norm_num) hvp3.le hvp_le (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by linarith [h.hup0], by linarith [hup63]⟩
    ⟨by linarith [hvp3, h.hb0], by linarith [hvp_le, hu80, hu]⟩
    ⟨by linarith [hvp3, hu80, h.hb0], by linarith [hvp_le, hu]⟩
    ⟨by linarith [hv_mid, h.hup0], by linarith [hup63, hv124]⟩
    (fun a1 a2 a3 a4 => by linarith only [hu, h.hb0, h.hup0, hv_mid, hv124, hvp3, hvp_le, a1, a2, a3, a4])

/-- **Step 3**: If `11/20 ≤ u` and `up ≤ 21/20`, then `5/4 < vp ∧ up < 11/20`. -/
theorem step_u_ge_implies {u v b up vp : ℝ} (h : ValidStep u v b up vp)
    (hu : 11 / 20 ≤ u) (hup_cap : up ≤ 21 / 20) : 5 / 4 < vp ∧ up < 11 / 20 := by
  have hvp_gt : 5 / 4 < vp := by
    by_contra! hvp_le
    obtain ⟨hub, hv2, _, _, _, _⟩ := validStep_bounds h
    have hv124 : v ≤ 124 / 100 := by
      have husq : (5 - (u + b)) ^ 2 ≤ (89 / 20 : ℝ) ^ 2 := by nlinarith only [hu, h.hb0, hub]
      nlinarith only [h.hintra, h.hv0, hv2, husq]
    rcases le_or_gt vp (9 / 10) with hvp1 | hvp1
    · have hdx : (5 + vp - u) ^ 2 ≤ (107 / 20 : ℝ) ^ 2 := by
        nlinarith only [hu, hub, h.hb0, h.hvp0, hvp1]
      have hdy : (up + v) ^ 2 ≤ (229 / 100 : ℝ) ^ 2 := by
        nlinarith only [h.hup0, hup_cap, h.hv0, hv124]
      nlinarith only [h.hinner, hdx, hdy]
    · rcases le_or_gt vp (103 / 100) with hvp2 | hvp2
      · have hup_lin : (103 / 100 - 9 / 10 : ℝ) * up ≤
            (103 / 100 - 9 / 10) * (86 / 100) + (73 / 100 - 86 / 100) * (vp - 9 / 10) :=
          delta_linear_bound (ga := 86 / 100) (gb := 73 / 100) h.hup0 h.hup5 hvp1.le hvp2 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.hintrap
        have hdx : (5 + vp - u) ^ 2 ≤ (89 / 20 + vp) ^ 2 := by
          nlinarith only [hu, hub, h.hb0, h.hvp0]
        have hdy : (up + v) ^ 2 ≤ (3 - vp) ^ 2 := by
          nlinarith only [h.hup0, h.hv0, hv124, hup_lin, hvp2]
        have hconv : (89 / 20 + vp) ^ 2 + (3 - vp) ^ 2 < 34 := by
          nlinarith only [hvp1, hvp2, mul_nonneg (sub_nonneg.mpr hvp1.le) (sub_nonneg.mpr hvp2)]
        linarith only [h.hinner, hdx, hdy, hconv]
      · rcases le_or_gt v (68 / 100) with hv_lo | hv_hi
        · have hup_lin : (5 / 4 - 103 / 100 : ℝ) * up ≤
              (5 / 4 - 103 / 100) * (73 / 100) + (54 / 100 - 73 / 100) * (vp - 103 / 100) :=
            delta_linear_bound (ga := 73 / 100) (gb := 54 / 100) h.hup0 h.hup5 hvp2.le hvp_le (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.hintrap
          have hdx : (5 + vp - u) ^ 2 ≤ (89 / 20 + vp) ^ 2 := by
            nlinarith only [hu, hub, h.hb0, h.hvp0]
          have hdy : (up + v) ^ 2 ≤ (73 / 100 + 68 / 100 - (19 / 22) * (vp - 103 / 100)) ^ 2 := by
            nlinarith only [h.hup0, h.hv0, hv_lo, hup_lin, hvp_le]
          have hconv : (89 / 20 + vp) ^ 2 + (73 / 100 + 68 / 100 - (19 / 22) * (vp - 103 / 100)) ^ 2 < 34 := by
            nlinarith only [hvp2, hvp_le, mul_nonneg (sub_nonneg.mpr hvp2.le) (sub_nonneg.mpr hvp_le)]
          linarith only [h.hinner, hdx, hdy, hconv]
        · rcases le_or_gt vp (114 / 100) with hvp3 | hvp3
          · exact step_u_ge_box1 h hu hup_cap hv_hi hv124 hvp2 hvp3
          · rcases le_or_gt v (96 / 100) with hv_mid | hv_mid
            · exact step_u_ge_box2 h hu hup_cap hv_hi hv_mid hvp3 hvp_le
            · exact step_u_ge_box3 h hu hup_cap hv_mid hv124 hvp3 hvp_le
  have hup_lt : up < 11 / 20 := by
    have hvsq : (5 - vp) ^ 2 < (15 / 4 : ℝ) ^ 2 := by nlinarith only [hvp_gt, h.hvp5]
    have hup2 : up ≤ 2 := (validStep_bounds h).2.2.2.1
    nlinarith only [h.hintrap, h.hup0, hup2, hvsq]
  exact ⟨hvp_gt, hup_lt⟩

/-- **4-Cycle Alternation Theorem**: On any cyclic 4-tuple of `ValidStep`s, the two opposite pairs
must alternate between `(5/4 ≤ v, u < 11/20)` and `(11/20 ≤ u, v < 5/4)`. -/
theorem cycle4_alternates {u0 v0 b0 u1 v1 b1 u2 v2 b2 u3 v3 b3 : ℝ}
    (s01 : ValidStep u0 v0 b0 u1 v1)
    (s12 : ValidStep u1 v1 b1 u2 v2)
    (s23 : ValidStep u2 v2 b2 u3 v3)
    (s30 : ValidStep u3 v3 b3 u0 v0) :
    (5 / 4 ≤ v0 ∧ 5 / 4 ≤ v2 ∧ 11 / 20 ≤ u1 ∧ 11 / 20 ≤ u3) ∨
    (5 / 4 ≤ v1 ∧ 5 / 4 ≤ v3 ∧ 11 / 20 ≤ u0 ∧ 11 / 20 ≤ u2) := by
  have c0 := step_u_le_105 s01
  have c1 := step_u_le_105 s12
  have c2 := step_u_le_105 s23
  have c3 := step_u_le_105 s30
  by_cases h0 : 11 / 20 ≤ u0
  · obtain ⟨hv1, hu1⟩ := step_u_ge_implies s01 h0 c1
    have hu2 := step_v_ge_implies s12 hv1.le
    obtain ⟨hv3, hu3⟩ := step_u_ge_implies s23 hu2.le c3
    exact Or.inr ⟨hv1.le, hv3.le, h0, hu2.le⟩
  · by_cases h1 : 11 / 20 ≤ u1
    · obtain ⟨hv2, hu2⟩ := step_u_ge_implies s12 h1 c2
      have hu3 := step_v_ge_implies s23 hv2.le
      obtain ⟨hv0, hu0⟩ := step_u_ge_implies s30 hu3.le c0
      exact Or.inl ⟨hv0.le, hv2.le, h1, hu3.le⟩
    · by_cases h2 : 11 / 20 ≤ u2
      · obtain ⟨hv3, hu3⟩ := step_u_ge_implies s23 h2 c3
        have hu0 := step_v_ge_implies s30 hv3.le
        exact absurd hu0.le h0
      · by_cases h3 : 11 / 20 ≤ u3
        · obtain ⟨hv0, hu0⟩ := step_u_ge_implies s30 h3 c0
          have hu1 := step_v_ge_implies s01 hv0.le
          exact absurd hu1.le h1
        · push_neg at h0 h1 h2 h3
          exfalso
          have hv0 : v0 < 5 / 4 := by
            by_contra! hge
            exact absurd (step_v_ge_implies s01 hge) (not_lt.mpr h1.le)
          have hv1 : v1 < 5 / 4 := by
            by_contra! hge
            exact absurd (step_v_ge_implies s12 hge) (not_lt.mpr h2.le)
          have hv2 : v2 < 5 / 4 := by
            by_contra! hge
            exact absurd (step_v_ge_implies s23 hge) (not_lt.mpr h3.le)
          have hv3 : v3 < 5 / 4 := by
            by_contra! hge
            exact absurd (step_v_ge_implies s30 hge) (not_lt.mpr h0.le)
          have g01 := step_mid_strict_inc s01 h1.le hv0
          have g12 := step_mid_strict_inc s12 h2.le hv1
          have g23 := step_mid_strict_inc s23 h3.le hv2
          have g30 := step_mid_strict_inc s30 h0.le hv3
          linarith only [g01, g12, g23, g30]

private lemma center_tb_sec1_a {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 : ℝ}
    (ha0_lo : 0 ≤ a0)
    (ha0_hi : a0 ≤ 3 / 4)
    (hb0_lo : 0 ≤ b0)
    (hb0_hi : b0 ≤ 11 / 20)
    (hu0_lo : 0 ≤ u0)
    (hu0_hi : u0 ≤ 11 / 20)
    (hw0_lo : 0 ≤ w0)
    (hw0_hi : w0 ≤ 3 / 4)
    (hv1_lo : 0 ≤ v1)
    (hv1_hi : v1 ≤ 5 / 4)
    (hz1_lo : -(9 / 20) ≤ z1)
    (hz1_hi : z1 ≤ 1 / 20)
    (ha1_lo : 0 ≤ a1)
    (ha1_hi : a1 ≤ 2)
    (hc1_lo : -1 ≤ c1)
    (hc1_hi : c1 ≤ 1)
    (hu2_lo : 0 ≤ u2)
    (hu2_hi : u2 ≤ 11 / 20)
    (hw2_lo : 0 ≤ w2)
    (hw2_hi : w2 ≤ 3 / 4)
    (ha2_lo : 0 ≤ a2)
    (ha2_hi : a2 ≤ 3 / 4)
    (hb2_lo : 0 ≤ b2)
    (hb2_hi : b2 ≤ 11 / 20)
    (hv3_lo : 0 ≤ v3)
    (hv3_hi : v3 ≤ 5 / 4)
    (hz3_lo : -(9 / 20) ≤ z3)
    (hz3_hi : z3 ≤ 1 / 20)
    (ha3_lo : 0 ≤ a3)
    (ha3_hi : a3 ≤ 2)
    (hc3_lo : -1 ≤ c3)
    (hc3_hi : c3 ≤ 1)
    (qToTi : 34 ≤ (5 - u0 - b0) ^ 2 + (3 - a0 + w0) ^ 2)
    (qRiRo : 34 ≤ (5 - a1 - v1) ^ 2 + (3 + c1 - z1) ^ 2)
    (qBiBo : 34 ≤ (5 - u2 - b2) ^ 2 + (3 + w2 - a2) ^ 2)
    (qLiLo : 34 ≤ (5 - v3 - a3) ^ 2 + (3 + c3 - z3) ^ 2)
    (qTiRo : 34 ≤ (5 + u0 - a1) ^ 2 + (3 - w0 - c1) ^ 2)
    (qBiLo : 34 ≤ (5 + u2 - a3) ^ 2 + (3 - c3 - w2) ^ 2)
    (qTiLi : 34 ≤ (5 + v3 - u0) ^ 2 + (3 + z3 - w0) ^ 2) :
    0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))) ∧ 0 ≤ (((7 / 4) + 5) * (5 - a1 - v1) + ((39 / 20) + (89 / 20)) * (3 + c1 - z1) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))) ∧ 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))) ∧ 0 ≤ (((7 / 4) + 5) * (5 - v3 - a3) + ((39 / 20) + (89 / 20)) * (3 + c3 - z3) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))) ∧ 0 ≤ ((3 + (111 / 20)) * (5 + u0 - a1) + ((5 / 4) + 4) * (3 - w0 - c1) - (34 + 3 * (111 / 20) + (5 / 4) * 4)) ∧ 0 ≤ ((3 + (111 / 20)) * (5 + u2 - a3) + ((5 / 4) + 4) * (3 - c3 - w2) - (34 + 3 * (111 / 20) + (5 / 4) * 4)) ∧ 0 ≤ (((89 / 20) + (25 / 4)) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))) := by
  have s1_ToTi : 0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))) :=
    circle_secant_nonneg (x := 5 - u0 - b0) (y := 3 - a0 + w0)
    (xlo := (39 / 10)) (xhi := 5) (ylo := (9 / 4)) (yhi := (15 / 4))
    (by linarith only [ha0_lo, ha0_hi, hb0_lo, hb0_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi]) (by linarith only [ha0_lo, ha0_hi, hb0_lo, hb0_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi]) (by linarith only [ha0_lo, ha0_hi, hb0_lo, hb0_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi]) (by linarith only [ha0_lo, ha0_hi, hb0_lo, hb0_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi]) qToTi
  have s1_RiRo : 0 ≤ (((7 / 4) + 5) * (5 - a1 - v1) + ((39 / 20) + (89 / 20)) * (3 + c1 - z1) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))) :=
    circle_secant_nonneg (x := 5 - a1 - v1) (y := 3 + c1 - z1)
    (xlo := (7 / 4)) (xhi := 5) (ylo := (39 / 20)) (yhi := (89 / 20))
    (by linarith only [ha1_lo, ha1_hi, hv1_lo, hv1_hi, hc1_lo, hc1_hi, hz1_lo, hz1_hi]) (by linarith only [ha1_lo, ha1_hi, hv1_lo, hv1_hi, hc1_lo, hc1_hi, hz1_lo, hz1_hi]) (by linarith only [ha1_lo, ha1_hi, hv1_lo, hv1_hi, hc1_lo, hc1_hi, hz1_lo, hz1_hi]) (by linarith only [ha1_lo, ha1_hi, hv1_lo, hv1_hi, hc1_lo, hc1_hi, hz1_lo, hz1_hi]) qRiRo
  have s1_BiBo : 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))) :=
    circle_secant_nonneg (x := 5 - u2 - b2) (y := 3 + w2 - a2)
    (xlo := (39 / 10)) (xhi := 5) (ylo := (9 / 4)) (yhi := (15 / 4))
    (by linarith only [hu2_lo, hu2_hi, hb2_lo, hb2_hi, hw2_lo, hw2_hi, ha2_lo, ha2_hi]) (by linarith only [hu2_lo, hu2_hi, hb2_lo, hb2_hi, hw2_lo, hw2_hi, ha2_lo, ha2_hi]) (by linarith only [hu2_lo, hu2_hi, hb2_lo, hb2_hi, hw2_lo, hw2_hi, ha2_lo, ha2_hi]) (by linarith only [hu2_lo, hu2_hi, hb2_lo, hb2_hi, hw2_lo, hw2_hi, ha2_lo, ha2_hi]) qBiBo
  have s1_LiLo : 0 ≤ (((7 / 4) + 5) * (5 - v3 - a3) + ((39 / 20) + (89 / 20)) * (3 + c3 - z3) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))) :=
    circle_secant_nonneg (x := 5 - v3 - a3) (y := 3 + c3 - z3)
    (xlo := (7 / 4)) (xhi := 5) (ylo := (39 / 20)) (yhi := (89 / 20))
    (by linarith only [hv3_lo, hv3_hi, ha3_lo, ha3_hi, hc3_lo, hc3_hi, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, hv3_hi, ha3_lo, ha3_hi, hc3_lo, hc3_hi, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, hv3_hi, ha3_lo, ha3_hi, hc3_lo, hc3_hi, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, hv3_hi, ha3_lo, ha3_hi, hc3_lo, hc3_hi, hz3_lo, hz3_hi]) qLiLo
  have s1_TiRo : 0 ≤ ((3 + (111 / 20)) * (5 + u0 - a1) + ((5 / 4) + 4) * (3 - w0 - c1) - (34 + 3 * (111 / 20) + (5 / 4) * 4)) :=
    circle_secant_nonneg (x := 5 + u0 - a1) (y := 3 - w0 - c1)
    (xlo := 3) (xhi := (111 / 20)) (ylo := (5 / 4)) (yhi := 4)
    (by linarith only [hu0_lo, hu0_hi, ha1_lo, ha1_hi, hw0_lo, hw0_hi, hc1_lo, hc1_hi]) (by linarith only [hu0_lo, hu0_hi, ha1_lo, ha1_hi, hw0_lo, hw0_hi, hc1_lo, hc1_hi]) (by linarith only [hu0_lo, hu0_hi, ha1_lo, ha1_hi, hw0_lo, hw0_hi, hc1_lo, hc1_hi]) (by linarith only [hu0_lo, hu0_hi, ha1_lo, ha1_hi, hw0_lo, hw0_hi, hc1_lo, hc1_hi]) qTiRo
  have s1_BiLo : 0 ≤ ((3 + (111 / 20)) * (5 + u2 - a3) + ((5 / 4) + 4) * (3 - c3 - w2) - (34 + 3 * (111 / 20) + (5 / 4) * 4)) :=
    circle_secant_nonneg (x := 5 + u2 - a3) (y := 3 - c3 - w2)
    (xlo := 3) (xhi := (111 / 20)) (ylo := (5 / 4)) (yhi := 4)
    (by linarith only [hu2_lo, hu2_hi, ha3_lo, ha3_hi, hc3_lo, hc3_hi, hw2_lo, hw2_hi]) (by linarith only [hu2_lo, hu2_hi, ha3_lo, ha3_hi, hc3_lo, hc3_hi, hw2_lo, hw2_hi]) (by linarith only [hu2_lo, hu2_hi, ha3_lo, ha3_hi, hc3_lo, hc3_hi, hw2_lo, hw2_hi]) (by linarith only [hu2_lo, hu2_hi, ha3_lo, ha3_hi, hc3_lo, hc3_hi, hw2_lo, hw2_hi]) qBiLo
  have s1_TiLi : 0 ≤ (((89 / 20) + (25 / 4)) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))) :=
    circle_secant_nonneg (x := 5 + v3 - u0) (y := 3 + z3 - w0)
    (xlo := (89 / 20)) (xhi := (25 / 4)) (ylo := (9 / 5)) (yhi := (61 / 20))
    (by linarith only [hv3_lo, hv3_hi, hu0_lo, hu0_hi, hz3_lo, hz3_hi, hw0_lo, hw0_hi]) (by linarith only [hv3_lo, hv3_hi, hu0_lo, hu0_hi, hz3_lo, hz3_hi, hw0_lo, hw0_hi]) (by linarith only [hv3_lo, hv3_hi, hu0_lo, hu0_hi, hz3_lo, hz3_hi, hw0_lo, hw0_hi]) (by linarith only [hv3_lo, hv3_hi, hu0_lo, hu0_hi, hz3_lo, hz3_hi, hw0_lo, hw0_hi]) qTiLi
  exact ⟨s1_ToTi, s1_RiRo, s1_BiBo, s1_LiLo, s1_TiRo, s1_BiLo, s1_TiLi⟩

private lemma center_tb_sec1_b {a0 b0 u0 w0 v1 z1 u2 w2 a2 b2 v3 z3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (ha0_hi : a0 ≤ 3 / 4)
    (hb0_lo : 0 ≤ b0)
    (hb0_hi : b0 ≤ 11 / 20)
    (hu0_lo : 0 ≤ u0)
    (hu0_hi : u0 ≤ 11 / 20)
    (hw0_lo : 0 ≤ w0)
    (hw0_hi : w0 ≤ 3 / 4)
    (hv1_lo : 0 ≤ v1)
    (hv1_hi : v1 ≤ 5 / 4)
    (hz1_lo : -(9 / 20) ≤ z1)
    (hz1_hi : z1 ≤ 1 / 20)
    (hu2_lo : 0 ≤ u2)
    (hu2_hi : u2 ≤ 11 / 20)
    (hw2_lo : 0 ≤ w2)
    (hw2_hi : w2 ≤ 3 / 4)
    (ha2_lo : 0 ≤ a2)
    (ha2_hi : a2 ≤ 3 / 4)
    (hb2_lo : 0 ≤ b2)
    (hb2_hi : b2 ≤ 11 / 20)
    (hv3_lo : 0 ≤ v3)
    (hv3_hi : v3 ≤ 5 / 4)
    (hz3_lo : -(9 / 20) ≤ z3)
    (hz3_hi : z3 ≤ 1 / 20)
    (hdTL_lo : -2 ≤ dTL)
    (hdTL_hi : dTL ≤ 5 / 4)
    (hdBR_lo : -(5 / 4) ≤ dBR)
    (hdBR_hi : dBR ≤ 2)
    (qLiBi : 34 ≤ (u2 + v3) ^ 2 + (6 - z3 - w2) ^ 2)
    (qToCTL : 34 ≤ (5 + b0) ^ 2 + (3 - a0 - dTL) ^ 2)
    (qLiCTL : 34 ≤ (5 - v3) ^ 2 + (3 + dTL + z3) ^ 2)
    (qBoCBR : 34 ≤ (5 + b2) ^ 2 + (3 + dBR - a2) ^ 2)
    (qRiCBR : 34 ≤ (5 - v1) ^ 2 + (3 + z1 - dBR) ^ 2)
    (qRiBi : 34 ≤ (5 + v1 - u2) ^ 2 + (3 + z1 - w2) ^ 2)
    (qTiRi : 34 ≤ (v1 + u0) ^ 2 + (6 - w0 - z1) ^ 2) :
    0 ≤ ((0 + (9 / 5)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (9 / 5) + (26 / 5) * (129 / 20))) ∧ 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + 5) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * 5)) ∧ 0 ≤ (((15 / 4) + 5) * (5 - v3) + ((11 / 20) + (43 / 10)) * (3 + dTL + z3) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))) ∧ 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + 5) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * 5)) ∧ 0 ≤ (((15 / 4) + 5) * (5 - v1) + ((11 / 20) + (43 / 10)) * (3 + z1 - dBR) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))) ∧ 0 ≤ (((89 / 20) + (25 / 4)) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))) ∧ 0 ≤ ((0 + (9 / 5)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (9 / 5) + (26 / 5) * (129 / 20))) := by
  have s1_LiBi : 0 ≤ ((0 + (9 / 5)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (9 / 5) + (26 / 5) * (129 / 20))) :=
    circle_secant_nonneg (x := u2 + v3) (y := 6 - z3 - w2)
    (xlo := 0) (xhi := (9 / 5)) (ylo := (26 / 5)) (yhi := (129 / 20))
    (by linarith only [hu2_lo, hu2_hi, hv3_lo, hv3_hi, hz3_lo, hz3_hi, hw2_lo, hw2_hi]) (by linarith only [hu2_lo, hu2_hi, hv3_lo, hv3_hi, hz3_lo, hz3_hi, hw2_lo, hw2_hi]) (by linarith only [hu2_lo, hu2_hi, hv3_lo, hv3_hi, hz3_lo, hz3_hi, hw2_lo, hw2_hi]) (by linarith only [hu2_lo, hu2_hi, hv3_lo, hv3_hi, hz3_lo, hz3_hi, hw2_lo, hw2_hi]) qLiBi
  have s1_ToCTL : 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + 5) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * 5)) :=
    circle_secant_nonneg (x := 5 + b0) (y := 3 - a0 - dTL)
    (xlo := 5) (xhi := (111 / 20)) (ylo := 1) (yhi := 5)
    (by linarith only [hb0_lo, hb0_hi, ha0_lo, ha0_hi, hdTL_lo, hdTL_hi]) (by linarith only [hb0_lo, hb0_hi, ha0_lo, ha0_hi, hdTL_lo, hdTL_hi]) (by linarith only [hb0_lo, hb0_hi, ha0_lo, ha0_hi, hdTL_lo, hdTL_hi]) (by linarith only [hb0_lo, hb0_hi, ha0_lo, ha0_hi, hdTL_lo, hdTL_hi]) qToCTL
  have s1_LiCTL : 0 ≤ (((15 / 4) + 5) * (5 - v3) + ((11 / 20) + (43 / 10)) * (3 + dTL + z3) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))) :=
    circle_secant_nonneg (x := 5 - v3) (y := 3 + dTL + z3)
    (xlo := (15 / 4)) (xhi := 5) (ylo := (11 / 20)) (yhi := (43 / 10))
    (by linarith only [hv3_lo, hv3_hi, hdTL_lo, hdTL_hi, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, hv3_hi, hdTL_lo, hdTL_hi, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, hv3_hi, hdTL_lo, hdTL_hi, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, hv3_hi, hdTL_lo, hdTL_hi, hz3_lo, hz3_hi]) qLiCTL
  have s1_BoCBR : 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + 5) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * 5)) :=
    circle_secant_nonneg (x := 5 + b2) (y := 3 + dBR - a2)
    (xlo := 5) (xhi := (111 / 20)) (ylo := 1) (yhi := 5)
    (by linarith only [hb2_lo, hb2_hi, ha2_lo, ha2_hi, hdBR_lo, hdBR_hi]) (by linarith only [hb2_lo, hb2_hi, ha2_lo, ha2_hi, hdBR_lo, hdBR_hi]) (by linarith only [hb2_lo, hb2_hi, ha2_lo, ha2_hi, hdBR_lo, hdBR_hi]) (by linarith only [hb2_lo, hb2_hi, ha2_lo, ha2_hi, hdBR_lo, hdBR_hi]) qBoCBR
  have s1_RiCBR : 0 ≤ (((15 / 4) + 5) * (5 - v1) + ((11 / 20) + (43 / 10)) * (3 + z1 - dBR) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))) :=
    circle_secant_nonneg (x := 5 - v1) (y := 3 + z1 - dBR)
    (xlo := (15 / 4)) (xhi := 5) (ylo := (11 / 20)) (yhi := (43 / 10))
    (by linarith only [hv1_lo, hv1_hi, hz1_lo, hz1_hi, hdBR_lo, hdBR_hi]) (by linarith only [hv1_lo, hv1_hi, hz1_lo, hz1_hi, hdBR_lo, hdBR_hi]) (by linarith only [hv1_lo, hv1_hi, hz1_lo, hz1_hi, hdBR_lo, hdBR_hi]) (by linarith only [hv1_lo, hv1_hi, hz1_lo, hz1_hi, hdBR_lo, hdBR_hi]) qRiCBR
  have s1_RiBi : 0 ≤ (((89 / 20) + (25 / 4)) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))) :=
    circle_secant_nonneg (x := 5 + v1 - u2) (y := 3 + z1 - w2)
    (xlo := (89 / 20)) (xhi := (25 / 4)) (ylo := (9 / 5)) (yhi := (61 / 20))
    (by linarith only [hv1_lo, hv1_hi, hu2_lo, hu2_hi, hz1_lo, hz1_hi, hw2_lo, hw2_hi]) (by linarith only [hv1_lo, hv1_hi, hu2_lo, hu2_hi, hz1_lo, hz1_hi, hw2_lo, hw2_hi]) (by linarith only [hv1_lo, hv1_hi, hu2_lo, hu2_hi, hz1_lo, hz1_hi, hw2_lo, hw2_hi]) (by linarith only [hv1_lo, hv1_hi, hu2_lo, hu2_hi, hz1_lo, hz1_hi, hw2_lo, hw2_hi]) qRiBi
  have s1_TiRi : 0 ≤ ((0 + (9 / 5)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (9 / 5) + (26 / 5) * (129 / 20))) :=
    circle_secant_nonneg (x := v1 + u0) (y := 6 - w0 - z1)
    (xlo := 0) (xhi := (9 / 5)) (ylo := (26 / 5)) (yhi := (129 / 20))
    (by linarith only [hv1_lo, hv1_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi, hz1_lo, hz1_hi]) (by linarith only [hv1_lo, hv1_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi, hz1_lo, hz1_hi]) (by linarith only [hv1_lo, hv1_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi, hz1_lo, hz1_hi]) (by linarith only [hv1_lo, hv1_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi, hz1_lo, hz1_hi]) qTiRi
  exact ⟨s1_LiBi, s1_ToCTL, s1_LiCTL, s1_BoCBR, s1_RiCBR, s1_RiBi, s1_TiRi⟩

private lemma center_tb_iter1_1 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hz1_lo' : 0 ≤ z1 + (9 / 20))
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (ha3_lo : 0 ≤ a3)
    (hdBR_lo' : 0 ≤ dBR + (5 / 4))
    (hs_ToTi : 0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_RiRo : 0 ≤ (((7 / 4) + 5) * (5 - a1 - v1) + ((39 / 20) + (89 / 20)) * (3 + c1 - z1) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))))
    (hs_BiBo : 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_LiLo : 0 ≤ (((7 / 4) + 5) * (5 - v3 - a3) + ((39 / 20) + (89 / 20)) * (3 + c3 - z3) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))))
    (hs_TiRo : 0 ≤ ((3 + (111 / 20)) * (5 + u0 - a1) + ((5 / 4) + 4) * (3 - w0 - c1) - (34 + 3 * (111 / 20) + (5 / 4) * 4)))
    (hs_BiLo : 0 ≤ ((3 + (111 / 20)) * (5 + u2 - a3) + ((5 / 4) + 4) * (3 - c3 - w2) - (34 + 3 * (111 / 20) + (5 / 4) * 4)))
    (hs_TiLi : 0 ≤ (((89 / 20) + (25 / 4)) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))))
    (hs_LiBi : 0 ≤ ((0 + (9 / 5)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (9 / 5) + (26 / 5) * (129 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + 5) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * 5)))
    (hs_LiCTL : 0 ≤ (((15 / 4) + 5) * (5 - v3) + ((11 / 20) + (43 / 10)) * (3 + dTL + z3) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + 5) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * 5)))
    (hs_RiCBR : 0 ≤ (((15 / 4) + 5) * (5 - v1) + ((11 / 20) + (43 / 10)) * (3 + z1 - dBR) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))))
    (hs_RiBi : 0 ≤ (((89 / 20) + (25 / 4)) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20)))) :
    v1 ≤ 1 ∧ a1 ≤ (1 / 2) := by
  set e1_ToTi : ℝ := ((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s1_ToTi : 0 ≤ e1_ToTi := hs_ToTi
  set e1_RiRo : ℝ := ((7 / 4) + 5) * (5 - a1 - v1) + ((39 / 20) + (89 / 20)) * (3 + c1 - z1) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))
  have s1_RiRo : 0 ≤ e1_RiRo := hs_RiRo
  set e1_BiBo : ℝ := ((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s1_BiBo : 0 ≤ e1_BiBo := hs_BiBo
  set e1_LiLo : ℝ := ((7 / 4) + 5) * (5 - v3 - a3) + ((39 / 20) + (89 / 20)) * (3 + c3 - z3) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))
  have s1_LiLo : 0 ≤ e1_LiLo := hs_LiLo
  set e1_TiRo : ℝ := (3 + (111 / 20)) * (5 + u0 - a1) + ((5 / 4) + 4) * (3 - w0 - c1) - (34 + 3 * (111 / 20) + (5 / 4) * 4)
  have s1_TiRo : 0 ≤ e1_TiRo := hs_TiRo
  set e1_BiLo : ℝ := (3 + (111 / 20)) * (5 + u2 - a3) + ((5 / 4) + 4) * (3 - c3 - w2) - (34 + 3 * (111 / 20) + (5 / 4) * 4)
  have s1_BiLo : 0 ≤ e1_BiLo := hs_BiLo
  set e1_TiLi : ℝ := ((89 / 20) + (25 / 4)) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))
  have s1_TiLi : 0 ≤ e1_TiLi := hs_TiLi
  set e1_LiBi : ℝ := (0 + (9 / 5)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (9 / 5) + (26 / 5) * (129 / 20))
  have s1_LiBi : 0 ≤ e1_LiBi := hs_LiBi
  set e1_ToCTL : ℝ := (5 + (111 / 20)) * (5 + b0) + (1 + 5) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * 5)
  have s1_ToCTL : 0 ≤ e1_ToCTL := hs_ToCTL
  set e1_LiCTL : ℝ := ((15 / 4) + 5) * (5 - v3) + ((11 / 20) + (43 / 10)) * (3 + dTL + z3) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))
  have s1_LiCTL : 0 ≤ e1_LiCTL := hs_LiCTL
  set e1_BoCBR : ℝ := (5 + (111 / 20)) * (5 + b2) + (1 + 5) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * 5)
  have s1_BoCBR : 0 ≤ e1_BoCBR := hs_BoCBR
  set e1_RiCBR : ℝ := ((15 / 4) + 5) * (5 - v1) + ((11 / 20) + (43 / 10)) * (3 + z1 - dBR) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))
  have s1_RiCBR : 0 ≤ e1_RiCBR := hs_RiCBR
  set e1_RiBi : ℝ := ((89 / 20) + (25 / 4)) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))
  have s1_RiBi : 0 ≤ e1_RiBi := hs_RiBi
  have b1_v1_hi : v1 ≤ 1 := by
    have h0 : 1 - v1 = (2072823148794649543 / 237585174527069110140) + (268561092729984 / 725935419723535) * a0 + (1916685645267888 / 3629677098617675) * b0 + (1166037 / 1242325) * a1 + (5691836768518144 / 153172373561665885) * a2 + (530894780530816 / 10889031295853025) * a3 + (10194910759501696 / 30634474712333177) * (dBR + (5 / 4)) + (323287808 / 5335288945) * e1_ToTi + (388 / 7099) * e1_RiRo + (7315985563648 / 2177806259170605) * e1_BiBo + (2123579122123264 / 747983115471138363) * e1_LiLo + (49664 / 745395) * e1_TiRo + (271818127631777792 / 78538227124469528115) * e1_BiLo + (3029504 / 1067057789) * e1_TiLi + (892550238765056 / 5235881808297968541) * e1_LiBi + (22076374336 / 20741011992101) * e1_ToCTL + (27310978560 / 20741011992101) * e1_LiCTL + (1302245430329344 / 459517120684997655) * e1_BoCBR + (512 / 7099) * e1_RiCBR := by dsimp only [e1_ToTi, e1_RiRo, e1_BiBo, e1_LiLo, e1_TiRo, e1_BiLo, e1_TiLi, e1_LiBi, e1_ToCTL, e1_LiCTL, e1_BoCBR, e1_RiCBR]; ring
    have hpos : 0 ≤ (2072823148794649543 / 237585174527069110140) + (268561092729984 / 725935419723535) * a0 + (1916685645267888 / 3629677098617675) * b0 + (1166037 / 1242325) * a1 + (5691836768518144 / 153172373561665885) * a2 + (530894780530816 / 10889031295853025) * a3 + (10194910759501696 / 30634474712333177) * (dBR + (5 / 4)) + (323287808 / 5335288945) * e1_ToTi + (388 / 7099) * e1_RiRo + (7315985563648 / 2177806259170605) * e1_BiBo + (2123579122123264 / 747983115471138363) * e1_LiLo + (49664 / 745395) * e1_TiRo + (271818127631777792 / 78538227124469528115) * e1_BiLo + (3029504 / 1067057789) * e1_TiLi + (892550238765056 / 5235881808297968541) * e1_LiBi + (22076374336 / 20741011992101) * e1_ToCTL + (27310978560 / 20741011992101) * e1_LiCTL + (1302245430329344 / 459517120684997655) * e1_BoCBR + (512 / 7099) * e1_RiCBR := by positivity
    linarith only [h0, hpos]
  have b1_a1_hi : a1 ≤ (1 / 2) := by
    have h0 : (1 / 2) - a1 = (650050288794052 / 20587498198918245) + (720628250752 / 1832443097367) * a0 + (15507457127056 / 27486646460505) * b0 + (7686566038327 / 21378502802615) * u2 + (77935819614263 / 392142822836538) * w2 + (294619264 / 5335288945) * a3 + (500395 / 2572494) * (z1 + (9 / 20)) + (16664320 / 258126933) * e1_ToTi + (700 / 12021) * e1_RiRo + (5892385280 / 1832443097367) * e1_LiLo + (2560 / 36063) * e1_TiRo + (150845063168 / 38481305044707) * e1_BiLo + (780800 / 258126933) * e1_TiLi + (15750 / 428749) * e1_RiBi + (5414102336 / 5497329292101) * e1_ToCTL + (2232619520 / 1832443097367) * e1_LiCTL := by dsimp only [e1_ToTi, e1_RiRo, e1_LiLo, e1_TiRo, e1_BiLo, e1_TiLi, e1_RiBi, e1_ToCTL, e1_LiCTL]; ring
    have hpos : 0 ≤ (650050288794052 / 20587498198918245) + (720628250752 / 1832443097367) * a0 + (15507457127056 / 27486646460505) * b0 + (7686566038327 / 21378502802615) * u2 + (77935819614263 / 392142822836538) * w2 + (294619264 / 5335288945) * a3 + (500395 / 2572494) * (z1 + (9 / 20)) + (16664320 / 258126933) * e1_ToTi + (700 / 12021) * e1_RiRo + (5892385280 / 1832443097367) * e1_LiLo + (2560 / 36063) * e1_TiRo + (150845063168 / 38481305044707) * e1_BiLo + (780800 / 258126933) * e1_TiLi + (15750 / 428749) * e1_RiBi + (5414102336 / 5497329292101) * e1_ToCTL + (2232619520 / 1832443097367) * e1_LiCTL := by positivity
    linarith only [h0, hpos]
  exact ⟨b1_v1_hi, b1_a1_hi⟩

private lemma center_tb_iter1_2 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 v3 z3 dTL : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hz1_lo' : 0 ≤ z1 + (9 / 20))
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (hz3_hi' : 0 ≤ (1 / 20) - z3)
    (hs_ToTi : 0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_TiRo : 0 ≤ ((3 + (111 / 20)) * (5 + u0 - a1) + ((5 / 4) + 4) * (3 - w0 - c1) - (34 + 3 * (111 / 20) + (5 / 4) * 4)))
    (hs_TiLi : 0 ≤ (((89 / 20) + (25 / 4)) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + 5) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * 5)))
    (hs_LiCTL : 0 ≤ (((15 / 4) + 5) * (5 - v3) + ((11 / 20) + (43 / 10)) * (3 + dTL + z3) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))))
    (hs_RiRo : 0 ≤ (((7 / 4) + 5) * (5 - a1 - v1) + ((39 / 20) + (89 / 20)) * (3 + c1 - z1) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))))
    (hs_RiBi : 0 ≤ (((89 / 20) + (25 / 4)) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20)))) :
    c1 ≤ (3 / 4) ∧ -(11 / 20) ≤ c1 := by
  set e1_ToTi : ℝ := ((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s1_ToTi : 0 ≤ e1_ToTi := hs_ToTi
  set e1_TiRo : ℝ := (3 + (111 / 20)) * (5 + u0 - a1) + ((5 / 4) + 4) * (3 - w0 - c1) - (34 + 3 * (111 / 20) + (5 / 4) * 4)
  have s1_TiRo : 0 ≤ e1_TiRo := hs_TiRo
  set e1_TiLi : ℝ := ((89 / 20) + (25 / 4)) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))
  have s1_TiLi : 0 ≤ e1_TiLi := hs_TiLi
  set e1_ToCTL : ℝ := (5 + (111 / 20)) * (5 + b0) + (1 + 5) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * 5)
  have s1_ToCTL : 0 ≤ e1_ToCTL := hs_ToCTL
  set e1_LiCTL : ℝ := ((15 / 4) + 5) * (5 - v3) + ((11 / 20) + (43 / 10)) * (3 + dTL + z3) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))
  have s1_LiCTL : 0 ≤ e1_LiCTL := hs_LiCTL
  set e1_RiRo : ℝ := ((7 / 4) + 5) * (5 - a1 - v1) + ((39 / 20) + (89 / 20)) * (3 + c1 - z1) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))
  have s1_RiRo : 0 ≤ e1_RiRo := hs_RiRo
  set e1_RiBi : ℝ := ((89 / 20) + (25 / 4)) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))
  have s1_RiBi : 0 ≤ e1_RiBi := hs_RiBi
  have b1_c1_hi : c1 ≤ (3 / 4) := by
    have h0 : (3 / 4) - c1 = (112233931 / 3156531000) + (28606138 / 26304425) * a0 + (2299662991 / 1578265500) * b0 + (57 / 35) * a1 + (2301713 / 26304425) * ((1 / 20) - z3) + (26038 / 150311) * e1_ToTi + (4 / 21) * e1_TiRo + (1220 / 150311) * e1_TiLi + (633119 / 78913275) * e1_ToCTL + (52216 / 5260885) * e1_LiCTL := by dsimp only [e1_ToTi, e1_TiRo, e1_TiLi, e1_ToCTL, e1_LiCTL]; ring
    have hpos : 0 ≤ (112233931 / 3156531000) + (28606138 / 26304425) * a0 + (2299662991 / 1578265500) * b0 + (57 / 35) * a1 + (2301713 / 26304425) * ((1 / 20) - z3) + (26038 / 150311) * e1_ToTi + (4 / 21) * e1_TiRo + (1220 / 150311) * e1_TiLi + (633119 / 78913275) * e1_ToCTL + (52216 / 5260885) * e1_LiCTL := by positivity
    linarith only [h0, hpos]
  have b1_c1_lo : -(11 / 20) ≤ c1 := by
    have h0 : c1 + (11 / 20) = (487 / 136960) + (135 / 128) * a1 + (135 / 128) * u2 + (13095 / 27392) * w2 + (14297 / 27392) * (z1 + (9 / 20)) + (5 / 32) * e1_RiRo + (675 / 6848) * e1_RiBi := by dsimp only [e1_RiRo, e1_RiBi]; ring
    have hpos : 0 ≤ (487 / 136960) + (135 / 128) * a1 + (135 / 128) * u2 + (13095 / 27392) * w2 + (14297 / 27392) * (z1 + (9 / 20)) + (5 / 32) * e1_RiRo + (675 / 6848) * e1_RiBi := by positivity
    linarith only [h0, hpos]
  exact ⟨b1_c1_hi, b1_c1_lo⟩

private lemma center_tb_iter1_3 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (hz3_lo' : 0 ≤ z3 + (9 / 20))
    (ha3_lo : 0 ≤ a3)
    (hdTL_hi' : 0 ≤ (5 / 4) - dTL)
    (hs_ToTi : 0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_RiRo : 0 ≤ (((7 / 4) + 5) * (5 - a1 - v1) + ((39 / 20) + (89 / 20)) * (3 + c1 - z1) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))))
    (hs_BiBo : 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_LiLo : 0 ≤ (((7 / 4) + 5) * (5 - v3 - a3) + ((39 / 20) + (89 / 20)) * (3 + c3 - z3) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))))
    (hs_TiRo : 0 ≤ ((3 + (111 / 20)) * (5 + u0 - a1) + ((5 / 4) + 4) * (3 - w0 - c1) - (34 + 3 * (111 / 20) + (5 / 4) * 4)))
    (hs_BiLo : 0 ≤ ((3 + (111 / 20)) * (5 + u2 - a3) + ((5 / 4) + 4) * (3 - c3 - w2) - (34 + 3 * (111 / 20) + (5 / 4) * 4)))
    (hs_RiBi : 0 ≤ (((89 / 20) + (25 / 4)) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))))
    (hs_TiRi : 0 ≤ ((0 + (9 / 5)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (9 / 5) + (26 / 5) * (129 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + 5) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * 5)))
    (hs_LiCTL : 0 ≤ (((15 / 4) + 5) * (5 - v3) + ((11 / 20) + (43 / 10)) * (3 + dTL + z3) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + 5) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * 5)))
    (hs_RiCBR : 0 ≤ (((15 / 4) + 5) * (5 - v1) + ((11 / 20) + (43 / 10)) * (3 + z1 - dBR) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))))
    (hs_TiLi : 0 ≤ (((89 / 20) + (25 / 4)) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20)))) :
    v3 ≤ 1 ∧ a3 ≤ (1 / 2) := by
  set e1_ToTi : ℝ := ((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s1_ToTi : 0 ≤ e1_ToTi := hs_ToTi
  set e1_RiRo : ℝ := ((7 / 4) + 5) * (5 - a1 - v1) + ((39 / 20) + (89 / 20)) * (3 + c1 - z1) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))
  have s1_RiRo : 0 ≤ e1_RiRo := hs_RiRo
  set e1_BiBo : ℝ := ((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s1_BiBo : 0 ≤ e1_BiBo := hs_BiBo
  set e1_LiLo : ℝ := ((7 / 4) + 5) * (5 - v3 - a3) + ((39 / 20) + (89 / 20)) * (3 + c3 - z3) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))
  have s1_LiLo : 0 ≤ e1_LiLo := hs_LiLo
  set e1_TiRo : ℝ := (3 + (111 / 20)) * (5 + u0 - a1) + ((5 / 4) + 4) * (3 - w0 - c1) - (34 + 3 * (111 / 20) + (5 / 4) * 4)
  have s1_TiRo : 0 ≤ e1_TiRo := hs_TiRo
  set e1_BiLo : ℝ := (3 + (111 / 20)) * (5 + u2 - a3) + ((5 / 4) + 4) * (3 - c3 - w2) - (34 + 3 * (111 / 20) + (5 / 4) * 4)
  have s1_BiLo : 0 ≤ e1_BiLo := hs_BiLo
  set e1_RiBi : ℝ := ((89 / 20) + (25 / 4)) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))
  have s1_RiBi : 0 ≤ e1_RiBi := hs_RiBi
  set e1_TiRi : ℝ := (0 + (9 / 5)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (9 / 5) + (26 / 5) * (129 / 20))
  have s1_TiRi : 0 ≤ e1_TiRi := hs_TiRi
  set e1_ToCTL : ℝ := (5 + (111 / 20)) * (5 + b0) + (1 + 5) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * 5)
  have s1_ToCTL : 0 ≤ e1_ToCTL := hs_ToCTL
  set e1_LiCTL : ℝ := ((15 / 4) + 5) * (5 - v3) + ((11 / 20) + (43 / 10)) * (3 + dTL + z3) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))
  have s1_LiCTL : 0 ≤ e1_LiCTL := hs_LiCTL
  set e1_BoCBR : ℝ := (5 + (111 / 20)) * (5 + b2) + (1 + 5) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * 5)
  have s1_BoCBR : 0 ≤ e1_BoCBR := hs_BoCBR
  set e1_RiCBR : ℝ := ((15 / 4) + 5) * (5 - v1) + ((11 / 20) + (43 / 10)) * (3 + z1 - dBR) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))
  have s1_RiCBR : 0 ≤ e1_RiCBR := hs_RiCBR
  set e1_TiLi : ℝ := ((89 / 20) + (25 / 4)) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))
  have s1_TiLi : 0 ≤ e1_TiLi := hs_TiLi
  have b1_v3_hi : v3 ≤ 1 := by
    have h0 : 1 - v3 = (2072823148794649543 / 237585174527069110140) + (5691836768518144 / 153172373561665885) * a0 + (530894780530816 / 10889031295853025) * a1 + (268561092729984 / 725935419723535) * a2 + (1916685645267888 / 3629677098617675) * b2 + (1166037 / 1242325) * a3 + (10194910759501696 / 30634474712333177) * ((5 / 4) - dTL) + (7315985563648 / 2177806259170605) * e1_ToTi + (2123579122123264 / 747983115471138363) * e1_RiRo + (323287808 / 5335288945) * e1_BiBo + (388 / 7099) * e1_LiLo + (271818127631777792 / 78538227124469528115) * e1_TiRo + (49664 / 745395) * e1_BiLo + (3029504 / 1067057789) * e1_RiBi + (892550238765056 / 5235881808297968541) * e1_TiRi + (1302245430329344 / 459517120684997655) * e1_ToCTL + (512 / 7099) * e1_LiCTL + (22076374336 / 20741011992101) * e1_BoCBR + (27310978560 / 20741011992101) * e1_RiCBR := by dsimp only [e1_ToTi, e1_RiRo, e1_BiBo, e1_LiLo, e1_TiRo, e1_BiLo, e1_RiBi, e1_TiRi, e1_ToCTL, e1_LiCTL, e1_BoCBR, e1_RiCBR]; ring
    have hpos : 0 ≤ (2072823148794649543 / 237585174527069110140) + (5691836768518144 / 153172373561665885) * a0 + (530894780530816 / 10889031295853025) * a1 + (268561092729984 / 725935419723535) * a2 + (1916685645267888 / 3629677098617675) * b2 + (1166037 / 1242325) * a3 + (10194910759501696 / 30634474712333177) * ((5 / 4) - dTL) + (7315985563648 / 2177806259170605) * e1_ToTi + (2123579122123264 / 747983115471138363) * e1_RiRo + (323287808 / 5335288945) * e1_BiBo + (388 / 7099) * e1_LiLo + (271818127631777792 / 78538227124469528115) * e1_TiRo + (49664 / 745395) * e1_BiLo + (3029504 / 1067057789) * e1_RiBi + (892550238765056 / 5235881808297968541) * e1_TiRi + (1302245430329344 / 459517120684997655) * e1_ToCTL + (512 / 7099) * e1_LiCTL + (22076374336 / 20741011992101) * e1_BoCBR + (27310978560 / 20741011992101) * e1_RiCBR := by positivity
    linarith only [h0, hpos]
  have b1_a3_hi : a3 ≤ (1 / 2) := by
    have h0 : (1 / 2) - a3 = (650050288794052 / 20587498198918245) + (7686566038327 / 21378502802615) * u0 + (77935819614263 / 392142822836538) * w0 + (294619264 / 5335288945) * a1 + (720628250752 / 1832443097367) * a2 + (15507457127056 / 27486646460505) * b2 + (500395 / 2572494) * (z3 + (9 / 20)) + (5892385280 / 1832443097367) * e1_RiRo + (16664320 / 258126933) * e1_BiBo + (700 / 12021) * e1_LiLo + (150845063168 / 38481305044707) * e1_TiRo + (2560 / 36063) * e1_BiLo + (15750 / 428749) * e1_TiLi + (780800 / 258126933) * e1_RiBi + (5414102336 / 5497329292101) * e1_BoCBR + (2232619520 / 1832443097367) * e1_RiCBR := by dsimp only [e1_RiRo, e1_BiBo, e1_LiLo, e1_TiRo, e1_BiLo, e1_TiLi, e1_RiBi, e1_BoCBR, e1_RiCBR]; ring
    have hpos : 0 ≤ (650050288794052 / 20587498198918245) + (7686566038327 / 21378502802615) * u0 + (77935819614263 / 392142822836538) * w0 + (294619264 / 5335288945) * a1 + (720628250752 / 1832443097367) * a2 + (15507457127056 / 27486646460505) * b2 + (500395 / 2572494) * (z3 + (9 / 20)) + (5892385280 / 1832443097367) * e1_RiRo + (16664320 / 258126933) * e1_BiBo + (700 / 12021) * e1_LiLo + (150845063168 / 38481305044707) * e1_TiRo + (2560 / 36063) * e1_BiLo + (15750 / 428749) * e1_TiLi + (780800 / 258126933) * e1_RiBi + (5414102336 / 5497329292101) * e1_BoCBR + (2232619520 / 1832443097367) * e1_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b1_v3_hi, b1_a3_hi⟩

private lemma center_tb_iter1_4 {u0 w0 v1 z1 u2 w2 a2 b2 v3 z3 a3 c3 dBR : ℝ}
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (hz1_hi' : 0 ≤ (1 / 20) - z1)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (hz3_lo' : 0 ≤ z3 + (9 / 20))
    (ha3_lo : 0 ≤ a3)
    (hs_BiBo : 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_BiLo : 0 ≤ ((3 + (111 / 20)) * (5 + u2 - a3) + ((5 / 4) + 4) * (3 - c3 - w2) - (34 + 3 * (111 / 20) + (5 / 4) * 4)))
    (hs_RiBi : 0 ≤ (((89 / 20) + (25 / 4)) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))))
    (hs_BoCBR : 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + 5) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * 5)))
    (hs_RiCBR : 0 ≤ (((15 / 4) + 5) * (5 - v1) + ((11 / 20) + (43 / 10)) * (3 + z1 - dBR) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))))
    (hs_LiLo : 0 ≤ (((7 / 4) + 5) * (5 - v3 - a3) + ((39 / 20) + (89 / 20)) * (3 + c3 - z3) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))))
    (hs_TiLi : 0 ≤ (((89 / 20) + (25 / 4)) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20)))) :
    c3 ≤ (3 / 4) ∧ -(11 / 20) ≤ c3 := by
  set e1_BiBo : ℝ := ((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s1_BiBo : 0 ≤ e1_BiBo := hs_BiBo
  set e1_BiLo : ℝ := (3 + (111 / 20)) * (5 + u2 - a3) + ((5 / 4) + 4) * (3 - c3 - w2) - (34 + 3 * (111 / 20) + (5 / 4) * 4)
  have s1_BiLo : 0 ≤ e1_BiLo := hs_BiLo
  set e1_RiBi : ℝ := ((89 / 20) + (25 / 4)) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))
  have s1_RiBi : 0 ≤ e1_RiBi := hs_RiBi
  set e1_BoCBR : ℝ := (5 + (111 / 20)) * (5 + b2) + (1 + 5) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * 5)
  have s1_BoCBR : 0 ≤ e1_BoCBR := hs_BoCBR
  set e1_RiCBR : ℝ := ((15 / 4) + 5) * (5 - v1) + ((11 / 20) + (43 / 10)) * (3 + z1 - dBR) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))
  have s1_RiCBR : 0 ≤ e1_RiCBR := hs_RiCBR
  set e1_LiLo : ℝ := ((7 / 4) + 5) * (5 - v3 - a3) + ((39 / 20) + (89 / 20)) * (3 + c3 - z3) - (34 + (7 / 4) * 5 + (39 / 20) * (89 / 20))
  have s1_LiLo : 0 ≤ e1_LiLo := hs_LiLo
  set e1_TiLi : ℝ := ((89 / 20) + (25 / 4)) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * (25 / 4) + (9 / 5) * (61 / 20))
  have s1_TiLi : 0 ≤ e1_TiLi := hs_TiLi
  have b1_c3_hi : c3 ≤ (3 / 4) := by
    have h0 : (3 / 4) - c3 = (112233931 / 3156531000) + (28606138 / 26304425) * a2 + (2299662991 / 1578265500) * b2 + (57 / 35) * a3 + (2301713 / 26304425) * ((1 / 20) - z1) + (26038 / 150311) * e1_BiBo + (4 / 21) * e1_BiLo + (1220 / 150311) * e1_RiBi + (633119 / 78913275) * e1_BoCBR + (52216 / 5260885) * e1_RiCBR := by dsimp only [e1_BiBo, e1_BiLo, e1_RiBi, e1_BoCBR, e1_RiCBR]; ring
    have hpos : 0 ≤ (112233931 / 3156531000) + (28606138 / 26304425) * a2 + (2299662991 / 1578265500) * b2 + (57 / 35) * a3 + (2301713 / 26304425) * ((1 / 20) - z1) + (26038 / 150311) * e1_BiBo + (4 / 21) * e1_BiLo + (1220 / 150311) * e1_RiBi + (633119 / 78913275) * e1_BoCBR + (52216 / 5260885) * e1_RiCBR := by positivity
    linarith only [h0, hpos]
  have b1_c3_lo : -(11 / 20) ≤ c3 := by
    have h0 : c3 + (11 / 20) = (487 / 136960) + (135 / 128) * u0 + (13095 / 27392) * w0 + (135 / 128) * a3 + (14297 / 27392) * (z3 + (9 / 20)) + (5 / 32) * e1_LiLo + (675 / 6848) * e1_TiLi := by dsimp only [e1_LiLo, e1_TiLi]; ring
    have hpos : 0 ≤ (487 / 136960) + (135 / 128) * u0 + (13095 / 27392) * w0 + (135 / 128) * a3 + (14297 / 27392) * (z3 + (9 / 20)) + (5 / 32) * e1_LiLo + (675 / 6848) * e1_TiLi := by positivity
    linarith only [h0, hpos]
  exact ⟨b1_c3_hi, b1_c3_lo⟩

private lemma center_tb_iter1_5 {v1 z1 v3 z3 dTL dBR : ℝ}
    (hv1_lo : 0 ≤ v1)
    (hz1_hi' : 0 ≤ (1 / 20) - z1)
    (hv3_lo : 0 ≤ v3)
    (hz3_hi' : 0 ≤ (1 / 20) - z3)
    (hs_LiCTL : 0 ≤ (((15 / 4) + 5) * (5 - v3) + ((11 / 20) + (43 / 10)) * (3 + dTL + z3) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))))
    (hs_RiCBR : 0 ≤ (((15 / 4) + 5) * (5 - v1) + ((11 / 20) + (43 / 10)) * (3 + z1 - dBR) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10)))) :
    -(3 / 4) ≤ dTL ∧ dBR ≤ (3 / 4) := by
  set e1_LiCTL : ℝ := ((15 / 4) + 5) * (5 - v3) + ((11 / 20) + (43 / 10)) * (3 + dTL + z3) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))
  have s1_LiCTL : 0 ≤ e1_LiCTL := hs_LiCTL
  set e1_RiCBR : ℝ := ((15 / 4) + 5) * (5 - v1) + ((11 / 20) + (43 / 10)) * (3 + z1 - dBR) - (34 + (15 / 4) * 5 + (11 / 20) * (43 / 10))
  have s1_RiCBR : 0 ≤ e1_RiCBR := hs_RiCBR
  have b1_dTL_lo : -(3 / 4) ≤ dTL := by
    have h0 : dTL + (3 / 4) = (21 / 485) + (175 / 97) * v3 + ((1 / 20) - z3) + (20 / 97) * e1_LiCTL := by dsimp only [e1_LiCTL]; ring
    have hpos : 0 ≤ (21 / 485) + (175 / 97) * v3 + ((1 / 20) - z3) + (20 / 97) * e1_LiCTL := by positivity
    linarith only [h0, hpos]
  have b1_dBR_hi : dBR ≤ (3 / 4) := by
    have h0 : (3 / 4) - dBR = (21 / 485) + (175 / 97) * v1 + ((1 / 20) - z1) + (20 / 97) * e1_RiCBR := by dsimp only [e1_RiCBR]; ring
    have hpos : 0 ≤ (21 / 485) + (175 / 97) * v1 + ((1 / 20) - z1) + (20 / 97) * e1_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b1_dTL_lo, b1_dBR_hi⟩

private lemma center_tb_sec2_a {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 v3 z3 dTL : ℝ}
    (ha0_lo : 0 ≤ a0)
    (ha0_hi : a0 ≤ 3 / 4)
    (hb0_lo : 0 ≤ b0)
    (hb0_hi : b0 ≤ 11 / 20)
    (hu0_lo : 0 ≤ u0)
    (hu0_hi : u0 ≤ 11 / 20)
    (hw0_lo : 0 ≤ w0)
    (hw0_hi : w0 ≤ 3 / 4)
    (hv1_lo : 0 ≤ v1)
    (b1_v1_hi : v1 ≤ 1)
    (hz1_lo : -(9 / 20) ≤ z1)
    (hz1_hi : z1 ≤ 1 / 20)
    (ha1_lo : 0 ≤ a1)
    (b1_a1_hi : a1 ≤ (1 / 2))
    (b1_c1_hi : c1 ≤ (3 / 4))
    (b1_c1_lo : -(11 / 20) ≤ c1)
    (hu2_lo : 0 ≤ u2)
    (hu2_hi : u2 ≤ 11 / 20)
    (hw2_lo : 0 ≤ w2)
    (hw2_hi : w2 ≤ 3 / 4)
    (hv3_lo : 0 ≤ v3)
    (b1_v3_hi : v3 ≤ 1)
    (hz3_lo : -(9 / 20) ≤ z3)
    (hz3_hi : z3 ≤ 1 / 20)
    (hdTL_hi : dTL ≤ 5 / 4)
    (b1_dTL_lo : -(3 / 4) ≤ dTL)
    (qToTi : 34 ≤ (5 - u0 - b0) ^ 2 + (3 - a0 + w0) ^ 2)
    (qRiRo : 34 ≤ (5 - a1 - v1) ^ 2 + (3 + c1 - z1) ^ 2)
    (qTiRo : 34 ≤ (5 + u0 - a1) ^ 2 + (3 - w0 - c1) ^ 2)
    (qTiLi : 34 ≤ (5 + v3 - u0) ^ 2 + (3 + z3 - w0) ^ 2)
    (qRiBi : 34 ≤ (5 + v1 - u2) ^ 2 + (3 + z1 - w2) ^ 2)
    (qToCTL : 34 ≤ (5 + b0) ^ 2 + (3 - a0 - dTL) ^ 2)
    (qLiCTL : 34 ≤ (5 - v3) ^ 2 + (3 + dTL + z3) ^ 2) :
    0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))) ∧ 0 ≤ (((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))) ∧ 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))) ∧ 0 ≤ (((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))) ∧ 0 ≤ (((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))) ∧ 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))) ∧ 0 ≤ ((4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))) := by
  have s2_ToTi : 0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))) :=
    circle_secant_nonneg (x := 5 - u0 - b0) (y := 3 - a0 + w0)
    (xlo := (39 / 10)) (xhi := 5) (ylo := (9 / 4)) (yhi := (15 / 4))
    (by linarith only [ha0_lo, ha0_hi, hb0_lo, hb0_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi]) (by linarith only [ha0_lo, ha0_hi, hb0_lo, hb0_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi]) (by linarith only [ha0_lo, ha0_hi, hb0_lo, hb0_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi]) (by linarith only [ha0_lo, ha0_hi, hb0_lo, hb0_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi]) qToTi
  have s2_RiRo : 0 ≤ (((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))) :=
    circle_secant_nonneg (x := 5 - a1 - v1) (y := 3 + c1 - z1)
    (xlo := (7 / 2)) (xhi := 5) (ylo := (12 / 5)) (yhi := (21 / 5))
    (by linarith only [ha1_lo, b1_a1_hi, hv1_lo, b1_v1_hi, b1_c1_hi, b1_c1_lo, hz1_lo, hz1_hi]) (by linarith only [ha1_lo, b1_a1_hi, hv1_lo, b1_v1_hi, b1_c1_hi, b1_c1_lo, hz1_lo, hz1_hi]) (by linarith only [ha1_lo, b1_a1_hi, hv1_lo, b1_v1_hi, b1_c1_hi, b1_c1_lo, hz1_lo, hz1_hi]) (by linarith only [ha1_lo, b1_a1_hi, hv1_lo, b1_v1_hi, b1_c1_hi, b1_c1_lo, hz1_lo, hz1_hi]) qRiRo
  have s2_TiRo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))) :=
    circle_secant_nonneg (x := 5 + u0 - a1) (y := 3 - w0 - c1)
    (xlo := (9 / 2)) (xhi := (111 / 20)) (ylo := (3 / 2)) (yhi := (71 / 20))
    (by linarith only [hu0_lo, hu0_hi, ha1_lo, b1_a1_hi, hw0_lo, hw0_hi, b1_c1_hi, b1_c1_lo]) (by linarith only [hu0_lo, hu0_hi, ha1_lo, b1_a1_hi, hw0_lo, hw0_hi, b1_c1_hi, b1_c1_lo]) (by linarith only [hu0_lo, hu0_hi, ha1_lo, b1_a1_hi, hw0_lo, hw0_hi, b1_c1_hi, b1_c1_lo]) (by linarith only [hu0_lo, hu0_hi, ha1_lo, b1_a1_hi, hw0_lo, hw0_hi, b1_c1_hi, b1_c1_lo]) qTiRo
  have s2_TiLi : 0 ≤ (((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))) :=
    circle_secant_nonneg (x := 5 + v3 - u0) (y := 3 + z3 - w0)
    (xlo := (89 / 20)) (xhi := 6) (ylo := (9 / 5)) (yhi := (61 / 20))
    (by linarith only [hv3_lo, b1_v3_hi, hu0_lo, hu0_hi, hz3_lo, hz3_hi, hw0_lo, hw0_hi]) (by linarith only [hv3_lo, b1_v3_hi, hu0_lo, hu0_hi, hz3_lo, hz3_hi, hw0_lo, hw0_hi]) (by linarith only [hv3_lo, b1_v3_hi, hu0_lo, hu0_hi, hz3_lo, hz3_hi, hw0_lo, hw0_hi]) (by linarith only [hv3_lo, b1_v3_hi, hu0_lo, hu0_hi, hz3_lo, hz3_hi, hw0_lo, hw0_hi]) qTiLi
  have s2_RiBi : 0 ≤ (((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))) :=
    circle_secant_nonneg (x := 5 + v1 - u2) (y := 3 + z1 - w2)
    (xlo := (89 / 20)) (xhi := 6) (ylo := (9 / 5)) (yhi := (61 / 20))
    (by linarith only [hv1_lo, b1_v1_hi, hu2_lo, hu2_hi, hz1_lo, hz1_hi, hw2_lo, hw2_hi]) (by linarith only [hv1_lo, b1_v1_hi, hu2_lo, hu2_hi, hz1_lo, hz1_hi, hw2_lo, hw2_hi]) (by linarith only [hv1_lo, b1_v1_hi, hu2_lo, hu2_hi, hz1_lo, hz1_hi, hw2_lo, hw2_hi]) (by linarith only [hv1_lo, b1_v1_hi, hu2_lo, hu2_hi, hz1_lo, hz1_hi, hw2_lo, hw2_hi]) qRiBi
  have s2_ToCTL : 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))) :=
    circle_secant_nonneg (x := 5 + b0) (y := 3 - a0 - dTL)
    (xlo := 5) (xhi := (111 / 20)) (ylo := 1) (yhi := (15 / 4))
    (by linarith only [hb0_lo, hb0_hi, ha0_lo, ha0_hi, hdTL_hi, b1_dTL_lo]) (by linarith only [hb0_lo, hb0_hi, ha0_lo, ha0_hi, hdTL_hi, b1_dTL_lo]) (by linarith only [hb0_lo, hb0_hi, ha0_lo, ha0_hi, hdTL_hi, b1_dTL_lo]) (by linarith only [hb0_lo, hb0_hi, ha0_lo, ha0_hi, hdTL_hi, b1_dTL_lo]) qToCTL
  have s2_LiCTL : 0 ≤ ((4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))) :=
    circle_secant_nonneg (x := 5 - v3) (y := 3 + dTL + z3)
    (xlo := 4) (xhi := 5) (ylo := (9 / 5)) (yhi := (43 / 10))
    (by linarith only [hv3_lo, b1_v3_hi, hdTL_hi, b1_dTL_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b1_v3_hi, hdTL_hi, b1_dTL_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b1_v3_hi, hdTL_hi, b1_dTL_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b1_v3_hi, hdTL_hi, b1_dTL_lo, hz3_lo, hz3_hi]) qLiCTL
  exact ⟨s2_ToTi, s2_RiRo, s2_TiRo, s2_TiLi, s2_RiBi, s2_ToCTL, s2_LiCTL⟩

private lemma center_tb_sec2_b {u0 w0 v1 z1 u2 w2 a2 b2 v3 z3 a3 c3 dBR : ℝ}
    (hu0_lo : 0 ≤ u0)
    (hu0_hi : u0 ≤ 11 / 20)
    (hw0_lo : 0 ≤ w0)
    (hw0_hi : w0 ≤ 3 / 4)
    (hv1_lo : 0 ≤ v1)
    (b1_v1_hi : v1 ≤ 1)
    (hz1_lo : -(9 / 20) ≤ z1)
    (hz1_hi : z1 ≤ 1 / 20)
    (hu2_lo : 0 ≤ u2)
    (hu2_hi : u2 ≤ 11 / 20)
    (hw2_lo : 0 ≤ w2)
    (hw2_hi : w2 ≤ 3 / 4)
    (ha2_lo : 0 ≤ a2)
    (ha2_hi : a2 ≤ 3 / 4)
    (hb2_lo : 0 ≤ b2)
    (hb2_hi : b2 ≤ 11 / 20)
    (hv3_lo : 0 ≤ v3)
    (b1_v3_hi : v3 ≤ 1)
    (hz3_lo : -(9 / 20) ≤ z3)
    (hz3_hi : z3 ≤ 1 / 20)
    (ha3_lo : 0 ≤ a3)
    (b1_a3_hi : a3 ≤ (1 / 2))
    (b1_c3_hi : c3 ≤ (3 / 4))
    (b1_c3_lo : -(11 / 20) ≤ c3)
    (hdBR_lo : -(5 / 4) ≤ dBR)
    (b1_dBR_hi : dBR ≤ (3 / 4))
    (qTiRi : 34 ≤ (v1 + u0) ^ 2 + (6 - w0 - z1) ^ 2)
    (qBiBo : 34 ≤ (5 - u2 - b2) ^ 2 + (3 + w2 - a2) ^ 2)
    (qLiLo : 34 ≤ (5 - v3 - a3) ^ 2 + (3 + c3 - z3) ^ 2)
    (qBiLo : 34 ≤ (5 + u2 - a3) ^ 2 + (3 - c3 - w2) ^ 2)
    (qBoCBR : 34 ≤ (5 + b2) ^ 2 + (3 + dBR - a2) ^ 2)
    (qRiCBR : 34 ≤ (5 - v1) ^ 2 + (3 + z1 - dBR) ^ 2)
    (qLiBi : 34 ≤ (u2 + v3) ^ 2 + (6 - z3 - w2) ^ 2) :
    0 ≤ ((0 + (31 / 20)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))) ∧ 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))) ∧ 0 ≤ (((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))) ∧ 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))) ∧ 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))) ∧ 0 ≤ ((4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))) ∧ 0 ≤ ((0 + (31 / 20)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))) := by
  have s2_TiRi : 0 ≤ ((0 + (31 / 20)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))) :=
    circle_secant_nonneg (x := v1 + u0) (y := 6 - w0 - z1)
    (xlo := 0) (xhi := (31 / 20)) (ylo := (26 / 5)) (yhi := (129 / 20))
    (by linarith only [hv1_lo, b1_v1_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi, hz1_lo, hz1_hi]) (by linarith only [hv1_lo, b1_v1_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi, hz1_lo, hz1_hi]) (by linarith only [hv1_lo, b1_v1_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi, hz1_lo, hz1_hi]) (by linarith only [hv1_lo, b1_v1_hi, hu0_lo, hu0_hi, hw0_lo, hw0_hi, hz1_lo, hz1_hi]) qTiRi
  have s2_BiBo : 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))) :=
    circle_secant_nonneg (x := 5 - u2 - b2) (y := 3 + w2 - a2)
    (xlo := (39 / 10)) (xhi := 5) (ylo := (9 / 4)) (yhi := (15 / 4))
    (by linarith only [hu2_lo, hu2_hi, hb2_lo, hb2_hi, hw2_lo, hw2_hi, ha2_lo, ha2_hi]) (by linarith only [hu2_lo, hu2_hi, hb2_lo, hb2_hi, hw2_lo, hw2_hi, ha2_lo, ha2_hi]) (by linarith only [hu2_lo, hu2_hi, hb2_lo, hb2_hi, hw2_lo, hw2_hi, ha2_lo, ha2_hi]) (by linarith only [hu2_lo, hu2_hi, hb2_lo, hb2_hi, hw2_lo, hw2_hi, ha2_lo, ha2_hi]) qBiBo
  have s2_LiLo : 0 ≤ (((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))) :=
    circle_secant_nonneg (x := 5 - v3 - a3) (y := 3 + c3 - z3)
    (xlo := (7 / 2)) (xhi := 5) (ylo := (12 / 5)) (yhi := (21 / 5))
    (by linarith only [hv3_lo, b1_v3_hi, ha3_lo, b1_a3_hi, b1_c3_hi, b1_c3_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b1_v3_hi, ha3_lo, b1_a3_hi, b1_c3_hi, b1_c3_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b1_v3_hi, ha3_lo, b1_a3_hi, b1_c3_hi, b1_c3_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b1_v3_hi, ha3_lo, b1_a3_hi, b1_c3_hi, b1_c3_lo, hz3_lo, hz3_hi]) qLiLo
  have s2_BiLo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))) :=
    circle_secant_nonneg (x := 5 + u2 - a3) (y := 3 - c3 - w2)
    (xlo := (9 / 2)) (xhi := (111 / 20)) (ylo := (3 / 2)) (yhi := (71 / 20))
    (by linarith only [hu2_lo, hu2_hi, ha3_lo, b1_a3_hi, b1_c3_hi, b1_c3_lo, hw2_lo, hw2_hi]) (by linarith only [hu2_lo, hu2_hi, ha3_lo, b1_a3_hi, b1_c3_hi, b1_c3_lo, hw2_lo, hw2_hi]) (by linarith only [hu2_lo, hu2_hi, ha3_lo, b1_a3_hi, b1_c3_hi, b1_c3_lo, hw2_lo, hw2_hi]) (by linarith only [hu2_lo, hu2_hi, ha3_lo, b1_a3_hi, b1_c3_hi, b1_c3_lo, hw2_lo, hw2_hi]) qBiLo
  have s2_BoCBR : 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))) :=
    circle_secant_nonneg (x := 5 + b2) (y := 3 + dBR - a2)
    (xlo := 5) (xhi := (111 / 20)) (ylo := 1) (yhi := (15 / 4))
    (by linarith only [hb2_lo, hb2_hi, ha2_lo, ha2_hi, hdBR_lo, b1_dBR_hi]) (by linarith only [hb2_lo, hb2_hi, ha2_lo, ha2_hi, hdBR_lo, b1_dBR_hi]) (by linarith only [hb2_lo, hb2_hi, ha2_lo, ha2_hi, hdBR_lo, b1_dBR_hi]) (by linarith only [hb2_lo, hb2_hi, ha2_lo, ha2_hi, hdBR_lo, b1_dBR_hi]) qBoCBR
  have s2_RiCBR : 0 ≤ ((4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))) :=
    circle_secant_nonneg (x := 5 - v1) (y := 3 + z1 - dBR)
    (xlo := 4) (xhi := 5) (ylo := (9 / 5)) (yhi := (43 / 10))
    (by linarith only [hv1_lo, b1_v1_hi, hz1_lo, hz1_hi, hdBR_lo, b1_dBR_hi]) (by linarith only [hv1_lo, b1_v1_hi, hz1_lo, hz1_hi, hdBR_lo, b1_dBR_hi]) (by linarith only [hv1_lo, b1_v1_hi, hz1_lo, hz1_hi, hdBR_lo, b1_dBR_hi]) (by linarith only [hv1_lo, b1_v1_hi, hz1_lo, hz1_hi, hdBR_lo, b1_dBR_hi]) qRiCBR
  have s2_LiBi : 0 ≤ ((0 + (31 / 20)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))) :=
    circle_secant_nonneg (x := u2 + v3) (y := 6 - z3 - w2)
    (xlo := 0) (xhi := (31 / 20)) (ylo := (26 / 5)) (yhi := (129 / 20))
    (by linarith only [hu2_lo, hu2_hi, hv3_lo, b1_v3_hi, hz3_lo, hz3_hi, hw2_lo, hw2_hi]) (by linarith only [hu2_lo, hu2_hi, hv3_lo, b1_v3_hi, hz3_lo, hz3_hi, hw2_lo, hw2_hi]) (by linarith only [hu2_lo, hu2_hi, hv3_lo, b1_v3_hi, hz3_lo, hz3_hi, hw2_lo, hw2_hi]) (by linarith only [hu2_lo, hu2_hi, hv3_lo, b1_v3_hi, hz3_lo, hz3_hi, hw2_lo, hw2_hi]) qLiBi
  exact ⟨s2_TiRi, s2_BiBo, s2_LiLo, s2_BiLo, s2_BoCBR, s2_RiCBR, s2_LiBi⟩

private lemma center_tb_iter2_1 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 v3 z3 dTL : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hz1_lo' : 0 ≤ z1 + (9 / 20))
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (hz3_hi' : 0 ≤ (1 / 20) - z3)
    (hs_ToTi : 0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_RiRo : 0 ≤ (((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))))
    (hs_TiRo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))))
    (hs_TiLi : 0 ≤ (((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_LiCTL : 0 ≤ ((4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_TiRi : 0 ≤ ((0 + (31 / 20)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20)))) :
    a0 ≤ (11 / 20) ∧ b0 ≤ (1 / 2) := by
  set e2_ToTi : ℝ := ((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_ToTi : 0 ≤ e2_ToTi := hs_ToTi
  set e2_RiRo : ℝ := ((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_RiRo : 0 ≤ e2_RiRo := hs_RiRo
  set e2_TiRo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_TiRo : 0 ≤ e2_TiRo := hs_TiRo
  set e2_TiLi : ℝ := ((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_TiLi : 0 ≤ e2_TiLi := hs_TiLi
  set e2_RiBi : ℝ := ((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_RiBi : 0 ≤ e2_RiBi := hs_RiBi
  set e2_ToCTL : ℝ := (5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_ToCTL : 0 ≤ e2_ToCTL := hs_ToCTL
  set e2_LiCTL : ℝ := (4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_LiCTL : 0 ≤ e2_LiCTL := hs_LiCTL
  set e2_TiRi : ℝ := (0 + (31 / 20)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))
  have s2_TiRi : 0 ≤ e2_TiRi := hs_TiRi
  have b2_a0_hi : a0 ≤ (11 / 20) := by
    have h0 : (11 / 20) - a0 = (183841137387 / 26318669958680) + (1191475049 / 1430984665) * u0 + (3357777617 / 3148166263) * a1 + (13061695 / 31169963) * u2 + (1266984415 / 6514522267) * w2 + (852698183 / 6514522267) * (z1 + (9 / 20)) + (1911631 / 2833633) * ((1 / 20) - z3) + (422 / 4223) * e2_ToTi + (1536670 / 31169963) * e2_RiRo + (18440040 / 286196933) * e2_TiRo + (160200 / 2833633) * e2_TiLi + (261233900 / 6514522267) * e2_RiBi + (356 / 4223) * e2_ToCTL + (16910 / 257603) * e2_LiCTL := by dsimp only [e2_ToTi, e2_RiRo, e2_TiRo, e2_TiLi, e2_RiBi, e2_ToCTL, e2_LiCTL]; ring
    have hpos : 0 ≤ (183841137387 / 26318669958680) + (1191475049 / 1430984665) * u0 + (3357777617 / 3148166263) * a1 + (13061695 / 31169963) * u2 + (1266984415 / 6514522267) * w2 + (852698183 / 6514522267) * (z1 + (9 / 20)) + (1911631 / 2833633) * ((1 / 20) - z3) + (422 / 4223) * e2_ToTi + (1536670 / 31169963) * e2_RiRo + (18440040 / 286196933) * e2_TiRo + (160200 / 2833633) * e2_TiLi + (261233900 / 6514522267) * e2_RiBi + (356 / 4223) * e2_ToCTL + (16910 / 257603) * e2_LiCTL := by positivity
    linarith only [h0, hpos]
  have b2_b0_hi : b0 ≤ (1 / 2) := by
    have h0 : (1 / 2) - b0 = (29213207473 / 1073029190640) + (60 / 89) * a0 + (18877 / 11748) * a1 + (7129 / 11748) * u2 + (691513 / 2455332) * w2 + (963767 / 2455332) * (z1 + (9 / 20)) + (10 / 89) * e2_ToTi + (9532885 / 128352774) * e2_RiRo + (188770 / 1944739) * e2_TiRo + (35645 / 613833) * e2_RiBi + (30710 / 1944739) * e2_TiRi := by dsimp only [e2_ToTi, e2_RiRo, e2_TiRo, e2_RiBi, e2_TiRi]; ring
    have hpos : 0 ≤ (29213207473 / 1073029190640) + (60 / 89) * a0 + (18877 / 11748) * a1 + (7129 / 11748) * u2 + (691513 / 2455332) * w2 + (963767 / 2455332) * (z1 + (9 / 20)) + (10 / 89) * e2_ToTi + (9532885 / 128352774) * e2_RiRo + (188770 / 1944739) * e2_TiRo + (35645 / 613833) * e2_RiBi + (30710 / 1944739) * e2_TiRi := by positivity
    linarith only [h0, hpos]
  exact ⟨b2_a0_hi, b2_b0_hi⟩

private lemma center_tb_iter2_2 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hz1_lo' : 0 ≤ z1 + (9 / 20))
    (ha1_lo : 0 ≤ a1)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (hz3_lo' : 0 ≤ z3 + (9 / 20))
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_BiBo : 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_LiLo : 0 ≤ (((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))))
    (hs_BiLo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))))
    (hs_TiLi : 0 ≤ (((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_TiRi : 0 ≤ ((0 + (31 / 20)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_LiCTL : 0 ≤ ((4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_RiCBR : 0 ≤ ((4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_RiRo : 0 ≤ (((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))))
    (hs_TiRo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20)))) :
    u0 ≤ (7 / 20) ∧ w0 ≤ (7 / 10) := by
  set e2_ToTi : ℝ := ((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_ToTi : 0 ≤ e2_ToTi := hs_ToTi
  set e2_BiBo : ℝ := ((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_BiBo : 0 ≤ e2_BiBo := hs_BiBo
  set e2_LiLo : ℝ := ((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_LiLo : 0 ≤ e2_LiLo := hs_LiLo
  set e2_BiLo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_BiLo : 0 ≤ e2_BiLo := hs_BiLo
  set e2_TiLi : ℝ := ((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_TiLi : 0 ≤ e2_TiLi := hs_TiLi
  set e2_RiBi : ℝ := ((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_RiBi : 0 ≤ e2_RiBi := hs_RiBi
  set e2_TiRi : ℝ := (0 + (31 / 20)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))
  have s2_TiRi : 0 ≤ e2_TiRi := hs_TiRi
  set e2_ToCTL : ℝ := (5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_ToCTL : 0 ≤ e2_ToCTL := hs_ToCTL
  set e2_LiCTL : ℝ := (4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_LiCTL : 0 ≤ e2_LiCTL := hs_LiCTL
  set e2_BoCBR : ℝ := (5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_BoCBR : 0 ≤ e2_BoCBR := hs_BoCBR
  set e2_RiCBR : ℝ := (4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_RiCBR : 0 ≤ e2_RiCBR := hs_RiCBR
  set e2_RiRo : ℝ := ((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_RiRo : 0 ≤ e2_RiRo := hs_RiRo
  set e2_TiRo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_TiRo : 0 ≤ e2_TiRo := hs_TiRo
  have b2_u0_hi : u0 ≤ (7 / 20) := by
    have h0 : (7 / 20) - u0 = (382879351694584794167 / 8645433557796595194520) + (4777563979632533760 / 11375570470784993677) * a0 + (76326670295595590887 / 216135838944914879863) * b0 + (4777563979632533760 / 11375570470784993677) * a2 + (76663050954113665008 / 216135838944914879863) * b2 + (11375608339284572580 / 11375570470784993677) * a3 + (658157400511694330 / 11375570470784993677) * e2_ToTi + (658953944813181600 / 11375570470784993677) * e2_BiBo + (525804971062075800 / 11375570470784993677) * e2_LiLo + (687190655249445600 / 11375570470784993677) * e2_BiLo + (544679016999450000 / 11375570470784993677) * e2_TiLi + (99672342241111200 / 11375570470784993677) * e2_RiBi + (112210400911831200 / 11375570470784993677) * e2_TiRi + (3314478306249471120 / 216135838944914879863) * e2_ToCTL + (135839274846289800 / 11375570470784993677) * e2_LiCTL + (3295361243013776640 / 216135838944914879863) * e2_BoCBR + (135055788648105600 / 11375570470784993677) * e2_RiCBR := by dsimp only [e2_ToTi, e2_BiBo, e2_LiLo, e2_BiLo, e2_TiLi, e2_RiBi, e2_TiRi, e2_ToCTL, e2_LiCTL, e2_BoCBR, e2_RiCBR]; ring
    have hpos : 0 ≤ (382879351694584794167 / 8645433557796595194520) + (4777563979632533760 / 11375570470784993677) * a0 + (76326670295595590887 / 216135838944914879863) * b0 + (4777563979632533760 / 11375570470784993677) * a2 + (76663050954113665008 / 216135838944914879863) * b2 + (11375608339284572580 / 11375570470784993677) * a3 + (658157400511694330 / 11375570470784993677) * e2_ToTi + (658953944813181600 / 11375570470784993677) * e2_BiBo + (525804971062075800 / 11375570470784993677) * e2_LiLo + (687190655249445600 / 11375570470784993677) * e2_BiLo + (544679016999450000 / 11375570470784993677) * e2_TiLi + (99672342241111200 / 11375570470784993677) * e2_RiBi + (112210400911831200 / 11375570470784993677) * e2_TiRi + (3314478306249471120 / 216135838944914879863) * e2_ToCTL + (135839274846289800 / 11375570470784993677) * e2_LiCTL + (3295361243013776640 / 216135838944914879863) * e2_BoCBR + (135055788648105600 / 11375570470784993677) * e2_RiCBR := by positivity
    linarith only [h0, hpos]
  have b2_w0_hi : w0 ≤ (7 / 10) := by
    have h0 : (7 / 10) - w0 = (237348319894669103 / 68823905501695922788) + (176700010795781 / 3149691341434988) * a1 + (180360471254865 / 787422835358747) * a2 + (1244549833267697 / 3149691341434988) * a3 + (2580981719335195 / 3149691341434988) * (z1 + (9 / 20)) + (152732262919667 / 3149691341434988) * (z3 + (9 / 20)) + (89233505451869405 / 34411952750847961394) * e2_RiRo + (18023234399610 / 787422835358747) * e2_BiBo + (28762878852235 / 1574845670717494) * e2_LiLo + (58311003562607730 / 17205976375423980697) * e2_TiRo + (18795544596510 / 787422835358747) * e2_BiLo + (11697821542775 / 787422835358747) * e2_TiLi + (2726166223770 / 787422835358747) * e2_RiBi + (1345219028288120645 / 17205976375423980697) * e2_TiRi + (15204434706780 / 787422835358747) * e2_BoCBR + (11839518829050 / 787422835358747) * e2_RiCBR := by dsimp only [e2_RiRo, e2_BiBo, e2_LiLo, e2_TiRo, e2_BiLo, e2_TiLi, e2_RiBi, e2_TiRi, e2_BoCBR, e2_RiCBR]; ring
    have hpos : 0 ≤ (237348319894669103 / 68823905501695922788) + (176700010795781 / 3149691341434988) * a1 + (180360471254865 / 787422835358747) * a2 + (1244549833267697 / 3149691341434988) * a3 + (2580981719335195 / 3149691341434988) * (z1 + (9 / 20)) + (152732262919667 / 3149691341434988) * (z3 + (9 / 20)) + (89233505451869405 / 34411952750847961394) * e2_RiRo + (18023234399610 / 787422835358747) * e2_BiBo + (28762878852235 / 1574845670717494) * e2_LiLo + (58311003562607730 / 17205976375423980697) * e2_TiRo + (18795544596510 / 787422835358747) * e2_BiLo + (11697821542775 / 787422835358747) * e2_TiLi + (2726166223770 / 787422835358747) * e2_RiBi + (1345219028288120645 / 17205976375423980697) * e2_TiRi + (15204434706780 / 787422835358747) * e2_BoCBR + (11839518829050 / 787422835358747) * e2_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b2_u0_hi, b2_w0_hi⟩

private lemma center_tb_iter2_3 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hw0_lo : 0 ≤ w0)
    (hz1_lo' : 0 ≤ z1 + (9 / 20))
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_RiRo : 0 ≤ (((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))))
    (hs_BiBo : 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_LiLo : 0 ≤ (((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))))
    (hs_TiRo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))))
    (hs_BiLo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))))
    (hs_TiLi : 0 ≤ (((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_LiBi : 0 ≤ ((0 + (31 / 20)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_LiCTL : 0 ≤ ((4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_RiCBR : 0 ≤ ((4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_RiBi : 0 ≤ (((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20)))) :
    v1 ≤ (7 / 10) ∧ a1 ≤ (1 / 4) := by
  set e2_ToTi : ℝ := ((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_ToTi : 0 ≤ e2_ToTi := hs_ToTi
  set e2_RiRo : ℝ := ((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_RiRo : 0 ≤ e2_RiRo := hs_RiRo
  set e2_BiBo : ℝ := ((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_BiBo : 0 ≤ e2_BiBo := hs_BiBo
  set e2_LiLo : ℝ := ((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_LiLo : 0 ≤ e2_LiLo := hs_LiLo
  set e2_TiRo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_TiRo : 0 ≤ e2_TiRo := hs_TiRo
  set e2_BiLo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_BiLo : 0 ≤ e2_BiLo := hs_BiLo
  set e2_TiLi : ℝ := ((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_TiLi : 0 ≤ e2_TiLi := hs_TiLi
  set e2_LiBi : ℝ := (0 + (31 / 20)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))
  have s2_LiBi : 0 ≤ e2_LiBi := hs_LiBi
  set e2_ToCTL : ℝ := (5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_ToCTL : 0 ≤ e2_ToCTL := hs_ToCTL
  set e2_LiCTL : ℝ := (4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_LiCTL : 0 ≤ e2_LiCTL := hs_LiCTL
  set e2_BoCBR : ℝ := (5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_BoCBR : 0 ≤ e2_BoCBR := hs_BoCBR
  set e2_RiCBR : ℝ := (4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_RiCBR : 0 ≤ e2_RiCBR := hs_RiCBR
  set e2_RiBi : ℝ := ((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_RiBi : 0 ≤ e2_RiBi := hs_RiBi
  have b2_v1_hi : v1 ≤ (7 / 10) := by
    have h0 : (7 / 10) - v1 = (5314842577704052899397 / 426202749736236072013200) + (35150211586802081 / 97524769973052966) * a0 + (250709195461733063 / 487623849865264830) * w0 + (1367805113120947 / 913153276901245) * a1 + (127204930702630 / 182630655380249) * a2 + (1090700746174237 / 1095783932281494) * a3 + (162590053220452 / 913153276901245) * (z1 + (9 / 20)) + (1756262051815117 / 48762384986526483) * e2_ToTi + (12644576122394 / 182630655380249) * e2_RiRo + (12711456489820 / 182630655380249) * e2_BiBo + (550803876817989685 / 11971987352141462697) * e2_LiLo + (16525584635208 / 182630655380249) * e2_TiRo + (239954164158332140 / 3990662450713820899) * e2_BiLo + (30872743690910 / 547891966140747) * e2_TiLi + (39036882880237220 / 3990662450713820899) * e2_LiBi + (16647033666494 / 547891966140747) * e2_ToCTL + (12962854084565 / 547891966140747) * e2_LiCTL + (10723408792360 / 182630655380249) * e2_BoCBR + (8350195371100 / 182630655380249) * e2_RiCBR := by dsimp only [e2_ToTi, e2_RiRo, e2_BiBo, e2_LiLo, e2_TiRo, e2_BiLo, e2_TiLi, e2_LiBi, e2_ToCTL, e2_LiCTL, e2_BoCBR, e2_RiCBR]; ring
    have hpos : 0 ≤ (5314842577704052899397 / 426202749736236072013200) + (35150211586802081 / 97524769973052966) * a0 + (250709195461733063 / 487623849865264830) * w0 + (1367805113120947 / 913153276901245) * a1 + (127204930702630 / 182630655380249) * a2 + (1090700746174237 / 1095783932281494) * a3 + (162590053220452 / 913153276901245) * (z1 + (9 / 20)) + (1756262051815117 / 48762384986526483) * e2_ToTi + (12644576122394 / 182630655380249) * e2_RiRo + (12711456489820 / 182630655380249) * e2_BiBo + (550803876817989685 / 11971987352141462697) * e2_LiLo + (16525584635208 / 182630655380249) * e2_TiRo + (239954164158332140 / 3990662450713820899) * e2_BiLo + (30872743690910 / 547891966140747) * e2_TiLi + (39036882880237220 / 3990662450713820899) * e2_LiBi + (16647033666494 / 547891966140747) * e2_ToCTL + (12962854084565 / 547891966140747) * e2_LiCTL + (10723408792360 / 182630655380249) * e2_BoCBR + (8350195371100 / 182630655380249) * e2_RiCBR := by positivity
    linarith only [h0, hpos]
  have b2_a1_hi : a1 ≤ (1 / 4) := by
    have h0 : (1 / 4) - a1 = (4516895384998011 / 543239572063326875) + (1857504311454 / 5146994855875) * a0 + (237609375665706 / 488964511308125) * b0 + (146488113841121 / 519846480443375) * u2 + (256204849312261 / 1075721924877875) * w2 + (4353492594 / 23790512125) * a3 + (560449 / 4566859) * (z1 + (9 / 20)) + (26799960 / 462651223) * e2_ToTi + (1010 / 21851) * e2_RiRo + (8706985188 / 1029398971175) * e2_LiLo + (1320 / 21851) * e2_TiRo + (1149322044816 / 103969296088675) * e2_BiLo + (4053720 / 462651223) * e2_TiLi + (171700 / 4566859) * e2_RiBi + (8852513736 / 3154609750375) * e2_ToCTL + (72561588 / 33206418425) * e2_LiCTL := by dsimp only [e2_ToTi, e2_RiRo, e2_LiLo, e2_TiRo, e2_BiLo, e2_TiLi, e2_RiBi, e2_ToCTL, e2_LiCTL]; ring
    have hpos : 0 ≤ (4516895384998011 / 543239572063326875) + (1857504311454 / 5146994855875) * a0 + (237609375665706 / 488964511308125) * b0 + (146488113841121 / 519846480443375) * u2 + (256204849312261 / 1075721924877875) * w2 + (4353492594 / 23790512125) * a3 + (560449 / 4566859) * (z1 + (9 / 20)) + (26799960 / 462651223) * e2_ToTi + (1010 / 21851) * e2_RiRo + (8706985188 / 1029398971175) * e2_LiLo + (1320 / 21851) * e2_TiRo + (1149322044816 / 103969296088675) * e2_BiLo + (4053720 / 462651223) * e2_TiLi + (171700 / 4566859) * e2_RiBi + (8852513736 / 3154609750375) * e2_ToCTL + (72561588 / 33206418425) * e2_LiCTL := by positivity
    linarith only [h0, hpos]
  exact ⟨b2_v1_hi, b2_a1_hi⟩

private lemma center_tb_iter2_4 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hz1_lo' : 0 ≤ z1 + (9 / 20))
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_BiBo : 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_LiLo : 0 ≤ (((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))))
    (hs_TiRo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))))
    (hs_BiLo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))))
    (hs_TiLi : 0 ≤ (((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_TiRi : 0 ≤ ((0 + (31 / 20)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_LiCTL : 0 ≤ ((4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_RiCBR : 0 ≤ ((4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_RiRo : 0 ≤ (((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5)))) :
    c1 ≤ (1 / 2) ∧ -(2 / 5) ≤ c1 := by
  set e2_ToTi : ℝ := ((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_ToTi : 0 ≤ e2_ToTi := hs_ToTi
  set e2_BiBo : ℝ := ((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_BiBo : 0 ≤ e2_BiBo := hs_BiBo
  set e2_LiLo : ℝ := ((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_LiLo : 0 ≤ e2_LiLo := hs_LiLo
  set e2_TiRo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_TiRo : 0 ≤ e2_TiRo := hs_TiRo
  set e2_BiLo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_BiLo : 0 ≤ e2_BiLo := hs_BiLo
  set e2_TiLi : ℝ := ((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_TiLi : 0 ≤ e2_TiLi := hs_TiLi
  set e2_RiBi : ℝ := ((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_RiBi : 0 ≤ e2_RiBi := hs_RiBi
  set e2_TiRi : ℝ := (0 + (31 / 20)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))
  have s2_TiRi : 0 ≤ e2_TiRi := hs_TiRi
  set e2_ToCTL : ℝ := (5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_ToCTL : 0 ≤ e2_ToCTL := hs_ToCTL
  set e2_LiCTL : ℝ := (4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_LiCTL : 0 ≤ e2_LiCTL := hs_LiCTL
  set e2_BoCBR : ℝ := (5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_BoCBR : 0 ≤ e2_BoCBR := hs_BoCBR
  set e2_RiCBR : ℝ := (4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_RiCBR : 0 ≤ e2_RiCBR := hs_RiCBR
  set e2_RiRo : ℝ := ((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_RiRo : 0 ≤ e2_RiRo := hs_RiRo
  have b2_c1_hi : c1 ≤ (1 / 2) := by
    have h0 : (1 / 2) - c1 = (14627355610544889131663 / 436594394668728057323260) + (1393464267240142880993 / 1148932617549284361377) * a0 + (181437021729467826225207 / 109148598667182014330815) * b0 + (201 / 101) * a1 + (244531649690858519616 / 1148932617549284361377) * a2 + (19619352456673588769964 / 109148598667182014330815) * b2 + (582241553499048706553 / 1148932617549284361377) * a3 + (225175459207737615020 / 1148932617549284361377) * e2_ToTi + (33727459408688011560 / 1148932617549284361377) * e2_BiBo + (266459911902910030 / 11375570470784993677) * e2_LiLo + (20 / 101) * e2_TiRo + (35172708371184123960 / 1148932617549284361377) * e2_BiLo + (276024630561932500 / 11375570470784993677) * e2_TiLi + (5101562717040874920 / 1148932617549284361377) * e2_RiBi + (5743302353337226920 / 1148932617549284361377) * e2_TiRi + (1679663841335334292 / 216135838944914879863) * e2_ToCTL + (68838682021939930 / 11375570470784993677) * e2_LiCTL + (168667572954921801024 / 21829719733436402866163) * e2_BoCBR + (6912605448972204960 / 1148932617549284361377) * e2_RiCBR := by dsimp only [e2_ToTi, e2_BiBo, e2_LiLo, e2_TiRo, e2_BiLo, e2_TiLi, e2_RiBi, e2_TiRi, e2_ToCTL, e2_LiCTL, e2_BoCBR, e2_RiCBR]; ring
    have hpos : 0 ≤ (14627355610544889131663 / 436594394668728057323260) + (1393464267240142880993 / 1148932617549284361377) * a0 + (181437021729467826225207 / 109148598667182014330815) * b0 + (201 / 101) * a1 + (244531649690858519616 / 1148932617549284361377) * a2 + (19619352456673588769964 / 109148598667182014330815) * b2 + (582241553499048706553 / 1148932617549284361377) * a3 + (225175459207737615020 / 1148932617549284361377) * e2_ToTi + (33727459408688011560 / 1148932617549284361377) * e2_BiBo + (266459911902910030 / 11375570470784993677) * e2_LiLo + (20 / 101) * e2_TiRo + (35172708371184123960 / 1148932617549284361377) * e2_BiLo + (276024630561932500 / 11375570470784993677) * e2_TiLi + (5101562717040874920 / 1148932617549284361377) * e2_RiBi + (5743302353337226920 / 1148932617549284361377) * e2_TiRi + (1679663841335334292 / 216135838944914879863) * e2_ToCTL + (68838682021939930 / 11375570470784993677) * e2_LiCTL + (168667572954921801024 / 21829719733436402866163) * e2_BoCBR + (6912605448972204960 / 1148932617549284361377) * e2_RiCBR := by positivity
    linarith only [h0, hpos]
  have b2_c1_lo : -(2 / 5) ≤ c1 := by
    have h0 : c1 + (2 / 5) = (1915 / 55176) + (85 / 66) * a1 + (85 / 66) * u2 + (8245 / 13794) * w2 + (5549 / 13794) * (z1 + (9 / 20)) + (5 / 33) * e2_RiRo + (850 / 6897) * e2_RiBi := by dsimp only [e2_RiRo, e2_RiBi]; ring
    have hpos : 0 ≤ (1915 / 55176) + (85 / 66) * a1 + (85 / 66) * u2 + (8245 / 13794) * w2 + (5549 / 13794) * (z1 + (9 / 20)) + (5 / 33) * e2_RiRo + (850 / 6897) * e2_RiBi := by positivity
    linarith only [h0, hpos]
  exact ⟨b2_c1_hi, b2_c1_lo⟩

private lemma center_tb_iter2_5 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hz1_lo' : 0 ≤ z1 + (9 / 20))
    (ha1_lo : 0 ≤ a1)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (hz3_lo' : 0 ≤ z3 + (9 / 20))
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_RiRo : 0 ≤ (((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))))
    (hs_BiBo : 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_TiRo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))))
    (hs_TiLi : 0 ≤ (((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_LiBi : 0 ≤ ((0 + (31 / 20)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_LiCTL : 0 ≤ ((4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_RiCBR : 0 ≤ ((4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_LiLo : 0 ≤ (((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))))
    (hs_BiLo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20)))) :
    u2 ≤ (7 / 20) ∧ w2 ≤ (7 / 10) := by
  set e2_ToTi : ℝ := ((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_ToTi : 0 ≤ e2_ToTi := hs_ToTi
  set e2_RiRo : ℝ := ((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_RiRo : 0 ≤ e2_RiRo := hs_RiRo
  set e2_BiBo : ℝ := ((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_BiBo : 0 ≤ e2_BiBo := hs_BiBo
  set e2_TiRo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_TiRo : 0 ≤ e2_TiRo := hs_TiRo
  set e2_TiLi : ℝ := ((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_TiLi : 0 ≤ e2_TiLi := hs_TiLi
  set e2_RiBi : ℝ := ((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_RiBi : 0 ≤ e2_RiBi := hs_RiBi
  set e2_LiBi : ℝ := (0 + (31 / 20)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))
  have s2_LiBi : 0 ≤ e2_LiBi := hs_LiBi
  set e2_ToCTL : ℝ := (5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_ToCTL : 0 ≤ e2_ToCTL := hs_ToCTL
  set e2_LiCTL : ℝ := (4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_LiCTL : 0 ≤ e2_LiCTL := hs_LiCTL
  set e2_BoCBR : ℝ := (5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_BoCBR : 0 ≤ e2_BoCBR := hs_BoCBR
  set e2_RiCBR : ℝ := (4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_RiCBR : 0 ≤ e2_RiCBR := hs_RiCBR
  set e2_LiLo : ℝ := ((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_LiLo : 0 ≤ e2_LiLo := hs_LiLo
  set e2_BiLo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_BiLo : 0 ≤ e2_BiLo := hs_BiLo
  have b2_u2_hi : u2 ≤ (7 / 20) := by
    have h0 : (7 / 20) - u2 = (382879351694584794167 / 8645433557796595194520) + (4777563979632533760 / 11375570470784993677) * a0 + (76663050954113665008 / 216135838944914879863) * b0 + (11375608339284572580 / 11375570470784993677) * a1 + (4777563979632533760 / 11375570470784993677) * a2 + (76326670295595590887 / 216135838944914879863) * b2 + (658953944813181600 / 11375570470784993677) * e2_ToTi + (525804971062075800 / 11375570470784993677) * e2_RiRo + (658157400511694330 / 11375570470784993677) * e2_BiBo + (687190655249445600 / 11375570470784993677) * e2_TiRo + (99672342241111200 / 11375570470784993677) * e2_TiLi + (544679016999450000 / 11375570470784993677) * e2_RiBi + (112210400911831200 / 11375570470784993677) * e2_LiBi + (3295361243013776640 / 216135838944914879863) * e2_ToCTL + (135055788648105600 / 11375570470784993677) * e2_LiCTL + (3314478306249471120 / 216135838944914879863) * e2_BoCBR + (135839274846289800 / 11375570470784993677) * e2_RiCBR := by dsimp only [e2_ToTi, e2_RiRo, e2_BiBo, e2_TiRo, e2_TiLi, e2_RiBi, e2_LiBi, e2_ToCTL, e2_LiCTL, e2_BoCBR, e2_RiCBR]; ring
    have hpos : 0 ≤ (382879351694584794167 / 8645433557796595194520) + (4777563979632533760 / 11375570470784993677) * a0 + (76663050954113665008 / 216135838944914879863) * b0 + (11375608339284572580 / 11375570470784993677) * a1 + (4777563979632533760 / 11375570470784993677) * a2 + (76326670295595590887 / 216135838944914879863) * b2 + (658953944813181600 / 11375570470784993677) * e2_ToTi + (525804971062075800 / 11375570470784993677) * e2_RiRo + (658157400511694330 / 11375570470784993677) * e2_BiBo + (687190655249445600 / 11375570470784993677) * e2_TiRo + (99672342241111200 / 11375570470784993677) * e2_TiLi + (544679016999450000 / 11375570470784993677) * e2_RiBi + (112210400911831200 / 11375570470784993677) * e2_LiBi + (3295361243013776640 / 216135838944914879863) * e2_ToCTL + (135055788648105600 / 11375570470784993677) * e2_LiCTL + (3314478306249471120 / 216135838944914879863) * e2_BoCBR + (135839274846289800 / 11375570470784993677) * e2_RiCBR := by positivity
    linarith only [h0, hpos]
  have b2_w2_hi : w2 ≤ (7 / 10) := by
    have h0 : (7 / 10) - w2 = (237348319894669103 / 68823905501695922788) + (180360471254865 / 787422835358747) * a0 + (1244549833267697 / 3149691341434988) * a1 + (176700010795781 / 3149691341434988) * a3 + (152732262919667 / 3149691341434988) * (z1 + (9 / 20)) + (2580981719335195 / 3149691341434988) * (z3 + (9 / 20)) + (18023234399610 / 787422835358747) * e2_ToTi + (28762878852235 / 1574845670717494) * e2_RiRo + (89233505451869405 / 34411952750847961394) * e2_LiLo + (18795544596510 / 787422835358747) * e2_TiRo + (58311003562607730 / 17205976375423980697) * e2_BiLo + (2726166223770 / 787422835358747) * e2_TiLi + (11697821542775 / 787422835358747) * e2_RiBi + (1345219028288120645 / 17205976375423980697) * e2_LiBi + (15204434706780 / 787422835358747) * e2_ToCTL + (11839518829050 / 787422835358747) * e2_LiCTL := by dsimp only [e2_ToTi, e2_RiRo, e2_LiLo, e2_TiRo, e2_BiLo, e2_TiLi, e2_RiBi, e2_LiBi, e2_ToCTL, e2_LiCTL]; ring
    have hpos : 0 ≤ (237348319894669103 / 68823905501695922788) + (180360471254865 / 787422835358747) * a0 + (1244549833267697 / 3149691341434988) * a1 + (176700010795781 / 3149691341434988) * a3 + (152732262919667 / 3149691341434988) * (z1 + (9 / 20)) + (2580981719335195 / 3149691341434988) * (z3 + (9 / 20)) + (18023234399610 / 787422835358747) * e2_ToTi + (28762878852235 / 1574845670717494) * e2_RiRo + (89233505451869405 / 34411952750847961394) * e2_LiLo + (18795544596510 / 787422835358747) * e2_TiRo + (58311003562607730 / 17205976375423980697) * e2_BiLo + (2726166223770 / 787422835358747) * e2_TiLi + (11697821542775 / 787422835358747) * e2_RiBi + (1345219028288120645 / 17205976375423980697) * e2_LiBi + (15204434706780 / 787422835358747) * e2_ToCTL + (11839518829050 / 787422835358747) * e2_LiCTL := by positivity
    linarith only [h0, hpos]
  exact ⟨b2_u2_hi, b2_w2_hi⟩

private lemma center_tb_iter2_6 {u0 w0 v1 z1 u2 w2 a2 b2 v3 z3 a3 c3 dBR : ℝ}
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (hz1_hi' : 0 ≤ (1 / 20) - z1)
    (hu2_lo : 0 ≤ u2)
    (ha2_lo : 0 ≤ a2)
    (hz3_lo' : 0 ≤ z3 + (9 / 20))
    (ha3_lo : 0 ≤ a3)
    (hs_BiBo : 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_LiLo : 0 ≤ (((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))))
    (hs_BiLo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))))
    (hs_TiLi : 0 ≤ (((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_BoCBR : 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_RiCBR : 0 ≤ ((4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_LiBi : 0 ≤ ((0 + (31 / 20)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20)))) :
    a2 ≤ (11 / 20) ∧ b2 ≤ (1 / 2) := by
  set e2_BiBo : ℝ := ((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_BiBo : 0 ≤ e2_BiBo := hs_BiBo
  set e2_LiLo : ℝ := ((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_LiLo : 0 ≤ e2_LiLo := hs_LiLo
  set e2_BiLo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_BiLo : 0 ≤ e2_BiLo := hs_BiLo
  set e2_TiLi : ℝ := ((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_TiLi : 0 ≤ e2_TiLi := hs_TiLi
  set e2_RiBi : ℝ := ((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_RiBi : 0 ≤ e2_RiBi := hs_RiBi
  set e2_BoCBR : ℝ := (5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_BoCBR : 0 ≤ e2_BoCBR := hs_BoCBR
  set e2_RiCBR : ℝ := (4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_RiCBR : 0 ≤ e2_RiCBR := hs_RiCBR
  set e2_LiBi : ℝ := (0 + (31 / 20)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))
  have s2_LiBi : 0 ≤ e2_LiBi := hs_LiBi
  have b2_a2_hi : a2 ≤ (11 / 20) := by
    have h0 : (11 / 20) - a2 = (183841137387 / 26318669958680) + (13061695 / 31169963) * u0 + (1266984415 / 6514522267) * w0 + (1191475049 / 1430984665) * u2 + (3357777617 / 3148166263) * a3 + (1911631 / 2833633) * ((1 / 20) - z1) + (852698183 / 6514522267) * (z3 + (9 / 20)) + (422 / 4223) * e2_BiBo + (1536670 / 31169963) * e2_LiLo + (18440040 / 286196933) * e2_BiLo + (261233900 / 6514522267) * e2_TiLi + (160200 / 2833633) * e2_RiBi + (356 / 4223) * e2_BoCBR + (16910 / 257603) * e2_RiCBR := by dsimp only [e2_BiBo, e2_LiLo, e2_BiLo, e2_TiLi, e2_RiBi, e2_BoCBR, e2_RiCBR]; ring
    have hpos : 0 ≤ (183841137387 / 26318669958680) + (13061695 / 31169963) * u0 + (1266984415 / 6514522267) * w0 + (1191475049 / 1430984665) * u2 + (3357777617 / 3148166263) * a3 + (1911631 / 2833633) * ((1 / 20) - z1) + (852698183 / 6514522267) * (z3 + (9 / 20)) + (422 / 4223) * e2_BiBo + (1536670 / 31169963) * e2_LiLo + (18440040 / 286196933) * e2_BiLo + (261233900 / 6514522267) * e2_TiLi + (160200 / 2833633) * e2_RiBi + (356 / 4223) * e2_BoCBR + (16910 / 257603) * e2_RiCBR := by positivity
    linarith only [h0, hpos]
  have b2_b2_hi : b2 ≤ (1 / 2) := by
    have h0 : (1 / 2) - b2 = (29213207473 / 1073029190640) + (7129 / 11748) * u0 + (691513 / 2455332) * w0 + (60 / 89) * a2 + (18877 / 11748) * a3 + (963767 / 2455332) * (z3 + (9 / 20)) + (10 / 89) * e2_BiBo + (9532885 / 128352774) * e2_LiLo + (188770 / 1944739) * e2_BiLo + (35645 / 613833) * e2_TiLi + (30710 / 1944739) * e2_LiBi := by dsimp only [e2_BiBo, e2_LiLo, e2_BiLo, e2_TiLi, e2_LiBi]; ring
    have hpos : 0 ≤ (29213207473 / 1073029190640) + (7129 / 11748) * u0 + (691513 / 2455332) * w0 + (60 / 89) * a2 + (18877 / 11748) * a3 + (963767 / 2455332) * (z3 + (9 / 20)) + (10 / 89) * e2_BiBo + (9532885 / 128352774) * e2_LiLo + (188770 / 1944739) * e2_BiLo + (35645 / 613833) * e2_TiLi + (30710 / 1944739) * e2_LiBi := by positivity
    linarith only [h0, hpos]
  exact ⟨b2_a2_hi, b2_b2_hi⟩

private lemma center_tb_iter2_7 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (hz3_lo' : 0 ≤ z3 + (9 / 20))
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_RiRo : 0 ≤ (((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))))
    (hs_BiBo : 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_LiLo : 0 ≤ (((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))))
    (hs_TiRo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))))
    (hs_BiLo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))))
    (hs_RiBi : 0 ≤ (((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_TiRi : 0 ≤ ((0 + (31 / 20)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_LiCTL : 0 ≤ ((4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_RiCBR : 0 ≤ ((4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_TiLi : 0 ≤ (((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20)))) :
    v3 ≤ (7 / 10) ∧ a3 ≤ (1 / 4) := by
  set e2_ToTi : ℝ := ((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_ToTi : 0 ≤ e2_ToTi := hs_ToTi
  set e2_RiRo : ℝ := ((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_RiRo : 0 ≤ e2_RiRo := hs_RiRo
  set e2_BiBo : ℝ := ((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_BiBo : 0 ≤ e2_BiBo := hs_BiBo
  set e2_LiLo : ℝ := ((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_LiLo : 0 ≤ e2_LiLo := hs_LiLo
  set e2_TiRo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_TiRo : 0 ≤ e2_TiRo := hs_TiRo
  set e2_BiLo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_BiLo : 0 ≤ e2_BiLo := hs_BiLo
  set e2_RiBi : ℝ := ((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_RiBi : 0 ≤ e2_RiBi := hs_RiBi
  set e2_TiRi : ℝ := (0 + (31 / 20)) * (v1 + u0) + ((26 / 5) + (129 / 20)) * (6 - w0 - z1) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))
  have s2_TiRi : 0 ≤ e2_TiRi := hs_TiRi
  set e2_ToCTL : ℝ := (5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_ToCTL : 0 ≤ e2_ToCTL := hs_ToCTL
  set e2_LiCTL : ℝ := (4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_LiCTL : 0 ≤ e2_LiCTL := hs_LiCTL
  set e2_BoCBR : ℝ := (5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_BoCBR : 0 ≤ e2_BoCBR := hs_BoCBR
  set e2_RiCBR : ℝ := (4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_RiCBR : 0 ≤ e2_RiCBR := hs_RiCBR
  set e2_TiLi : ℝ := ((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_TiLi : 0 ≤ e2_TiLi := hs_TiLi
  have b2_v3_hi : v3 ≤ (7 / 10) := by
    have h0 : (7 / 10) - v3 = (5314842577704052899397 / 426202749736236072013200) + (127204930702630 / 182630655380249) * a0 + (1090700746174237 / 1095783932281494) * a1 + (250709195461733063 / 487623849865264830) * w2 + (35150211586802081 / 97524769973052966) * a2 + (1367805113120947 / 913153276901245) * a3 + (162590053220452 / 913153276901245) * (z3 + (9 / 20)) + (12711456489820 / 182630655380249) * e2_ToTi + (550803876817989685 / 11971987352141462697) * e2_RiRo + (1756262051815117 / 48762384986526483) * e2_BiBo + (12644576122394 / 182630655380249) * e2_LiLo + (239954164158332140 / 3990662450713820899) * e2_TiRo + (16525584635208 / 182630655380249) * e2_BiLo + (30872743690910 / 547891966140747) * e2_RiBi + (39036882880237220 / 3990662450713820899) * e2_TiRi + (10723408792360 / 182630655380249) * e2_ToCTL + (8350195371100 / 182630655380249) * e2_LiCTL + (16647033666494 / 547891966140747) * e2_BoCBR + (12962854084565 / 547891966140747) * e2_RiCBR := by dsimp only [e2_ToTi, e2_RiRo, e2_BiBo, e2_LiLo, e2_TiRo, e2_BiLo, e2_RiBi, e2_TiRi, e2_ToCTL, e2_LiCTL, e2_BoCBR, e2_RiCBR]; ring
    have hpos : 0 ≤ (5314842577704052899397 / 426202749736236072013200) + (127204930702630 / 182630655380249) * a0 + (1090700746174237 / 1095783932281494) * a1 + (250709195461733063 / 487623849865264830) * w2 + (35150211586802081 / 97524769973052966) * a2 + (1367805113120947 / 913153276901245) * a3 + (162590053220452 / 913153276901245) * (z3 + (9 / 20)) + (12711456489820 / 182630655380249) * e2_ToTi + (550803876817989685 / 11971987352141462697) * e2_RiRo + (1756262051815117 / 48762384986526483) * e2_BiBo + (12644576122394 / 182630655380249) * e2_LiLo + (239954164158332140 / 3990662450713820899) * e2_TiRo + (16525584635208 / 182630655380249) * e2_BiLo + (30872743690910 / 547891966140747) * e2_RiBi + (39036882880237220 / 3990662450713820899) * e2_TiRi + (10723408792360 / 182630655380249) * e2_ToCTL + (8350195371100 / 182630655380249) * e2_LiCTL + (16647033666494 / 547891966140747) * e2_BoCBR + (12962854084565 / 547891966140747) * e2_RiCBR := by positivity
    linarith only [h0, hpos]
  have b2_a3_hi : a3 ≤ (1 / 4) := by
    have h0 : (1 / 4) - a3 = (4516895384998011 / 543239572063326875) + (146488113841121 / 519846480443375) * u0 + (256204849312261 / 1075721924877875) * w0 + (4353492594 / 23790512125) * a1 + (1857504311454 / 5146994855875) * a2 + (237609375665706 / 488964511308125) * b2 + (560449 / 4566859) * (z3 + (9 / 20)) + (8706985188 / 1029398971175) * e2_RiRo + (26799960 / 462651223) * e2_BiBo + (1010 / 21851) * e2_LiLo + (1149322044816 / 103969296088675) * e2_TiRo + (1320 / 21851) * e2_BiLo + (171700 / 4566859) * e2_TiLi + (4053720 / 462651223) * e2_RiBi + (8852513736 / 3154609750375) * e2_BoCBR + (72561588 / 33206418425) * e2_RiCBR := by dsimp only [e2_RiRo, e2_BiBo, e2_LiLo, e2_TiRo, e2_BiLo, e2_TiLi, e2_RiBi, e2_BoCBR, e2_RiCBR]; ring
    have hpos : 0 ≤ (4516895384998011 / 543239572063326875) + (146488113841121 / 519846480443375) * u0 + (256204849312261 / 1075721924877875) * w0 + (4353492594 / 23790512125) * a1 + (1857504311454 / 5146994855875) * a2 + (237609375665706 / 488964511308125) * b2 + (560449 / 4566859) * (z3 + (9 / 20)) + (8706985188 / 1029398971175) * e2_RiRo + (26799960 / 462651223) * e2_BiBo + (1010 / 21851) * e2_LiLo + (1149322044816 / 103969296088675) * e2_TiRo + (1320 / 21851) * e2_BiLo + (171700 / 4566859) * e2_TiLi + (4053720 / 462651223) * e2_RiBi + (8852513736 / 3154609750375) * e2_BoCBR + (72561588 / 33206418425) * e2_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b2_v3_hi, b2_a3_hi⟩

private lemma center_tb_iter2_8 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (hz3_lo' : 0 ≤ z3 + (9 / 20))
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_RiRo : 0 ≤ (((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))))
    (hs_BiBo : 0 ≤ (((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))))
    (hs_TiRo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))))
    (hs_BiLo : 0 ≤ (((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))))
    (hs_TiLi : 0 ≤ (((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))))
    (hs_LiBi : 0 ≤ ((0 + (31 / 20)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_LiCTL : 0 ≤ ((4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))))
    (hs_RiCBR : 0 ≤ ((4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_LiLo : 0 ≤ (((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5)))) :
    c3 ≤ (1 / 2) ∧ -(2 / 5) ≤ c3 := by
  set e2_ToTi : ℝ := ((39 / 10) + 5) * (5 - u0 - b0) + ((9 / 4) + (15 / 4)) * (3 - a0 + w0) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_ToTi : 0 ≤ e2_ToTi := hs_ToTi
  set e2_RiRo : ℝ := ((7 / 2) + 5) * (5 - a1 - v1) + ((12 / 5) + (21 / 5)) * (3 + c1 - z1) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_RiRo : 0 ≤ e2_RiRo := hs_RiRo
  set e2_BiBo : ℝ := ((39 / 10) + 5) * (5 - u2 - b2) + ((9 / 4) + (15 / 4)) * (3 + w2 - a2) - (34 + (39 / 10) * 5 + (9 / 4) * (15 / 4))
  have s2_BiBo : 0 ≤ e2_BiBo := hs_BiBo
  set e2_TiRo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u0 - a1) + ((3 / 2) + (71 / 20)) * (3 - w0 - c1) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_TiRo : 0 ≤ e2_TiRo := hs_TiRo
  set e2_BiLo : ℝ := ((9 / 2) + (111 / 20)) * (5 + u2 - a3) + ((3 / 2) + (71 / 20)) * (3 - c3 - w2) - (34 + (9 / 2) * (111 / 20) + (3 / 2) * (71 / 20))
  have s2_BiLo : 0 ≤ e2_BiLo := hs_BiLo
  set e2_TiLi : ℝ := ((89 / 20) + 6) * (5 + v3 - u0) + ((9 / 5) + (61 / 20)) * (3 + z3 - w0) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_TiLi : 0 ≤ e2_TiLi := hs_TiLi
  set e2_RiBi : ℝ := ((89 / 20) + 6) * (5 + v1 - u2) + ((9 / 5) + (61 / 20)) * (3 + z1 - w2) - (34 + (89 / 20) * 6 + (9 / 5) * (61 / 20))
  have s2_RiBi : 0 ≤ e2_RiBi := hs_RiBi
  set e2_LiBi : ℝ := (0 + (31 / 20)) * (u2 + v3) + ((26 / 5) + (129 / 20)) * (6 - z3 - w2) - (34 + 0 * (31 / 20) + (26 / 5) * (129 / 20))
  have s2_LiBi : 0 ≤ e2_LiBi := hs_LiBi
  set e2_ToCTL : ℝ := (5 + (111 / 20)) * (5 + b0) + (1 + (15 / 4)) * (3 - a0 - dTL) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_ToCTL : 0 ≤ e2_ToCTL := hs_ToCTL
  set e2_LiCTL : ℝ := (4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_LiCTL : 0 ≤ e2_LiCTL := hs_LiCTL
  set e2_BoCBR : ℝ := (5 + (111 / 20)) * (5 + b2) + (1 + (15 / 4)) * (3 + dBR - a2) - (34 + 5 * (111 / 20) + 1 * (15 / 4))
  have s2_BoCBR : 0 ≤ e2_BoCBR := hs_BoCBR
  set e2_RiCBR : ℝ := (4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_RiCBR : 0 ≤ e2_RiCBR := hs_RiCBR
  set e2_LiLo : ℝ := ((7 / 2) + 5) * (5 - v3 - a3) + ((12 / 5) + (21 / 5)) * (3 + c3 - z3) - (34 + (7 / 2) * 5 + (12 / 5) * (21 / 5))
  have s2_LiLo : 0 ≤ e2_LiLo := hs_LiLo
  have b2_c3_hi : c3 ≤ (1 / 2) := by
    have h0 : (1 / 2) - c3 = (14627355610544889131663 / 436594394668728057323260) + (244531649690858519616 / 1148932617549284361377) * a0 + (19619352456673588769964 / 109148598667182014330815) * b0 + (582241553499048706553 / 1148932617549284361377) * a1 + (1393464267240142880993 / 1148932617549284361377) * a2 + (181437021729467826225207 / 109148598667182014330815) * b2 + (201 / 101) * a3 + (33727459408688011560 / 1148932617549284361377) * e2_ToTi + (266459911902910030 / 11375570470784993677) * e2_RiRo + (225175459207737615020 / 1148932617549284361377) * e2_BiBo + (35172708371184123960 / 1148932617549284361377) * e2_TiRo + (20 / 101) * e2_BiLo + (5101562717040874920 / 1148932617549284361377) * e2_TiLi + (276024630561932500 / 11375570470784993677) * e2_RiBi + (5743302353337226920 / 1148932617549284361377) * e2_LiBi + (168667572954921801024 / 21829719733436402866163) * e2_ToCTL + (6912605448972204960 / 1148932617549284361377) * e2_LiCTL + (1679663841335334292 / 216135838944914879863) * e2_BoCBR + (68838682021939930 / 11375570470784993677) * e2_RiCBR := by dsimp only [e2_ToTi, e2_RiRo, e2_BiBo, e2_TiRo, e2_BiLo, e2_TiLi, e2_RiBi, e2_LiBi, e2_ToCTL, e2_LiCTL, e2_BoCBR, e2_RiCBR]; ring
    have hpos : 0 ≤ (14627355610544889131663 / 436594394668728057323260) + (244531649690858519616 / 1148932617549284361377) * a0 + (19619352456673588769964 / 109148598667182014330815) * b0 + (582241553499048706553 / 1148932617549284361377) * a1 + (1393464267240142880993 / 1148932617549284361377) * a2 + (181437021729467826225207 / 109148598667182014330815) * b2 + (201 / 101) * a3 + (33727459408688011560 / 1148932617549284361377) * e2_ToTi + (266459911902910030 / 11375570470784993677) * e2_RiRo + (225175459207737615020 / 1148932617549284361377) * e2_BiBo + (35172708371184123960 / 1148932617549284361377) * e2_TiRo + (20 / 101) * e2_BiLo + (5101562717040874920 / 1148932617549284361377) * e2_TiLi + (276024630561932500 / 11375570470784993677) * e2_RiBi + (5743302353337226920 / 1148932617549284361377) * e2_LiBi + (168667572954921801024 / 21829719733436402866163) * e2_ToCTL + (6912605448972204960 / 1148932617549284361377) * e2_LiCTL + (1679663841335334292 / 216135838944914879863) * e2_BoCBR + (68838682021939930 / 11375570470784993677) * e2_RiCBR := by positivity
    linarith only [h0, hpos]
  have b2_c3_lo : -(2 / 5) ≤ c3 := by
    have h0 : c3 + (2 / 5) = (1915 / 55176) + (85 / 66) * u0 + (8245 / 13794) * w0 + (85 / 66) * a3 + (5549 / 13794) * (z3 + (9 / 20)) + (5 / 33) * e2_LiLo + (850 / 6897) * e2_TiLi := by dsimp only [e2_LiLo, e2_TiLi]; ring
    have hpos : 0 ≤ (1915 / 55176) + (85 / 66) * u0 + (8245 / 13794) * w0 + (85 / 66) * a3 + (5549 / 13794) * (z3 + (9 / 20)) + (5 / 33) * e2_LiLo + (850 / 6897) * e2_TiLi := by positivity
    linarith only [h0, hpos]
  exact ⟨b2_c3_hi, b2_c3_lo⟩

private lemma center_tb_iter2_9 {v1 z1 v3 z3 dTL dBR : ℝ}
    (hv1_lo : 0 ≤ v1)
    (hz1_hi' : 0 ≤ (1 / 20) - z1)
    (hv3_lo : 0 ≤ v3)
    (hz3_hi' : 0 ≤ (1 / 20) - z3)
    (hs_LiCTL : 0 ≤ ((4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))))
    (hs_RiCBR : 0 ≤ ((4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10)))) :
    -(7 / 20) ≤ dTL ∧ dBR ≤ (7 / 20) := by
  set e2_LiCTL : ℝ := (4 + 5) * (5 - v3) + ((9 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_LiCTL : 0 ≤ e2_LiCTL := hs_LiCTL
  set e2_RiCBR : ℝ := (4 + 5) * (5 - v1) + ((9 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + 4 * 5 + (9 / 5) * (43 / 10))
  have s2_RiCBR : 0 ≤ e2_RiCBR := hs_RiCBR
  have b2_dTL_lo : -(7 / 20) ≤ dTL := by
    have h0 : dTL + (7 / 20) = (27 / 610) + (90 / 61) * v3 + ((1 / 20) - z3) + (10 / 61) * e2_LiCTL := by dsimp only [e2_LiCTL]; ring
    have hpos : 0 ≤ (27 / 610) + (90 / 61) * v3 + ((1 / 20) - z3) + (10 / 61) * e2_LiCTL := by positivity
    linarith only [h0, hpos]
  have b2_dBR_hi : dBR ≤ (7 / 20) := by
    have h0 : (7 / 20) - dBR = (27 / 610) + (90 / 61) * v1 + ((1 / 20) - z1) + (10 / 61) * e2_RiCBR := by dsimp only [e2_RiCBR]; ring
    have hpos : 0 ≤ (27 / 610) + (90 / 61) * v1 + ((1 / 20) - z1) + (10 / 61) * e2_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b2_dTL_lo, b2_dBR_hi⟩

private lemma center_tb_sec3_a {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 : ℝ}
    (ha0_lo : 0 ≤ a0)
    (b2_a0_hi : a0 ≤ (11 / 20))
    (hb0_lo : 0 ≤ b0)
    (b2_b0_hi : b0 ≤ (1 / 2))
    (hu0_lo : 0 ≤ u0)
    (b2_u0_hi : u0 ≤ (7 / 20))
    (hw0_lo : 0 ≤ w0)
    (b2_w0_hi : w0 ≤ (7 / 10))
    (hv1_lo : 0 ≤ v1)
    (b2_v1_hi : v1 ≤ (7 / 10))
    (hz1_lo : -(9 / 20) ≤ z1)
    (hz1_hi : z1 ≤ 1 / 20)
    (ha1_lo : 0 ≤ a1)
    (b2_a1_hi : a1 ≤ (1 / 4))
    (b2_c1_hi : c1 ≤ (1 / 2))
    (b2_c1_lo : -(2 / 5) ≤ c1)
    (hu2_lo : 0 ≤ u2)
    (b2_u2_hi : u2 ≤ (7 / 20))
    (hw2_lo : 0 ≤ w2)
    (b2_w2_hi : w2 ≤ (7 / 10))
    (ha2_lo : 0 ≤ a2)
    (b2_a2_hi : a2 ≤ (11 / 20))
    (hb2_lo : 0 ≤ b2)
    (b2_b2_hi : b2 ≤ (1 / 2))
    (hv3_lo : 0 ≤ v3)
    (b2_v3_hi : v3 ≤ (7 / 10))
    (hz3_lo : -(9 / 20) ≤ z3)
    (hz3_hi : z3 ≤ 1 / 20)
    (ha3_lo : 0 ≤ a3)
    (b2_a3_hi : a3 ≤ (1 / 4))
    (b2_c3_hi : c3 ≤ (1 / 2))
    (b2_c3_lo : -(2 / 5) ≤ c3)
    (qToTi : 34 ≤ (5 - u0 - b0) ^ 2 + (3 - a0 + w0) ^ 2)
    (qRiRo : 34 ≤ (5 - a1 - v1) ^ 2 + (3 + c1 - z1) ^ 2)
    (qBiBo : 34 ≤ (5 - u2 - b2) ^ 2 + (3 + w2 - a2) ^ 2)
    (qLiLo : 34 ≤ (5 - v3 - a3) ^ 2 + (3 + c3 - z3) ^ 2)
    (qTiRo : 34 ≤ (5 + u0 - a1) ^ 2 + (3 - w0 - c1) ^ 2)
    (qBiLo : 34 ≤ (5 + u2 - a3) ^ 2 + (3 - c3 - w2) ^ 2) :
    0 ≤ (((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))) ∧ 0 ≤ (((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))) ∧ 0 ≤ (((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))) ∧ 0 ≤ (((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))) ∧ 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))) ∧ 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))) := by
  have s3_ToTi : 0 ≤ (((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))) :=
    circle_secant_nonneg (x := 5 - u0 - b0) (y := 3 - a0 + w0)
    (xlo := (83 / 20)) (xhi := 5) (ylo := (49 / 20)) (yhi := (37 / 10))
    (by linarith only [ha0_lo, b2_a0_hi, hb0_lo, b2_b0_hi, hu0_lo, b2_u0_hi, hw0_lo, b2_w0_hi]) (by linarith only [ha0_lo, b2_a0_hi, hb0_lo, b2_b0_hi, hu0_lo, b2_u0_hi, hw0_lo, b2_w0_hi]) (by linarith only [ha0_lo, b2_a0_hi, hb0_lo, b2_b0_hi, hu0_lo, b2_u0_hi, hw0_lo, b2_w0_hi]) (by linarith only [ha0_lo, b2_a0_hi, hb0_lo, b2_b0_hi, hu0_lo, b2_u0_hi, hw0_lo, b2_w0_hi]) qToTi
  have s3_RiRo : 0 ≤ (((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))) :=
    circle_secant_nonneg (x := 5 - a1 - v1) (y := 3 + c1 - z1)
    (xlo := (81 / 20)) (xhi := 5) (ylo := (51 / 20)) (yhi := (79 / 20))
    (by linarith only [ha1_lo, b2_a1_hi, hv1_lo, b2_v1_hi, b2_c1_hi, b2_c1_lo, hz1_lo, hz1_hi]) (by linarith only [ha1_lo, b2_a1_hi, hv1_lo, b2_v1_hi, b2_c1_hi, b2_c1_lo, hz1_lo, hz1_hi]) (by linarith only [ha1_lo, b2_a1_hi, hv1_lo, b2_v1_hi, b2_c1_hi, b2_c1_lo, hz1_lo, hz1_hi]) (by linarith only [ha1_lo, b2_a1_hi, hv1_lo, b2_v1_hi, b2_c1_hi, b2_c1_lo, hz1_lo, hz1_hi]) qRiRo
  have s3_BiBo : 0 ≤ (((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))) :=
    circle_secant_nonneg (x := 5 - u2 - b2) (y := 3 + w2 - a2)
    (xlo := (83 / 20)) (xhi := 5) (ylo := (49 / 20)) (yhi := (37 / 10))
    (by linarith only [hu2_lo, b2_u2_hi, hb2_lo, b2_b2_hi, hw2_lo, b2_w2_hi, ha2_lo, b2_a2_hi]) (by linarith only [hu2_lo, b2_u2_hi, hb2_lo, b2_b2_hi, hw2_lo, b2_w2_hi, ha2_lo, b2_a2_hi]) (by linarith only [hu2_lo, b2_u2_hi, hb2_lo, b2_b2_hi, hw2_lo, b2_w2_hi, ha2_lo, b2_a2_hi]) (by linarith only [hu2_lo, b2_u2_hi, hb2_lo, b2_b2_hi, hw2_lo, b2_w2_hi, ha2_lo, b2_a2_hi]) qBiBo
  have s3_LiLo : 0 ≤ (((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))) :=
    circle_secant_nonneg (x := 5 - v3 - a3) (y := 3 + c3 - z3)
    (xlo := (81 / 20)) (xhi := 5) (ylo := (51 / 20)) (yhi := (79 / 20))
    (by linarith only [hv3_lo, b2_v3_hi, ha3_lo, b2_a3_hi, b2_c3_hi, b2_c3_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b2_v3_hi, ha3_lo, b2_a3_hi, b2_c3_hi, b2_c3_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b2_v3_hi, ha3_lo, b2_a3_hi, b2_c3_hi, b2_c3_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b2_v3_hi, ha3_lo, b2_a3_hi, b2_c3_hi, b2_c3_lo, hz3_lo, hz3_hi]) qLiLo
  have s3_TiRo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))) :=
    circle_secant_nonneg (x := 5 + u0 - a1) (y := 3 - w0 - c1)
    (xlo := (19 / 4)) (xhi := (107 / 20)) (ylo := (9 / 5)) (yhi := (17 / 5))
    (by linarith only [hu0_lo, b2_u0_hi, ha1_lo, b2_a1_hi, hw0_lo, b2_w0_hi, b2_c1_hi, b2_c1_lo]) (by linarith only [hu0_lo, b2_u0_hi, ha1_lo, b2_a1_hi, hw0_lo, b2_w0_hi, b2_c1_hi, b2_c1_lo]) (by linarith only [hu0_lo, b2_u0_hi, ha1_lo, b2_a1_hi, hw0_lo, b2_w0_hi, b2_c1_hi, b2_c1_lo]) (by linarith only [hu0_lo, b2_u0_hi, ha1_lo, b2_a1_hi, hw0_lo, b2_w0_hi, b2_c1_hi, b2_c1_lo]) qTiRo
  have s3_BiLo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))) :=
    circle_secant_nonneg (x := 5 + u2 - a3) (y := 3 - c3 - w2)
    (xlo := (19 / 4)) (xhi := (107 / 20)) (ylo := (9 / 5)) (yhi := (17 / 5))
    (by linarith only [hu2_lo, b2_u2_hi, ha3_lo, b2_a3_hi, b2_c3_hi, b2_c3_lo, hw2_lo, b2_w2_hi]) (by linarith only [hu2_lo, b2_u2_hi, ha3_lo, b2_a3_hi, b2_c3_hi, b2_c3_lo, hw2_lo, b2_w2_hi]) (by linarith only [hu2_lo, b2_u2_hi, ha3_lo, b2_a3_hi, b2_c3_hi, b2_c3_lo, hw2_lo, b2_w2_hi]) (by linarith only [hu2_lo, b2_u2_hi, ha3_lo, b2_a3_hi, b2_c3_hi, b2_c3_lo, hw2_lo, b2_w2_hi]) qBiLo
  exact ⟨s3_ToTi, s3_RiRo, s3_BiBo, s3_LiLo, s3_TiRo, s3_BiLo⟩

private lemma center_tb_sec3_b {a0 b0 u0 w0 v1 z1 u2 w2 a2 b2 v3 z3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (b2_a0_hi : a0 ≤ (11 / 20))
    (hb0_lo : 0 ≤ b0)
    (b2_b0_hi : b0 ≤ (1 / 2))
    (hu0_lo : 0 ≤ u0)
    (b2_u0_hi : u0 ≤ (7 / 20))
    (hw0_lo : 0 ≤ w0)
    (b2_w0_hi : w0 ≤ (7 / 10))
    (hv1_lo : 0 ≤ v1)
    (b2_v1_hi : v1 ≤ (7 / 10))
    (hz1_lo : -(9 / 20) ≤ z1)
    (hz1_hi : z1 ≤ 1 / 20)
    (hu2_lo : 0 ≤ u2)
    (b2_u2_hi : u2 ≤ (7 / 20))
    (hw2_lo : 0 ≤ w2)
    (b2_w2_hi : w2 ≤ (7 / 10))
    (ha2_lo : 0 ≤ a2)
    (b2_a2_hi : a2 ≤ (11 / 20))
    (hb2_lo : 0 ≤ b2)
    (b2_b2_hi : b2 ≤ (1 / 2))
    (hv3_lo : 0 ≤ v3)
    (b2_v3_hi : v3 ≤ (7 / 10))
    (hz3_lo : -(9 / 20) ≤ z3)
    (hz3_hi : z3 ≤ 1 / 20)
    (hdTL_hi : dTL ≤ 5 / 4)
    (b2_dTL_lo : -(7 / 20) ≤ dTL)
    (hdBR_lo : -(5 / 4) ≤ dBR)
    (b2_dBR_hi : dBR ≤ (7 / 20))
    (qTiLi : 34 ≤ (5 + v3 - u0) ^ 2 + (3 + z3 - w0) ^ 2)
    (qRiBi : 34 ≤ (5 + v1 - u2) ^ 2 + (3 + z1 - w2) ^ 2)
    (qToCTL : 34 ≤ (5 + b0) ^ 2 + (3 - a0 - dTL) ^ 2)
    (qLiCTL : 34 ≤ (5 - v3) ^ 2 + (3 + dTL + z3) ^ 2)
    (qBoCBR : 34 ≤ (5 + b2) ^ 2 + (3 + dBR - a2) ^ 2)
    (qRiCBR : 34 ≤ (5 - v1) ^ 2 + (3 + z1 - dBR) ^ 2) :
    0 ≤ (((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))) ∧ 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))) ∧ 0 ≤ ((5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))) ∧ 0 ≤ (((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))) ∧ 0 ≤ ((5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))) ∧ 0 ≤ (((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))) := by
  have s3_TiLi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))) :=
    circle_secant_nonneg (x := 5 + v3 - u0) (y := 3 + z3 - w0)
    (xlo := (93 / 20)) (xhi := (57 / 10)) (ylo := (37 / 20)) (yhi := (61 / 20))
    (by linarith only [hv3_lo, b2_v3_hi, hu0_lo, b2_u0_hi, hz3_lo, hz3_hi, hw0_lo, b2_w0_hi]) (by linarith only [hv3_lo, b2_v3_hi, hu0_lo, b2_u0_hi, hz3_lo, hz3_hi, hw0_lo, b2_w0_hi]) (by linarith only [hv3_lo, b2_v3_hi, hu0_lo, b2_u0_hi, hz3_lo, hz3_hi, hw0_lo, b2_w0_hi]) (by linarith only [hv3_lo, b2_v3_hi, hu0_lo, b2_u0_hi, hz3_lo, hz3_hi, hw0_lo, b2_w0_hi]) qTiLi
  have s3_RiBi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))) :=
    circle_secant_nonneg (x := 5 + v1 - u2) (y := 3 + z1 - w2)
    (xlo := (93 / 20)) (xhi := (57 / 10)) (ylo := (37 / 20)) (yhi := (61 / 20))
    (by linarith only [hv1_lo, b2_v1_hi, hu2_lo, b2_u2_hi, hz1_lo, hz1_hi, hw2_lo, b2_w2_hi]) (by linarith only [hv1_lo, b2_v1_hi, hu2_lo, b2_u2_hi, hz1_lo, hz1_hi, hw2_lo, b2_w2_hi]) (by linarith only [hv1_lo, b2_v1_hi, hu2_lo, b2_u2_hi, hz1_lo, hz1_hi, hw2_lo, b2_w2_hi]) (by linarith only [hv1_lo, b2_v1_hi, hu2_lo, b2_u2_hi, hz1_lo, hz1_hi, hw2_lo, b2_w2_hi]) qRiBi
  have s3_ToCTL : 0 ≤ ((5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))) :=
    circle_secant_nonneg (x := 5 + b0) (y := 3 - a0 - dTL)
    (xlo := 5) (xhi := (11 / 2)) (ylo := (6 / 5)) (yhi := (67 / 20))
    (by linarith only [hb0_lo, b2_b0_hi, ha0_lo, b2_a0_hi, hdTL_hi, b2_dTL_lo]) (by linarith only [hb0_lo, b2_b0_hi, ha0_lo, b2_a0_hi, hdTL_hi, b2_dTL_lo]) (by linarith only [hb0_lo, b2_b0_hi, ha0_lo, b2_a0_hi, hdTL_hi, b2_dTL_lo]) (by linarith only [hb0_lo, b2_b0_hi, ha0_lo, b2_a0_hi, hdTL_hi, b2_dTL_lo]) qToCTL
  have s3_LiCTL : 0 ≤ (((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))) :=
    circle_secant_nonneg (x := 5 - v3) (y := 3 + dTL + z3)
    (xlo := (43 / 10)) (xhi := 5) (ylo := (11 / 5)) (yhi := (43 / 10))
    (by linarith only [hv3_lo, b2_v3_hi, hdTL_hi, b2_dTL_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b2_v3_hi, hdTL_hi, b2_dTL_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b2_v3_hi, hdTL_hi, b2_dTL_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b2_v3_hi, hdTL_hi, b2_dTL_lo, hz3_lo, hz3_hi]) qLiCTL
  have s3_BoCBR : 0 ≤ ((5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))) :=
    circle_secant_nonneg (x := 5 + b2) (y := 3 + dBR - a2)
    (xlo := 5) (xhi := (11 / 2)) (ylo := (6 / 5)) (yhi := (67 / 20))
    (by linarith only [hb2_lo, b2_b2_hi, ha2_lo, b2_a2_hi, hdBR_lo, b2_dBR_hi]) (by linarith only [hb2_lo, b2_b2_hi, ha2_lo, b2_a2_hi, hdBR_lo, b2_dBR_hi]) (by linarith only [hb2_lo, b2_b2_hi, ha2_lo, b2_a2_hi, hdBR_lo, b2_dBR_hi]) (by linarith only [hb2_lo, b2_b2_hi, ha2_lo, b2_a2_hi, hdBR_lo, b2_dBR_hi]) qBoCBR
  have s3_RiCBR : 0 ≤ (((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))) :=
    circle_secant_nonneg (x := 5 - v1) (y := 3 + z1 - dBR)
    (xlo := (43 / 10)) (xhi := 5) (ylo := (11 / 5)) (yhi := (43 / 10))
    (by linarith only [hv1_lo, b2_v1_hi, hz1_lo, hz1_hi, hdBR_lo, b2_dBR_hi]) (by linarith only [hv1_lo, b2_v1_hi, hz1_lo, hz1_hi, hdBR_lo, b2_dBR_hi]) (by linarith only [hv1_lo, b2_v1_hi, hz1_lo, hz1_hi, hdBR_lo, b2_dBR_hi]) (by linarith only [hv1_lo, b2_v1_hi, hz1_lo, hz1_hi, hdBR_lo, b2_dBR_hi]) qRiCBR
  exact ⟨s3_TiLi, s3_RiBi, s3_ToCTL, s3_LiCTL, s3_BoCBR, s3_RiCBR⟩

private lemma center_tb_iter3_1 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hz3_hi' : 0 ≤ (1 / 20) - z3)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_RiRo : 0 ≤ (((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_BiBo : 0 ≤ (((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_LiLo : 0 ≤ (((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_TiRo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_BiLo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_TiLi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_LiCTL : 0 ≤ (((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_RiCBR : 0 ≤ (((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10)))) :
    a0 ≤ (7 / 20) ∧ b0 ≤ (3 / 10) := by
  set e3_ToTi : ℝ := ((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_ToTi : 0 ≤ e3_ToTi := hs_ToTi
  set e3_RiRo : ℝ := ((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_RiRo : 0 ≤ e3_RiRo := hs_RiRo
  set e3_BiBo : ℝ := ((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_BiBo : 0 ≤ e3_BiBo := hs_BiBo
  set e3_LiLo : ℝ := ((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_LiLo : 0 ≤ e3_LiLo := hs_LiLo
  set e3_TiRo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_TiRo : 0 ≤ e3_TiRo := hs_TiRo
  set e3_BiLo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_BiLo : 0 ≤ e3_BiLo := hs_BiLo
  set e3_TiLi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_TiLi : 0 ≤ e3_TiLi := hs_TiLi
  set e3_RiBi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_RiBi : 0 ≤ e3_RiBi := hs_RiBi
  set e3_ToCTL : ℝ := (5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_ToCTL : 0 ≤ e3_ToCTL := hs_ToCTL
  set e3_LiCTL : ℝ := ((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_LiCTL : 0 ≤ e3_LiCTL := hs_LiCTL
  set e3_BoCBR : ℝ := (5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_BoCBR : 0 ≤ e3_BoCBR := hs_BoCBR
  set e3_RiCBR : ℝ := ((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_RiCBR : 0 ≤ e3_RiCBR := hs_RiCBR
  have b3_a0_hi : a0 ≤ (7 / 20) := by
    have h0 : (7 / 20) - a0 = (913960416491623 / 21829595424148610) + (49611540831687 / 35786222006801) * u0 + (408649525506 / 619138789045) * a1 + (686816918038712 / 2182959542414861) * w2 + (110716275952 / 1079070460907) * a2 + (452758996836 / 619138789045) * a3 + (20855140952873 / 35786222006801) * ((1 / 20) - z3) + (200 / 2023) * e3_ToTi + (1089732068016 / 35786222006801) * e3_RiRo + (22143255190400 / 2182959542414861) * e3_BiBo + (1207357324896 / 35786222006801) * e3_LiLo + (1362165085020 / 35786222006801) * e3_TiRo + (1509196656120 / 35786222006801) * e3_BiLo + (2994907667940 / 35786222006801) * e3_TiLi + (1151825888720 / 35786222006801) * e3_RiBi + (1220 / 14161) * e3_ToCTL + (122 / 2023) * e3_LiCTL + (2214325519040 / 250503554047607) * e3_BoCBR + (221432551904 / 35786222006801) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (913960416491623 / 21829595424148610) + (49611540831687 / 35786222006801) * u0 + (408649525506 / 619138789045) * a1 + (686816918038712 / 2182959542414861) * w2 + (110716275952 / 1079070460907) * a2 + (452758996836 / 619138789045) * a3 + (20855140952873 / 35786222006801) * ((1 / 20) - z3) + (200 / 2023) * e3_ToTi + (1089732068016 / 35786222006801) * e3_RiRo + (22143255190400 / 2182959542414861) * e3_BiBo + (1207357324896 / 35786222006801) * e3_LiLo + (1362165085020 / 35786222006801) * e3_TiRo + (1509196656120 / 35786222006801) * e3_BiLo + (2994907667940 / 35786222006801) * e3_TiLi + (1151825888720 / 35786222006801) * e3_RiBi + (1220 / 14161) * e3_ToCTL + (122 / 2023) * e3_LiCTL + (2214325519040 / 250503554047607) * e3_BoCBR + (221432551904 / 35786222006801) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  have b3_b0_hi : b0 ≤ (3 / 10) := by
    have h0 : (3 / 10) - b0 = (7945636350053637 / 210972485115779680) + (2078627083 / 2873326241) * a0 + (11966770101 / 5746652482) * a1 + (99577871722037 / 86464133244172) * u2 + (1581140433535507 / 3955734095920869) * w2 + (1280524179274340 / 3955734095920869) * a2 + (18960735987 / 57466524820) * a3 + (985784020 / 8619978723) * e3_ToTi + (276050060 / 2873326241) * e3_RiRo + (126596557516000 / 3955734095920869) * e3_BiBo + (43738722 / 2873326241) * e3_LiLo + (345062575 / 2873326241) * e3_TiRo + (109346805 / 5746652482) * e3_BiLo + (46230990 / 2873326241) * e3_TiLi + (6585174181300 / 64848099933129) * e3_RiBi + (88876680 / 20113283687) * e3_ToCTL + (8887668 / 2873326241) * e3_LiCTL + (12659655751600 / 453936699531903) * e3_BoCBR + (1265965575160 / 64848099933129) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (7945636350053637 / 210972485115779680) + (2078627083 / 2873326241) * a0 + (11966770101 / 5746652482) * a1 + (99577871722037 / 86464133244172) * u2 + (1581140433535507 / 3955734095920869) * w2 + (1280524179274340 / 3955734095920869) * a2 + (18960735987 / 57466524820) * a3 + (985784020 / 8619978723) * e3_ToTi + (276050060 / 2873326241) * e3_RiRo + (126596557516000 / 3955734095920869) * e3_BiBo + (43738722 / 2873326241) * e3_LiLo + (345062575 / 2873326241) * e3_TiRo + (109346805 / 5746652482) * e3_BiLo + (46230990 / 2873326241) * e3_TiLi + (6585174181300 / 64848099933129) * e3_RiBi + (88876680 / 20113283687) * e3_ToCTL + (8887668 / 2873326241) * e3_LiCTL + (12659655751600 / 453936699531903) * e3_BoCBR + (1265965575160 / 64848099933129) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b3_a0_hi, b3_b0_hi⟩

private lemma center_tb_iter3_2 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_RiRo : 0 ≤ (((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_BiBo : 0 ≤ (((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_LiLo : 0 ≤ (((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_TiRo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_BiLo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_TiLi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_LiCTL : 0 ≤ (((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_RiCBR : 0 ≤ (((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10)))) :
    u0 ≤ (1 / 5) ∧ w0 ≤ (9 / 20) := by
  set e3_ToTi : ℝ := ((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_ToTi : 0 ≤ e3_ToTi := hs_ToTi
  set e3_RiRo : ℝ := ((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_RiRo : 0 ≤ e3_RiRo := hs_RiRo
  set e3_BiBo : ℝ := ((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_BiBo : 0 ≤ e3_BiBo := hs_BiBo
  set e3_LiLo : ℝ := ((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_LiLo : 0 ≤ e3_LiLo := hs_LiLo
  set e3_TiRo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_TiRo : 0 ≤ e3_TiRo := hs_TiRo
  set e3_BiLo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_BiLo : 0 ≤ e3_BiLo := hs_BiLo
  set e3_TiLi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_TiLi : 0 ≤ e3_TiLi := hs_TiLi
  set e3_RiBi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_RiBi : 0 ≤ e3_RiBi := hs_RiBi
  set e3_ToCTL : ℝ := (5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_ToCTL : 0 ≤ e3_ToCTL := hs_ToCTL
  set e3_LiCTL : ℝ := ((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_LiCTL : 0 ≤ e3_LiCTL := hs_LiCTL
  set e3_BoCBR : ℝ := (5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_BoCBR : 0 ≤ e3_BoCBR := hs_BoCBR
  set e3_RiCBR : ℝ := ((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_RiCBR : 0 ≤ e3_RiCBR := hs_RiCBR
  have b3_u0_hi : u0 ≤ (1 / 5) := by
    have h0 : (1 / 5) - u0 = (494144359 / 13938680280) + (48117108 / 116155669) * a0 + (6324561734142028 / 18572639955952579) * b0 + (17544918870114723 / 92863199779762895) * a1 + (48117108 / 116155669) * a2 + (10635088389033156 / 18572639955952579) * b2 + (22146398821576458 / 18572639955952579) * a3 + (3094700671814960 / 55717919867857737) * e3_ToTi + (161890831558152 / 18572639955952579) * e3_RiRo + (1216232721923440 / 18572639955952579) * e3_BiBo + (1021748503878960 / 18572639955952579) * e3_LiLo + (202363539447690 / 18572639955952579) * e3_TiRo + (1277185629848700 / 18572639955952579) * e3_BiLo + (1079968565733200 / 18572639955952579) * e3_TiLi + (171115502982840 / 18572639955952579) * e3_RiBi + (2076183543262400 / 130008479691668053) * e3_ToCTL + (207618354326240 / 18572639955952579) * e3_LiCTL + (328960677710880 / 130008479691668053) * e3_BoCBR + (32896067771088 / 18572639955952579) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (494144359 / 13938680280) + (48117108 / 116155669) * a0 + (6324561734142028 / 18572639955952579) * b0 + (17544918870114723 / 92863199779762895) * a1 + (48117108 / 116155669) * a2 + (10635088389033156 / 18572639955952579) * b2 + (22146398821576458 / 18572639955952579) * a3 + (3094700671814960 / 55717919867857737) * e3_ToTi + (161890831558152 / 18572639955952579) * e3_RiRo + (1216232721923440 / 18572639955952579) * e3_BiBo + (1021748503878960 / 18572639955952579) * e3_LiLo + (202363539447690 / 18572639955952579) * e3_TiRo + (1277185629848700 / 18572639955952579) * e3_BiLo + (1079968565733200 / 18572639955952579) * e3_TiLi + (171115502982840 / 18572639955952579) * e3_RiBi + (2076183543262400 / 130008479691668053) * e3_ToCTL + (207618354326240 / 18572639955952579) * e3_LiCTL + (328960677710880 / 130008479691668053) * e3_BoCBR + (32896067771088 / 18572639955952579) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  have b3_w0_hi : w0 ≤ (9 / 20) := by
    have h0 : (9 / 20) - w0 = (159911699709021 / 3458565329766880) + (937025278 / 2873326241) * a0 + (66783429459 / 28733262410) * a1 + (24038921525445 / 86464133244172) * u2 + (20855140952873 / 21616033311043) * w2 + (7810133524564 / 21616033311043) * a2 + (120554277003 / 57466524820) * a3 + (92637200 / 2873326241) * e3_ToTi + (308112708 / 2873326241) * e3_RiRo + (772133813600 / 21616033311043) * e3_BiBo + (278095218 / 2873326241) * e3_LiLo + (385140885 / 2873326241) * e3_TiRo + (695238045 / 5746652482) * e3_BiLo + (293941310 / 2873326241) * e3_TiLi + (2450009549780 / 21616033311043) * e3_RiBi + (565086920 / 20113283687) * e3_ToCTL + (56508692 / 2873326241) * e3_LiCTL + (4710016262960 / 151312233177301) * e3_BoCBR + (471001626296 / 21616033311043) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (159911699709021 / 3458565329766880) + (937025278 / 2873326241) * a0 + (66783429459 / 28733262410) * a1 + (24038921525445 / 86464133244172) * u2 + (20855140952873 / 21616033311043) * w2 + (7810133524564 / 21616033311043) * a2 + (120554277003 / 57466524820) * a3 + (92637200 / 2873326241) * e3_ToTi + (308112708 / 2873326241) * e3_RiRo + (772133813600 / 21616033311043) * e3_BiBo + (278095218 / 2873326241) * e3_LiLo + (385140885 / 2873326241) * e3_TiRo + (695238045 / 5746652482) * e3_BiLo + (293941310 / 2873326241) * e3_TiLi + (2450009549780 / 21616033311043) * e3_RiBi + (565086920 / 20113283687) * e3_ToCTL + (56508692 / 2873326241) * e3_LiCTL + (4710016262960 / 151312233177301) * e3_BoCBR + (471001626296 / 21616033311043) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b3_u0_hi, b3_w0_hi⟩

private lemma center_tb_iter3_3 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_RiRo : 0 ≤ (((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_BiBo : 0 ≤ (((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_LiLo : 0 ≤ (((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_TiRo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_BiLo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_TiLi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_LiCTL : 0 ≤ (((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_RiCBR : 0 ≤ (((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10)))) :
    v1 ≤ (2 / 5) ∧ a1 ≤ (3 / 20) := by
  set e3_ToTi : ℝ := ((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_ToTi : 0 ≤ e3_ToTi := hs_ToTi
  set e3_RiRo : ℝ := ((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_RiRo : 0 ≤ e3_RiRo := hs_RiRo
  set e3_BiBo : ℝ := ((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_BiBo : 0 ≤ e3_BiBo := hs_BiBo
  set e3_LiLo : ℝ := ((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_LiLo : 0 ≤ e3_LiLo := hs_LiLo
  set e3_TiRo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_TiRo : 0 ≤ e3_TiRo := hs_TiRo
  set e3_BiLo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_BiLo : 0 ≤ e3_BiLo := hs_BiLo
  set e3_TiLi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_TiLi : 0 ≤ e3_TiLi := hs_TiLi
  set e3_RiBi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_RiBi : 0 ≤ e3_RiBi := hs_RiBi
  set e3_ToCTL : ℝ := (5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_ToCTL : 0 ≤ e3_ToCTL := hs_ToCTL
  set e3_LiCTL : ℝ := ((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_LiCTL : 0 ≤ e3_LiCTL := hs_LiCTL
  set e3_BoCBR : ℝ := (5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_BoCBR : 0 ≤ e3_BoCBR := hs_BoCBR
  set e3_RiCBR : ℝ := ((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_RiCBR : 0 ≤ e3_RiCBR := hs_RiCBR
  have b3_v1_hi : v1 ≤ (2 / 5) := by
    have h0 : (2 / 5) - v1 = (1885842992888399 / 105486242557889840) + (348916670102000 / 1318578031973623) * a0 + (10955269581005 / 43232066622086) * u0 + (897899693488070 / 1318578031973623) * w0 + (8337863571 / 5746652482) * a1 + (2716949690 / 2873326241) * a2 + (4891050450 / 2873326241) * a3 + (34494974800000 / 1318578031973623) * e3_ToTi + (192338260 / 2873326241) * e3_RiRo + (268606000 / 2873326241) * e3_BiBo + (225654000 / 2873326241) * e3_LiLo + (240422825 / 2873326241) * e3_TiRo + (282067500 / 2873326241) * e3_BiLo + (1794325390000 / 21616033311043) * e3_TiLi + (37791000 / 2873326241) * e3_RiBi + (3449497480000 / 151312233177301) * e3_ToCTL + (344949748000 / 21616033311043) * e3_LiCTL + (1638496600 / 20113283687) * e3_BoCBR + (163849660 / 2873326241) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (1885842992888399 / 105486242557889840) + (348916670102000 / 1318578031973623) * a0 + (10955269581005 / 43232066622086) * u0 + (897899693488070 / 1318578031973623) * w0 + (8337863571 / 5746652482) * a1 + (2716949690 / 2873326241) * a2 + (4891050450 / 2873326241) * a3 + (34494974800000 / 1318578031973623) * e3_ToTi + (192338260 / 2873326241) * e3_RiRo + (268606000 / 2873326241) * e3_BiBo + (225654000 / 2873326241) * e3_LiLo + (240422825 / 2873326241) * e3_TiRo + (282067500 / 2873326241) * e3_BiLo + (1794325390000 / 21616033311043) * e3_TiLi + (37791000 / 2873326241) * e3_RiBi + (3449497480000 / 151312233177301) * e3_ToCTL + (344949748000 / 21616033311043) * e3_LiCTL + (1638496600 / 20113283687) * e3_BoCBR + (163849660 / 2873326241) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  have b3_a1_hi : a1 ≤ (3 / 20) := by
    have h0 : (3 / 20) - a1 = (3517643737076723 / 146442311990912080) + (319788782 / 920520777) * a0 + (5746652482 / 11966770101) * b0 + (99577871722037 / 180052022939646) * u2 + (243252374390078 / 1267289238382893) * w2 + (642040 / 4130127) * a2 + (21869361 / 138025030) * a3 + (413240 / 7524693) * e3_ToTi + (40 / 867) * e3_RiRo + (18344000 / 1193606703) * e3_BiBo + (1715244 / 234642551) * e3_LiLo + (50 / 867) * e3_TiRo + (2144055 / 234642551) * e3_BiLo + (380 / 49181) * e3_TiLi + (954200 / 19567323) * e3_RiBi + (3485360 / 1642497857) * e3_ToCTL + (348536 / 234642551) * e3_LiCTL + (1834400 / 136971261) * e3_BoCBR + (183440 / 19567323) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (3517643737076723 / 146442311990912080) + (319788782 / 920520777) * a0 + (5746652482 / 11966770101) * b0 + (99577871722037 / 180052022939646) * u2 + (243252374390078 / 1267289238382893) * w2 + (642040 / 4130127) * a2 + (21869361 / 138025030) * a3 + (413240 / 7524693) * e3_ToTi + (40 / 867) * e3_RiRo + (18344000 / 1193606703) * e3_BiBo + (1715244 / 234642551) * e3_LiLo + (50 / 867) * e3_TiRo + (2144055 / 234642551) * e3_BiLo + (380 / 49181) * e3_TiLi + (954200 / 19567323) * e3_RiBi + (3485360 / 1642497857) * e3_ToCTL + (348536 / 234642551) * e3_LiCTL + (1834400 / 136971261) * e3_BoCBR + (183440 / 19567323) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b3_v1_hi, b3_a1_hi⟩

private lemma center_tb_iter3_4 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_RiRo : 0 ≤ (((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_BiBo : 0 ≤ (((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_LiLo : 0 ≤ (((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_TiRo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_BiLo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_TiLi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_LiCTL : 0 ≤ (((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_RiCBR : 0 ≤ (((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10)))) :
    c1 ≤ (1 / 4) ∧ -(1 / 5) ≤ c1 := by
  set e3_ToTi : ℝ := ((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_ToTi : 0 ≤ e3_ToTi := hs_ToTi
  set e3_RiRo : ℝ := ((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_RiRo : 0 ≤ e3_RiRo := hs_RiRo
  set e3_BiBo : ℝ := ((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_BiBo : 0 ≤ e3_BiBo := hs_BiBo
  set e3_LiLo : ℝ := ((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_LiLo : 0 ≤ e3_LiLo := hs_LiLo
  set e3_TiRo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_TiRo : 0 ≤ e3_TiRo := hs_TiRo
  set e3_BiLo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_BiLo : 0 ≤ e3_BiLo := hs_BiLo
  set e3_TiLi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_TiLi : 0 ≤ e3_TiLi := hs_TiLi
  set e3_RiBi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_RiBi : 0 ≤ e3_RiBi := hs_RiBi
  set e3_ToCTL : ℝ := (5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_ToCTL : 0 ≤ e3_ToCTL := hs_ToCTL
  set e3_LiCTL : ℝ := ((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_LiCTL : 0 ≤ e3_LiCTL := hs_LiCTL
  set e3_BoCBR : ℝ := (5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_BoCBR : 0 ≤ e3_BoCBR := hs_BoCBR
  set e3_RiCBR : ℝ := ((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_RiCBR : 0 ≤ e3_RiCBR := hs_RiCBR
  have b3_c1_hi : c1 ≤ (1 / 4) := by
    have h0 : (1 / 4) - c1 = (1259690317 / 362405687280) + (138025030 / 116155669) * a0 + (30506995431831710 / 18572639955952579) * b0 + (4896921178940723351 / 2414443194273835270) * a1 + (21869361 / 116155669) * a2 + (62837808835202001 / 241444319427383527) * b2 + (20131201180213497 / 37145279911905158) * a3 + (10466374533386200 / 55717919867857737) * e3_ToTi + (956537901096642 / 241444319427383527) * e3_RiRo + (552781194907980 / 18572639955952579) * e3_BiBo + (464387570477820 / 18572639955952579) * e3_LiLo + (3663636328173250 / 18572639955952579) * e3_TiRo + (580484463097275 / 18572639955952579) * e3_BiLo + (490848752436900 / 18572639955952579) * e3_TiLi + (77772477669030 / 18572639955952579) * e3_RiBi + (943631263330800 / 130008479691668053) * e3_ToCTL + (94363126333080 / 18572639955952579) * e3_LiCTL + (1943676199401480 / 1690110235991684689) * e3_BoCBR + (194367619940148 / 241444319427383527) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (1259690317 / 362405687280) + (138025030 / 116155669) * a0 + (30506995431831710 / 18572639955952579) * b0 + (4896921178940723351 / 2414443194273835270) * a1 + (21869361 / 116155669) * a2 + (62837808835202001 / 241444319427383527) * b2 + (20131201180213497 / 37145279911905158) * a3 + (10466374533386200 / 55717919867857737) * e3_ToTi + (956537901096642 / 241444319427383527) * e3_RiRo + (552781194907980 / 18572639955952579) * e3_BiBo + (464387570477820 / 18572639955952579) * e3_LiLo + (3663636328173250 / 18572639955952579) * e3_TiRo + (580484463097275 / 18572639955952579) * e3_BiLo + (490848752436900 / 18572639955952579) * e3_TiLi + (77772477669030 / 18572639955952579) * e3_RiBi + (943631263330800 / 130008479691668053) * e3_ToCTL + (94363126333080 / 18572639955952579) * e3_LiCTL + (1943676199401480 / 1690110235991684689) * e3_BoCBR + (194367619940148 / 241444319427383527) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  have b3_c1_lo : -(1 / 5) ≤ c1 := by
    have h0 : c1 + (1 / 5) = (1669039 / 357944340) + (181 / 130) * a1 + (420919 / 195598) * u2 + (8619739 / 17897217) * w2 + (9277478 / 17897217) * a2 + (2 / 13) * e3_RiRo + (917200 / 17897217) * e3_BiBo + (3670 / 22569) * e3_RiBi + (91720 / 2053779) * e3_BoCBR + (9172 / 293397) * e3_RiCBR := by dsimp only [e3_RiRo, e3_BiBo, e3_RiBi, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (1669039 / 357944340) + (181 / 130) * a1 + (420919 / 195598) * u2 + (8619739 / 17897217) * w2 + (9277478 / 17897217) * a2 + (2 / 13) * e3_RiRo + (917200 / 17897217) * e3_BiBo + (3670 / 22569) * e3_RiBi + (91720 / 2053779) * e3_BoCBR + (9172 / 293397) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b3_c1_hi, b3_c1_lo⟩

private lemma center_tb_iter3_5 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_RiRo : 0 ≤ (((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_BiBo : 0 ≤ (((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_LiLo : 0 ≤ (((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_TiRo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_BiLo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_TiLi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_LiCTL : 0 ≤ (((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_RiCBR : 0 ≤ (((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10)))) :
    u2 ≤ (1 / 5) ∧ w2 ≤ (9 / 20) := by
  set e3_ToTi : ℝ := ((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_ToTi : 0 ≤ e3_ToTi := hs_ToTi
  set e3_RiRo : ℝ := ((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_RiRo : 0 ≤ e3_RiRo := hs_RiRo
  set e3_BiBo : ℝ := ((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_BiBo : 0 ≤ e3_BiBo := hs_BiBo
  set e3_LiLo : ℝ := ((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_LiLo : 0 ≤ e3_LiLo := hs_LiLo
  set e3_TiRo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_TiRo : 0 ≤ e3_TiRo := hs_TiRo
  set e3_BiLo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_BiLo : 0 ≤ e3_BiLo := hs_BiLo
  set e3_TiLi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_TiLi : 0 ≤ e3_TiLi := hs_TiLi
  set e3_RiBi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_RiBi : 0 ≤ e3_RiBi := hs_RiBi
  set e3_ToCTL : ℝ := (5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_ToCTL : 0 ≤ e3_ToCTL := hs_ToCTL
  set e3_LiCTL : ℝ := ((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_LiCTL : 0 ≤ e3_LiCTL := hs_LiCTL
  set e3_BoCBR : ℝ := (5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_BoCBR : 0 ≤ e3_BoCBR := hs_BoCBR
  set e3_RiCBR : ℝ := ((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_RiCBR : 0 ≤ e3_RiCBR := hs_RiCBR
  have b3_u2_hi : u2 ≤ (1 / 5) := by
    have h0 : (1 / 5) - u2 = (494144359 / 13938680280) + (48117108 / 116155669) * a0 + (10635088389033156 / 18572639955952579) * b0 + (22146398821576458 / 18572639955952579) * a1 + (48117108 / 116155669) * a2 + (6324561734142028 / 18572639955952579) * b2 + (17544918870114723 / 92863199779762895) * a3 + (1216232721923440 / 18572639955952579) * e3_ToTi + (1021748503878960 / 18572639955952579) * e3_RiRo + (3094700671814960 / 55717919867857737) * e3_BiBo + (161890831558152 / 18572639955952579) * e3_LiLo + (1277185629848700 / 18572639955952579) * e3_TiRo + (202363539447690 / 18572639955952579) * e3_BiLo + (171115502982840 / 18572639955952579) * e3_TiLi + (1079968565733200 / 18572639955952579) * e3_RiBi + (328960677710880 / 130008479691668053) * e3_ToCTL + (32896067771088 / 18572639955952579) * e3_LiCTL + (2076183543262400 / 130008479691668053) * e3_BoCBR + (207618354326240 / 18572639955952579) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (494144359 / 13938680280) + (48117108 / 116155669) * a0 + (10635088389033156 / 18572639955952579) * b0 + (22146398821576458 / 18572639955952579) * a1 + (48117108 / 116155669) * a2 + (6324561734142028 / 18572639955952579) * b2 + (17544918870114723 / 92863199779762895) * a3 + (1216232721923440 / 18572639955952579) * e3_ToTi + (1021748503878960 / 18572639955952579) * e3_RiRo + (3094700671814960 / 55717919867857737) * e3_BiBo + (161890831558152 / 18572639955952579) * e3_LiLo + (1277185629848700 / 18572639955952579) * e3_TiRo + (202363539447690 / 18572639955952579) * e3_BiLo + (171115502982840 / 18572639955952579) * e3_TiLi + (1079968565733200 / 18572639955952579) * e3_RiBi + (328960677710880 / 130008479691668053) * e3_ToCTL + (32896067771088 / 18572639955952579) * e3_LiCTL + (2076183543262400 / 130008479691668053) * e3_BoCBR + (207618354326240 / 18572639955952579) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  have b3_w2_hi : w2 ≤ (9 / 20) := by
    have h0 : (9 / 20) - w2 = (159911699709021 / 3458565329766880) + (7810133524564 / 21616033311043) * a0 + (24038921525445 / 86464133244172) * u0 + (20855140952873 / 21616033311043) * w0 + (120554277003 / 57466524820) * a1 + (937025278 / 2873326241) * a2 + (66783429459 / 28733262410) * a3 + (772133813600 / 21616033311043) * e3_ToTi + (278095218 / 2873326241) * e3_RiRo + (92637200 / 2873326241) * e3_BiBo + (308112708 / 2873326241) * e3_LiLo + (695238045 / 5746652482) * e3_TiRo + (385140885 / 2873326241) * e3_BiLo + (2450009549780 / 21616033311043) * e3_TiLi + (293941310 / 2873326241) * e3_RiBi + (4710016262960 / 151312233177301) * e3_ToCTL + (471001626296 / 21616033311043) * e3_LiCTL + (565086920 / 20113283687) * e3_BoCBR + (56508692 / 2873326241) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (159911699709021 / 3458565329766880) + (7810133524564 / 21616033311043) * a0 + (24038921525445 / 86464133244172) * u0 + (20855140952873 / 21616033311043) * w0 + (120554277003 / 57466524820) * a1 + (937025278 / 2873326241) * a2 + (66783429459 / 28733262410) * a3 + (772133813600 / 21616033311043) * e3_ToTi + (278095218 / 2873326241) * e3_RiRo + (92637200 / 2873326241) * e3_BiBo + (308112708 / 2873326241) * e3_LiLo + (695238045 / 5746652482) * e3_TiRo + (385140885 / 2873326241) * e3_BiLo + (2450009549780 / 21616033311043) * e3_TiLi + (293941310 / 2873326241) * e3_RiBi + (4710016262960 / 151312233177301) * e3_ToCTL + (471001626296 / 21616033311043) * e3_LiCTL + (565086920 / 20113283687) * e3_BoCBR + (56508692 / 2873326241) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b3_u2_hi, b3_w2_hi⟩

private lemma center_tb_iter3_6 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (hz1_hi' : 0 ≤ (1 / 20) - z1)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (ha2_lo : 0 ≤ a2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_RiRo : 0 ≤ (((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_BiBo : 0 ≤ (((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_LiLo : 0 ≤ (((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_TiRo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_BiLo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_TiLi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_LiCTL : 0 ≤ (((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_RiCBR : 0 ≤ (((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10)))) :
    a2 ≤ (7 / 20) ∧ b2 ≤ (3 / 10) := by
  set e3_ToTi : ℝ := ((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_ToTi : 0 ≤ e3_ToTi := hs_ToTi
  set e3_RiRo : ℝ := ((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_RiRo : 0 ≤ e3_RiRo := hs_RiRo
  set e3_BiBo : ℝ := ((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_BiBo : 0 ≤ e3_BiBo := hs_BiBo
  set e3_LiLo : ℝ := ((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_LiLo : 0 ≤ e3_LiLo := hs_LiLo
  set e3_TiRo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_TiRo : 0 ≤ e3_TiRo := hs_TiRo
  set e3_BiLo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_BiLo : 0 ≤ e3_BiLo := hs_BiLo
  set e3_TiLi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_TiLi : 0 ≤ e3_TiLi := hs_TiLi
  set e3_RiBi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_RiBi : 0 ≤ e3_RiBi := hs_RiBi
  set e3_ToCTL : ℝ := (5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_ToCTL : 0 ≤ e3_ToCTL := hs_ToCTL
  set e3_LiCTL : ℝ := ((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_LiCTL : 0 ≤ e3_LiCTL := hs_LiCTL
  set e3_BoCBR : ℝ := (5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_BoCBR : 0 ≤ e3_BoCBR := hs_BoCBR
  set e3_RiCBR : ℝ := ((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_RiCBR : 0 ≤ e3_RiCBR := hs_RiCBR
  have b3_a2_hi : a2 ≤ (7 / 20) := by
    have h0 : (7 / 20) - a2 = (913960416491623 / 21829595424148610) + (110716275952 / 1079070460907) * a0 + (686816918038712 / 2182959542414861) * w0 + (452758996836 / 619138789045) * a1 + (49611540831687 / 35786222006801) * u2 + (408649525506 / 619138789045) * a3 + (20855140952873 / 35786222006801) * ((1 / 20) - z1) + (22143255190400 / 2182959542414861) * e3_ToTi + (1207357324896 / 35786222006801) * e3_RiRo + (200 / 2023) * e3_BiBo + (1089732068016 / 35786222006801) * e3_LiLo + (1509196656120 / 35786222006801) * e3_TiRo + (1362165085020 / 35786222006801) * e3_BiLo + (1151825888720 / 35786222006801) * e3_TiLi + (2994907667940 / 35786222006801) * e3_RiBi + (2214325519040 / 250503554047607) * e3_ToCTL + (221432551904 / 35786222006801) * e3_LiCTL + (1220 / 14161) * e3_BoCBR + (122 / 2023) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (913960416491623 / 21829595424148610) + (110716275952 / 1079070460907) * a0 + (686816918038712 / 2182959542414861) * w0 + (452758996836 / 619138789045) * a1 + (49611540831687 / 35786222006801) * u2 + (408649525506 / 619138789045) * a3 + (20855140952873 / 35786222006801) * ((1 / 20) - z1) + (22143255190400 / 2182959542414861) * e3_ToTi + (1207357324896 / 35786222006801) * e3_RiRo + (200 / 2023) * e3_BiBo + (1089732068016 / 35786222006801) * e3_LiLo + (1509196656120 / 35786222006801) * e3_TiRo + (1362165085020 / 35786222006801) * e3_BiLo + (1151825888720 / 35786222006801) * e3_TiLi + (2994907667940 / 35786222006801) * e3_RiBi + (2214325519040 / 250503554047607) * e3_ToCTL + (221432551904 / 35786222006801) * e3_LiCTL + (1220 / 14161) * e3_BoCBR + (122 / 2023) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  have b3_b2_hi : b2 ≤ (3 / 10) := by
    have h0 : (3 / 10) - b2 = (7945636350053637 / 210972485115779680) + (1280524179274340 / 3955734095920869) * a0 + (99577871722037 / 86464133244172) * u0 + (1581140433535507 / 3955734095920869) * w0 + (18960735987 / 57466524820) * a1 + (2078627083 / 2873326241) * a2 + (11966770101 / 5746652482) * a3 + (126596557516000 / 3955734095920869) * e3_ToTi + (43738722 / 2873326241) * e3_RiRo + (985784020 / 8619978723) * e3_BiBo + (276050060 / 2873326241) * e3_LiLo + (109346805 / 5746652482) * e3_TiRo + (345062575 / 2873326241) * e3_BiLo + (6585174181300 / 64848099933129) * e3_TiLi + (46230990 / 2873326241) * e3_RiBi + (12659655751600 / 453936699531903) * e3_ToCTL + (1265965575160 / 64848099933129) * e3_LiCTL + (88876680 / 20113283687) * e3_BoCBR + (8887668 / 2873326241) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (7945636350053637 / 210972485115779680) + (1280524179274340 / 3955734095920869) * a0 + (99577871722037 / 86464133244172) * u0 + (1581140433535507 / 3955734095920869) * w0 + (18960735987 / 57466524820) * a1 + (2078627083 / 2873326241) * a2 + (11966770101 / 5746652482) * a3 + (126596557516000 / 3955734095920869) * e3_ToTi + (43738722 / 2873326241) * e3_RiRo + (985784020 / 8619978723) * e3_BiBo + (276050060 / 2873326241) * e3_LiLo + (109346805 / 5746652482) * e3_TiRo + (345062575 / 2873326241) * e3_BiLo + (6585174181300 / 64848099933129) * e3_TiLi + (46230990 / 2873326241) * e3_RiBi + (12659655751600 / 453936699531903) * e3_ToCTL + (1265965575160 / 64848099933129) * e3_LiCTL + (88876680 / 20113283687) * e3_BoCBR + (8887668 / 2873326241) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b3_a2_hi, b3_b2_hi⟩

private lemma center_tb_iter3_7 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_RiRo : 0 ≤ (((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_BiBo : 0 ≤ (((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_LiLo : 0 ≤ (((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_TiRo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_BiLo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_TiLi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_LiCTL : 0 ≤ (((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_RiCBR : 0 ≤ (((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10)))) :
    v3 ≤ (2 / 5) ∧ a3 ≤ (3 / 20) := by
  set e3_ToTi : ℝ := ((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_ToTi : 0 ≤ e3_ToTi := hs_ToTi
  set e3_RiRo : ℝ := ((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_RiRo : 0 ≤ e3_RiRo := hs_RiRo
  set e3_BiBo : ℝ := ((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_BiBo : 0 ≤ e3_BiBo := hs_BiBo
  set e3_LiLo : ℝ := ((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_LiLo : 0 ≤ e3_LiLo := hs_LiLo
  set e3_TiRo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_TiRo : 0 ≤ e3_TiRo := hs_TiRo
  set e3_BiLo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_BiLo : 0 ≤ e3_BiLo := hs_BiLo
  set e3_TiLi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_TiLi : 0 ≤ e3_TiLi := hs_TiLi
  set e3_RiBi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_RiBi : 0 ≤ e3_RiBi := hs_RiBi
  set e3_ToCTL : ℝ := (5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_ToCTL : 0 ≤ e3_ToCTL := hs_ToCTL
  set e3_LiCTL : ℝ := ((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_LiCTL : 0 ≤ e3_LiCTL := hs_LiCTL
  set e3_BoCBR : ℝ := (5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_BoCBR : 0 ≤ e3_BoCBR := hs_BoCBR
  set e3_RiCBR : ℝ := ((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_RiCBR : 0 ≤ e3_RiCBR := hs_RiCBR
  have b3_v3_hi : v3 ≤ (2 / 5) := by
    have h0 : (2 / 5) - v3 = (1885842992888399 / 105486242557889840) + (2716949690 / 2873326241) * a0 + (4891050450 / 2873326241) * a1 + (10955269581005 / 43232066622086) * u2 + (897899693488070 / 1318578031973623) * w2 + (348916670102000 / 1318578031973623) * a2 + (8337863571 / 5746652482) * a3 + (268606000 / 2873326241) * e3_ToTi + (225654000 / 2873326241) * e3_RiRo + (34494974800000 / 1318578031973623) * e3_BiBo + (192338260 / 2873326241) * e3_LiLo + (282067500 / 2873326241) * e3_TiRo + (240422825 / 2873326241) * e3_BiLo + (37791000 / 2873326241) * e3_TiLi + (1794325390000 / 21616033311043) * e3_RiBi + (1638496600 / 20113283687) * e3_ToCTL + (163849660 / 2873326241) * e3_LiCTL + (3449497480000 / 151312233177301) * e3_BoCBR + (344949748000 / 21616033311043) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (1885842992888399 / 105486242557889840) + (2716949690 / 2873326241) * a0 + (4891050450 / 2873326241) * a1 + (10955269581005 / 43232066622086) * u2 + (897899693488070 / 1318578031973623) * w2 + (348916670102000 / 1318578031973623) * a2 + (8337863571 / 5746652482) * a3 + (268606000 / 2873326241) * e3_ToTi + (225654000 / 2873326241) * e3_RiRo + (34494974800000 / 1318578031973623) * e3_BiBo + (192338260 / 2873326241) * e3_LiLo + (282067500 / 2873326241) * e3_TiRo + (240422825 / 2873326241) * e3_BiLo + (37791000 / 2873326241) * e3_TiLi + (1794325390000 / 21616033311043) * e3_RiBi + (1638496600 / 20113283687) * e3_ToCTL + (163849660 / 2873326241) * e3_LiCTL + (3449497480000 / 151312233177301) * e3_BoCBR + (344949748000 / 21616033311043) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  have b3_a3_hi : a3 ≤ (3 / 20) := by
    have h0 : (3 / 20) - a3 = (3517643737076723 / 146442311990912080) + (642040 / 4130127) * a0 + (99577871722037 / 180052022939646) * u0 + (243252374390078 / 1267289238382893) * w0 + (21869361 / 138025030) * a1 + (319788782 / 920520777) * a2 + (5746652482 / 11966770101) * b2 + (18344000 / 1193606703) * e3_ToTi + (1715244 / 234642551) * e3_RiRo + (413240 / 7524693) * e3_BiBo + (40 / 867) * e3_LiLo + (2144055 / 234642551) * e3_TiRo + (50 / 867) * e3_BiLo + (954200 / 19567323) * e3_TiLi + (380 / 49181) * e3_RiBi + (1834400 / 136971261) * e3_ToCTL + (183440 / 19567323) * e3_LiCTL + (3485360 / 1642497857) * e3_BoCBR + (348536 / 234642551) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (3517643737076723 / 146442311990912080) + (642040 / 4130127) * a0 + (99577871722037 / 180052022939646) * u0 + (243252374390078 / 1267289238382893) * w0 + (21869361 / 138025030) * a1 + (319788782 / 920520777) * a2 + (5746652482 / 11966770101) * b2 + (18344000 / 1193606703) * e3_ToTi + (1715244 / 234642551) * e3_RiRo + (413240 / 7524693) * e3_BiBo + (40 / 867) * e3_LiLo + (2144055 / 234642551) * e3_TiRo + (50 / 867) * e3_BiLo + (954200 / 19567323) * e3_TiLi + (380 / 49181) * e3_RiBi + (1834400 / 136971261) * e3_ToCTL + (183440 / 19567323) * e3_LiCTL + (3485360 / 1642497857) * e3_BoCBR + (348536 / 234642551) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b3_v3_hi, b3_a3_hi⟩

private lemma center_tb_iter3_8 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_RiRo : 0 ≤ (((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_BiBo : 0 ≤ (((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_LiLo : 0 ≤ (((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_TiRo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_BiLo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_TiLi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_LiCTL : 0 ≤ (((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_RiCBR : 0 ≤ (((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10)))) :
    c3 ≤ (1 / 4) ∧ -(1 / 5) ≤ c3 := by
  set e3_ToTi : ℝ := ((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_ToTi : 0 ≤ e3_ToTi := hs_ToTi
  set e3_RiRo : ℝ := ((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_RiRo : 0 ≤ e3_RiRo := hs_RiRo
  set e3_BiBo : ℝ := ((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_BiBo : 0 ≤ e3_BiBo := hs_BiBo
  set e3_LiLo : ℝ := ((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_LiLo : 0 ≤ e3_LiLo := hs_LiLo
  set e3_TiRo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_TiRo : 0 ≤ e3_TiRo := hs_TiRo
  set e3_BiLo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_BiLo : 0 ≤ e3_BiLo := hs_BiLo
  set e3_TiLi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_TiLi : 0 ≤ e3_TiLi := hs_TiLi
  set e3_RiBi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_RiBi : 0 ≤ e3_RiBi := hs_RiBi
  set e3_ToCTL : ℝ := (5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_ToCTL : 0 ≤ e3_ToCTL := hs_ToCTL
  set e3_LiCTL : ℝ := ((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_LiCTL : 0 ≤ e3_LiCTL := hs_LiCTL
  set e3_BoCBR : ℝ := (5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_BoCBR : 0 ≤ e3_BoCBR := hs_BoCBR
  set e3_RiCBR : ℝ := ((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_RiCBR : 0 ≤ e3_RiCBR := hs_RiCBR
  have b3_c3_hi : c3 ≤ (1 / 4) := by
    have h0 : (1 / 4) - c3 = (1259690317 / 362405687280) + (21869361 / 116155669) * a0 + (62837808835202001 / 241444319427383527) * b0 + (20131201180213497 / 37145279911905158) * a1 + (138025030 / 116155669) * a2 + (30506995431831710 / 18572639955952579) * b2 + (4896921178940723351 / 2414443194273835270) * a3 + (552781194907980 / 18572639955952579) * e3_ToTi + (464387570477820 / 18572639955952579) * e3_RiRo + (10466374533386200 / 55717919867857737) * e3_BiBo + (956537901096642 / 241444319427383527) * e3_LiLo + (580484463097275 / 18572639955952579) * e3_TiRo + (3663636328173250 / 18572639955952579) * e3_BiLo + (77772477669030 / 18572639955952579) * e3_TiLi + (490848752436900 / 18572639955952579) * e3_RiBi + (1943676199401480 / 1690110235991684689) * e3_ToCTL + (194367619940148 / 241444319427383527) * e3_LiCTL + (943631263330800 / 130008479691668053) * e3_BoCBR + (94363126333080 / 18572639955952579) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (1259690317 / 362405687280) + (21869361 / 116155669) * a0 + (62837808835202001 / 241444319427383527) * b0 + (20131201180213497 / 37145279911905158) * a1 + (138025030 / 116155669) * a2 + (30506995431831710 / 18572639955952579) * b2 + (4896921178940723351 / 2414443194273835270) * a3 + (552781194907980 / 18572639955952579) * e3_ToTi + (464387570477820 / 18572639955952579) * e3_RiRo + (10466374533386200 / 55717919867857737) * e3_BiBo + (956537901096642 / 241444319427383527) * e3_LiLo + (580484463097275 / 18572639955952579) * e3_TiRo + (3663636328173250 / 18572639955952579) * e3_BiLo + (77772477669030 / 18572639955952579) * e3_TiLi + (490848752436900 / 18572639955952579) * e3_RiBi + (1943676199401480 / 1690110235991684689) * e3_ToCTL + (194367619940148 / 241444319427383527) * e3_LiCTL + (943631263330800 / 130008479691668053) * e3_BoCBR + (94363126333080 / 18572639955952579) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  have b3_c3_lo : -(1 / 5) ≤ c3 := by
    have h0 : c3 + (1 / 5) = (1669039 / 357944340) + (9277478 / 17897217) * a0 + (420919 / 195598) * u0 + (8619739 / 17897217) * w0 + (181 / 130) * a3 + (917200 / 17897217) * e3_ToTi + (2 / 13) * e3_LiLo + (3670 / 22569) * e3_TiLi + (91720 / 2053779) * e3_ToCTL + (9172 / 293397) * e3_LiCTL := by dsimp only [e3_ToTi, e3_LiLo, e3_TiLi, e3_ToCTL, e3_LiCTL]; ring
    have hpos : 0 ≤ (1669039 / 357944340) + (9277478 / 17897217) * a0 + (420919 / 195598) * u0 + (8619739 / 17897217) * w0 + (181 / 130) * a3 + (917200 / 17897217) * e3_ToTi + (2 / 13) * e3_LiLo + (3670 / 22569) * e3_TiLi + (91720 / 2053779) * e3_ToCTL + (9172 / 293397) * e3_LiCTL := by positivity
    linarith only [h0, hpos]
  exact ⟨b3_c3_hi, b3_c3_lo⟩

private lemma center_tb_iter3_9 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hv3_lo : 0 ≤ v3)
    (hz3_hi' : 0 ≤ (1 / 20) - z3)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_RiRo : 0 ≤ (((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_BiBo : 0 ≤ (((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_LiLo : 0 ≤ (((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_TiRo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_BiLo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_TiLi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_LiCTL : 0 ≤ (((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_RiCBR : 0 ≤ (((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10)))) :
    dTL ≤ (3 / 4) ∧ -(1 / 4) ≤ dTL := by
  set e3_ToTi : ℝ := ((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_ToTi : 0 ≤ e3_ToTi := hs_ToTi
  set e3_RiRo : ℝ := ((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_RiRo : 0 ≤ e3_RiRo := hs_RiRo
  set e3_BiBo : ℝ := ((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_BiBo : 0 ≤ e3_BiBo := hs_BiBo
  set e3_LiLo : ℝ := ((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_LiLo : 0 ≤ e3_LiLo := hs_LiLo
  set e3_TiRo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_TiRo : 0 ≤ e3_TiRo := hs_TiRo
  set e3_BiLo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_BiLo : 0 ≤ e3_BiLo := hs_BiLo
  set e3_TiLi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_TiLi : 0 ≤ e3_TiLi := hs_TiLi
  set e3_RiBi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_RiBi : 0 ≤ e3_RiBi := hs_RiBi
  set e3_ToCTL : ℝ := (5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_ToCTL : 0 ≤ e3_ToCTL := hs_ToCTL
  set e3_LiCTL : ℝ := ((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_LiCTL : 0 ≤ e3_LiCTL := hs_LiCTL
  set e3_BoCBR : ℝ := (5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_BoCBR : 0 ≤ e3_BoCBR := hs_BoCBR
  set e3_RiCBR : ℝ := ((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_RiCBR : 0 ≤ e3_RiCBR := hs_RiCBR
  have b3_dTL_hi : dTL ≤ (3 / 4) := by
    have h0 : (3 / 4) - dTL = (8423990565020223 / 1371321153252567920) + (7670157971 / 2873326241) * a0 + (13807811655 / 2873326241) * a1 + (1493668075830555 / 562016866087118) * u2 + (1216261871950390 / 1318578031973623) * w2 + (985018599441800 / 1318578031973623) * a2 + (56882207961 / 74706482266) * a3 + (758295400 / 2873326241) * e3_ToTi + (637038600 / 2873326241) * e3_RiRo + (97381967320000 / 1318578031973623) * e3_BiBo + (1312161660 / 37353241133) * e3_LiLo + (796298250 / 2873326241) * e3_TiRo + (1640202075 / 37353241133) * e3_BiLo + (106686900 / 2873326241) * e3_TiLi + (5065518601000 / 21616033311043) * e3_RiBi + (4625601940 / 20113283687) * e3_ToCTL + (266630040 / 37353241133) * e3_LiCTL + (9738196732000 / 151312233177301) * e3_BoCBR + (973819673200 / 21616033311043) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (8423990565020223 / 1371321153252567920) + (7670157971 / 2873326241) * a0 + (13807811655 / 2873326241) * a1 + (1493668075830555 / 562016866087118) * u2 + (1216261871950390 / 1318578031973623) * w2 + (985018599441800 / 1318578031973623) * a2 + (56882207961 / 74706482266) * a3 + (758295400 / 2873326241) * e3_ToTi + (637038600 / 2873326241) * e3_RiRo + (97381967320000 / 1318578031973623) * e3_BiBo + (1312161660 / 37353241133) * e3_LiLo + (796298250 / 2873326241) * e3_TiRo + (1640202075 / 37353241133) * e3_BiLo + (106686900 / 2873326241) * e3_TiLi + (5065518601000 / 21616033311043) * e3_RiBi + (4625601940 / 20113283687) * e3_ToCTL + (266630040 / 37353241133) * e3_LiCTL + (9738196732000 / 151312233177301) * e3_BoCBR + (973819673200 / 21616033311043) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  have b3_dTL_lo : -(1 / 4) ≤ dTL := by
    have h0 : dTL + (1 / 4) = (1 / 25) + (93 / 65) * v3 + ((1 / 20) - z3) + (2 / 13) * e3_LiCTL := by dsimp only [e3_LiCTL]; ring
    have hpos : 0 ≤ (1 / 25) + (93 / 65) * v3 + ((1 / 20) - z3) + (2 / 13) * e3_LiCTL := by positivity
    linarith only [h0, hpos]
  exact ⟨b3_dTL_hi, b3_dTL_lo⟩

private lemma center_tb_iter3_10 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (hv1_lo : 0 ≤ v1)
    (hz1_hi' : 0 ≤ (1 / 20) - z1)
    (ha1_lo : 0 ≤ a1)
    (ha2_lo : 0 ≤ a2)
    (ha3_lo : 0 ≤ a3)
    (hs_RiCBR : 0 ≤ (((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))))
    (hs_ToTi : 0 ≤ (((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_RiRo : 0 ≤ (((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_BiBo : 0 ≤ (((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))))
    (hs_LiLo : 0 ≤ (((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))))
    (hs_TiRo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_BiLo : 0 ≤ (((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))))
    (hs_TiLi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))))
    (hs_LiCTL : 0 ≤ (((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20)))) :
    dBR ≤ (1 / 4) ∧ -(3 / 4) ≤ dBR := by
  set e3_RiCBR : ℝ := ((43 / 10) + 5) * (5 - v1) + ((11 / 5) + (43 / 10)) * (3 + z1 - dBR) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_RiCBR : 0 ≤ e3_RiCBR := hs_RiCBR
  set e3_ToTi : ℝ := ((83 / 20) + 5) * (5 - u0 - b0) + ((49 / 20) + (37 / 10)) * (3 - a0 + w0) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_ToTi : 0 ≤ e3_ToTi := hs_ToTi
  set e3_RiRo : ℝ := ((81 / 20) + 5) * (5 - a1 - v1) + ((51 / 20) + (79 / 20)) * (3 + c1 - z1) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_RiRo : 0 ≤ e3_RiRo := hs_RiRo
  set e3_BiBo : ℝ := ((83 / 20) + 5) * (5 - u2 - b2) + ((49 / 20) + (37 / 10)) * (3 + w2 - a2) - (34 + (83 / 20) * 5 + (49 / 20) * (37 / 10))
  have s3_BiBo : 0 ≤ e3_BiBo := hs_BiBo
  set e3_LiLo : ℝ := ((81 / 20) + 5) * (5 - v3 - a3) + ((51 / 20) + (79 / 20)) * (3 + c3 - z3) - (34 + (81 / 20) * 5 + (51 / 20) * (79 / 20))
  have s3_LiLo : 0 ≤ e3_LiLo := hs_LiLo
  set e3_TiRo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u0 - a1) + ((9 / 5) + (17 / 5)) * (3 - w0 - c1) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_TiRo : 0 ≤ e3_TiRo := hs_TiRo
  set e3_BiLo : ℝ := ((19 / 4) + (107 / 20)) * (5 + u2 - a3) + ((9 / 5) + (17 / 5)) * (3 - c3 - w2) - (34 + (19 / 4) * (107 / 20) + (9 / 5) * (17 / 5))
  have s3_BiLo : 0 ≤ e3_BiLo := hs_BiLo
  set e3_TiLi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v3 - u0) + ((37 / 20) + (61 / 20)) * (3 + z3 - w0) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_TiLi : 0 ≤ e3_TiLi := hs_TiLi
  set e3_RiBi : ℝ := ((93 / 20) + (57 / 10)) * (5 + v1 - u2) + ((37 / 20) + (61 / 20)) * (3 + z1 - w2) - (34 + (93 / 20) * (57 / 10) + (37 / 20) * (61 / 20))
  have s3_RiBi : 0 ≤ e3_RiBi := hs_RiBi
  set e3_ToCTL : ℝ := (5 + (11 / 2)) * (5 + b0) + ((6 / 5) + (67 / 20)) * (3 - a0 - dTL) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_ToCTL : 0 ≤ e3_ToCTL := hs_ToCTL
  set e3_LiCTL : ℝ := ((43 / 10) + 5) * (5 - v3) + ((11 / 5) + (43 / 10)) * (3 + dTL + z3) - (34 + (43 / 10) * 5 + (11 / 5) * (43 / 10))
  have s3_LiCTL : 0 ≤ e3_LiCTL := hs_LiCTL
  set e3_BoCBR : ℝ := (5 + (11 / 2)) * (5 + b2) + ((6 / 5) + (67 / 20)) * (3 + dBR - a2) - (34 + 5 * (11 / 2) + (6 / 5) * (67 / 20))
  have s3_BoCBR : 0 ≤ e3_BoCBR := hs_BoCBR
  have b3_dBR_hi : dBR ≤ (1 / 4) := by
    have h0 : (1 / 4) - dBR = (1 / 25) + (93 / 65) * v1 + ((1 / 20) - z1) + (2 / 13) * e3_RiCBR := by dsimp only [e3_RiCBR]; ring
    have hpos : 0 ≤ (1 / 25) + (93 / 65) * v1 + ((1 / 20) - z1) + (2 / 13) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  have b3_dBR_lo : -(3 / 4) ≤ dBR := by
    have h0 : dBR + (3 / 4) = (8423990565020223 / 1371321153252567920) + (985018599441800 / 1318578031973623) * a0 + (1493668075830555 / 562016866087118) * u0 + (1216261871950390 / 1318578031973623) * w0 + (56882207961 / 74706482266) * a1 + (7670157971 / 2873326241) * a2 + (13807811655 / 2873326241) * a3 + (97381967320000 / 1318578031973623) * e3_ToTi + (1312161660 / 37353241133) * e3_RiRo + (758295400 / 2873326241) * e3_BiBo + (637038600 / 2873326241) * e3_LiLo + (1640202075 / 37353241133) * e3_TiRo + (796298250 / 2873326241) * e3_BiLo + (5065518601000 / 21616033311043) * e3_TiLi + (106686900 / 2873326241) * e3_RiBi + (9738196732000 / 151312233177301) * e3_ToCTL + (973819673200 / 21616033311043) * e3_LiCTL + (4625601940 / 20113283687) * e3_BoCBR + (266630040 / 37353241133) * e3_RiCBR := by dsimp only [e3_ToTi, e3_RiRo, e3_BiBo, e3_LiLo, e3_TiRo, e3_BiLo, e3_TiLi, e3_RiBi, e3_ToCTL, e3_LiCTL, e3_BoCBR, e3_RiCBR]; ring
    have hpos : 0 ≤ (8423990565020223 / 1371321153252567920) + (985018599441800 / 1318578031973623) * a0 + (1493668075830555 / 562016866087118) * u0 + (1216261871950390 / 1318578031973623) * w0 + (56882207961 / 74706482266) * a1 + (7670157971 / 2873326241) * a2 + (13807811655 / 2873326241) * a3 + (97381967320000 / 1318578031973623) * e3_ToTi + (1312161660 / 37353241133) * e3_RiRo + (758295400 / 2873326241) * e3_BiBo + (637038600 / 2873326241) * e3_LiLo + (1640202075 / 37353241133) * e3_TiRo + (796298250 / 2873326241) * e3_BiLo + (5065518601000 / 21616033311043) * e3_TiLi + (106686900 / 2873326241) * e3_RiBi + (9738196732000 / 151312233177301) * e3_ToCTL + (973819673200 / 21616033311043) * e3_LiCTL + (4625601940 / 20113283687) * e3_BoCBR + (266630040 / 37353241133) * e3_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b3_dBR_hi, b3_dBR_lo⟩

private lemma center_tb_sec4_a {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 : ℝ}
    (ha0_lo : 0 ≤ a0)
    (b3_a0_hi : a0 ≤ (7 / 20))
    (hb0_lo : 0 ≤ b0)
    (b3_b0_hi : b0 ≤ (3 / 10))
    (hu0_lo : 0 ≤ u0)
    (b3_u0_hi : u0 ≤ (1 / 5))
    (hw0_lo : 0 ≤ w0)
    (b3_w0_hi : w0 ≤ (9 / 20))
    (hv1_lo : 0 ≤ v1)
    (b3_v1_hi : v1 ≤ (2 / 5))
    (hz1_lo : -(9 / 20) ≤ z1)
    (hz1_hi : z1 ≤ 1 / 20)
    (ha1_lo : 0 ≤ a1)
    (b3_a1_hi : a1 ≤ (3 / 20))
    (b3_c1_hi : c1 ≤ (1 / 4))
    (b3_c1_lo : -(1 / 5) ≤ c1)
    (hu2_lo : 0 ≤ u2)
    (b3_u2_hi : u2 ≤ (1 / 5))
    (hw2_lo : 0 ≤ w2)
    (b3_w2_hi : w2 ≤ (9 / 20))
    (ha2_lo : 0 ≤ a2)
    (b3_a2_hi : a2 ≤ (7 / 20))
    (hb2_lo : 0 ≤ b2)
    (b3_b2_hi : b2 ≤ (3 / 10))
    (hv3_lo : 0 ≤ v3)
    (b3_v3_hi : v3 ≤ (2 / 5))
    (hz3_lo : -(9 / 20) ≤ z3)
    (hz3_hi : z3 ≤ 1 / 20)
    (ha3_lo : 0 ≤ a3)
    (b3_a3_hi : a3 ≤ (3 / 20))
    (b3_c3_hi : c3 ≤ (1 / 4))
    (b3_c3_lo : -(1 / 5) ≤ c3)
    (qToTi : 34 ≤ (5 - u0 - b0) ^ 2 + (3 - a0 + w0) ^ 2)
    (qRiRo : 34 ≤ (5 - a1 - v1) ^ 2 + (3 + c1 - z1) ^ 2)
    (qBiBo : 34 ≤ (5 - u2 - b2) ^ 2 + (3 + w2 - a2) ^ 2)
    (qLiLo : 34 ≤ (5 - v3 - a3) ^ 2 + (3 + c3 - z3) ^ 2)
    (qTiRo : 34 ≤ (5 + u0 - a1) ^ 2 + (3 - w0 - c1) ^ 2)
    (qBiLo : 34 ≤ (5 + u2 - a3) ^ 2 + (3 - c3 - w2) ^ 2) :
    0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))) ∧ 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))) ∧ 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))) ∧ 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))) ∧ 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))) ∧ 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))) := by
  have s4_ToTi : 0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))) :=
    circle_secant_nonneg (x := 5 - u0 - b0) (y := 3 - a0 + w0)
    (xlo := (9 / 2)) (xhi := 5) (ylo := (53 / 20)) (yhi := (69 / 20))
    (by linarith only [ha0_lo, b3_a0_hi, hb0_lo, b3_b0_hi, hu0_lo, b3_u0_hi, hw0_lo, b3_w0_hi]) (by linarith only [ha0_lo, b3_a0_hi, hb0_lo, b3_b0_hi, hu0_lo, b3_u0_hi, hw0_lo, b3_w0_hi]) (by linarith only [ha0_lo, b3_a0_hi, hb0_lo, b3_b0_hi, hu0_lo, b3_u0_hi, hw0_lo, b3_w0_hi]) (by linarith only [ha0_lo, b3_a0_hi, hb0_lo, b3_b0_hi, hu0_lo, b3_u0_hi, hw0_lo, b3_w0_hi]) qToTi
  have s4_RiRo : 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))) :=
    circle_secant_nonneg (x := 5 - a1 - v1) (y := 3 + c1 - z1)
    (xlo := (89 / 20)) (xhi := 5) (ylo := (11 / 4)) (yhi := (37 / 10))
    (by linarith only [ha1_lo, b3_a1_hi, hv1_lo, b3_v1_hi, b3_c1_hi, b3_c1_lo, hz1_lo, hz1_hi]) (by linarith only [ha1_lo, b3_a1_hi, hv1_lo, b3_v1_hi, b3_c1_hi, b3_c1_lo, hz1_lo, hz1_hi]) (by linarith only [ha1_lo, b3_a1_hi, hv1_lo, b3_v1_hi, b3_c1_hi, b3_c1_lo, hz1_lo, hz1_hi]) (by linarith only [ha1_lo, b3_a1_hi, hv1_lo, b3_v1_hi, b3_c1_hi, b3_c1_lo, hz1_lo, hz1_hi]) qRiRo
  have s4_BiBo : 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))) :=
    circle_secant_nonneg (x := 5 - u2 - b2) (y := 3 + w2 - a2)
    (xlo := (9 / 2)) (xhi := 5) (ylo := (53 / 20)) (yhi := (69 / 20))
    (by linarith only [hu2_lo, b3_u2_hi, hb2_lo, b3_b2_hi, hw2_lo, b3_w2_hi, ha2_lo, b3_a2_hi]) (by linarith only [hu2_lo, b3_u2_hi, hb2_lo, b3_b2_hi, hw2_lo, b3_w2_hi, ha2_lo, b3_a2_hi]) (by linarith only [hu2_lo, b3_u2_hi, hb2_lo, b3_b2_hi, hw2_lo, b3_w2_hi, ha2_lo, b3_a2_hi]) (by linarith only [hu2_lo, b3_u2_hi, hb2_lo, b3_b2_hi, hw2_lo, b3_w2_hi, ha2_lo, b3_a2_hi]) qBiBo
  have s4_LiLo : 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))) :=
    circle_secant_nonneg (x := 5 - v3 - a3) (y := 3 + c3 - z3)
    (xlo := (89 / 20)) (xhi := 5) (ylo := (11 / 4)) (yhi := (37 / 10))
    (by linarith only [hv3_lo, b3_v3_hi, ha3_lo, b3_a3_hi, b3_c3_hi, b3_c3_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b3_v3_hi, ha3_lo, b3_a3_hi, b3_c3_hi, b3_c3_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b3_v3_hi, ha3_lo, b3_a3_hi, b3_c3_hi, b3_c3_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b3_v3_hi, ha3_lo, b3_a3_hi, b3_c3_hi, b3_c3_lo, hz3_lo, hz3_hi]) qLiLo
  have s4_TiRo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))) :=
    circle_secant_nonneg (x := 5 + u0 - a1) (y := 3 - w0 - c1)
    (xlo := (97 / 20)) (xhi := (26 / 5)) (ylo := (23 / 10)) (yhi := (16 / 5))
    (by linarith only [hu0_lo, b3_u0_hi, ha1_lo, b3_a1_hi, hw0_lo, b3_w0_hi, b3_c1_hi, b3_c1_lo]) (by linarith only [hu0_lo, b3_u0_hi, ha1_lo, b3_a1_hi, hw0_lo, b3_w0_hi, b3_c1_hi, b3_c1_lo]) (by linarith only [hu0_lo, b3_u0_hi, ha1_lo, b3_a1_hi, hw0_lo, b3_w0_hi, b3_c1_hi, b3_c1_lo]) (by linarith only [hu0_lo, b3_u0_hi, ha1_lo, b3_a1_hi, hw0_lo, b3_w0_hi, b3_c1_hi, b3_c1_lo]) qTiRo
  have s4_BiLo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))) :=
    circle_secant_nonneg (x := 5 + u2 - a3) (y := 3 - c3 - w2)
    (xlo := (97 / 20)) (xhi := (26 / 5)) (ylo := (23 / 10)) (yhi := (16 / 5))
    (by linarith only [hu2_lo, b3_u2_hi, ha3_lo, b3_a3_hi, b3_c3_hi, b3_c3_lo, hw2_lo, b3_w2_hi]) (by linarith only [hu2_lo, b3_u2_hi, ha3_lo, b3_a3_hi, b3_c3_hi, b3_c3_lo, hw2_lo, b3_w2_hi]) (by linarith only [hu2_lo, b3_u2_hi, ha3_lo, b3_a3_hi, b3_c3_hi, b3_c3_lo, hw2_lo, b3_w2_hi]) (by linarith only [hu2_lo, b3_u2_hi, ha3_lo, b3_a3_hi, b3_c3_hi, b3_c3_lo, hw2_lo, b3_w2_hi]) qBiLo
  exact ⟨s4_ToTi, s4_RiRo, s4_BiBo, s4_LiLo, s4_TiRo, s4_BiLo⟩

private lemma center_tb_sec4_b {a0 b0 u0 w0 v1 z1 u2 w2 a2 b2 v3 z3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (b3_a0_hi : a0 ≤ (7 / 20))
    (hb0_lo : 0 ≤ b0)
    (b3_b0_hi : b0 ≤ (3 / 10))
    (hu0_lo : 0 ≤ u0)
    (b3_u0_hi : u0 ≤ (1 / 5))
    (hw0_lo : 0 ≤ w0)
    (b3_w0_hi : w0 ≤ (9 / 20))
    (hv1_lo : 0 ≤ v1)
    (b3_v1_hi : v1 ≤ (2 / 5))
    (hz1_lo : -(9 / 20) ≤ z1)
    (hz1_hi : z1 ≤ 1 / 20)
    (hu2_lo : 0 ≤ u2)
    (b3_u2_hi : u2 ≤ (1 / 5))
    (hw2_lo : 0 ≤ w2)
    (b3_w2_hi : w2 ≤ (9 / 20))
    (ha2_lo : 0 ≤ a2)
    (b3_a2_hi : a2 ≤ (7 / 20))
    (hb2_lo : 0 ≤ b2)
    (b3_b2_hi : b2 ≤ (3 / 10))
    (hv3_lo : 0 ≤ v3)
    (b3_v3_hi : v3 ≤ (2 / 5))
    (hz3_lo : -(9 / 20) ≤ z3)
    (hz3_hi : z3 ≤ 1 / 20)
    (b3_dTL_hi : dTL ≤ (3 / 4))
    (b3_dTL_lo : -(1 / 4) ≤ dTL)
    (b3_dBR_hi : dBR ≤ (1 / 4))
    (b3_dBR_lo : -(3 / 4) ≤ dBR)
    (qTiLi : 34 ≤ (5 + v3 - u0) ^ 2 + (3 + z3 - w0) ^ 2)
    (qRiBi : 34 ≤ (5 + v1 - u2) ^ 2 + (3 + z1 - w2) ^ 2)
    (qToCTL : 34 ≤ (5 + b0) ^ 2 + (3 - a0 - dTL) ^ 2)
    (qLiCTL : 34 ≤ (5 - v3) ^ 2 + (3 + dTL + z3) ^ 2)
    (qBoCBR : 34 ≤ (5 + b2) ^ 2 + (3 + dBR - a2) ^ 2)
    (qRiCBR : 34 ≤ (5 - v1) ^ 2 + (3 + z1 - dBR) ^ 2) :
    0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))) ∧ 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))) ∧ 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))) ∧ 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))) ∧ 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))) ∧ 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))) := by
  have s4_TiLi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))) :=
    circle_secant_nonneg (x := 5 + v3 - u0) (y := 3 + z3 - w0)
    (xlo := (24 / 5)) (xhi := (27 / 5)) (ylo := (21 / 10)) (yhi := (61 / 20))
    (by linarith only [hv3_lo, b3_v3_hi, hu0_lo, b3_u0_hi, hz3_lo, hz3_hi, hw0_lo, b3_w0_hi]) (by linarith only [hv3_lo, b3_v3_hi, hu0_lo, b3_u0_hi, hz3_lo, hz3_hi, hw0_lo, b3_w0_hi]) (by linarith only [hv3_lo, b3_v3_hi, hu0_lo, b3_u0_hi, hz3_lo, hz3_hi, hw0_lo, b3_w0_hi]) (by linarith only [hv3_lo, b3_v3_hi, hu0_lo, b3_u0_hi, hz3_lo, hz3_hi, hw0_lo, b3_w0_hi]) qTiLi
  have s4_RiBi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))) :=
    circle_secant_nonneg (x := 5 + v1 - u2) (y := 3 + z1 - w2)
    (xlo := (24 / 5)) (xhi := (27 / 5)) (ylo := (21 / 10)) (yhi := (61 / 20))
    (by linarith only [hv1_lo, b3_v1_hi, hu2_lo, b3_u2_hi, hz1_lo, hz1_hi, hw2_lo, b3_w2_hi]) (by linarith only [hv1_lo, b3_v1_hi, hu2_lo, b3_u2_hi, hz1_lo, hz1_hi, hw2_lo, b3_w2_hi]) (by linarith only [hv1_lo, b3_v1_hi, hu2_lo, b3_u2_hi, hz1_lo, hz1_hi, hw2_lo, b3_w2_hi]) (by linarith only [hv1_lo, b3_v1_hi, hu2_lo, b3_u2_hi, hz1_lo, hz1_hi, hw2_lo, b3_w2_hi]) qRiBi
  have s4_ToCTL : 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))) :=
    circle_secant_nonneg (x := 5 + b0) (y := 3 - a0 - dTL)
    (xlo := 5) (xhi := (53 / 10)) (ylo := (19 / 10)) (yhi := (13 / 4))
    (by linarith only [hb0_lo, b3_b0_hi, ha0_lo, b3_a0_hi, b3_dTL_hi, b3_dTL_lo]) (by linarith only [hb0_lo, b3_b0_hi, ha0_lo, b3_a0_hi, b3_dTL_hi, b3_dTL_lo]) (by linarith only [hb0_lo, b3_b0_hi, ha0_lo, b3_a0_hi, b3_dTL_hi, b3_dTL_lo]) (by linarith only [hb0_lo, b3_b0_hi, ha0_lo, b3_a0_hi, b3_dTL_hi, b3_dTL_lo]) qToCTL
  have s4_LiCTL : 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))) :=
    circle_secant_nonneg (x := 5 - v3) (y := 3 + dTL + z3)
    (xlo := (23 / 5)) (xhi := 5) (ylo := (23 / 10)) (yhi := (19 / 5))
    (by linarith only [hv3_lo, b3_v3_hi, b3_dTL_hi, b3_dTL_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b3_v3_hi, b3_dTL_hi, b3_dTL_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b3_v3_hi, b3_dTL_hi, b3_dTL_lo, hz3_lo, hz3_hi]) (by linarith only [hv3_lo, b3_v3_hi, b3_dTL_hi, b3_dTL_lo, hz3_lo, hz3_hi]) qLiCTL
  have s4_BoCBR : 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))) :=
    circle_secant_nonneg (x := 5 + b2) (y := 3 + dBR - a2)
    (xlo := 5) (xhi := (53 / 10)) (ylo := (19 / 10)) (yhi := (13 / 4))
    (by linarith only [hb2_lo, b3_b2_hi, ha2_lo, b3_a2_hi, b3_dBR_hi, b3_dBR_lo]) (by linarith only [hb2_lo, b3_b2_hi, ha2_lo, b3_a2_hi, b3_dBR_hi, b3_dBR_lo]) (by linarith only [hb2_lo, b3_b2_hi, ha2_lo, b3_a2_hi, b3_dBR_hi, b3_dBR_lo]) (by linarith only [hb2_lo, b3_b2_hi, ha2_lo, b3_a2_hi, b3_dBR_hi, b3_dBR_lo]) qBoCBR
  have s4_RiCBR : 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))) :=
    circle_secant_nonneg (x := 5 - v1) (y := 3 + z1 - dBR)
    (xlo := (23 / 5)) (xhi := 5) (ylo := (23 / 10)) (yhi := (19 / 5))
    (by linarith only [hv1_lo, b3_v1_hi, hz1_lo, hz1_hi, b3_dBR_hi, b3_dBR_lo]) (by linarith only [hv1_lo, b3_v1_hi, hz1_lo, hz1_hi, b3_dBR_hi, b3_dBR_lo]) (by linarith only [hv1_lo, b3_v1_hi, hz1_lo, hz1_hi, b3_dBR_hi, b3_dBR_lo]) (by linarith only [hv1_lo, b3_v1_hi, hz1_lo, hz1_hi, b3_dBR_hi, b3_dBR_lo]) qRiCBR
  exact ⟨s4_TiLi, s4_RiBi, s4_ToCTL, s4_LiCTL, s4_BoCBR, s4_RiCBR⟩

private lemma center_tb_iter4_1 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hu0_lo : 0 ≤ u0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_RiRo : 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_BiBo : 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_LiLo : 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_TiRo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_BiLo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_TiLi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_LiCTL : 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_BoCBR : 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_RiCBR : 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5)))) :
    a0 ≤ (3 / 20) ∧ b0 ≤ (1 / 10) := by
  set e4_ToTi : ℝ := ((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_ToTi : 0 ≤ e4_ToTi := hs_ToTi
  set e4_RiRo : ℝ := ((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_RiRo : 0 ≤ e4_RiRo := hs_RiRo
  set e4_BiBo : ℝ := ((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_BiBo : 0 ≤ e4_BiBo := hs_BiBo
  set e4_LiLo : ℝ := ((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_LiLo : 0 ≤ e4_LiLo := hs_LiLo
  set e4_TiRo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_TiRo : 0 ≤ e4_TiRo := hs_TiRo
  set e4_BiLo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_BiLo : 0 ≤ e4_BiLo := hs_BiLo
  set e4_TiLi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_TiLi : 0 ≤ e4_TiLi := hs_TiLi
  set e4_RiBi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_RiBi : 0 ≤ e4_RiBi := hs_RiBi
  set e4_ToCTL : ℝ := (5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_ToCTL : 0 ≤ e4_ToCTL := hs_ToCTL
  set e4_LiCTL : ℝ := ((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_LiCTL : 0 ≤ e4_LiCTL := hs_LiCTL
  set e4_BoCBR : ℝ := (5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_BoCBR : 0 ≤ e4_BoCBR := hs_BoCBR
  set e4_RiCBR : ℝ := ((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_RiCBR : 0 ≤ e4_RiCBR := hs_RiCBR
  have b4_a0_hi : a0 ≤ (3 / 20) := by
    have h0 : (3 / 20) - a0 = (40560341261887074373 / 1691914487549408538240) + (844147045448295 / 654958303351376) * b0 + (52052161242282737 / 36022706684325680) * u0 + (5825251953 / 3689790280) * a1 + (10721803483 / 12746548240) * w2 + (2024744757 / 12746548240) * a2 + (4943415255 / 2884745128) * a3 + (49632803044955 / 327479151675688) * e4_ToTi + (623435 / 8385887) * e4_RiRo + (9330621 / 637327412) * e4_BiBo + (87294625 / 1081779423) * e4_LiLo + (16084623 / 184489514) * e4_TiRo + (1587175 / 16771774) * e4_BiLo + (231941818625 / 2684255341604) * e4_TiLi + (2670285 / 33543548) * e4_RiBi + (4052303787125 / 276478300185212) * e4_ToCTL + (66431209625 / 5368510683208) * e4_LiCTL + (46653105 / 3454985444) * e4_BoCBR + (764805 / 67087096) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (40560341261887074373 / 1691914487549408538240) + (844147045448295 / 654958303351376) * b0 + (52052161242282737 / 36022706684325680) * u0 + (5825251953 / 3689790280) * a1 + (10721803483 / 12746548240) * w2 + (2024744757 / 12746548240) * a2 + (4943415255 / 2884745128) * a3 + (49632803044955 / 327479151675688) * e4_ToTi + (623435 / 8385887) * e4_RiRo + (9330621 / 637327412) * e4_BiBo + (87294625 / 1081779423) * e4_LiLo + (16084623 / 184489514) * e4_TiRo + (1587175 / 16771774) * e4_BiLo + (231941818625 / 2684255341604) * e4_TiLi + (2670285 / 33543548) * e4_RiBi + (4052303787125 / 276478300185212) * e4_ToCTL + (66431209625 / 5368510683208) * e4_LiCTL + (46653105 / 3454985444) * e4_BoCBR + (764805 / 67087096) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  have b4_b0_hi : b0 ≤ (1 / 10) := by
    have h0 : (1 / 10) - b0 = (79482411583980988061 / 5540990902903675932900) + (7076556442 / 10721803483) * a0 + (919779580569 / 461037549769) * a1 + (52052161242282737 / 47189498406605995) * u2 + (14974387575998377 / 32603653444564142) * w2 + (6544528918011931 / 32603653444564142) * a2 + (104970460566 / 589699191565) * a3 + (1146309510 / 10721803483) * e4_ToTi + (129937396600 / 1383112649307) * e4_RiRo + (301591194378430 / 16301826722282071) * e4_BiBo + (269621680 / 32165410449) * e4_LiLo + (1181249060 / 10721803483) * e4_TiRo + (1159373224 / 117939838313) * e4_BiLo + (96236540 / 10721803483) * e4_TiLi + (86310915691550 / 857990880120109) * e4_RiBi + (1681368620 / 1104345758749) * e4_ToCTL + (13781710 / 10721803483) * e4_LiCTL + (1507955971892150 / 88373060652371227) * e4_BoCBR + (12360294851575 / 857990880120109) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (79482411583980988061 / 5540990902903675932900) + (7076556442 / 10721803483) * a0 + (919779580569 / 461037549769) * a1 + (52052161242282737 / 47189498406605995) * u2 + (14974387575998377 / 32603653444564142) * w2 + (6544528918011931 / 32603653444564142) * a2 + (104970460566 / 589699191565) * a3 + (1146309510 / 10721803483) * e4_ToTi + (129937396600 / 1383112649307) * e4_RiRo + (301591194378430 / 16301826722282071) * e4_BiBo + (269621680 / 32165410449) * e4_LiLo + (1181249060 / 10721803483) * e4_TiRo + (1159373224 / 117939838313) * e4_BiLo + (96236540 / 10721803483) * e4_TiLi + (86310915691550 / 857990880120109) * e4_RiBi + (1681368620 / 1104345758749) * e4_ToCTL + (13781710 / 10721803483) * e4_LiCTL + (1507955971892150 / 88373060652371227) * e4_BoCBR + (12360294851575 / 857990880120109) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b4_a0_hi, b4_b0_hi⟩

private lemma center_tb_iter4_2 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_RiRo : 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_BiBo : 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_LiLo : 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_TiRo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_BiLo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_TiLi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_LiCTL : 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_BoCBR : 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_RiCBR : 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5)))) :
    u0 ≤ (1 / 10) ∧ w0 ≤ (3 / 20) := by
  set e4_ToTi : ℝ := ((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_ToTi : 0 ≤ e4_ToTi := hs_ToTi
  set e4_RiRo : ℝ := ((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_RiRo : 0 ≤ e4_RiRo := hs_RiRo
  set e4_BiBo : ℝ := ((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_BiBo : 0 ≤ e4_BiBo := hs_BiBo
  set e4_LiLo : ℝ := ((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_LiLo : 0 ≤ e4_LiLo := hs_LiLo
  set e4_TiRo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_TiRo : 0 ≤ e4_TiRo := hs_TiRo
  set e4_BiLo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_BiLo : 0 ≤ e4_BiLo := hs_BiLo
  set e4_TiLi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_TiLi : 0 ≤ e4_TiLi := hs_TiLi
  set e4_RiBi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_RiBi : 0 ≤ e4_RiBi := hs_RiBi
  set e4_ToCTL : ℝ := (5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_ToCTL : 0 ≤ e4_ToCTL := hs_ToCTL
  set e4_LiCTL : ℝ := ((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_LiCTL : 0 ≤ e4_LiCTL := hs_LiCTL
  set e4_BoCBR : ℝ := (5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_BoCBR : 0 ≤ e4_BoCBR := hs_BoCBR
  set e4_RiCBR : ℝ := ((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_RiCBR : 0 ≤ e4_RiCBR := hs_RiCBR
  have b4_u0_hi : u0 ≤ (1 / 10) := by
    have h0 : (1 / 10) - u0 = (339144170609 / 7313638457448) + (1073908660 / 2958591609) * a0 + (67507484973763175 / 171611807458328649) * b0 + (5600034110582012 / 57203935819442883) * a1 + (1073908660 / 2958591609) * a2 + (94378996813211990 / 171611807458328649) * b2 + (62762692646093330 / 57203935819442883) * a3 + (2950701777704450 / 57203935819442883) * e4_ToTi + (2373352926850400 / 514835422374985947) * e4_RiRo + (3363474617020100 / 57203935819442883) * e4_BiBo + (26599484457986000 / 514835422374985947) * e4_LiLo + (927765235041520 / 171611807458328649) * e4_TiRo + (10397980288121800 / 171611807458328649) * e4_BiLo + (9494200726070500 / 171611807458328649) * e4_TiLi + (847125030446200 / 171611807458328649) * e4_RiBi + (165875156908136500 / 17676016168207850847) * e4_ToCTL + (1359632433673250 / 171611807458328649) * e4_LiCTL + (14800297718608600 / 17676016168207850847) * e4_BoCBR + (121313915726300 / 171611807458328649) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (339144170609 / 7313638457448) + (1073908660 / 2958591609) * a0 + (67507484973763175 / 171611807458328649) * b0 + (5600034110582012 / 57203935819442883) * a1 + (1073908660 / 2958591609) * a2 + (94378996813211990 / 171611807458328649) * b2 + (62762692646093330 / 57203935819442883) * a3 + (2950701777704450 / 57203935819442883) * e4_ToTi + (2373352926850400 / 514835422374985947) * e4_RiRo + (3363474617020100 / 57203935819442883) * e4_BiBo + (26599484457986000 / 514835422374985947) * e4_LiLo + (927765235041520 / 171611807458328649) * e4_TiRo + (10397980288121800 / 171611807458328649) * e4_BiLo + (9494200726070500 / 171611807458328649) * e4_TiLi + (847125030446200 / 171611807458328649) * e4_RiBi + (165875156908136500 / 17676016168207850847) * e4_ToCTL + (1359632433673250 / 171611807458328649) * e4_LiCTL + (14800297718608600 / 17676016168207850847) * e4_BoCBR + (121313915726300 / 171611807458328649) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  have b4_w0_hi : w0 ≤ (3 / 20) := by
    have h0 : (3 / 20) - w0 = (1491793303917050773 / 58326220030565009820) + (2024744757 / 10721803483) * a0 + (939248898450 / 461037549769) * a1 + (1751760673932848 / 9437899681321199) * u2 + (844147045448295 / 857990880120109) * w2 + (175869984361225 / 857990880120109) * a2 + (221359574214 / 117939838313) * a3 + (186612420 / 10721803483) * e4_ToTi + (132687830000 / 1383112649307) * e4_RiRo + (16209215148500 / 857990880120109) * e4_BiBo + (947621200 / 10721803483) * e4_LiLo + (1206253000 / 10721803483) * e4_TiRo + (12224313480 / 117939838313) * e4_BiLo + (1014708300 / 10721803483) * e4_TiLi + (88137891077500 / 857990880120109) * e4_RiBi + (17728179900 / 1104345758749) * e4_ToCTL + (145312950 / 10721803483) * e4_LiCTL + (1539875439107500 / 88373060652371227) * e4_BoCBR + (12621929828750 / 857990880120109) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (1491793303917050773 / 58326220030565009820) + (2024744757 / 10721803483) * a0 + (939248898450 / 461037549769) * a1 + (1751760673932848 / 9437899681321199) * u2 + (844147045448295 / 857990880120109) * w2 + (175869984361225 / 857990880120109) * a2 + (221359574214 / 117939838313) * a3 + (186612420 / 10721803483) * e4_ToTi + (132687830000 / 1383112649307) * e4_RiRo + (16209215148500 / 857990880120109) * e4_BiBo + (947621200 / 10721803483) * e4_LiLo + (1206253000 / 10721803483) * e4_TiRo + (12224313480 / 117939838313) * e4_BiLo + (1014708300 / 10721803483) * e4_TiLi + (88137891077500 / 857990880120109) * e4_RiBi + (17728179900 / 1104345758749) * e4_ToCTL + (145312950 / 10721803483) * e4_LiCTL + (1539875439107500 / 88373060652371227) * e4_BoCBR + (12621929828750 / 857990880120109) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b4_u0_hi, b4_w0_hi⟩

private lemma center_tb_iter4_3 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (ha2_lo : 0 ≤ a2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_RiRo : 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_BiBo : 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_LiLo : 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_TiRo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_BiLo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_TiLi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_LiCTL : 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_BoCBR : 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_RiCBR : 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5)))) :
    v1 ≤ (3 / 20) ∧ -(3 / 20) ≤ z1 := by
  set e4_ToTi : ℝ := ((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_ToTi : 0 ≤ e4_ToTi := hs_ToTi
  set e4_RiRo : ℝ := ((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_RiRo : 0 ≤ e4_RiRo := hs_RiRo
  set e4_BiBo : ℝ := ((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_BiBo : 0 ≤ e4_BiBo := hs_BiBo
  set e4_LiLo : ℝ := ((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_LiLo : 0 ≤ e4_LiLo := hs_LiLo
  set e4_TiRo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_TiRo : 0 ≤ e4_TiRo := hs_TiRo
  set e4_BiLo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_BiLo : 0 ≤ e4_BiLo := hs_BiLo
  set e4_TiLi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_TiLi : 0 ≤ e4_TiLi := hs_TiLi
  set e4_RiBi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_RiBi : 0 ≤ e4_RiBi := hs_RiBi
  set e4_ToCTL : ℝ := (5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_ToCTL : 0 ≤ e4_ToCTL := hs_ToCTL
  set e4_LiCTL : ℝ := ((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_LiCTL : 0 ≤ e4_LiCTL := hs_LiCTL
  set e4_BoCBR : ℝ := (5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_BoCBR : 0 ≤ e4_BoCBR := hs_BoCBR
  set e4_RiCBR : ℝ := ((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_RiCBR : 0 ≤ e4_RiCBR := hs_RiCBR
  have b4_v1_hi : v1 ≤ (3 / 20) := by
    have h0 : (3 / 20) - v1 = (1148855001651819287 / 42953417851966480100) + (150250757997263 / 1137336748066191) * a0 + (820813384254547 / 6584581173014790) * u0 + (718046319983104 / 1137336748066191) * w0 + (1415952760801 / 1179398383130) * a1 + (8185535771 / 10721803483) * a2 + (14077670158 / 10721803483) * a3 + (13847996128780 / 1137336748066191) * e4_ToTi + (5455414220 / 96496231347) * e4_RiRo + (754427260 / 10721803483) * e4_BiBo + (5966263600 / 96496231347) * e4_LiLo + (23458281146 / 353819514939) * e4_TiRo + (2332266680 / 32165410449) * e4_BiLo + (3963090596300 / 59859828845589) * e4_TiLi + (190010120 / 32165410449) * e4_RiBi + (69239980643900 / 6165562371095667) * e4_ToCTL + (567540824950 / 59859828845589) * e4_LiCTL + (71670589700 / 1104345758749) * e4_BoCBR + (587463850 / 10721803483) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (1148855001651819287 / 42953417851966480100) + (150250757997263 / 1137336748066191) * a0 + (820813384254547 / 6584581173014790) * u0 + (718046319983104 / 1137336748066191) * w0 + (1415952760801 / 1179398383130) * a1 + (8185535771 / 10721803483) * a2 + (14077670158 / 10721803483) * a3 + (13847996128780 / 1137336748066191) * e4_ToTi + (5455414220 / 96496231347) * e4_RiRo + (754427260 / 10721803483) * e4_BiBo + (5966263600 / 96496231347) * e4_LiLo + (23458281146 / 353819514939) * e4_TiRo + (2332266680 / 32165410449) * e4_BiLo + (3963090596300 / 59859828845589) * e4_TiLi + (190010120 / 32165410449) * e4_RiBi + (69239980643900 / 6165562371095667) * e4_ToCTL + (567540824950 / 59859828845589) * e4_LiCTL + (71670589700 / 1104345758749) * e4_BoCBR + (587463850 / 10721803483) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  have b4_z1_lo : -(3 / 20) ≤ z1 := by
    have h0 : z1 + (3 / 20) = (137816845127613 / 12182272484687800) + (242939150769 / 2688056594150) * a0 + (1531115979 / 2829533257) * u0 + (490428431811 / 2688056594150) * w0 + (14516333 / 9723725) * u2 + (225029 / 176795) * a2 + (375574041 / 418120175) * a3 + (2239070514 / 268805659415) * e4_ToTi + (4148 / 35359) * e4_BiBo + (64312 / 1520437) * e4_LiLo + (96468 / 1944745) * e4_BiLo + (128157738 / 2829533257) * e4_TiLi + (160 / 1861) * e4_RiBi + (2239070514 / 291441925471) * e4_ToCTL + (18353037 / 2829533257) * e4_LiCTL + (20740 / 191683) * e4_BoCBR + (170 / 1861) * e4_RiCBR := by dsimp only [e4_ToTi, e4_BiBo, e4_LiLo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (137816845127613 / 12182272484687800) + (242939150769 / 2688056594150) * a0 + (1531115979 / 2829533257) * u0 + (490428431811 / 2688056594150) * w0 + (14516333 / 9723725) * u2 + (225029 / 176795) * a2 + (375574041 / 418120175) * a3 + (2239070514 / 268805659415) * e4_ToTi + (4148 / 35359) * e4_BiBo + (64312 / 1520437) * e4_LiLo + (96468 / 1944745) * e4_BiLo + (128157738 / 2829533257) * e4_TiLi + (160 / 1861) * e4_RiBi + (2239070514 / 291441925471) * e4_ToCTL + (18353037 / 2829533257) * e4_LiCTL + (20740 / 191683) * e4_BoCBR + (170 / 1861) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b4_v1_hi, b4_z1_lo⟩

private lemma center_tb_iter4_4 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_RiRo : 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_BiBo : 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_LiLo : 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_TiRo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_BiLo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_TiLi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_LiCTL : 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_BoCBR : 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_RiCBR : 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5)))) :
    a1 ≤ (1 / 20) ∧ c1 ≤ (1 / 10) := by
  set e4_ToTi : ℝ := ((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_ToTi : 0 ≤ e4_ToTi := hs_ToTi
  set e4_RiRo : ℝ := ((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_RiRo : 0 ≤ e4_RiRo := hs_RiRo
  set e4_BiBo : ℝ := ((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_BiBo : 0 ≤ e4_BiBo := hs_BiBo
  set e4_LiLo : ℝ := ((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_LiLo : 0 ≤ e4_LiLo := hs_LiLo
  set e4_TiRo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_TiRo : 0 ≤ e4_TiRo := hs_TiRo
  set e4_BiLo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_BiLo : 0 ≤ e4_BiLo := hs_BiLo
  set e4_TiLi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_TiLi : 0 ≤ e4_TiLi := hs_TiLi
  set e4_RiBi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_RiBi : 0 ≤ e4_RiBi := hs_RiBi
  set e4_ToCTL : ℝ := (5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_ToCTL : 0 ≤ e4_ToCTL := hs_ToCTL
  set e4_LiCTL : ℝ := ((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_LiCTL : 0 ≤ e4_LiCTL := hs_LiCTL
  set e4_BoCBR : ℝ := (5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_BoCBR : 0 ≤ e4_BoCBR := hs_BoCBR
  set e4_RiCBR : ℝ := ((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_RiCBR : 0 ≤ e4_RiCBR := hs_RiCBR
  have b4_a1_hi : a1 ≤ (1 / 20) := by
    have h0 : (1 / 20) - a1 = (19525743520358576354 / 2763598263939104553225) + (304291927006 / 919779580569) * a0 + (461037549769 / 919779580569) * b0 + (1794902111802853 / 3246346171349655) * u2 + (14974387575998377 / 65044972378678542) * w2 + (110806927 / 1101291414) * a2 + (289843306 / 3248434915) * a3 + (6183830 / 115390739) * e4_ToTi + (2200 / 46719) * e4_RiRo + (5106310 / 550645707) * e4_BiBo + (11593732240 / 2759338741707) * e4_LiLo + (860 / 15573) * e4_TiRo + (49853048632 / 10117575386259) * e4_BiLo + (1557460 / 346172217) * e4_TiLi + (1461350 / 28981353) * e4_RiBi + (72298850660 / 94737296798607) * e4_ToCTL + (592613530 / 919779580569) * e4_LiCTL + (25531550 / 2985079359) * e4_BoCBR + (209275 / 28981353) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (19525743520358576354 / 2763598263939104553225) + (304291927006 / 919779580569) * a0 + (461037549769 / 919779580569) * b0 + (1794902111802853 / 3246346171349655) * u2 + (14974387575998377 / 65044972378678542) * w2 + (110806927 / 1101291414) * a2 + (289843306 / 3248434915) * a3 + (6183830 / 115390739) * e4_ToTi + (2200 / 46719) * e4_RiRo + (5106310 / 550645707) * e4_BiBo + (11593732240 / 2759338741707) * e4_LiLo + (860 / 15573) * e4_TiRo + (49853048632 / 10117575386259) * e4_BiLo + (1557460 / 346172217) * e4_TiLi + (1461350 / 28981353) * e4_RiBi + (72298850660 / 94737296798607) * e4_ToCTL + (592613530 / 919779580569) * e4_LiCTL + (25531550 / 2985079359) * e4_BoCBR + (209275 / 28981353) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  have b4_c1_hi : c1 ≤ (1 / 10) := by
    have h0 : (1 / 10) - c1 = (2106117875483 / 73136384574480) + (3248434915 / 2958591609) * a0 + (34829080785945808945 / 20936640509916095178) * b0 + (12936711251935512949 / 6978880169972031726) * a1 + (289843306 / 2958591609) * a2 + (1553821483897517399 / 10468320254958047589) * b2 + (1033302148927954733 / 3489440084986015863) * a3 + (620618639280090275 / 3489440084986015863) * e4_ToTi + (39074019550237040 / 31404960764874142767) * e4_RiRo + (55375023012940010 / 3489440084986015863) * e4_BiBo + (437924239576478600 / 31404960764874142767) * e4_LiLo + (1918605344907464950 / 10468320254958047589) * e4_TiRo + (171188566379896180 / 10468320254958047589) * e4_BiLo + (156309068317397050 / 10468320254958047589) * e4_TiLi + (13946758455800620 / 10468320254958047589) * e4_RiBi + (44768987952404650 / 17676016168207850847) * e4_ToCTL + (22384493976202325 / 10468320254958047589) * e4_LiCTL + (3994536388733260 / 17676016168207850847) * e4_BoCBR + (1997268194366630 / 10468320254958047589) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (2106117875483 / 73136384574480) + (3248434915 / 2958591609) * a0 + (34829080785945808945 / 20936640509916095178) * b0 + (12936711251935512949 / 6978880169972031726) * a1 + (289843306 / 2958591609) * a2 + (1553821483897517399 / 10468320254958047589) * b2 + (1033302148927954733 / 3489440084986015863) * a3 + (620618639280090275 / 3489440084986015863) * e4_ToTi + (39074019550237040 / 31404960764874142767) * e4_RiRo + (55375023012940010 / 3489440084986015863) * e4_BiBo + (437924239576478600 / 31404960764874142767) * e4_LiLo + (1918605344907464950 / 10468320254958047589) * e4_TiRo + (171188566379896180 / 10468320254958047589) * e4_BiLo + (156309068317397050 / 10468320254958047589) * e4_TiLi + (13946758455800620 / 10468320254958047589) * e4_RiBi + (44768987952404650 / 17676016168207850847) * e4_ToCTL + (22384493976202325 / 10468320254958047589) * e4_LiCTL + (3994536388733260 / 17676016168207850847) * e4_BoCBR + (1997268194366630 / 10468320254958047589) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b4_a1_hi, b4_c1_hi⟩

private lemma center_tb_iter4_5 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_RiRo : 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_BiBo : 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_RiBi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_BoCBR : 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_RiCBR : 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_ToTi : 0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_LiLo : 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_TiRo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_BiLo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_TiLi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_LiCTL : 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5)))) :
    -(1 / 10) ≤ c1 ∧ u2 ≤ (1 / 10) := by
  set e4_RiRo : ℝ := ((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_RiRo : 0 ≤ e4_RiRo := hs_RiRo
  set e4_BiBo : ℝ := ((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_BiBo : 0 ≤ e4_BiBo := hs_BiBo
  set e4_RiBi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_RiBi : 0 ≤ e4_RiBi := hs_RiBi
  set e4_BoCBR : ℝ := (5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_BoCBR : 0 ≤ e4_BoCBR := hs_BoCBR
  set e4_RiCBR : ℝ := ((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_RiCBR : 0 ≤ e4_RiCBR := hs_RiCBR
  set e4_ToTi : ℝ := ((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_ToTi : 0 ≤ e4_ToTi := hs_ToTi
  set e4_LiLo : ℝ := ((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_LiLo : 0 ≤ e4_LiLo := hs_LiLo
  set e4_TiRo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_TiRo : 0 ≤ e4_TiRo := hs_TiRo
  set e4_BiLo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_BiLo : 0 ≤ e4_BiLo := hs_BiLo
  set e4_TiLi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_TiLi : 0 ≤ e4_TiLi := hs_TiLi
  set e4_ToCTL : ℝ := (5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_ToCTL : 0 ≤ e4_ToCTL := hs_ToCTL
  set e4_LiCTL : ℝ := ((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_LiCTL : 0 ≤ e4_LiCTL := hs_LiCTL
  have b4_c1_lo : -(1 / 10) ≤ c1 := by
    have h0 : c1 + (1 / 10) = (4933060453 / 187926013200) + (63 / 43) * a1 + (317435 / 160046) * u2 + (20335383 / 30408740) * w2 + (10073357 / 30408740) * a2 + (20 / 129) * e4_RiRo + (46421 / 1520437) * e4_BiBo + (13285 / 80023) * e4_RiBi + (232105 / 8242369) * e4_BoCBR + (3805 / 160046) * e4_RiCBR := by dsimp only [e4_RiRo, e4_BiBo, e4_RiBi, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (4933060453 / 187926013200) + (63 / 43) * a1 + (317435 / 160046) * u2 + (20335383 / 30408740) * w2 + (10073357 / 30408740) * a2 + (20 / 129) * e4_RiRo + (46421 / 1520437) * e4_BiBo + (13285 / 80023) * e4_RiBi + (232105 / 8242369) * e4_BoCBR + (3805 / 160046) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  have b4_u2_hi : u2 ≤ (1 / 10) := by
    have h0 : (1 / 10) - u2 = (339144170609 / 7313638457448) + (1073908660 / 2958591609) * a0 + (94378996813211990 / 171611807458328649) * b0 + (62762692646093330 / 57203935819442883) * a1 + (1073908660 / 2958591609) * a2 + (67507484973763175 / 171611807458328649) * b2 + (5600034110582012 / 57203935819442883) * a3 + (3363474617020100 / 57203935819442883) * e4_ToTi + (26599484457986000 / 514835422374985947) * e4_RiRo + (2950701777704450 / 57203935819442883) * e4_BiBo + (2373352926850400 / 514835422374985947) * e4_LiLo + (10397980288121800 / 171611807458328649) * e4_TiRo + (927765235041520 / 171611807458328649) * e4_BiLo + (847125030446200 / 171611807458328649) * e4_TiLi + (9494200726070500 / 171611807458328649) * e4_RiBi + (14800297718608600 / 17676016168207850847) * e4_ToCTL + (121313915726300 / 171611807458328649) * e4_LiCTL + (165875156908136500 / 17676016168207850847) * e4_BoCBR + (1359632433673250 / 171611807458328649) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (339144170609 / 7313638457448) + (1073908660 / 2958591609) * a0 + (94378996813211990 / 171611807458328649) * b0 + (62762692646093330 / 57203935819442883) * a1 + (1073908660 / 2958591609) * a2 + (67507484973763175 / 171611807458328649) * b2 + (5600034110582012 / 57203935819442883) * a3 + (3363474617020100 / 57203935819442883) * e4_ToTi + (26599484457986000 / 514835422374985947) * e4_RiRo + (2950701777704450 / 57203935819442883) * e4_BiBo + (2373352926850400 / 514835422374985947) * e4_LiLo + (10397980288121800 / 171611807458328649) * e4_TiRo + (927765235041520 / 171611807458328649) * e4_BiLo + (847125030446200 / 171611807458328649) * e4_TiLi + (9494200726070500 / 171611807458328649) * e4_RiBi + (14800297718608600 / 17676016168207850847) * e4_ToCTL + (121313915726300 / 171611807458328649) * e4_LiCTL + (165875156908136500 / 17676016168207850847) * e4_BoCBR + (1359632433673250 / 171611807458328649) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b4_c1_lo, b4_u2_hi⟩

private lemma center_tb_iter4_6 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_RiRo : 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_BiBo : 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_LiLo : 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_TiRo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_BiLo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_TiLi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_LiCTL : 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_BoCBR : 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_RiCBR : 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5)))) :
    w2 ≤ (3 / 20) ∧ a2 ≤ (3 / 20) := by
  set e4_ToTi : ℝ := ((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_ToTi : 0 ≤ e4_ToTi := hs_ToTi
  set e4_RiRo : ℝ := ((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_RiRo : 0 ≤ e4_RiRo := hs_RiRo
  set e4_BiBo : ℝ := ((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_BiBo : 0 ≤ e4_BiBo := hs_BiBo
  set e4_LiLo : ℝ := ((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_LiLo : 0 ≤ e4_LiLo := hs_LiLo
  set e4_TiRo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_TiRo : 0 ≤ e4_TiRo := hs_TiRo
  set e4_BiLo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_BiLo : 0 ≤ e4_BiLo := hs_BiLo
  set e4_TiLi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_TiLi : 0 ≤ e4_TiLi := hs_TiLi
  set e4_RiBi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_RiBi : 0 ≤ e4_RiBi := hs_RiBi
  set e4_ToCTL : ℝ := (5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_ToCTL : 0 ≤ e4_ToCTL := hs_ToCTL
  set e4_LiCTL : ℝ := ((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_LiCTL : 0 ≤ e4_LiCTL := hs_LiCTL
  set e4_BoCBR : ℝ := (5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_BoCBR : 0 ≤ e4_BoCBR := hs_BoCBR
  set e4_RiCBR : ℝ := ((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_RiCBR : 0 ≤ e4_RiCBR := hs_RiCBR
  have b4_w2_hi : w2 ≤ (3 / 20) := by
    have h0 : (3 / 20) - w2 = (1491793303917050773 / 58326220030565009820) + (175869984361225 / 857990880120109) * a0 + (1751760673932848 / 9437899681321199) * u0 + (844147045448295 / 857990880120109) * w0 + (221359574214 / 117939838313) * a1 + (2024744757 / 10721803483) * a2 + (939248898450 / 461037549769) * a3 + (16209215148500 / 857990880120109) * e4_ToTi + (947621200 / 10721803483) * e4_RiRo + (186612420 / 10721803483) * e4_BiBo + (132687830000 / 1383112649307) * e4_LiLo + (12224313480 / 117939838313) * e4_TiRo + (1206253000 / 10721803483) * e4_BiLo + (88137891077500 / 857990880120109) * e4_TiLi + (1014708300 / 10721803483) * e4_RiBi + (1539875439107500 / 88373060652371227) * e4_ToCTL + (12621929828750 / 857990880120109) * e4_LiCTL + (17728179900 / 1104345758749) * e4_BoCBR + (145312950 / 10721803483) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (1491793303917050773 / 58326220030565009820) + (175869984361225 / 857990880120109) * a0 + (1751760673932848 / 9437899681321199) * u0 + (844147045448295 / 857990880120109) * w0 + (221359574214 / 117939838313) * a1 + (2024744757 / 10721803483) * a2 + (939248898450 / 461037549769) * a3 + (16209215148500 / 857990880120109) * e4_ToTi + (947621200 / 10721803483) * e4_RiRo + (186612420 / 10721803483) * e4_BiBo + (132687830000 / 1383112649307) * e4_LiLo + (12224313480 / 117939838313) * e4_TiRo + (1206253000 / 10721803483) * e4_BiLo + (88137891077500 / 857990880120109) * e4_TiLi + (1014708300 / 10721803483) * e4_RiBi + (1539875439107500 / 88373060652371227) * e4_ToCTL + (12621929828750 / 857990880120109) * e4_LiCTL + (17728179900 / 1104345758749) * e4_BoCBR + (145312950 / 10721803483) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  have b4_a2_hi : a2 ≤ (3 / 20) := by
    have h0 : (3 / 20) - a2 = (40560341261887074373 / 1691914487549408538240) + (2024744757 / 12746548240) * a0 + (10721803483 / 12746548240) * w0 + (4943415255 / 2884745128) * a1 + (52052161242282737 / 36022706684325680) * u2 + (844147045448295 / 654958303351376) * b2 + (5825251953 / 3689790280) * a3 + (9330621 / 637327412) * e4_ToTi + (87294625 / 1081779423) * e4_RiRo + (49632803044955 / 327479151675688) * e4_BiBo + (623435 / 8385887) * e4_LiLo + (1587175 / 16771774) * e4_TiRo + (16084623 / 184489514) * e4_BiLo + (2670285 / 33543548) * e4_TiLi + (231941818625 / 2684255341604) * e4_RiBi + (46653105 / 3454985444) * e4_ToCTL + (764805 / 67087096) * e4_LiCTL + (4052303787125 / 276478300185212) * e4_BoCBR + (66431209625 / 5368510683208) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (40560341261887074373 / 1691914487549408538240) + (2024744757 / 12746548240) * a0 + (10721803483 / 12746548240) * w0 + (4943415255 / 2884745128) * a1 + (52052161242282737 / 36022706684325680) * u2 + (844147045448295 / 654958303351376) * b2 + (5825251953 / 3689790280) * a3 + (9330621 / 637327412) * e4_ToTi + (87294625 / 1081779423) * e4_RiRo + (49632803044955 / 327479151675688) * e4_BiBo + (623435 / 8385887) * e4_LiLo + (1587175 / 16771774) * e4_TiRo + (16084623 / 184489514) * e4_BiLo + (2670285 / 33543548) * e4_TiLi + (231941818625 / 2684255341604) * e4_RiBi + (46653105 / 3454985444) * e4_ToCTL + (764805 / 67087096) * e4_LiCTL + (4052303787125 / 276478300185212) * e4_BoCBR + (66431209625 / 5368510683208) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b4_w2_hi, b4_a2_hi⟩

private lemma center_tb_iter4_7 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_RiRo : 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_BiBo : 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_LiLo : 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_TiRo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_BiLo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_TiLi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_LiCTL : 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_BoCBR : 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_RiCBR : 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5)))) :
    b2 ≤ (1 / 10) ∧ v3 ≤ (3 / 20) := by
  set e4_ToTi : ℝ := ((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_ToTi : 0 ≤ e4_ToTi := hs_ToTi
  set e4_RiRo : ℝ := ((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_RiRo : 0 ≤ e4_RiRo := hs_RiRo
  set e4_BiBo : ℝ := ((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_BiBo : 0 ≤ e4_BiBo := hs_BiBo
  set e4_LiLo : ℝ := ((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_LiLo : 0 ≤ e4_LiLo := hs_LiLo
  set e4_TiRo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_TiRo : 0 ≤ e4_TiRo := hs_TiRo
  set e4_BiLo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_BiLo : 0 ≤ e4_BiLo := hs_BiLo
  set e4_TiLi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_TiLi : 0 ≤ e4_TiLi := hs_TiLi
  set e4_RiBi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_RiBi : 0 ≤ e4_RiBi := hs_RiBi
  set e4_ToCTL : ℝ := (5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_ToCTL : 0 ≤ e4_ToCTL := hs_ToCTL
  set e4_LiCTL : ℝ := ((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_LiCTL : 0 ≤ e4_LiCTL := hs_LiCTL
  set e4_BoCBR : ℝ := (5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_BoCBR : 0 ≤ e4_BoCBR := hs_BoCBR
  set e4_RiCBR : ℝ := ((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_RiCBR : 0 ≤ e4_RiCBR := hs_RiCBR
  have b4_b2_hi : b2 ≤ (1 / 10) := by
    have h0 : (1 / 10) - b2 = (79482411583980988061 / 5540990902903675932900) + (6544528918011931 / 32603653444564142) * a0 + (52052161242282737 / 47189498406605995) * u0 + (14974387575998377 / 32603653444564142) * w0 + (104970460566 / 589699191565) * a1 + (7076556442 / 10721803483) * a2 + (919779580569 / 461037549769) * a3 + (301591194378430 / 16301826722282071) * e4_ToTi + (269621680 / 32165410449) * e4_RiRo + (1146309510 / 10721803483) * e4_BiBo + (129937396600 / 1383112649307) * e4_LiLo + (1159373224 / 117939838313) * e4_TiRo + (1181249060 / 10721803483) * e4_BiLo + (86310915691550 / 857990880120109) * e4_TiLi + (96236540 / 10721803483) * e4_RiBi + (1507955971892150 / 88373060652371227) * e4_ToCTL + (12360294851575 / 857990880120109) * e4_LiCTL + (1681368620 / 1104345758749) * e4_BoCBR + (13781710 / 10721803483) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (79482411583980988061 / 5540990902903675932900) + (6544528918011931 / 32603653444564142) * a0 + (52052161242282737 / 47189498406605995) * u0 + (14974387575998377 / 32603653444564142) * w0 + (104970460566 / 589699191565) * a1 + (7076556442 / 10721803483) * a2 + (919779580569 / 461037549769) * a3 + (301591194378430 / 16301826722282071) * e4_ToTi + (269621680 / 32165410449) * e4_RiRo + (1146309510 / 10721803483) * e4_BiBo + (129937396600 / 1383112649307) * e4_LiLo + (1159373224 / 117939838313) * e4_TiRo + (1181249060 / 10721803483) * e4_BiLo + (86310915691550 / 857990880120109) * e4_TiLi + (96236540 / 10721803483) * e4_RiBi + (1507955971892150 / 88373060652371227) * e4_ToCTL + (12360294851575 / 857990880120109) * e4_LiCTL + (1681368620 / 1104345758749) * e4_BoCBR + (13781710 / 10721803483) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  have b4_v3_hi : v3 ≤ (3 / 20) := by
    have h0 : (3 / 20) - v3 = (1148855001651819287 / 42953417851966480100) + (8185535771 / 10721803483) * a0 + (14077670158 / 10721803483) * a1 + (820813384254547 / 6584581173014790) * u2 + (718046319983104 / 1137336748066191) * w2 + (150250757997263 / 1137336748066191) * a2 + (1415952760801 / 1179398383130) * a3 + (754427260 / 10721803483) * e4_ToTi + (5966263600 / 96496231347) * e4_RiRo + (13847996128780 / 1137336748066191) * e4_BiBo + (5455414220 / 96496231347) * e4_LiLo + (2332266680 / 32165410449) * e4_TiRo + (23458281146 / 353819514939) * e4_BiLo + (190010120 / 32165410449) * e4_TiLi + (3963090596300 / 59859828845589) * e4_RiBi + (71670589700 / 1104345758749) * e4_ToCTL + (587463850 / 10721803483) * e4_LiCTL + (69239980643900 / 6165562371095667) * e4_BoCBR + (567540824950 / 59859828845589) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (1148855001651819287 / 42953417851966480100) + (8185535771 / 10721803483) * a0 + (14077670158 / 10721803483) * a1 + (820813384254547 / 6584581173014790) * u2 + (718046319983104 / 1137336748066191) * w2 + (150250757997263 / 1137336748066191) * a2 + (1415952760801 / 1179398383130) * a3 + (754427260 / 10721803483) * e4_ToTi + (5966263600 / 96496231347) * e4_RiRo + (13847996128780 / 1137336748066191) * e4_BiBo + (5455414220 / 96496231347) * e4_LiLo + (2332266680 / 32165410449) * e4_TiRo + (23458281146 / 353819514939) * e4_BiLo + (190010120 / 32165410449) * e4_TiLi + (3963090596300 / 59859828845589) * e4_RiBi + (71670589700 / 1104345758749) * e4_ToCTL + (587463850 / 10721803483) * e4_LiCTL + (69239980643900 / 6165562371095667) * e4_BoCBR + (567540824950 / 59859828845589) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b4_b2_hi, b4_v3_hi⟩

private lemma center_tb_iter4_8 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (hs_ToTi : 0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_RiRo : 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_BiBo : 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_TiRo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_TiLi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_LiCTL : 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_BoCBR : 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_RiCBR : 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_LiLo : 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_BiLo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5)))) :
    -(3 / 20) ≤ z3 ∧ a3 ≤ (1 / 20) := by
  set e4_ToTi : ℝ := ((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_ToTi : 0 ≤ e4_ToTi := hs_ToTi
  set e4_RiRo : ℝ := ((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_RiRo : 0 ≤ e4_RiRo := hs_RiRo
  set e4_BiBo : ℝ := ((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_BiBo : 0 ≤ e4_BiBo := hs_BiBo
  set e4_TiRo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_TiRo : 0 ≤ e4_TiRo := hs_TiRo
  set e4_TiLi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_TiLi : 0 ≤ e4_TiLi := hs_TiLi
  set e4_RiBi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_RiBi : 0 ≤ e4_RiBi := hs_RiBi
  set e4_ToCTL : ℝ := (5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_ToCTL : 0 ≤ e4_ToCTL := hs_ToCTL
  set e4_LiCTL : ℝ := ((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_LiCTL : 0 ≤ e4_LiCTL := hs_LiCTL
  set e4_BoCBR : ℝ := (5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_BoCBR : 0 ≤ e4_BoCBR := hs_BoCBR
  set e4_RiCBR : ℝ := ((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_RiCBR : 0 ≤ e4_RiCBR := hs_RiCBR
  set e4_LiLo : ℝ := ((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_LiLo : 0 ≤ e4_LiLo := hs_LiLo
  set e4_BiLo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_BiLo : 0 ≤ e4_BiLo := hs_BiLo
  have b4_z3_lo : -(3 / 20) ≤ z3 := by
    have h0 : z3 + (3 / 20) = (137816845127613 / 12182272484687800) + (225029 / 176795) * a0 + (14516333 / 9723725) * u0 + (375574041 / 418120175) * a1 + (1531115979 / 2829533257) * u2 + (490428431811 / 2688056594150) * w2 + (242939150769 / 2688056594150) * a2 + (4148 / 35359) * e4_ToTi + (64312 / 1520437) * e4_RiRo + (2239070514 / 268805659415) * e4_BiBo + (96468 / 1944745) * e4_TiRo + (160 / 1861) * e4_TiLi + (128157738 / 2829533257) * e4_RiBi + (20740 / 191683) * e4_ToCTL + (170 / 1861) * e4_LiCTL + (2239070514 / 291441925471) * e4_BoCBR + (18353037 / 2829533257) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_TiRo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (137816845127613 / 12182272484687800) + (225029 / 176795) * a0 + (14516333 / 9723725) * u0 + (375574041 / 418120175) * a1 + (1531115979 / 2829533257) * u2 + (490428431811 / 2688056594150) * w2 + (242939150769 / 2688056594150) * a2 + (4148 / 35359) * e4_ToTi + (64312 / 1520437) * e4_RiRo + (2239070514 / 268805659415) * e4_BiBo + (96468 / 1944745) * e4_TiRo + (160 / 1861) * e4_TiLi + (128157738 / 2829533257) * e4_RiBi + (20740 / 191683) * e4_ToCTL + (170 / 1861) * e4_LiCTL + (2239070514 / 291441925471) * e4_BoCBR + (18353037 / 2829533257) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  have b4_a3_hi : a3 ≤ (1 / 20) := by
    have h0 : (1 / 20) - a3 = (19525743520358576354 / 2763598263939104553225) + (110806927 / 1101291414) * a0 + (1794902111802853 / 3246346171349655) * u0 + (14974387575998377 / 65044972378678542) * w0 + (289843306 / 3248434915) * a1 + (304291927006 / 919779580569) * a2 + (461037549769 / 919779580569) * b2 + (5106310 / 550645707) * e4_ToTi + (11593732240 / 2759338741707) * e4_RiRo + (6183830 / 115390739) * e4_BiBo + (2200 / 46719) * e4_LiLo + (49853048632 / 10117575386259) * e4_TiRo + (860 / 15573) * e4_BiLo + (1461350 / 28981353) * e4_TiLi + (1557460 / 346172217) * e4_RiBi + (25531550 / 2985079359) * e4_ToCTL + (209275 / 28981353) * e4_LiCTL + (72298850660 / 94737296798607) * e4_BoCBR + (592613530 / 919779580569) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (19525743520358576354 / 2763598263939104553225) + (110806927 / 1101291414) * a0 + (1794902111802853 / 3246346171349655) * u0 + (14974387575998377 / 65044972378678542) * w0 + (289843306 / 3248434915) * a1 + (304291927006 / 919779580569) * a2 + (461037549769 / 919779580569) * b2 + (5106310 / 550645707) * e4_ToTi + (11593732240 / 2759338741707) * e4_RiRo + (6183830 / 115390739) * e4_BiBo + (2200 / 46719) * e4_LiLo + (49853048632 / 10117575386259) * e4_TiRo + (860 / 15573) * e4_BiLo + (1461350 / 28981353) * e4_TiLi + (1557460 / 346172217) * e4_RiBi + (25531550 / 2985079359) * e4_ToCTL + (209275 / 28981353) * e4_LiCTL + (72298850660 / 94737296798607) * e4_BoCBR + (592613530 / 919779580569) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b4_z3_lo, b4_a3_hi⟩

private lemma center_tb_iter4_9 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_RiRo : 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_BiBo : 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_LiLo : 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_TiRo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_BiLo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_TiLi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_LiCTL : 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_BoCBR : 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_RiCBR : 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5)))) :
    c3 ≤ (1 / 10) ∧ -(1 / 10) ≤ c3 := by
  set e4_ToTi : ℝ := ((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_ToTi : 0 ≤ e4_ToTi := hs_ToTi
  set e4_RiRo : ℝ := ((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_RiRo : 0 ≤ e4_RiRo := hs_RiRo
  set e4_BiBo : ℝ := ((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_BiBo : 0 ≤ e4_BiBo := hs_BiBo
  set e4_LiLo : ℝ := ((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_LiLo : 0 ≤ e4_LiLo := hs_LiLo
  set e4_TiRo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_TiRo : 0 ≤ e4_TiRo := hs_TiRo
  set e4_BiLo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_BiLo : 0 ≤ e4_BiLo := hs_BiLo
  set e4_TiLi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_TiLi : 0 ≤ e4_TiLi := hs_TiLi
  set e4_RiBi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_RiBi : 0 ≤ e4_RiBi := hs_RiBi
  set e4_ToCTL : ℝ := (5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_ToCTL : 0 ≤ e4_ToCTL := hs_ToCTL
  set e4_LiCTL : ℝ := ((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_LiCTL : 0 ≤ e4_LiCTL := hs_LiCTL
  set e4_BoCBR : ℝ := (5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_BoCBR : 0 ≤ e4_BoCBR := hs_BoCBR
  set e4_RiCBR : ℝ := ((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_RiCBR : 0 ≤ e4_RiCBR := hs_RiCBR
  have b4_c3_hi : c3 ≤ (1 / 10) := by
    have h0 : (1 / 10) - c3 = (2106117875483 / 73136384574480) + (289843306 / 2958591609) * a0 + (1553821483897517399 / 10468320254958047589) * b0 + (1033302148927954733 / 3489440084986015863) * a1 + (3248434915 / 2958591609) * a2 + (34829080785945808945 / 20936640509916095178) * b2 + (12936711251935512949 / 6978880169972031726) * a3 + (55375023012940010 / 3489440084986015863) * e4_ToTi + (437924239576478600 / 31404960764874142767) * e4_RiRo + (620618639280090275 / 3489440084986015863) * e4_BiBo + (39074019550237040 / 31404960764874142767) * e4_LiLo + (171188566379896180 / 10468320254958047589) * e4_TiRo + (1918605344907464950 / 10468320254958047589) * e4_BiLo + (13946758455800620 / 10468320254958047589) * e4_TiLi + (156309068317397050 / 10468320254958047589) * e4_RiBi + (3994536388733260 / 17676016168207850847) * e4_ToCTL + (1997268194366630 / 10468320254958047589) * e4_LiCTL + (44768987952404650 / 17676016168207850847) * e4_BoCBR + (22384493976202325 / 10468320254958047589) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (2106117875483 / 73136384574480) + (289843306 / 2958591609) * a0 + (1553821483897517399 / 10468320254958047589) * b0 + (1033302148927954733 / 3489440084986015863) * a1 + (3248434915 / 2958591609) * a2 + (34829080785945808945 / 20936640509916095178) * b2 + (12936711251935512949 / 6978880169972031726) * a3 + (55375023012940010 / 3489440084986015863) * e4_ToTi + (437924239576478600 / 31404960764874142767) * e4_RiRo + (620618639280090275 / 3489440084986015863) * e4_BiBo + (39074019550237040 / 31404960764874142767) * e4_LiLo + (171188566379896180 / 10468320254958047589) * e4_TiRo + (1918605344907464950 / 10468320254958047589) * e4_BiLo + (13946758455800620 / 10468320254958047589) * e4_TiLi + (156309068317397050 / 10468320254958047589) * e4_RiBi + (3994536388733260 / 17676016168207850847) * e4_ToCTL + (1997268194366630 / 10468320254958047589) * e4_LiCTL + (44768987952404650 / 17676016168207850847) * e4_BoCBR + (22384493976202325 / 10468320254958047589) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  have b4_c3_lo : -(1 / 10) ≤ c3 := by
    have h0 : c3 + (1 / 10) = (4933060453 / 187926013200) + (10073357 / 30408740) * a0 + (317435 / 160046) * u0 + (20335383 / 30408740) * w0 + (63 / 43) * a3 + (46421 / 1520437) * e4_ToTi + (20 / 129) * e4_LiLo + (13285 / 80023) * e4_TiLi + (232105 / 8242369) * e4_ToCTL + (3805 / 160046) * e4_LiCTL := by dsimp only [e4_ToTi, e4_LiLo, e4_TiLi, e4_ToCTL, e4_LiCTL]; ring
    have hpos : 0 ≤ (4933060453 / 187926013200) + (10073357 / 30408740) * a0 + (317435 / 160046) * u0 + (20335383 / 30408740) * w0 + (63 / 43) * a3 + (46421 / 1520437) * e4_ToTi + (20 / 129) * e4_LiLo + (13285 / 80023) * e4_TiLi + (232105 / 8242369) * e4_ToCTL + (3805 / 160046) * e4_LiCTL := by positivity
    linarith only [h0, hpos]
  exact ⟨b4_c3_hi, b4_c3_lo⟩

private lemma center_tb_iter4_10 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hv3_lo : 0 ≤ v3)
    (hz3_hi' : 0 ≤ (1 / 20) - z3)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_RiRo : 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_BiBo : 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_LiLo : 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_TiRo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_BiLo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_TiLi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_LiCTL : 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_BoCBR : 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_RiCBR : 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5)))) :
    dTL ≤ (1 / 4) ∧ -(3 / 20) ≤ dTL := by
  set e4_ToTi : ℝ := ((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_ToTi : 0 ≤ e4_ToTi := hs_ToTi
  set e4_RiRo : ℝ := ((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_RiRo : 0 ≤ e4_RiRo := hs_RiRo
  set e4_BiBo : ℝ := ((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_BiBo : 0 ≤ e4_BiBo := hs_BiBo
  set e4_LiLo : ℝ := ((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_LiLo : 0 ≤ e4_LiLo := hs_LiLo
  set e4_TiRo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_TiRo : 0 ≤ e4_TiRo := hs_TiRo
  set e4_BiLo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_BiLo : 0 ≤ e4_BiLo := hs_BiLo
  set e4_TiLi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_TiLi : 0 ≤ e4_TiLi := hs_TiLi
  set e4_RiBi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_RiBi : 0 ≤ e4_RiBi := hs_RiBi
  set e4_ToCTL : ℝ := (5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_ToCTL : 0 ≤ e4_ToCTL := hs_ToCTL
  set e4_LiCTL : ℝ := ((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_LiCTL : 0 ≤ e4_LiCTL := hs_LiCTL
  set e4_BoCBR : ℝ := (5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_BoCBR : 0 ≤ e4_BoCBR := hs_BoCBR
  set e4_RiCBR : ℝ := ((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_RiCBR : 0 ≤ e4_RiCBR := hs_RiCBR
  have b4_dTL_hi : dTL ≤ (1 / 4) := by
    have h0 : (1 / 4) - dTL = (140136213303726184117 / 5540990902903675932900) + (24874916367 / 10721803483) * a0 + (1839559161138 / 461037549769) * a1 + (104104322484565474 / 47189498406605995) * u2 + (14974387575998377 / 16301826722282071) * w2 + (6544528918011931 / 16301826722282071) * a2 + (209940921132 / 589699191565) * a3 + (2292619020 / 10721803483) * e4_ToTi + (259874793200 / 1383112649307) * e4_RiRo + (603182388756860 / 16301826722282071) * e4_BiBo + (539243360 / 32165410449) * e4_LiLo + (2362498120 / 10721803483) * e4_TiRo + (2318746448 / 117939838313) * e4_BiLo + (192473080 / 10721803483) * e4_TiLi + (172621831383100 / 857990880120109) * e4_RiBi + (217798806900 / 1104345758749) * e4_ToCTL + (27563420 / 10721803483) * e4_LiCTL + (3015911943784300 / 88373060652371227) * e4_BoCBR + (24720589703150 / 857990880120109) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (140136213303726184117 / 5540990902903675932900) + (24874916367 / 10721803483) * a0 + (1839559161138 / 461037549769) * a1 + (104104322484565474 / 47189498406605995) * u2 + (14974387575998377 / 16301826722282071) * w2 + (6544528918011931 / 16301826722282071) * a2 + (209940921132 / 589699191565) * a3 + (2292619020 / 10721803483) * e4_ToTi + (259874793200 / 1383112649307) * e4_RiRo + (603182388756860 / 16301826722282071) * e4_BiBo + (539243360 / 32165410449) * e4_LiLo + (2362498120 / 10721803483) * e4_TiRo + (2318746448 / 117939838313) * e4_BiLo + (192473080 / 10721803483) * e4_TiLi + (172621831383100 / 857990880120109) * e4_RiBi + (217798806900 / 1104345758749) * e4_ToCTL + (27563420 / 10721803483) * e4_LiCTL + (3015911943784300 / 88373060652371227) * e4_BoCBR + (24720589703150 / 857990880120109) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  have b4_dTL_lo : -(3 / 20) ≤ dTL := by
    have h0 : dTL + (3 / 20) = (1 / 122) + (96 / 61) * v3 + ((1 / 20) - z3) + (10 / 61) * e4_LiCTL := by dsimp only [e4_LiCTL]; ring
    have hpos : 0 ≤ (1 / 122) + (96 / 61) * v3 + ((1 / 20) - z3) + (10 / 61) * e4_LiCTL := by positivity
    linarith only [h0, hpos]
  exact ⟨b4_dTL_hi, b4_dTL_lo⟩

private lemma center_tb_iter4_11 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (hv1_lo : 0 ≤ v1)
    (hz1_hi' : 0 ≤ (1 / 20) - z1)
    (ha1_lo : 0 ≤ a1)
    (ha2_lo : 0 ≤ a2)
    (ha3_lo : 0 ≤ a3)
    (hs_RiCBR : 0 ≤ (((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_ToTi : 0 ≤ (((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_RiRo : 0 ≤ (((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_BiBo : 0 ≤ (((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))))
    (hs_LiLo : 0 ≤ (((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))))
    (hs_TiRo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_BiLo : 0 ≤ (((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))))
    (hs_TiLi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))))
    (hs_LiCTL : 0 ≤ (((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))))
    (hs_BoCBR : 0 ≤ ((5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4)))) :
    dBR ≤ (3 / 20) ∧ -(1 / 4) ≤ dBR := by
  set e4_RiCBR : ℝ := ((23 / 5) + 5) * (5 - v1) + ((23 / 10) + (19 / 5)) * (3 + z1 - dBR) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_RiCBR : 0 ≤ e4_RiCBR := hs_RiCBR
  set e4_ToTi : ℝ := ((9 / 2) + 5) * (5 - u0 - b0) + ((53 / 20) + (69 / 20)) * (3 - a0 + w0) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_ToTi : 0 ≤ e4_ToTi := hs_ToTi
  set e4_RiRo : ℝ := ((89 / 20) + 5) * (5 - a1 - v1) + ((11 / 4) + (37 / 10)) * (3 + c1 - z1) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_RiRo : 0 ≤ e4_RiRo := hs_RiRo
  set e4_BiBo : ℝ := ((9 / 2) + 5) * (5 - u2 - b2) + ((53 / 20) + (69 / 20)) * (3 + w2 - a2) - (34 + (9 / 2) * 5 + (53 / 20) * (69 / 20))
  have s4_BiBo : 0 ≤ e4_BiBo := hs_BiBo
  set e4_LiLo : ℝ := ((89 / 20) + 5) * (5 - v3 - a3) + ((11 / 4) + (37 / 10)) * (3 + c3 - z3) - (34 + (89 / 20) * 5 + (11 / 4) * (37 / 10))
  have s4_LiLo : 0 ≤ e4_LiLo := hs_LiLo
  set e4_TiRo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u0 - a1) + ((23 / 10) + (16 / 5)) * (3 - w0 - c1) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_TiRo : 0 ≤ e4_TiRo := hs_TiRo
  set e4_BiLo : ℝ := ((97 / 20) + (26 / 5)) * (5 + u2 - a3) + ((23 / 10) + (16 / 5)) * (3 - c3 - w2) - (34 + (97 / 20) * (26 / 5) + (23 / 10) * (16 / 5))
  have s4_BiLo : 0 ≤ e4_BiLo := hs_BiLo
  set e4_TiLi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v3 - u0) + ((21 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_TiLi : 0 ≤ e4_TiLi := hs_TiLi
  set e4_RiBi : ℝ := ((24 / 5) + (27 / 5)) * (5 + v1 - u2) + ((21 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (24 / 5) * (27 / 5) + (21 / 10) * (61 / 20))
  have s4_RiBi : 0 ≤ e4_RiBi := hs_RiBi
  set e4_ToCTL : ℝ := (5 + (53 / 10)) * (5 + b0) + ((19 / 10) + (13 / 4)) * (3 - a0 - dTL) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_ToCTL : 0 ≤ e4_ToCTL := hs_ToCTL
  set e4_LiCTL : ℝ := ((23 / 5) + 5) * (5 - v3) + ((23 / 10) + (19 / 5)) * (3 + dTL + z3) - (34 + (23 / 5) * 5 + (23 / 10) * (19 / 5))
  have s4_LiCTL : 0 ≤ e4_LiCTL := hs_LiCTL
  set e4_BoCBR : ℝ := (5 + (53 / 10)) * (5 + b2) + ((19 / 10) + (13 / 4)) * (3 + dBR - a2) - (34 + 5 * (53 / 10) + (19 / 10) * (13 / 4))
  have s4_BoCBR : 0 ≤ e4_BoCBR := hs_BoCBR
  have b4_dBR_hi : dBR ≤ (3 / 20) := by
    have h0 : (3 / 20) - dBR = (1 / 122) + (96 / 61) * v1 + ((1 / 20) - z1) + (10 / 61) * e4_RiCBR := by dsimp only [e4_RiCBR]; ring
    have hpos : 0 ≤ (1 / 122) + (96 / 61) * v1 + ((1 / 20) - z1) + (10 / 61) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  have b4_dBR_lo : -(1 / 4) ≤ dBR := by
    have h0 : dBR + (1 / 4) = (140136213303726184117 / 5540990902903675932900) + (6544528918011931 / 16301826722282071) * a0 + (104104322484565474 / 47189498406605995) * u0 + (14974387575998377 / 16301826722282071) * w0 + (209940921132 / 589699191565) * a1 + (24874916367 / 10721803483) * a2 + (1839559161138 / 461037549769) * a3 + (603182388756860 / 16301826722282071) * e4_ToTi + (539243360 / 32165410449) * e4_RiRo + (2292619020 / 10721803483) * e4_BiBo + (259874793200 / 1383112649307) * e4_LiLo + (2318746448 / 117939838313) * e4_TiRo + (2362498120 / 10721803483) * e4_BiLo + (172621831383100 / 857990880120109) * e4_TiLi + (192473080 / 10721803483) * e4_RiBi + (3015911943784300 / 88373060652371227) * e4_ToCTL + (24720589703150 / 857990880120109) * e4_LiCTL + (217798806900 / 1104345758749) * e4_BoCBR + (27563420 / 10721803483) * e4_RiCBR := by dsimp only [e4_ToTi, e4_RiRo, e4_BiBo, e4_LiLo, e4_TiRo, e4_BiLo, e4_TiLi, e4_RiBi, e4_ToCTL, e4_LiCTL, e4_BoCBR, e4_RiCBR]; ring
    have hpos : 0 ≤ (140136213303726184117 / 5540990902903675932900) + (6544528918011931 / 16301826722282071) * a0 + (104104322484565474 / 47189498406605995) * u0 + (14974387575998377 / 16301826722282071) * w0 + (209940921132 / 589699191565) * a1 + (24874916367 / 10721803483) * a2 + (1839559161138 / 461037549769) * a3 + (603182388756860 / 16301826722282071) * e4_ToTi + (539243360 / 32165410449) * e4_RiRo + (2292619020 / 10721803483) * e4_BiBo + (259874793200 / 1383112649307) * e4_LiLo + (2318746448 / 117939838313) * e4_TiRo + (2362498120 / 10721803483) * e4_BiLo + (172621831383100 / 857990880120109) * e4_TiLi + (192473080 / 10721803483) * e4_RiBi + (3015911943784300 / 88373060652371227) * e4_ToCTL + (24720589703150 / 857990880120109) * e4_LiCTL + (217798806900 / 1104345758749) * e4_BoCBR + (27563420 / 10721803483) * e4_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b4_dBR_hi, b4_dBR_lo⟩

private lemma center_tb_sec5_a {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 : ℝ}
    (ha0_lo : 0 ≤ a0)
    (b4_a0_hi : a0 ≤ (3 / 20))
    (hb0_lo : 0 ≤ b0)
    (b4_b0_hi : b0 ≤ (1 / 10))
    (hu0_lo : 0 ≤ u0)
    (b4_u0_hi : u0 ≤ (1 / 10))
    (hw0_lo : 0 ≤ w0)
    (b4_w0_hi : w0 ≤ (3 / 20))
    (hv1_lo : 0 ≤ v1)
    (b4_v1_hi : v1 ≤ (3 / 20))
    (hz1_hi : z1 ≤ 1 / 20)
    (b4_z1_lo : -(3 / 20) ≤ z1)
    (ha1_lo : 0 ≤ a1)
    (b4_a1_hi : a1 ≤ (1 / 20))
    (b4_c1_hi : c1 ≤ (1 / 10))
    (b4_c1_lo : -(1 / 10) ≤ c1)
    (hu2_lo : 0 ≤ u2)
    (b4_u2_hi : u2 ≤ (1 / 10))
    (hw2_lo : 0 ≤ w2)
    (b4_w2_hi : w2 ≤ (3 / 20))
    (ha2_lo : 0 ≤ a2)
    (b4_a2_hi : a2 ≤ (3 / 20))
    (hb2_lo : 0 ≤ b2)
    (b4_b2_hi : b2 ≤ (1 / 10))
    (hv3_lo : 0 ≤ v3)
    (b4_v3_hi : v3 ≤ (3 / 20))
    (hz3_hi : z3 ≤ 1 / 20)
    (b4_z3_lo : -(3 / 20) ≤ z3)
    (ha3_lo : 0 ≤ a3)
    (b4_a3_hi : a3 ≤ (1 / 20))
    (b4_c3_hi : c3 ≤ (1 / 10))
    (b4_c3_lo : -(1 / 10) ≤ c3)
    (qToTi : 34 ≤ (5 - u0 - b0) ^ 2 + (3 - a0 + w0) ^ 2)
    (qRiRo : 34 ≤ (5 - a1 - v1) ^ 2 + (3 + c1 - z1) ^ 2)
    (qBiBo : 34 ≤ (5 - u2 - b2) ^ 2 + (3 + w2 - a2) ^ 2)
    (qLiLo : 34 ≤ (5 - v3 - a3) ^ 2 + (3 + c3 - z3) ^ 2)
    (qTiRo : 34 ≤ (5 + u0 - a1) ^ 2 + (3 - w0 - c1) ^ 2)
    (qBiLo : 34 ≤ (5 + u2 - a3) ^ 2 + (3 - c3 - w2) ^ 2) :
    0 ≤ (((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))) ∧ 0 ≤ (((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))) ∧ 0 ≤ (((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))) ∧ 0 ≤ (((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))) ∧ 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))) ∧ 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))) := by
  have s5_ToTi : 0 ≤ (((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))) :=
    circle_secant_nonneg (x := 5 - u0 - b0) (y := 3 - a0 + w0)
    (xlo := (24 / 5)) (xhi := 5) (ylo := (57 / 20)) (yhi := (63 / 20))
    (by linarith only [ha0_lo, b4_a0_hi, hb0_lo, b4_b0_hi, hu0_lo, b4_u0_hi, hw0_lo, b4_w0_hi]) (by linarith only [ha0_lo, b4_a0_hi, hb0_lo, b4_b0_hi, hu0_lo, b4_u0_hi, hw0_lo, b4_w0_hi]) (by linarith only [ha0_lo, b4_a0_hi, hb0_lo, b4_b0_hi, hu0_lo, b4_u0_hi, hw0_lo, b4_w0_hi]) (by linarith only [ha0_lo, b4_a0_hi, hb0_lo, b4_b0_hi, hu0_lo, b4_u0_hi, hw0_lo, b4_w0_hi]) qToTi
  have s5_RiRo : 0 ≤ (((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))) :=
    circle_secant_nonneg (x := 5 - a1 - v1) (y := 3 + c1 - z1)
    (xlo := (24 / 5)) (xhi := 5) (ylo := (57 / 20)) (yhi := (13 / 4))
    (by linarith only [ha1_lo, b4_a1_hi, hv1_lo, b4_v1_hi, b4_c1_hi, b4_c1_lo, hz1_hi, b4_z1_lo]) (by linarith only [ha1_lo, b4_a1_hi, hv1_lo, b4_v1_hi, b4_c1_hi, b4_c1_lo, hz1_hi, b4_z1_lo]) (by linarith only [ha1_lo, b4_a1_hi, hv1_lo, b4_v1_hi, b4_c1_hi, b4_c1_lo, hz1_hi, b4_z1_lo]) (by linarith only [ha1_lo, b4_a1_hi, hv1_lo, b4_v1_hi, b4_c1_hi, b4_c1_lo, hz1_hi, b4_z1_lo]) qRiRo
  have s5_BiBo : 0 ≤ (((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))) :=
    circle_secant_nonneg (x := 5 - u2 - b2) (y := 3 + w2 - a2)
    (xlo := (24 / 5)) (xhi := 5) (ylo := (57 / 20)) (yhi := (63 / 20))
    (by linarith only [hu2_lo, b4_u2_hi, hb2_lo, b4_b2_hi, hw2_lo, b4_w2_hi, ha2_lo, b4_a2_hi]) (by linarith only [hu2_lo, b4_u2_hi, hb2_lo, b4_b2_hi, hw2_lo, b4_w2_hi, ha2_lo, b4_a2_hi]) (by linarith only [hu2_lo, b4_u2_hi, hb2_lo, b4_b2_hi, hw2_lo, b4_w2_hi, ha2_lo, b4_a2_hi]) (by linarith only [hu2_lo, b4_u2_hi, hb2_lo, b4_b2_hi, hw2_lo, b4_w2_hi, ha2_lo, b4_a2_hi]) qBiBo
  have s5_LiLo : 0 ≤ (((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))) :=
    circle_secant_nonneg (x := 5 - v3 - a3) (y := 3 + c3 - z3)
    (xlo := (24 / 5)) (xhi := 5) (ylo := (57 / 20)) (yhi := (13 / 4))
    (by linarith only [hv3_lo, b4_v3_hi, ha3_lo, b4_a3_hi, b4_c3_hi, b4_c3_lo, hz3_hi, b4_z3_lo]) (by linarith only [hv3_lo, b4_v3_hi, ha3_lo, b4_a3_hi, b4_c3_hi, b4_c3_lo, hz3_hi, b4_z3_lo]) (by linarith only [hv3_lo, b4_v3_hi, ha3_lo, b4_a3_hi, b4_c3_hi, b4_c3_lo, hz3_hi, b4_z3_lo]) (by linarith only [hv3_lo, b4_v3_hi, ha3_lo, b4_a3_hi, b4_c3_hi, b4_c3_lo, hz3_hi, b4_z3_lo]) qLiLo
  have s5_TiRo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))) :=
    circle_secant_nonneg (x := 5 + u0 - a1) (y := 3 - w0 - c1)
    (xlo := (99 / 20)) (xhi := (51 / 10)) (ylo := (11 / 4)) (yhi := (31 / 10))
    (by linarith only [hu0_lo, b4_u0_hi, ha1_lo, b4_a1_hi, hw0_lo, b4_w0_hi, b4_c1_hi, b4_c1_lo]) (by linarith only [hu0_lo, b4_u0_hi, ha1_lo, b4_a1_hi, hw0_lo, b4_w0_hi, b4_c1_hi, b4_c1_lo]) (by linarith only [hu0_lo, b4_u0_hi, ha1_lo, b4_a1_hi, hw0_lo, b4_w0_hi, b4_c1_hi, b4_c1_lo]) (by linarith only [hu0_lo, b4_u0_hi, ha1_lo, b4_a1_hi, hw0_lo, b4_w0_hi, b4_c1_hi, b4_c1_lo]) qTiRo
  have s5_BiLo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))) :=
    circle_secant_nonneg (x := 5 + u2 - a3) (y := 3 - c3 - w2)
    (xlo := (99 / 20)) (xhi := (51 / 10)) (ylo := (11 / 4)) (yhi := (31 / 10))
    (by linarith only [hu2_lo, b4_u2_hi, ha3_lo, b4_a3_hi, b4_c3_hi, b4_c3_lo, hw2_lo, b4_w2_hi]) (by linarith only [hu2_lo, b4_u2_hi, ha3_lo, b4_a3_hi, b4_c3_hi, b4_c3_lo, hw2_lo, b4_w2_hi]) (by linarith only [hu2_lo, b4_u2_hi, ha3_lo, b4_a3_hi, b4_c3_hi, b4_c3_lo, hw2_lo, b4_w2_hi]) (by linarith only [hu2_lo, b4_u2_hi, ha3_lo, b4_a3_hi, b4_c3_hi, b4_c3_lo, hw2_lo, b4_w2_hi]) qBiLo
  exact ⟨s5_ToTi, s5_RiRo, s5_BiBo, s5_LiLo, s5_TiRo, s5_BiLo⟩

private lemma center_tb_sec5_b {a0 b0 u0 w0 v1 z1 u2 w2 a2 b2 v3 z3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (b4_a0_hi : a0 ≤ (3 / 20))
    (hb0_lo : 0 ≤ b0)
    (b4_b0_hi : b0 ≤ (1 / 10))
    (hu0_lo : 0 ≤ u0)
    (b4_u0_hi : u0 ≤ (1 / 10))
    (hw0_lo : 0 ≤ w0)
    (b4_w0_hi : w0 ≤ (3 / 20))
    (hv1_lo : 0 ≤ v1)
    (b4_v1_hi : v1 ≤ (3 / 20))
    (hz1_hi : z1 ≤ 1 / 20)
    (b4_z1_lo : -(3 / 20) ≤ z1)
    (hu2_lo : 0 ≤ u2)
    (b4_u2_hi : u2 ≤ (1 / 10))
    (hw2_lo : 0 ≤ w2)
    (b4_w2_hi : w2 ≤ (3 / 20))
    (ha2_lo : 0 ≤ a2)
    (b4_a2_hi : a2 ≤ (3 / 20))
    (hb2_lo : 0 ≤ b2)
    (b4_b2_hi : b2 ≤ (1 / 10))
    (hv3_lo : 0 ≤ v3)
    (b4_v3_hi : v3 ≤ (3 / 20))
    (hz3_hi : z3 ≤ 1 / 20)
    (b4_z3_lo : -(3 / 20) ≤ z3)
    (b4_dTL_hi : dTL ≤ (1 / 4))
    (b4_dTL_lo : -(3 / 20) ≤ dTL)
    (b4_dBR_hi : dBR ≤ (3 / 20))
    (b4_dBR_lo : -(1 / 4) ≤ dBR)
    (qTiLi : 34 ≤ (5 + v3 - u0) ^ 2 + (3 + z3 - w0) ^ 2)
    (qRiBi : 34 ≤ (5 + v1 - u2) ^ 2 + (3 + z1 - w2) ^ 2)
    (qToCTL : 34 ≤ (5 + b0) ^ 2 + (3 - a0 - dTL) ^ 2)
    (qLiCTL : 34 ≤ (5 - v3) ^ 2 + (3 + dTL + z3) ^ 2)
    (qBoCBR : 34 ≤ (5 + b2) ^ 2 + (3 + dBR - a2) ^ 2)
    (qRiCBR : 34 ≤ (5 - v1) ^ 2 + (3 + z1 - dBR) ^ 2) :
    0 ≤ (((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))) ∧ 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))) ∧ 0 ≤ ((5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))) ∧ 0 ≤ (((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))) ∧ 0 ≤ ((5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))) ∧ 0 ≤ (((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))) := by
  have s5_TiLi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))) :=
    circle_secant_nonneg (x := 5 + v3 - u0) (y := 3 + z3 - w0)
    (xlo := (49 / 10)) (xhi := (103 / 20)) (ylo := (27 / 10)) (yhi := (61 / 20))
    (by linarith only [hv3_lo, b4_v3_hi, hu0_lo, b4_u0_hi, hz3_hi, b4_z3_lo, hw0_lo, b4_w0_hi]) (by linarith only [hv3_lo, b4_v3_hi, hu0_lo, b4_u0_hi, hz3_hi, b4_z3_lo, hw0_lo, b4_w0_hi]) (by linarith only [hv3_lo, b4_v3_hi, hu0_lo, b4_u0_hi, hz3_hi, b4_z3_lo, hw0_lo, b4_w0_hi]) (by linarith only [hv3_lo, b4_v3_hi, hu0_lo, b4_u0_hi, hz3_hi, b4_z3_lo, hw0_lo, b4_w0_hi]) qTiLi
  have s5_RiBi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))) :=
    circle_secant_nonneg (x := 5 + v1 - u2) (y := 3 + z1 - w2)
    (xlo := (49 / 10)) (xhi := (103 / 20)) (ylo := (27 / 10)) (yhi := (61 / 20))
    (by linarith only [hv1_lo, b4_v1_hi, hu2_lo, b4_u2_hi, hz1_hi, b4_z1_lo, hw2_lo, b4_w2_hi]) (by linarith only [hv1_lo, b4_v1_hi, hu2_lo, b4_u2_hi, hz1_hi, b4_z1_lo, hw2_lo, b4_w2_hi]) (by linarith only [hv1_lo, b4_v1_hi, hu2_lo, b4_u2_hi, hz1_hi, b4_z1_lo, hw2_lo, b4_w2_hi]) (by linarith only [hv1_lo, b4_v1_hi, hu2_lo, b4_u2_hi, hz1_hi, b4_z1_lo, hw2_lo, b4_w2_hi]) qRiBi
  have s5_ToCTL : 0 ≤ ((5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))) :=
    circle_secant_nonneg (x := 5 + b0) (y := 3 - a0 - dTL)
    (xlo := 5) (xhi := (51 / 10)) (ylo := (13 / 5)) (yhi := (63 / 20))
    (by linarith only [hb0_lo, b4_b0_hi, ha0_lo, b4_a0_hi, b4_dTL_hi, b4_dTL_lo]) (by linarith only [hb0_lo, b4_b0_hi, ha0_lo, b4_a0_hi, b4_dTL_hi, b4_dTL_lo]) (by linarith only [hb0_lo, b4_b0_hi, ha0_lo, b4_a0_hi, b4_dTL_hi, b4_dTL_lo]) (by linarith only [hb0_lo, b4_b0_hi, ha0_lo, b4_a0_hi, b4_dTL_hi, b4_dTL_lo]) qToCTL
  have s5_LiCTL : 0 ≤ (((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))) :=
    circle_secant_nonneg (x := 5 - v3) (y := 3 + dTL + z3)
    (xlo := (97 / 20)) (xhi := 5) (ylo := (27 / 10)) (yhi := (33 / 10))
    (by linarith only [hv3_lo, b4_v3_hi, b4_dTL_hi, b4_dTL_lo, hz3_hi, b4_z3_lo]) (by linarith only [hv3_lo, b4_v3_hi, b4_dTL_hi, b4_dTL_lo, hz3_hi, b4_z3_lo]) (by linarith only [hv3_lo, b4_v3_hi, b4_dTL_hi, b4_dTL_lo, hz3_hi, b4_z3_lo]) (by linarith only [hv3_lo, b4_v3_hi, b4_dTL_hi, b4_dTL_lo, hz3_hi, b4_z3_lo]) qLiCTL
  have s5_BoCBR : 0 ≤ ((5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))) :=
    circle_secant_nonneg (x := 5 + b2) (y := 3 + dBR - a2)
    (xlo := 5) (xhi := (51 / 10)) (ylo := (13 / 5)) (yhi := (63 / 20))
    (by linarith only [hb2_lo, b4_b2_hi, ha2_lo, b4_a2_hi, b4_dBR_hi, b4_dBR_lo]) (by linarith only [hb2_lo, b4_b2_hi, ha2_lo, b4_a2_hi, b4_dBR_hi, b4_dBR_lo]) (by linarith only [hb2_lo, b4_b2_hi, ha2_lo, b4_a2_hi, b4_dBR_hi, b4_dBR_lo]) (by linarith only [hb2_lo, b4_b2_hi, ha2_lo, b4_a2_hi, b4_dBR_hi, b4_dBR_lo]) qBoCBR
  have s5_RiCBR : 0 ≤ (((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))) :=
    circle_secant_nonneg (x := 5 - v1) (y := 3 + z1 - dBR)
    (xlo := (97 / 20)) (xhi := 5) (ylo := (27 / 10)) (yhi := (33 / 10))
    (by linarith only [hv1_lo, b4_v1_hi, hz1_hi, b4_z1_lo, b4_dBR_hi, b4_dBR_lo]) (by linarith only [hv1_lo, b4_v1_hi, hz1_hi, b4_z1_lo, b4_dBR_hi, b4_dBR_lo]) (by linarith only [hv1_lo, b4_v1_hi, hz1_hi, b4_z1_lo, b4_dBR_hi, b4_dBR_lo]) (by linarith only [hv1_lo, b4_v1_hi, hz1_hi, b4_z1_lo, b4_dBR_hi, b4_dBR_lo]) qRiCBR
  exact ⟨s5_TiLi, s5_RiBi, s5_ToCTL, s5_LiCTL, s5_BoCBR, s5_RiCBR⟩

private lemma center_tb_iter5_1 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hu0_lo : 0 ≤ u0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_RiRo : 0 ≤ (((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_BiBo : 0 ≤ (((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_LiLo : 0 ≤ (((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_TiRo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_BiLo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_TiLi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_LiCTL : 0 ≤ (((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_RiCBR : 0 ≤ (((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10)))) :
    a0 ≤ (1 / 20) ∧ b0 ≤ (1 / 20) := by
  set e5_ToTi : ℝ := ((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_ToTi : 0 ≤ e5_ToTi := hs_ToTi
  set e5_RiRo : ℝ := ((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_RiRo : 0 ≤ e5_RiRo := hs_RiRo
  set e5_BiBo : ℝ := ((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_BiBo : 0 ≤ e5_BiBo := hs_BiBo
  set e5_LiLo : ℝ := ((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_LiLo : 0 ≤ e5_LiLo := hs_LiLo
  set e5_TiRo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_TiRo : 0 ≤ e5_TiRo := hs_TiRo
  set e5_BiLo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_BiLo : 0 ≤ e5_BiLo := hs_BiLo
  set e5_TiLi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_TiLi : 0 ≤ e5_TiLi := hs_TiLi
  set e5_RiBi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_RiBi : 0 ≤ e5_RiBi := hs_RiBi
  set e5_ToCTL : ℝ := (5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_ToCTL : 0 ≤ e5_ToCTL := hs_ToCTL
  set e5_LiCTL : ℝ := ((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_LiCTL : 0 ≤ e5_LiCTL := hs_LiCTL
  set e5_BoCBR : ℝ := (5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_BoCBR : 0 ≤ e5_BoCBR := hs_BoCBR
  set e5_RiCBR : ℝ := ((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_RiCBR : 0 ≤ e5_RiCBR := hs_RiCBR
  have b5_a0_hi : a0 ≤ (1 / 20) := by
    have h0 : (1 / 20) - a0 = (643262719541587442711 / 22250715292558871664000) + (682050408841839733 / 436630990827293400) * b0 + (130989891281930957 / 82263809866011800) * u0 + (570082894975 / 345976366944) * a1 + (52006493243 / 54336031988) * w2 + (2329538745 / 54336031988) * a2 + (907363497051 / 541142522656) * a3 + (619496466955127 / 3796791224585160) * e5_ToTi + (360401375 / 4435594448) * e5_RiRo + (100591455 / 27168015994) * e5_BiBo + (22371460605 / 270571261328) * e5_LiLo + (21984483875 / 259482275208) * e5_TiRo + (191209065 / 2217797224) * e5_BiLo + (106385243761017 / 1265597074861720) * e5_TiLi + (183201785 / 2217797224) * e5_RiBi + (13302070475733 / 3638591590227445) * e5_ToCTL + (4434023491911 / 1265597074861720) * e5_LiCTL + (995955 / 277224653) * e5_BoCBR + (7635655 / 2217797224) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (643262719541587442711 / 22250715292558871664000) + (682050408841839733 / 436630990827293400) * b0 + (130989891281930957 / 82263809866011800) * u0 + (570082894975 / 345976366944) * a1 + (52006493243 / 54336031988) * w2 + (2329538745 / 54336031988) * a2 + (907363497051 / 541142522656) * a3 + (619496466955127 / 3796791224585160) * e5_ToTi + (360401375 / 4435594448) * e5_RiRo + (100591455 / 27168015994) * e5_BiBo + (22371460605 / 270571261328) * e5_LiLo + (21984483875 / 259482275208) * e5_TiRo + (191209065 / 2217797224) * e5_BiLo + (106385243761017 / 1265597074861720) * e5_TiLi + (183201785 / 2217797224) * e5_RiBi + (13302070475733 / 3638591590227445) * e5_ToCTL + (4434023491911 / 1265597074861720) * e5_LiCTL + (995955 / 277224653) * e5_BoCBR + (7635655 / 2217797224) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  have b5_b0_hi : b0 ≤ (1 / 20) := by
    have h0 : (1 / 20) - b0 = (55903266567196607733 / 1512378924864729048400) + (31910958195 / 52006493243) * a0 + (50453489950435 / 25379168702584) * a1 + (392969673845792871 / 385810950220594145) * u2 + (163415510928156252 / 290842100935524817) * w2 + (15043937989767453 / 290842100935524817) * a2 + (280787097525 / 5408675297272) * a3 + (5312851765 / 52006493243) * e5_ToTi + (1243953791925 / 12689584351292) * e5_RiRo + (1299219954652854 / 290842100935524817) * e5_BiBo + (532533375 / 208025972972) * e5_LiLo + (31896251075 / 312038959458) * e5_TiRo + (59170375 / 22166702038) * e5_BiLo + (270701145 / 104012986486) * e5_TiLi + (1183099572424029 / 11871106160633666) * e5_RiBi + (5886540 / 52006493243) * e5_ToCTL + (11282535 / 104012986486) * e5_LiCTL + (25727127814908 / 5935553080316833) * e5_BoCBR + (49310328311907 / 11871106160633666) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (55903266567196607733 / 1512378924864729048400) + (31910958195 / 52006493243) * a0 + (50453489950435 / 25379168702584) * a1 + (392969673845792871 / 385810950220594145) * u2 + (163415510928156252 / 290842100935524817) * w2 + (15043937989767453 / 290842100935524817) * a2 + (280787097525 / 5408675297272) * a3 + (5312851765 / 52006493243) * e5_ToTi + (1243953791925 / 12689584351292) * e5_RiRo + (1299219954652854 / 290842100935524817) * e5_BiBo + (532533375 / 208025972972) * e5_LiLo + (31896251075 / 312038959458) * e5_TiRo + (59170375 / 22166702038) * e5_BiLo + (270701145 / 104012986486) * e5_TiLi + (1183099572424029 / 11871106160633666) * e5_RiBi + (5886540 / 52006493243) * e5_ToCTL + (11282535 / 104012986486) * e5_LiCTL + (25727127814908 / 5935553080316833) * e5_BoCBR + (49310328311907 / 11871106160633666) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b5_a0_hi, b5_b0_hi⟩

private lemma center_tb_iter5_2 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_RiRo : 0 ≤ (((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_BiBo : 0 ≤ (((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_LiLo : 0 ≤ (((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_TiRo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_BiLo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_TiLi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_LiCTL : 0 ≤ (((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_RiCBR : 0 ≤ (((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10)))) :
    u0 ≤ (1 / 20) ∧ w0 ≤ (1 / 20) := by
  set e5_ToTi : ℝ := ((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_ToTi : 0 ≤ e5_ToTi := hs_ToTi
  set e5_RiRo : ℝ := ((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_RiRo : 0 ≤ e5_RiRo := hs_RiRo
  set e5_BiBo : ℝ := ((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_BiBo : 0 ≤ e5_BiBo := hs_BiBo
  set e5_LiLo : ℝ := ((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_LiLo : 0 ≤ e5_LiLo := hs_LiLo
  set e5_TiRo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_TiRo : 0 ≤ e5_TiRo := hs_TiRo
  set e5_BiLo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_BiLo : 0 ≤ e5_BiLo := hs_BiLo
  set e5_TiLi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_TiLi : 0 ≤ e5_TiLi := hs_TiLi
  set e5_RiBi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_RiBi : 0 ≤ e5_RiBi := hs_RiBi
  set e5_ToCTL : ℝ := (5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_ToCTL : 0 ≤ e5_ToCTL := hs_ToCTL
  set e5_LiCTL : ℝ := ((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_LiCTL : 0 ≤ e5_LiCTL := hs_LiCTL
  set e5_BoCBR : ℝ := (5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_BoCBR : 0 ≤ e5_BoCBR := hs_BoCBR
  set e5_RiCBR : ℝ := ((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_RiCBR : 0 ≤ e5_RiCBR := hs_RiCBR
  have b5_u0_hi : u0 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u0 = (27252699849 / 646116936560) + (111277725 / 351150509) * a0 + (354066940344338546 / 747036614190131417) * b0 + (6966633092962125 / 259838822327002232) * a1 + (111277725 / 351150509) * a2 + (385810950220594145 / 747036614190131417) * b2 + (266778312187919675 / 259838822327002232) * a3 + (1645771072559120 / 32479852790875279) * e5_ToTi + (171765514366875 / 129919411163501116) * e5_RiRo + (1713629152670825 / 32479852790875279) * e5_BiBo + (6577540887172125 / 129919411163501116) * e5_LiLo + (89552960481875 / 64959705581750558) * e5_TiRo + (10287948567115375 / 194879116745251674) * e5_BiLo + (3343542269893995 / 64959705581750558) * e5_TiLi + (87313065421725 / 64959705581750558) * e5_RiBi + (1672263307969020 / 747036614190131417) * e5_ToCTL + (139355275664085 / 64959705581750558) * e5_LiCTL + (43669385288100 / 747036614190131417) * e5_BoCBR + (3639115440675 / 64959705581750558) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (27252699849 / 646116936560) + (111277725 / 351150509) * a0 + (354066940344338546 / 747036614190131417) * b0 + (6966633092962125 / 259838822327002232) * a1 + (111277725 / 351150509) * a2 + (385810950220594145 / 747036614190131417) * b2 + (266778312187919675 / 259838822327002232) * a3 + (1645771072559120 / 32479852790875279) * e5_ToTi + (171765514366875 / 129919411163501116) * e5_RiRo + (1713629152670825 / 32479852790875279) * e5_BiBo + (6577540887172125 / 129919411163501116) * e5_LiLo + (89552960481875 / 64959705581750558) * e5_TiRo + (10287948567115375 / 194879116745251674) * e5_BiLo + (3343542269893995 / 64959705581750558) * e5_TiLi + (87313065421725 / 64959705581750558) * e5_RiBi + (1672263307969020 / 747036614190131417) * e5_ToCTL + (139355275664085 / 64959705581750558) * e5_LiCTL + (43669385288100 / 747036614190131417) * e5_BoCBR + (3639115440675 / 64959705581750558) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  have b5_w0_hi : w0 ≤ (1 / 20) := by
    have h0 : (1 / 20) - w0 = (84420634419622368559 / 2662095556522099600500) + (2329538745 / 52006493243) * a0 + (44460811355499 / 25379168702584) * a1 + (4205355995978327848 / 133104777826104980025) * u2 + (682050408841839733 / 682588604236435795) * w2 + (31113542842739487 / 682588604236435795) * a2 + (27934061853775 / 16226025891816) * a3 + (201182910 / 52006493243) * e5_ToTi + (1096201569645 / 12689584351292) * e5_RiRo + (2687018236098066 / 682588604236435795) * e5_BiBo + (17659667375 / 208025972972) * e5_LiLo + (9369244185 / 104012986486) * e5_TiRo + (17659667375 / 199500318342) * e5_BiLo + (8976887465 / 104012986486) * e5_TiLi + (5212876944289833 / 59355530803168330) * e5_RiBi + (195207180 / 52006493243) * e5_ToCTL + (374147095 / 104012986486) * e5_LiCTL + (2607205813243668 / 682588604236435795) * e5_BoCBR + (217267151103639 / 59355530803168330) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (84420634419622368559 / 2662095556522099600500) + (2329538745 / 52006493243) * a0 + (44460811355499 / 25379168702584) * a1 + (4205355995978327848 / 133104777826104980025) * u2 + (682050408841839733 / 682588604236435795) * w2 + (31113542842739487 / 682588604236435795) * a2 + (27934061853775 / 16226025891816) * a3 + (201182910 / 52006493243) * e5_ToTi + (1096201569645 / 12689584351292) * e5_RiRo + (2687018236098066 / 682588604236435795) * e5_BiBo + (17659667375 / 208025972972) * e5_LiLo + (9369244185 / 104012986486) * e5_TiRo + (17659667375 / 199500318342) * e5_BiLo + (8976887465 / 104012986486) * e5_TiLi + (5212876944289833 / 59355530803168330) * e5_RiBi + (195207180 / 52006493243) * e5_ToCTL + (374147095 / 104012986486) * e5_LiCTL + (2607205813243668 / 682588604236435795) * e5_BoCBR + (217267151103639 / 59355530803168330) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b5_u0_hi, b5_w0_hi⟩

private lemma center_tb_iter5_3 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (ha2_lo : 0 ≤ a2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_RiRo : 0 ≤ (((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_BiBo : 0 ≤ (((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_LiLo : 0 ≤ (((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_TiRo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_BiLo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_TiLi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_LiCTL : 0 ≤ (((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_RiCBR : 0 ≤ (((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10)))) :
    v1 ≤ (1 / 20) ∧ -(1 / 20) ≤ z1 := by
  set e5_ToTi : ℝ := ((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_ToTi : 0 ≤ e5_ToTi := hs_ToTi
  set e5_RiRo : ℝ := ((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_RiRo : 0 ≤ e5_RiRo := hs_RiRo
  set e5_BiBo : ℝ := ((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_BiBo : 0 ≤ e5_BiBo := hs_BiBo
  set e5_LiLo : ℝ := ((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_LiLo : 0 ≤ e5_LiLo := hs_LiLo
  set e5_TiRo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_TiRo : 0 ≤ e5_TiRo := hs_TiRo
  set e5_BiLo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_BiLo : 0 ≤ e5_BiLo := hs_BiLo
  set e5_TiLi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_TiLi : 0 ≤ e5_TiLi := hs_TiLi
  set e5_RiBi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_RiBi : 0 ≤ e5_RiBi := hs_RiBi
  set e5_ToCTL : ℝ := (5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_ToCTL : 0 ≤ e5_ToCTL := hs_ToCTL
  set e5_LiCTL : ℝ := ((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_LiCTL : 0 ≤ e5_LiCTL := hs_LiCTL
  set e5_BoCBR : ℝ := (5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_BoCBR : 0 ≤ e5_BoCBR := hs_BoCBR
  set e5_RiCBR : ℝ := ((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_RiCBR : 0 ≤ e5_RiCBR := hs_RiCBR
  have b5_v1_hi : v1 ≤ (1 / 20) := by
    have h0 : (1 / 20) - v1 = (4511858531853378983 / 142560308491347410300) + (3067376514042672 / 109661775762574931) * a0 + (3187093386497704 / 145469702542191235) * u0 + (67080060376067208 / 109661775762574931) * w0 + (11654781490 / 11083351019) * a1 + (545361240 / 852565463) * a2 + (55908641910 / 52006493243) * a3 + (264903828916896 / 109661775762574931) * e5_ToTi + (44208300 / 852565463) * e5_RiRo + (47098320 / 852565463) * e5_BiBo + (2756906100 / 52006493243) * e5_LiLo + (29472200 / 545082837) * e5_TiRo + (47126600 / 852565463) * e5_BiLo + (5244076507176 / 97304148857653) * e5_TiLi + (1199880 / 852565463) * e5_RiBi + (5245620374592 / 2237995423726019) * e5_ToCTL + (218567515608 / 97304148857653) * e5_LiCTL + (45699360 / 852565463) * e5_BoCBR + (43795220 / 852565463) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (4511858531853378983 / 142560308491347410300) + (3067376514042672 / 109661775762574931) * a0 + (3187093386497704 / 145469702542191235) * u0 + (67080060376067208 / 109661775762574931) * w0 + (11654781490 / 11083351019) * a1 + (545361240 / 852565463) * a2 + (55908641910 / 52006493243) * a3 + (264903828916896 / 109661775762574931) * e5_ToTi + (44208300 / 852565463) * e5_RiRo + (47098320 / 852565463) * e5_BiBo + (2756906100 / 52006493243) * e5_LiLo + (29472200 / 545082837) * e5_TiRo + (47126600 / 852565463) * e5_BiLo + (5244076507176 / 97304148857653) * e5_TiLi + (1199880 / 852565463) * e5_RiBi + (5245620374592 / 2237995423726019) * e5_ToCTL + (218567515608 / 97304148857653) * e5_LiCTL + (45699360 / 852565463) * e5_BoCBR + (43795220 / 852565463) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  have b5_z1_lo : -(1 / 20) ≤ z1 := by
    have h0 : z1 + (1 / 20) = (1642116927094779379 / 52888329938735655000) + (41180737564776 / 6780555120350725) * a0 + (84925620945189 / 691893379627625) * u0 + (434895544509659 / 6780555120350725) * w0 + (3354592984 / 2055901575) * u2 + (11283336 / 10543085) * a2 + (5854645159 / 25081999215) * a3 + (3556438216368 / 6780555120350725) * e5_ToTi + (974448 / 10543085) * e5_BiBo + (1480502 / 128625637) * e5_LiLo + (2961004 / 246708189) * e5_BiLo + (70403792108 / 6016464170675) * e5_TiLi + (788 / 9355) * e5_RiBi + (70424519136 / 138378675925525) * e5_ToCTL + (2934354964 / 6016464170675) * e5_LiCTL + (19296 / 215165) * e5_BoCBR + (804 / 9355) * e5_RiCBR := by dsimp only [e5_ToTi, e5_BiBo, e5_LiLo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (1642116927094779379 / 52888329938735655000) + (41180737564776 / 6780555120350725) * a0 + (84925620945189 / 691893379627625) * u0 + (434895544509659 / 6780555120350725) * w0 + (3354592984 / 2055901575) * u2 + (11283336 / 10543085) * a2 + (5854645159 / 25081999215) * a3 + (3556438216368 / 6780555120350725) * e5_ToTi + (974448 / 10543085) * e5_BiBo + (1480502 / 128625637) * e5_LiLo + (2961004 / 246708189) * e5_BiLo + (70403792108 / 6016464170675) * e5_TiLi + (788 / 9355) * e5_RiBi + (70424519136 / 138378675925525) * e5_ToCTL + (2934354964 / 6016464170675) * e5_LiCTL + (19296 / 215165) * e5_BoCBR + (804 / 9355) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b5_v1_hi, b5_z1_lo⟩

private lemma center_tb_iter5_4 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_RiRo : 0 ≤ (((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_BiBo : 0 ≤ (((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_LiLo : 0 ≤ (((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_TiRo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_BiLo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_TiLi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_LiCTL : 0 ≤ (((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_RiCBR : 0 ≤ (((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10)))) :
    c1 ≤ (1 / 20) ∧ -(1 / 20) ≤ c1 := by
  set e5_ToTi : ℝ := ((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_ToTi : 0 ≤ e5_ToTi := hs_ToTi
  set e5_RiRo : ℝ := ((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_RiRo : 0 ≤ e5_RiRo := hs_RiRo
  set e5_BiBo : ℝ := ((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_BiBo : 0 ≤ e5_BiBo := hs_BiBo
  set e5_LiLo : ℝ := ((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_LiLo : 0 ≤ e5_LiLo := hs_LiLo
  set e5_TiRo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_TiRo : 0 ≤ e5_TiRo := hs_TiRo
  set e5_BiLo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_BiLo : 0 ≤ e5_BiLo := hs_BiLo
  set e5_TiLi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_TiLi : 0 ≤ e5_TiLi := hs_TiLi
  set e5_RiBi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_RiBi : 0 ≤ e5_RiBi := hs_RiBi
  set e5_ToCTL : ℝ := (5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_ToCTL : 0 ≤ e5_ToCTL := hs_ToCTL
  set e5_LiCTL : ℝ := ((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_LiCTL : 0 ≤ e5_LiCTL := hs_LiCTL
  set e5_BoCBR : ℝ := (5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_BoCBR : 0 ≤ e5_BoCBR := hs_BoCBR
  set e5_RiCBR : ℝ := ((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_RiCBR : 0 ≤ e5_RiCBR := hs_RiCBR
  have b5_c1_hi : c1 ≤ (1 / 20) := by
    have h0 : (1 / 20) - c1 = (392128712299 / 9691754048400) + (721132633 / 702301018) * a0 + (37503579405421298819 / 22411098425703942510) * b0 + (2681875536171680701 / 1559032933962013392) * a1 + (18831615 / 702301018) * a2 + (65291083883485163 / 1494073228380262834) * b2 + (45147098985647945 / 519677644654004464) * a3 + (33315398104636063 / 194879116745251674) * e5_ToTi + (29068010123625 / 259838822327002232) * e5_RiRo + (289998779682755 / 64959705581750558) * e5_BiBo + (1113122303982975 / 259838822327002232) * e5_LiLo + (200012413222120265 / 1169274700471510044) * e5_TiRo + (1741037449819525 / 389758233490503348) * e5_BiLo + (565830230289753 / 129919411163501116) * e5_TiLi + (14776057225215 / 129919411163501116) * e5_RiBi + (141499202981994 / 747036614190131417) * e5_ToCTL + (23583200496999 / 129919411163501116) * e5_LiCTL + (3695101832070 / 747036614190131417) * e5_BoCBR + (615850305345 / 129919411163501116) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (392128712299 / 9691754048400) + (721132633 / 702301018) * a0 + (37503579405421298819 / 22411098425703942510) * b0 + (2681875536171680701 / 1559032933962013392) * a1 + (18831615 / 702301018) * a2 + (65291083883485163 / 1494073228380262834) * b2 + (45147098985647945 / 519677644654004464) * a3 + (33315398104636063 / 194879116745251674) * e5_ToTi + (29068010123625 / 259838822327002232) * e5_RiRo + (289998779682755 / 64959705581750558) * e5_BiBo + (1113122303982975 / 259838822327002232) * e5_LiLo + (200012413222120265 / 1169274700471510044) * e5_TiRo + (1741037449819525 / 389758233490503348) * e5_BiLo + (565830230289753 / 129919411163501116) * e5_TiLi + (14776057225215 / 129919411163501116) * e5_RiBi + (141499202981994 / 747036614190131417) * e5_ToCTL + (23583200496999 / 129919411163501116) * e5_LiCTL + (3695101832070 / 747036614190131417) * e5_BoCBR + (615850305345 / 129919411163501116) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  have b5_c1_lo : -(1 / 20) ≤ c1 := by
    have h0 : c1 + (1 / 20) = (4839456851 / 128625637000) + (98 / 61) * a1 + (114725439 / 65625325) * u2 + (587497409 / 643128185) * w2 + (55630776 / 643128185) * a2 + (10 / 61) * e5_RiRo + (4804368 / 643128185) * e5_BiBo + (95108 / 570655) * e5_RiBi + (95136 / 13125065) * e5_BoCBR + (3964 / 570655) * e5_RiCBR := by dsimp only [e5_RiRo, e5_BiBo, e5_RiBi, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (4839456851 / 128625637000) + (98 / 61) * a1 + (114725439 / 65625325) * u2 + (587497409 / 643128185) * w2 + (55630776 / 643128185) * a2 + (10 / 61) * e5_RiRo + (4804368 / 643128185) * e5_BiBo + (95108 / 570655) * e5_RiBi + (95136 / 13125065) * e5_BoCBR + (3964 / 570655) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b5_c1_hi, b5_c1_lo⟩

private lemma center_tb_iter5_5 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_RiRo : 0 ≤ (((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_BiBo : 0 ≤ (((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_LiLo : 0 ≤ (((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_TiRo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_BiLo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_TiLi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_LiCTL : 0 ≤ (((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_RiCBR : 0 ≤ (((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10)))) :
    u2 ≤ (1 / 20) ∧ w2 ≤ (1 / 20) := by
  set e5_ToTi : ℝ := ((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_ToTi : 0 ≤ e5_ToTi := hs_ToTi
  set e5_RiRo : ℝ := ((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_RiRo : 0 ≤ e5_RiRo := hs_RiRo
  set e5_BiBo : ℝ := ((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_BiBo : 0 ≤ e5_BiBo := hs_BiBo
  set e5_LiLo : ℝ := ((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_LiLo : 0 ≤ e5_LiLo := hs_LiLo
  set e5_TiRo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_TiRo : 0 ≤ e5_TiRo := hs_TiRo
  set e5_BiLo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_BiLo : 0 ≤ e5_BiLo := hs_BiLo
  set e5_TiLi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_TiLi : 0 ≤ e5_TiLi := hs_TiLi
  set e5_RiBi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_RiBi : 0 ≤ e5_RiBi := hs_RiBi
  set e5_ToCTL : ℝ := (5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_ToCTL : 0 ≤ e5_ToCTL := hs_ToCTL
  set e5_LiCTL : ℝ := ((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_LiCTL : 0 ≤ e5_LiCTL := hs_LiCTL
  set e5_BoCBR : ℝ := (5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_BoCBR : 0 ≤ e5_BoCBR := hs_BoCBR
  set e5_RiCBR : ℝ := ((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_RiCBR : 0 ≤ e5_RiCBR := hs_RiCBR
  have b5_u2_hi : u2 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u2 = (27252699849 / 646116936560) + (111277725 / 351150509) * a0 + (385810950220594145 / 747036614190131417) * b0 + (266778312187919675 / 259838822327002232) * a1 + (111277725 / 351150509) * a2 + (354066940344338546 / 747036614190131417) * b2 + (6966633092962125 / 259838822327002232) * a3 + (1713629152670825 / 32479852790875279) * e5_ToTi + (6577540887172125 / 129919411163501116) * e5_RiRo + (1645771072559120 / 32479852790875279) * e5_BiBo + (171765514366875 / 129919411163501116) * e5_LiLo + (10287948567115375 / 194879116745251674) * e5_TiRo + (89552960481875 / 64959705581750558) * e5_BiLo + (87313065421725 / 64959705581750558) * e5_TiLi + (3343542269893995 / 64959705581750558) * e5_RiBi + (43669385288100 / 747036614190131417) * e5_ToCTL + (3639115440675 / 64959705581750558) * e5_LiCTL + (1672263307969020 / 747036614190131417) * e5_BoCBR + (139355275664085 / 64959705581750558) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (27252699849 / 646116936560) + (111277725 / 351150509) * a0 + (385810950220594145 / 747036614190131417) * b0 + (266778312187919675 / 259838822327002232) * a1 + (111277725 / 351150509) * a2 + (354066940344338546 / 747036614190131417) * b2 + (6966633092962125 / 259838822327002232) * a3 + (1713629152670825 / 32479852790875279) * e5_ToTi + (6577540887172125 / 129919411163501116) * e5_RiRo + (1645771072559120 / 32479852790875279) * e5_BiBo + (171765514366875 / 129919411163501116) * e5_LiLo + (10287948567115375 / 194879116745251674) * e5_TiRo + (89552960481875 / 64959705581750558) * e5_BiLo + (87313065421725 / 64959705581750558) * e5_TiLi + (3343542269893995 / 64959705581750558) * e5_RiBi + (43669385288100 / 747036614190131417) * e5_ToCTL + (3639115440675 / 64959705581750558) * e5_LiCTL + (1672263307969020 / 747036614190131417) * e5_BoCBR + (139355275664085 / 64959705581750558) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  have b5_w2_hi : w2 ≤ (1 / 20) := by
    have h0 : (1 / 20) - w2 = (84420634419622368559 / 2662095556522099600500) + (31113542842739487 / 682588604236435795) * a0 + (4205355995978327848 / 133104777826104980025) * u0 + (682050408841839733 / 682588604236435795) * w0 + (27934061853775 / 16226025891816) * a1 + (2329538745 / 52006493243) * a2 + (44460811355499 / 25379168702584) * a3 + (2687018236098066 / 682588604236435795) * e5_ToTi + (17659667375 / 208025972972) * e5_RiRo + (201182910 / 52006493243) * e5_BiBo + (1096201569645 / 12689584351292) * e5_LiLo + (17659667375 / 199500318342) * e5_TiRo + (9369244185 / 104012986486) * e5_BiLo + (5212876944289833 / 59355530803168330) * e5_TiLi + (8976887465 / 104012986486) * e5_RiBi + (2607205813243668 / 682588604236435795) * e5_ToCTL + (217267151103639 / 59355530803168330) * e5_LiCTL + (195207180 / 52006493243) * e5_BoCBR + (374147095 / 104012986486) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (84420634419622368559 / 2662095556522099600500) + (31113542842739487 / 682588604236435795) * a0 + (4205355995978327848 / 133104777826104980025) * u0 + (682050408841839733 / 682588604236435795) * w0 + (27934061853775 / 16226025891816) * a1 + (2329538745 / 52006493243) * a2 + (44460811355499 / 25379168702584) * a3 + (2687018236098066 / 682588604236435795) * e5_ToTi + (17659667375 / 208025972972) * e5_RiRo + (201182910 / 52006493243) * e5_BiBo + (1096201569645 / 12689584351292) * e5_LiLo + (17659667375 / 199500318342) * e5_TiRo + (9369244185 / 104012986486) * e5_BiLo + (5212876944289833 / 59355530803168330) * e5_TiLi + (8976887465 / 104012986486) * e5_RiBi + (2607205813243668 / 682588604236435795) * e5_ToCTL + (217267151103639 / 59355530803168330) * e5_LiCTL + (195207180 / 52006493243) * e5_BoCBR + (374147095 / 104012986486) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b5_u2_hi, b5_w2_hi⟩

private lemma center_tb_iter5_6 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_RiRo : 0 ≤ (((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_BiBo : 0 ≤ (((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_LiLo : 0 ≤ (((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_TiRo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_BiLo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_TiLi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_LiCTL : 0 ≤ (((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_RiCBR : 0 ≤ (((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10)))) :
    a2 ≤ (1 / 20) ∧ b2 ≤ (1 / 20) := by
  set e5_ToTi : ℝ := ((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_ToTi : 0 ≤ e5_ToTi := hs_ToTi
  set e5_RiRo : ℝ := ((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_RiRo : 0 ≤ e5_RiRo := hs_RiRo
  set e5_BiBo : ℝ := ((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_BiBo : 0 ≤ e5_BiBo := hs_BiBo
  set e5_LiLo : ℝ := ((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_LiLo : 0 ≤ e5_LiLo := hs_LiLo
  set e5_TiRo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_TiRo : 0 ≤ e5_TiRo := hs_TiRo
  set e5_BiLo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_BiLo : 0 ≤ e5_BiLo := hs_BiLo
  set e5_TiLi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_TiLi : 0 ≤ e5_TiLi := hs_TiLi
  set e5_RiBi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_RiBi : 0 ≤ e5_RiBi := hs_RiBi
  set e5_ToCTL : ℝ := (5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_ToCTL : 0 ≤ e5_ToCTL := hs_ToCTL
  set e5_LiCTL : ℝ := ((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_LiCTL : 0 ≤ e5_LiCTL := hs_LiCTL
  set e5_BoCBR : ℝ := (5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_BoCBR : 0 ≤ e5_BoCBR := hs_BoCBR
  set e5_RiCBR : ℝ := ((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_RiCBR : 0 ≤ e5_RiCBR := hs_RiCBR
  have b5_a2_hi : a2 ≤ (1 / 20) := by
    have h0 : (1 / 20) - a2 = (643262719541587442711 / 22250715292558871664000) + (2329538745 / 54336031988) * a0 + (52006493243 / 54336031988) * w0 + (907363497051 / 541142522656) * a1 + (130989891281930957 / 82263809866011800) * u2 + (682050408841839733 / 436630990827293400) * b2 + (570082894975 / 345976366944) * a3 + (100591455 / 27168015994) * e5_ToTi + (22371460605 / 270571261328) * e5_RiRo + (619496466955127 / 3796791224585160) * e5_BiBo + (360401375 / 4435594448) * e5_LiLo + (191209065 / 2217797224) * e5_TiRo + (21984483875 / 259482275208) * e5_BiLo + (183201785 / 2217797224) * e5_TiLi + (106385243761017 / 1265597074861720) * e5_RiBi + (995955 / 277224653) * e5_ToCTL + (7635655 / 2217797224) * e5_LiCTL + (13302070475733 / 3638591590227445) * e5_BoCBR + (4434023491911 / 1265597074861720) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (643262719541587442711 / 22250715292558871664000) + (2329538745 / 54336031988) * a0 + (52006493243 / 54336031988) * w0 + (907363497051 / 541142522656) * a1 + (130989891281930957 / 82263809866011800) * u2 + (682050408841839733 / 436630990827293400) * b2 + (570082894975 / 345976366944) * a3 + (100591455 / 27168015994) * e5_ToTi + (22371460605 / 270571261328) * e5_RiRo + (619496466955127 / 3796791224585160) * e5_BiBo + (360401375 / 4435594448) * e5_LiLo + (191209065 / 2217797224) * e5_TiRo + (21984483875 / 259482275208) * e5_BiLo + (183201785 / 2217797224) * e5_TiLi + (106385243761017 / 1265597074861720) * e5_RiBi + (995955 / 277224653) * e5_ToCTL + (7635655 / 2217797224) * e5_LiCTL + (13302070475733 / 3638591590227445) * e5_BoCBR + (4434023491911 / 1265597074861720) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  have b5_b2_hi : b2 ≤ (1 / 20) := by
    have h0 : (1 / 20) - b2 = (55903266567196607733 / 1512378924864729048400) + (15043937989767453 / 290842100935524817) * a0 + (392969673845792871 / 385810950220594145) * u0 + (163415510928156252 / 290842100935524817) * w0 + (280787097525 / 5408675297272) * a1 + (31910958195 / 52006493243) * a2 + (50453489950435 / 25379168702584) * a3 + (1299219954652854 / 290842100935524817) * e5_ToTi + (532533375 / 208025972972) * e5_RiRo + (5312851765 / 52006493243) * e5_BiBo + (1243953791925 / 12689584351292) * e5_LiLo + (59170375 / 22166702038) * e5_TiRo + (31896251075 / 312038959458) * e5_BiLo + (1183099572424029 / 11871106160633666) * e5_TiLi + (270701145 / 104012986486) * e5_RiBi + (25727127814908 / 5935553080316833) * e5_ToCTL + (49310328311907 / 11871106160633666) * e5_LiCTL + (5886540 / 52006493243) * e5_BoCBR + (11282535 / 104012986486) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (55903266567196607733 / 1512378924864729048400) + (15043937989767453 / 290842100935524817) * a0 + (392969673845792871 / 385810950220594145) * u0 + (163415510928156252 / 290842100935524817) * w0 + (280787097525 / 5408675297272) * a1 + (31910958195 / 52006493243) * a2 + (50453489950435 / 25379168702584) * a3 + (1299219954652854 / 290842100935524817) * e5_ToTi + (532533375 / 208025972972) * e5_RiRo + (5312851765 / 52006493243) * e5_BiBo + (1243953791925 / 12689584351292) * e5_LiLo + (59170375 / 22166702038) * e5_TiRo + (31896251075 / 312038959458) * e5_BiLo + (1183099572424029 / 11871106160633666) * e5_TiLi + (270701145 / 104012986486) * e5_RiBi + (25727127814908 / 5935553080316833) * e5_ToCTL + (49310328311907 / 11871106160633666) * e5_LiCTL + (5886540 / 52006493243) * e5_BoCBR + (11282535 / 104012986486) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b5_a2_hi, b5_b2_hi⟩

private lemma center_tb_iter5_7 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hu0_lo : 0 ≤ u0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_RiRo : 0 ≤ (((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_BiBo : 0 ≤ (((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_LiLo : 0 ≤ (((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_TiRo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_BiLo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_TiLi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_LiCTL : 0 ≤ (((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_RiCBR : 0 ≤ (((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10)))) :
    v3 ≤ (1 / 20) ∧ -(1 / 20) ≤ z3 := by
  set e5_ToTi : ℝ := ((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_ToTi : 0 ≤ e5_ToTi := hs_ToTi
  set e5_RiRo : ℝ := ((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_RiRo : 0 ≤ e5_RiRo := hs_RiRo
  set e5_BiBo : ℝ := ((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_BiBo : 0 ≤ e5_BiBo := hs_BiBo
  set e5_LiLo : ℝ := ((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_LiLo : 0 ≤ e5_LiLo := hs_LiLo
  set e5_TiRo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_TiRo : 0 ≤ e5_TiRo := hs_TiRo
  set e5_BiLo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_BiLo : 0 ≤ e5_BiLo := hs_BiLo
  set e5_TiLi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_TiLi : 0 ≤ e5_TiLi := hs_TiLi
  set e5_RiBi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_RiBi : 0 ≤ e5_RiBi := hs_RiBi
  set e5_ToCTL : ℝ := (5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_ToCTL : 0 ≤ e5_ToCTL := hs_ToCTL
  set e5_LiCTL : ℝ := ((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_LiCTL : 0 ≤ e5_LiCTL := hs_LiCTL
  set e5_BoCBR : ℝ := (5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_BoCBR : 0 ≤ e5_BoCBR := hs_BoCBR
  set e5_RiCBR : ℝ := ((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_RiCBR : 0 ≤ e5_RiCBR := hs_RiCBR
  have b5_v3_hi : v3 ≤ (1 / 20) := by
    have h0 : (1 / 20) - v3 = (4511858531853378983 / 142560308491347410300) + (545361240 / 852565463) * a0 + (55908641910 / 52006493243) * a1 + (3187093386497704 / 145469702542191235) * u2 + (67080060376067208 / 109661775762574931) * w2 + (3067376514042672 / 109661775762574931) * a2 + (11654781490 / 11083351019) * a3 + (47098320 / 852565463) * e5_ToTi + (2756906100 / 52006493243) * e5_RiRo + (264903828916896 / 109661775762574931) * e5_BiBo + (44208300 / 852565463) * e5_LiLo + (47126600 / 852565463) * e5_TiRo + (29472200 / 545082837) * e5_BiLo + (1199880 / 852565463) * e5_TiLi + (5244076507176 / 97304148857653) * e5_RiBi + (45699360 / 852565463) * e5_ToCTL + (43795220 / 852565463) * e5_LiCTL + (5245620374592 / 2237995423726019) * e5_BoCBR + (218567515608 / 97304148857653) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (4511858531853378983 / 142560308491347410300) + (545361240 / 852565463) * a0 + (55908641910 / 52006493243) * a1 + (3187093386497704 / 145469702542191235) * u2 + (67080060376067208 / 109661775762574931) * w2 + (3067376514042672 / 109661775762574931) * a2 + (11654781490 / 11083351019) * a3 + (47098320 / 852565463) * e5_ToTi + (2756906100 / 52006493243) * e5_RiRo + (264903828916896 / 109661775762574931) * e5_BiBo + (44208300 / 852565463) * e5_LiLo + (47126600 / 852565463) * e5_TiRo + (29472200 / 545082837) * e5_BiLo + (1199880 / 852565463) * e5_TiLi + (5244076507176 / 97304148857653) * e5_RiBi + (45699360 / 852565463) * e5_ToCTL + (43795220 / 852565463) * e5_LiCTL + (5245620374592 / 2237995423726019) * e5_BoCBR + (218567515608 / 97304148857653) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  have b5_z3_lo : -(1 / 20) ≤ z3 := by
    have h0 : z3 + (1 / 20) = (1642116927094779379 / 52888329938735655000) + (11283336 / 10543085) * a0 + (3354592984 / 2055901575) * u0 + (5854645159 / 25081999215) * a1 + (84925620945189 / 691893379627625) * u2 + (434895544509659 / 6780555120350725) * w2 + (41180737564776 / 6780555120350725) * a2 + (974448 / 10543085) * e5_ToTi + (1480502 / 128625637) * e5_RiRo + (3556438216368 / 6780555120350725) * e5_BiBo + (2961004 / 246708189) * e5_TiRo + (788 / 9355) * e5_TiLi + (70403792108 / 6016464170675) * e5_RiBi + (19296 / 215165) * e5_ToCTL + (804 / 9355) * e5_LiCTL + (70424519136 / 138378675925525) * e5_BoCBR + (2934354964 / 6016464170675) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_TiRo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (1642116927094779379 / 52888329938735655000) + (11283336 / 10543085) * a0 + (3354592984 / 2055901575) * u0 + (5854645159 / 25081999215) * a1 + (84925620945189 / 691893379627625) * u2 + (434895544509659 / 6780555120350725) * w2 + (41180737564776 / 6780555120350725) * a2 + (974448 / 10543085) * e5_ToTi + (1480502 / 128625637) * e5_RiRo + (3556438216368 / 6780555120350725) * e5_BiBo + (2961004 / 246708189) * e5_TiRo + (788 / 9355) * e5_TiLi + (70403792108 / 6016464170675) * e5_RiBi + (19296 / 215165) * e5_ToCTL + (804 / 9355) * e5_LiCTL + (70424519136 / 138378675925525) * e5_BoCBR + (2934354964 / 6016464170675) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b5_v3_hi, b5_z3_lo⟩

private lemma center_tb_iter5_8 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (ha1_lo : 0 ≤ a1)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_RiRo : 0 ≤ (((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_BiBo : 0 ≤ (((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_LiLo : 0 ≤ (((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_TiRo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_BiLo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_TiLi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_LiCTL : 0 ≤ (((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_RiCBR : 0 ≤ (((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10)))) :
    c3 ≤ (1 / 20) ∧ -(1 / 20) ≤ c3 := by
  set e5_ToTi : ℝ := ((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_ToTi : 0 ≤ e5_ToTi := hs_ToTi
  set e5_RiRo : ℝ := ((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_RiRo : 0 ≤ e5_RiRo := hs_RiRo
  set e5_BiBo : ℝ := ((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_BiBo : 0 ≤ e5_BiBo := hs_BiBo
  set e5_LiLo : ℝ := ((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_LiLo : 0 ≤ e5_LiLo := hs_LiLo
  set e5_TiRo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_TiRo : 0 ≤ e5_TiRo := hs_TiRo
  set e5_BiLo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_BiLo : 0 ≤ e5_BiLo := hs_BiLo
  set e5_TiLi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_TiLi : 0 ≤ e5_TiLi := hs_TiLi
  set e5_RiBi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_RiBi : 0 ≤ e5_RiBi := hs_RiBi
  set e5_ToCTL : ℝ := (5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_ToCTL : 0 ≤ e5_ToCTL := hs_ToCTL
  set e5_LiCTL : ℝ := ((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_LiCTL : 0 ≤ e5_LiCTL := hs_LiCTL
  set e5_BoCBR : ℝ := (5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_BoCBR : 0 ≤ e5_BoCBR := hs_BoCBR
  set e5_RiCBR : ℝ := ((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_RiCBR : 0 ≤ e5_RiCBR := hs_RiCBR
  have b5_c3_hi : c3 ≤ (1 / 20) := by
    have h0 : (1 / 20) - c3 = (392128712299 / 9691754048400) + (18831615 / 702301018) * a0 + (65291083883485163 / 1494073228380262834) * b0 + (45147098985647945 / 519677644654004464) * a1 + (721132633 / 702301018) * a2 + (37503579405421298819 / 22411098425703942510) * b2 + (2681875536171680701 / 1559032933962013392) * a3 + (289998779682755 / 64959705581750558) * e5_ToTi + (1113122303982975 / 259838822327002232) * e5_RiRo + (33315398104636063 / 194879116745251674) * e5_BiBo + (29068010123625 / 259838822327002232) * e5_LiLo + (1741037449819525 / 389758233490503348) * e5_TiRo + (200012413222120265 / 1169274700471510044) * e5_BiLo + (14776057225215 / 129919411163501116) * e5_TiLi + (565830230289753 / 129919411163501116) * e5_RiBi + (3695101832070 / 747036614190131417) * e5_ToCTL + (615850305345 / 129919411163501116) * e5_LiCTL + (141499202981994 / 747036614190131417) * e5_BoCBR + (23583200496999 / 129919411163501116) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (392128712299 / 9691754048400) + (18831615 / 702301018) * a0 + (65291083883485163 / 1494073228380262834) * b0 + (45147098985647945 / 519677644654004464) * a1 + (721132633 / 702301018) * a2 + (37503579405421298819 / 22411098425703942510) * b2 + (2681875536171680701 / 1559032933962013392) * a3 + (289998779682755 / 64959705581750558) * e5_ToTi + (1113122303982975 / 259838822327002232) * e5_RiRo + (33315398104636063 / 194879116745251674) * e5_BiBo + (29068010123625 / 259838822327002232) * e5_LiLo + (1741037449819525 / 389758233490503348) * e5_TiRo + (200012413222120265 / 1169274700471510044) * e5_BiLo + (14776057225215 / 129919411163501116) * e5_TiLi + (565830230289753 / 129919411163501116) * e5_RiBi + (3695101832070 / 747036614190131417) * e5_ToCTL + (615850305345 / 129919411163501116) * e5_LiCTL + (141499202981994 / 747036614190131417) * e5_BoCBR + (23583200496999 / 129919411163501116) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  have b5_c3_lo : -(1 / 20) ≤ c3 := by
    have h0 : c3 + (1 / 20) = (4839456851 / 128625637000) + (55630776 / 643128185) * a0 + (114725439 / 65625325) * u0 + (587497409 / 643128185) * w0 + (98 / 61) * a3 + (4804368 / 643128185) * e5_ToTi + (10 / 61) * e5_LiLo + (95108 / 570655) * e5_TiLi + (95136 / 13125065) * e5_ToCTL + (3964 / 570655) * e5_LiCTL := by dsimp only [e5_ToTi, e5_LiLo, e5_TiLi, e5_ToCTL, e5_LiCTL]; ring
    have hpos : 0 ≤ (4839456851 / 128625637000) + (55630776 / 643128185) * a0 + (114725439 / 65625325) * u0 + (587497409 / 643128185) * w0 + (98 / 61) * a3 + (4804368 / 643128185) * e5_ToTi + (10 / 61) * e5_LiLo + (95108 / 570655) * e5_TiLi + (95136 / 13125065) * e5_ToCTL + (3964 / 570655) * e5_LiCTL := by positivity
    linarith only [h0, hpos]
  exact ⟨b5_c3_hi, b5_c3_lo⟩

private lemma center_tb_iter5_9 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (ha1_lo : 0 ≤ a1)
    (hu2_lo : 0 ≤ u2)
    (hw2_lo : 0 ≤ w2)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (hv3_lo : 0 ≤ v3)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_RiRo : 0 ≤ (((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_BiBo : 0 ≤ (((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_LiLo : 0 ≤ (((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_TiRo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_BiLo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_TiLi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_LiCTL : 0 ≤ (((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_RiCBR : 0 ≤ (((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10)))) :
    dTL ≤ (1 / 20) ∧ -(1 / 20) ≤ dTL := by
  set e5_ToTi : ℝ := ((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_ToTi : 0 ≤ e5_ToTi := hs_ToTi
  set e5_RiRo : ℝ := ((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_RiRo : 0 ≤ e5_RiRo := hs_RiRo
  set e5_BiBo : ℝ := ((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_BiBo : 0 ≤ e5_BiBo := hs_BiBo
  set e5_LiLo : ℝ := ((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_LiLo : 0 ≤ e5_LiLo := hs_LiLo
  set e5_TiRo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_TiRo : 0 ≤ e5_TiRo := hs_TiRo
  set e5_BiLo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_BiLo : 0 ≤ e5_BiLo := hs_BiLo
  set e5_TiLi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_TiLi : 0 ≤ e5_TiLi := hs_TiLi
  set e5_RiBi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_RiBi : 0 ≤ e5_RiBi := hs_RiBi
  set e5_ToCTL : ℝ := (5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_ToCTL : 0 ≤ e5_ToCTL := hs_ToCTL
  set e5_LiCTL : ℝ := ((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_LiCTL : 0 ≤ e5_LiCTL := hs_LiCTL
  set e5_BoCBR : ℝ := (5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_BoCBR : 0 ≤ e5_BoCBR := hs_BoCBR
  set e5_RiCBR : ℝ := ((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_RiCBR : 0 ≤ e5_RiCBR := hs_RiCBR
  have b5_dTL_hi : dTL ≤ (1 / 20) := by
    have h0 : (1 / 20) - dTL = (1449378406787234271723 / 86961788179721920283000) + (108058785029 / 52006493243) * a0 + (44311325956469 / 12689584351292) * a1 + (79379874116850159942 / 44368259275368326675) * u2 + (33009933207487562904 / 33446841607585353955) * w2 + (3038875473933025506 / 33446841607585353955) * a2 + (246604320435 / 2704337648636) * a3 + (9332139622 / 52006493243) * e5_ToTi + (1092515938995 / 6344792175646) * e5_RiRo + (262442430839876508 / 33446841607585353955) * e5_BiBo + (467703225 / 104012986486) * e5_LiLo + (28013229205 / 156019479729) * e5_TiRo + (51967025 / 11083351019) * e5_BiLo + (237746223 / 52006493243) * e5_TiLi + (5195350296296823 / 29677765401584165) * e5_RiBi + (9054947356 / 52006493243) * e5_ToCTL + (9909009 / 52006493243) * e5_LiCTL + (5196879818611416 / 682588604236435795) * e5_BoCBR + (216536659108809 / 29677765401584165) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (1449378406787234271723 / 86961788179721920283000) + (108058785029 / 52006493243) * a0 + (44311325956469 / 12689584351292) * a1 + (79379874116850159942 / 44368259275368326675) * u2 + (33009933207487562904 / 33446841607585353955) * w2 + (3038875473933025506 / 33446841607585353955) * a2 + (246604320435 / 2704337648636) * a3 + (9332139622 / 52006493243) * e5_ToTi + (1092515938995 / 6344792175646) * e5_RiRo + (262442430839876508 / 33446841607585353955) * e5_BiBo + (467703225 / 104012986486) * e5_LiLo + (28013229205 / 156019479729) * e5_TiRo + (51967025 / 11083351019) * e5_BiLo + (237746223 / 52006493243) * e5_TiLi + (5195350296296823 / 29677765401584165) * e5_RiBi + (9054947356 / 52006493243) * e5_ToCTL + (9909009 / 52006493243) * e5_LiCTL + (5196879818611416 / 682588604236435795) * e5_BoCBR + (216536659108809 / 29677765401584165) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  have b5_dTL_lo : -(1 / 20) ≤ dTL := by
    have h0 : dTL + (1 / 20) = (44419425279469879 / 2299896346346416200) + (73179655890 / 2732117303809) * a0 + (119526771287 / 2732117303809) * b0 + (1898771879785 / 21856938430472) * a1 + (2805296959699 / 2732117303809) * a2 + (1577304933566947 / 942580469814105) * b2 + (32479852790875279 / 9999549331940940) * v3 + (13306120840928201 / 3999819732776376) * a3 + (12196609315 / 2732117303809) * e5_ToTi + (46815086175 / 10928469215236) * e5_RiRo + (1401160705919 / 8196351911427) * e5_BiBo + (109356158131285 / 666636622129396) * e5_LiLo + (73223596325 / 16392703822854) * e5_TiRo + (8412012163945 / 49178111468562) * e5_BiLo + (621443295 / 5464234607618) * e5_TiLi + (23797376889 / 5464234607618) * e5_RiBi + (1 / 6) * e5_LiCTL + (11902191444 / 62838697987607) * e5_BoCBR + (991849287 / 5464234607618) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (44419425279469879 / 2299896346346416200) + (73179655890 / 2732117303809) * a0 + (119526771287 / 2732117303809) * b0 + (1898771879785 / 21856938430472) * a1 + (2805296959699 / 2732117303809) * a2 + (1577304933566947 / 942580469814105) * b2 + (32479852790875279 / 9999549331940940) * v3 + (13306120840928201 / 3999819732776376) * a3 + (12196609315 / 2732117303809) * e5_ToTi + (46815086175 / 10928469215236) * e5_RiRo + (1401160705919 / 8196351911427) * e5_BiBo + (109356158131285 / 666636622129396) * e5_LiLo + (73223596325 / 16392703822854) * e5_TiRo + (8412012163945 / 49178111468562) * e5_BiLo + (621443295 / 5464234607618) * e5_TiLi + (23797376889 / 5464234607618) * e5_RiBi + (1 / 6) * e5_LiCTL + (11902191444 / 62838697987607) * e5_BoCBR + (991849287 / 5464234607618) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b5_dTL_hi, b5_dTL_lo⟩

private lemma center_tb_iter5_10 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0)
    (hb0_lo : 0 ≤ b0)
    (hu0_lo : 0 ≤ u0)
    (hw0_lo : 0 ≤ w0)
    (hv1_lo : 0 ≤ v1)
    (ha1_lo : 0 ≤ a1)
    (ha2_lo : 0 ≤ a2)
    (hb2_lo : 0 ≤ b2)
    (ha3_lo : 0 ≤ a3)
    (hs_ToTi : 0 ≤ (((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_RiRo : 0 ≤ (((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_BiBo : 0 ≤ (((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))))
    (hs_LiLo : 0 ≤ (((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))))
    (hs_TiRo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_BiLo : 0 ≤ (((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))))
    (hs_TiLi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_RiBi : 0 ≤ (((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))))
    (hs_ToCTL : 0 ≤ ((5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))))
    (hs_LiCTL : 0 ≤ (((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))))
    (hs_RiCBR : 0 ≤ (((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))))
    (hs_BoCBR : 0 ≤ ((5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20)))) :
    dBR ≤ (1 / 20) ∧ -(1 / 20) ≤ dBR := by
  set e5_ToTi : ℝ := ((24 / 5) + 5) * (5 - u0 - b0) + ((57 / 20) + (63 / 20)) * (3 - a0 + w0) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_ToTi : 0 ≤ e5_ToTi := hs_ToTi
  set e5_RiRo : ℝ := ((24 / 5) + 5) * (5 - a1 - v1) + ((57 / 20) + (13 / 4)) * (3 + c1 - z1) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_RiRo : 0 ≤ e5_RiRo := hs_RiRo
  set e5_BiBo : ℝ := ((24 / 5) + 5) * (5 - u2 - b2) + ((57 / 20) + (63 / 20)) * (3 + w2 - a2) - (34 + (24 / 5) * 5 + (57 / 20) * (63 / 20))
  have s5_BiBo : 0 ≤ e5_BiBo := hs_BiBo
  set e5_LiLo : ℝ := ((24 / 5) + 5) * (5 - v3 - a3) + ((57 / 20) + (13 / 4)) * (3 + c3 - z3) - (34 + (24 / 5) * 5 + (57 / 20) * (13 / 4))
  have s5_LiLo : 0 ≤ e5_LiLo := hs_LiLo
  set e5_TiRo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u0 - a1) + ((11 / 4) + (31 / 10)) * (3 - w0 - c1) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_TiRo : 0 ≤ e5_TiRo := hs_TiRo
  set e5_BiLo : ℝ := ((99 / 20) + (51 / 10)) * (5 + u2 - a3) + ((11 / 4) + (31 / 10)) * (3 - c3 - w2) - (34 + (99 / 20) * (51 / 10) + (11 / 4) * (31 / 10))
  have s5_BiLo : 0 ≤ e5_BiLo := hs_BiLo
  set e5_TiLi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v3 - u0) + ((27 / 10) + (61 / 20)) * (3 + z3 - w0) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_TiLi : 0 ≤ e5_TiLi := hs_TiLi
  set e5_RiBi : ℝ := ((49 / 10) + (103 / 20)) * (5 + v1 - u2) + ((27 / 10) + (61 / 20)) * (3 + z1 - w2) - (34 + (49 / 10) * (103 / 20) + (27 / 10) * (61 / 20))
  have s5_RiBi : 0 ≤ e5_RiBi := hs_RiBi
  set e5_ToCTL : ℝ := (5 + (51 / 10)) * (5 + b0) + ((13 / 5) + (63 / 20)) * (3 - a0 - dTL) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_ToCTL : 0 ≤ e5_ToCTL := hs_ToCTL
  set e5_LiCTL : ℝ := ((97 / 20) + 5) * (5 - v3) + ((27 / 10) + (33 / 10)) * (3 + dTL + z3) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_LiCTL : 0 ≤ e5_LiCTL := hs_LiCTL
  set e5_RiCBR : ℝ := ((97 / 20) + 5) * (5 - v1) + ((27 / 10) + (33 / 10)) * (3 + z1 - dBR) - (34 + (97 / 20) * 5 + (27 / 10) * (33 / 10))
  have s5_RiCBR : 0 ≤ e5_RiCBR := hs_RiCBR
  set e5_BoCBR : ℝ := (5 + (51 / 10)) * (5 + b2) + ((13 / 5) + (63 / 20)) * (3 + dBR - a2) - (34 + 5 * (51 / 10) + (13 / 5) * (63 / 20))
  have s5_BoCBR : 0 ≤ e5_BoCBR := hs_BoCBR
  have b5_dBR_hi : dBR ≤ (1 / 20) := by
    have h0 : (1 / 20) - dBR = (44419425279469879 / 2299896346346416200) + (2805296959699 / 2732117303809) * a0 + (1577304933566947 / 942580469814105) * b0 + (32479852790875279 / 9999549331940940) * v1 + (13306120840928201 / 3999819732776376) * a1 + (73179655890 / 2732117303809) * a2 + (119526771287 / 2732117303809) * b2 + (1898771879785 / 21856938430472) * a3 + (1401160705919 / 8196351911427) * e5_ToTi + (109356158131285 / 666636622129396) * e5_RiRo + (12196609315 / 2732117303809) * e5_BiBo + (46815086175 / 10928469215236) * e5_LiLo + (8412012163945 / 49178111468562) * e5_TiRo + (73223596325 / 16392703822854) * e5_BiLo + (23797376889 / 5464234607618) * e5_TiLi + (621443295 / 5464234607618) * e5_RiBi + (11902191444 / 62838697987607) * e5_ToCTL + (991849287 / 5464234607618) * e5_LiCTL + (1 / 6) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_RiCBR]; ring
    have hpos : 0 ≤ (44419425279469879 / 2299896346346416200) + (2805296959699 / 2732117303809) * a0 + (1577304933566947 / 942580469814105) * b0 + (32479852790875279 / 9999549331940940) * v1 + (13306120840928201 / 3999819732776376) * a1 + (73179655890 / 2732117303809) * a2 + (119526771287 / 2732117303809) * b2 + (1898771879785 / 21856938430472) * a3 + (1401160705919 / 8196351911427) * e5_ToTi + (109356158131285 / 666636622129396) * e5_RiRo + (12196609315 / 2732117303809) * e5_BiBo + (46815086175 / 10928469215236) * e5_LiLo + (8412012163945 / 49178111468562) * e5_TiRo + (73223596325 / 16392703822854) * e5_BiLo + (23797376889 / 5464234607618) * e5_TiLi + (621443295 / 5464234607618) * e5_RiBi + (11902191444 / 62838697987607) * e5_ToCTL + (991849287 / 5464234607618) * e5_LiCTL + (1 / 6) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  have b5_dBR_lo : -(1 / 20) ≤ dBR := by
    have h0 : dBR + (1 / 20) = (1449378406787234271723 / 86961788179721920283000) + (3038875473933025506 / 33446841607585353955) * a0 + (79379874116850159942 / 44368259275368326675) * u0 + (33009933207487562904 / 33446841607585353955) * w0 + (246604320435 / 2704337648636) * a1 + (108058785029 / 52006493243) * a2 + (44311325956469 / 12689584351292) * a3 + (262442430839876508 / 33446841607585353955) * e5_ToTi + (467703225 / 104012986486) * e5_RiRo + (9332139622 / 52006493243) * e5_BiBo + (1092515938995 / 6344792175646) * e5_LiLo + (51967025 / 11083351019) * e5_TiRo + (28013229205 / 156019479729) * e5_BiLo + (5195350296296823 / 29677765401584165) * e5_TiLi + (237746223 / 52006493243) * e5_RiBi + (5196879818611416 / 682588604236435795) * e5_ToCTL + (216536659108809 / 29677765401584165) * e5_LiCTL + (9054947356 / 52006493243) * e5_BoCBR + (9909009 / 52006493243) * e5_RiCBR := by dsimp only [e5_ToTi, e5_RiRo, e5_BiBo, e5_LiLo, e5_TiRo, e5_BiLo, e5_TiLi, e5_RiBi, e5_ToCTL, e5_LiCTL, e5_BoCBR, e5_RiCBR]; ring
    have hpos : 0 ≤ (1449378406787234271723 / 86961788179721920283000) + (3038875473933025506 / 33446841607585353955) * a0 + (79379874116850159942 / 44368259275368326675) * u0 + (33009933207487562904 / 33446841607585353955) * w0 + (246604320435 / 2704337648636) * a1 + (108058785029 / 52006493243) * a2 + (44311325956469 / 12689584351292) * a3 + (262442430839876508 / 33446841607585353955) * e5_ToTi + (467703225 / 104012986486) * e5_RiRo + (9332139622 / 52006493243) * e5_BiBo + (1092515938995 / 6344792175646) * e5_LiLo + (51967025 / 11083351019) * e5_TiRo + (28013229205 / 156019479729) * e5_BiLo + (5195350296296823 / 29677765401584165) * e5_TiLi + (237746223 / 52006493243) * e5_RiBi + (5196879818611416 / 682588604236435795) * e5_ToCTL + (216536659108809 / 29677765401584165) * e5_LiCTL + (9054947356 / 52006493243) * e5_BoCBR + (9909009 / 52006493243) * e5_RiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨b5_dBR_hi, b5_dBR_lo⟩

private lemma center_tb_cslack1 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 M : ℝ}
    (ha0_0 : 0 ≤ a0)
    (ba0 : a0 ≤ M)
    (hb0_0 : 0 ≤ b0)
    (bb0 : b0 ≤ M)
    (hu0_0 : 0 ≤ u0)
    (bu0 : u0 ≤ M)
    (hw0_0 : 0 ≤ w0)
    (bw0 : w0 ≤ M)
    (hv1_0 : 0 ≤ v1)
    (bv1 : v1 ≤ M)
    (bz1_lo : -M ≤ z1)
    (bz1_hi : z1 ≤ M)
    (ha1_0 : 0 ≤ a1)
    (ba1 : a1 ≤ M)
    (bc1_lo : -M ≤ c1)
    (bc1_hi : c1 ≤ M)
    (hu2_0 : 0 ≤ u2)
    (bu2 : u2 ≤ M)
    (hw2_0 : 0 ≤ w2)
    (bw2 : w2 ≤ M)
    (ha2_0 : 0 ≤ a2)
    (ba2 : a2 ≤ M)
    (hb2_0 : 0 ≤ b2)
    (bb2 : b2 ≤ M)
    (hv3_0 : 0 ≤ v3)
    (bv3 : v3 ≤ M)
    (bz3_lo : -M ≤ z3)
    (bz3_hi : z3 ≤ M)
    (ha3_0 : 0 ≤ a3)
    (ba3 : a3 ≤ M)
    (bc3_lo : -M ≤ c3)
    (bc3_hi : c3 ≤ M)
    (qToTi : 34 ≤ (5 - u0 - b0) ^ 2 + (3 - a0 + w0) ^ 2)
    (qRiRo : 34 ≤ (5 - a1 - v1) ^ 2 + (3 + c1 - z1) ^ 2)
    (qBiBo : 34 ≤ (5 - u2 - b2) ^ 2 + (3 + w2 - a2) ^ 2)
    (qLiLo : 34 ≤ (5 - v3 - a3) ^ 2 + (3 + c3 - z3) ^ 2)
    (qTiRo : 34 ≤ (5 + u0 - a1) ^ 2 + (3 - w0 - c1) ^ 2)
    (qBiLo : 34 ≤ (5 + u2 - a3) ^ 2 + (3 - c3 - w2) ^ 2)
    (qTiLi : 34 ≤ (5 + v3 - u0) ^ 2 + (3 + z3 - w0) ^ 2) :
    0 ≤ (-10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2) ∧ 0 ≤ (-10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2) ∧ 0 ≤ (-10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2) ∧ 0 ≤ (-10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2) ∧ 0 ≤ (-10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2) ∧ 0 ≤ (-10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2) ∧ 0 ≤ (-10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2) := by
  have lToTi : 0 ≤ (-10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2) := by nlinarith only [qToTi, ha0_0, ba0, hb0_0, bb0, hu0_0, bu0, hw0_0, bw0]
  have lRiRo : 0 ≤ (-10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2) := by nlinarith only [qRiRo, ha1_0, ba1, hv1_0, bv1, bc1_lo, bc1_hi, bz1_lo, bz1_hi]
  have lBiBo : 0 ≤ (-10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2) := by nlinarith only [qBiBo, hu2_0, bu2, hb2_0, bb2, hw2_0, bw2, ha2_0, ba2]
  have lLiLo : 0 ≤ (-10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2) := by nlinarith only [qLiLo, hv3_0, bv3, ha3_0, ba3, bc3_lo, bc3_hi, bz3_lo, bz3_hi]
  have lTiRo : 0 ≤ (-10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2) := by nlinarith only [qTiRo, hu0_0, bu0, ha1_0, ba1, hw0_0, bw0, bc1_lo, bc1_hi]
  have lBiLo : 0 ≤ (-10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2) := by nlinarith only [qBiLo, hu2_0, bu2, ha3_0, ba3, bc3_lo, bc3_hi, hw2_0, bw2]
  have lTiLi : 0 ≤ (-10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2) := by nlinarith only [qTiLi, hv3_0, bv3, hu0_0, bu0, bz3_lo, bz3_hi, hw0_0, bw0]
  exact ⟨lToTi, lRiRo, lBiBo, lLiLo, lTiRo, lBiLo, lTiLi⟩

private lemma center_tb_cslack2 {a0 b0 v1 z1 u2 w2 a2 b2 v3 z3 dTL dBR M : ℝ}
    (ba0 : a0 ≤ M)
    (hb0_0 : 0 ≤ b0)
    (bb0 : b0 ≤ M)
    (hv1_0 : 0 ≤ v1)
    (bv1 : v1 ≤ M)
    (bz1_lo : -M ≤ z1)
    (bz1_hi : z1 ≤ M)
    (hu2_0 : 0 ≤ u2)
    (bu2 : u2 ≤ M)
    (bw2 : w2 ≤ M)
    (ba2 : a2 ≤ M)
    (hb2_0 : 0 ≤ b2)
    (bb2 : b2 ≤ M)
    (hv3_0 : 0 ≤ v3)
    (bv3 : v3 ≤ M)
    (bz3_lo : -M ≤ z3)
    (bz3_hi : z3 ≤ M)
    (bdTL_lo : -M ≤ dTL)
    (bdTL_hi : dTL ≤ M)
    (bdBR_lo : -M ≤ dBR)
    (bdBR_hi : dBR ≤ M)
    (qRiBi : 34 ≤ (5 + v1 - u2) ^ 2 + (3 + z1 - w2) ^ 2)
    (qRiLi : 34 ≤ (5 + v1 + v3) ^ 2 + (3 - z3 - z1) ^ 2)
    (qToCTL : 34 ≤ (5 + b0) ^ 2 + (3 - a0 - dTL) ^ 2)
    (qLiCTL : 34 ≤ (5 - v3) ^ 2 + (3 + dTL + z3) ^ 2)
    (qBoCBR : 34 ≤ (5 + b2) ^ 2 + (3 + dBR - a2) ^ 2)
    (qRiCBR : 34 ≤ (5 - v1) ^ 2 + (3 + z1 - dBR) ^ 2) :
    0 ≤ (-10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2) ∧ 0 ≤ (10 * v1 + 10 * v3 - 6 * z3 - 6 * z1 + 8 * M ^ 2) ∧ 0 ≤ (10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2) ∧ 0 ≤ (-10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2) ∧ 0 ≤ (10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2) ∧ 0 ≤ (-10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2) := by
  have lRiBi : 0 ≤ (-10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2) := by nlinarith only [qRiBi, hv1_0, bv1, hu2_0, bu2, bz1_lo, bz1_hi, bw2]
  have lRiLi : 0 ≤ (10 * v1 + 10 * v3 - 6 * z3 - 6 * z1 + 8 * M ^ 2) := by nlinarith only [qRiLi, hv1_0, bv1, hv3_0, bv3, bz3_lo, bz3_hi, bz1_lo, bz1_hi]
  have lToCTL : 0 ≤ (10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2) := by nlinarith only [qToCTL, hb0_0, bb0, ba0, bdTL_lo, bdTL_hi]
  have lLiCTL : 0 ≤ (-10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2) := by nlinarith only [qLiCTL, hv3_0, bv3, bdTL_lo, bdTL_hi, bz3_lo, bz3_hi]
  have lBoCBR : 0 ≤ (10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2) := by nlinarith only [qBoCBR, hb2_0, bb2, ba2, bdBR_lo, bdBR_hi]
  have lRiCBR : 0 ≤ (-10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2) := by nlinarith only [qRiCBR, hv1_0, bv1, bz1_lo, bz1_hi, bdBR_lo, bdBR_hi]
  exact ⟨lRiBi, lRiLi, lToCTL, lLiCTL, lBoCBR, lRiCBR⟩

private lemma center_tb_contract1 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 v3 z3 a3 c3 dTL M : ℝ}
    (ha0_0 : 0 ≤ a0)
    (hu0_0 : 0 ≤ u0)
    (ha1_0 : 0 ≤ a1)
    (hw2_0 : 0 ≤ w2)
    (hv3_0 : 0 ≤ v3)
    (ha3_0 : 0 ≤ a3)
    (hl_ToTi : 0 ≤ (-10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2))
    (hl_RiRo : 0 ≤ (-10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2))
    (hl_LiLo : 0 ≤ (-10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2))
    (hl_TiRo : 0 ≤ (-10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2))
    (hl_BiLo : 0 ≤ (-10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2))
    (hl_RiBi : 0 ≤ (-10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2))
    (hl_ToCTL : 0 ≤ (10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2))
    (hl_LiCTL : 0 ≤ (-10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2))
    (hl_TiLi : 0 ≤ (-10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2)) :
    a0 ≤ (14 / 3) * M ^ 2 ∧ b0 ≤ (14 / 3) * M ^ 2 := by
  set e_lToTi : ℝ := -10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2
  have l_ToTi : 0 ≤ e_lToTi := hl_ToTi
  set e_lRiRo : ℝ := -10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2
  have l_RiRo : 0 ≤ e_lRiRo := hl_RiRo
  set e_lLiLo : ℝ := -10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2
  have l_LiLo : 0 ≤ e_lLiLo := hl_LiLo
  set e_lTiRo : ℝ := -10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2
  have l_TiRo : 0 ≤ e_lTiRo := hl_TiRo
  set e_lBiLo : ℝ := -10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2
  have l_BiLo : 0 ≤ e_lBiLo := hl_BiLo
  set e_lRiBi : ℝ := -10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2
  have l_RiBi : 0 ≤ e_lRiBi := hl_RiBi
  set e_lToCTL : ℝ := 10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2
  have l_ToCTL : 0 ≤ e_lToCTL := hl_ToCTL
  set e_lLiCTL : ℝ := -10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2
  have l_LiCTL : 0 ≤ e_lLiCTL := hl_LiCTL
  set e_lTiLi : ℝ := -10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2
  have l_TiLi : 0 ≤ e_lTiLi := hl_TiLi
  have c_a0_hi : a0 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - a0 = (5 / 6) * M ^ 2 + (5 / 3) * a1 + w2 + (5 / 3) * v3 + (5 / 3) * a3 + (1 / 12) * e_lToTi + (1 / 12) * e_lRiRo + (1 / 12) * e_lLiLo + (1 / 12) * e_lTiRo + (1 / 12) * e_lBiLo + (1 / 12) * e_lRiBi + (1 / 12) * e_lToCTL + (1 / 12) * e_lLiCTL := by dsimp only [e_lToTi, e_lRiRo, e_lLiLo, e_lTiRo, e_lBiLo, e_lRiBi, e_lToCTL, e_lLiCTL]; ring
    have hpos : 0 ≤ (5 / 6) * M ^ 2 + (5 / 3) * a1 + w2 + (5 / 3) * v3 + (5 / 3) * a3 + (1 / 12) * e_lToTi + (1 / 12) * e_lRiRo + (1 / 12) * e_lLiLo + (1 / 12) * e_lTiRo + (1 / 12) * e_lBiLo + (1 / 12) * e_lRiBi + (1 / 12) * e_lToCTL + (1 / 12) * e_lLiCTL := by positivity
    linarith only [h0, hpos]
  have c_b0_hi : b0 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - b0 = (71 / 30) * M ^ 2 + (3 / 5) * a0 + u0 + a1 + (3 / 5) * w2 + a3 + (1 / 10) * e_lToTi + (1 / 20) * e_lRiRo + (1 / 20) * e_lLiLo + (1 / 20) * e_lTiRo + (1 / 20) * e_lBiLo + (1 / 20) * e_lTiLi + (1 / 20) * e_lRiBi := by dsimp only [e_lToTi, e_lRiRo, e_lLiLo, e_lTiRo, e_lBiLo, e_lTiLi, e_lRiBi]; ring
    have hpos : 0 ≤ (71 / 30) * M ^ 2 + (3 / 5) * a0 + u0 + a1 + (3 / 5) * w2 + a3 + (1 / 10) * e_lToTi + (1 / 20) * e_lRiRo + (1 / 20) * e_lLiLo + (1 / 20) * e_lTiRo + (1 / 20) * e_lBiLo + (1 / 20) * e_lTiLi + (1 / 20) * e_lRiBi := by positivity
    linarith only [h0, hpos]
  exact ⟨c_a0_hi, c_b0_hi⟩

private lemma center_tb_contract2 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 M : ℝ}
    (ha0_0 : 0 ≤ a0)
    (hb0_0 : 0 ≤ b0)
    (ha1_0 : 0 ≤ a1)
    (hw2_0 : 0 ≤ w2)
    (ha2_0 : 0 ≤ a2)
    (hb2_0 : 0 ≤ b2)
    (ha3_0 : 0 ≤ a3)
    (hl_ToTi : 0 ≤ (-10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2))
    (hl_BiBo : 0 ≤ (-10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2))
    (hl_LiLo : 0 ≤ (-10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2))
    (hl_BiLo : 0 ≤ (-10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2))
    (hl_TiLi : 0 ≤ (-10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2))
    (hl_RiRo : 0 ≤ (-10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2))
    (hl_TiRo : 0 ≤ (-10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2))
    (hl_RiBi : 0 ≤ (-10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2)) :
    u0 ≤ (14 / 3) * M ^ 2 ∧ w0 ≤ (14 / 3) * M ^ 2 := by
  set e_lToTi : ℝ := -10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2
  have l_ToTi : 0 ≤ e_lToTi := hl_ToTi
  set e_lBiBo : ℝ := -10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2
  have l_BiBo : 0 ≤ e_lBiBo := hl_BiBo
  set e_lLiLo : ℝ := -10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2
  have l_LiLo : 0 ≤ e_lLiLo := hl_LiLo
  set e_lBiLo : ℝ := -10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2
  have l_BiLo : 0 ≤ e_lBiLo := hl_BiLo
  set e_lTiLi : ℝ := -10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2
  have l_TiLi : 0 ≤ e_lTiLi := hl_TiLi
  set e_lRiRo : ℝ := -10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2
  have l_RiRo : 0 ≤ e_lRiRo := hl_RiRo
  set e_lTiRo : ℝ := -10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2
  have l_TiRo : 0 ≤ e_lTiRo := hl_TiRo
  set e_lRiBi : ℝ := -10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2
  have l_RiBi : 0 ≤ e_lRiBi := hl_RiBi
  have c_u0_hi : u0 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - u0 = (49 / 15) * M ^ 2 + (3 / 10) * a0 + (1 / 2) * b0 + (3 / 10) * a2 + (1 / 2) * b2 + a3 + (1 / 20) * e_lToTi + (1 / 20) * e_lBiBo + (1 / 20) * e_lLiLo + (1 / 20) * e_lBiLo + (1 / 20) * e_lTiLi := by dsimp only [e_lToTi, e_lBiBo, e_lLiLo, e_lBiLo, e_lTiLi]; ring
    have hpos : 0 ≤ (49 / 15) * M ^ 2 + (3 / 10) * a0 + (1 / 2) * b0 + (3 / 10) * a2 + (1 / 2) * b2 + a3 + (1 / 20) * e_lToTi + (1 / 20) * e_lBiBo + (1 / 20) * e_lLiLo + (1 / 20) * e_lBiLo + (1 / 20) * e_lTiLi := by positivity
    linarith only [h0, hpos]
  have c_w0_hi : w0 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - w0 = (5 / 3) * M ^ 2 + (5 / 3) * a1 + w2 + (5 / 3) * a3 + (1 / 12) * e_lRiRo + (1 / 12) * e_lLiLo + (1 / 12) * e_lTiRo + (1 / 12) * e_lBiLo + (1 / 12) * e_lTiLi + (1 / 12) * e_lRiBi := by dsimp only [e_lRiRo, e_lLiLo, e_lTiRo, e_lBiLo, e_lTiLi, e_lRiBi]; ring
    have hpos : 0 ≤ (5 / 3) * M ^ 2 + (5 / 3) * a1 + w2 + (5 / 3) * a3 + (1 / 12) * e_lRiRo + (1 / 12) * e_lLiLo + (1 / 12) * e_lTiRo + (1 / 12) * e_lBiLo + (1 / 12) * e_lTiLi + (1 / 12) * e_lRiBi := by positivity
    linarith only [h0, hpos]
  exact ⟨c_u0_hi, c_w0_hi⟩

private lemma center_tb_contract3 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR M : ℝ}
    (ha0_0 : 0 ≤ a0)
    (hw0_0 : 0 ≤ w0)
    (ha1_0 : 0 ≤ a1)
    (ha2_0 : 0 ≤ a2)
    (ha3_0 : 0 ≤ a3)
    (hl_RiRo : 0 ≤ (-10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2))
    (hl_BiBo : 0 ≤ (-10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2))
    (hl_LiLo : 0 ≤ (-10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2))
    (hl_TiRo : 0 ≤ (-10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2))
    (hl_BiLo : 0 ≤ (-10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2))
    (hl_TiLi : 0 ≤ (-10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2))
    (hl_BoCBR : 0 ≤ (10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2))
    (hl_RiCBR : 0 ≤ (-10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2))
    (hl_ToTi : 0 ≤ (-10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2))
    (hl_RiLi : 0 ≤ (10 * v1 + 10 * v3 - 6 * z3 - 6 * z1 + 8 * M ^ 2))
    (hl_ToCTL : 0 ≤ (10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2))
    (hl_LiCTL : 0 ≤ (-10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2)) :
    v1 ≤ (14 / 3) * M ^ 2 ∧ z1 ≤ (14 / 3) * M ^ 2 := by
  set e_lRiRo : ℝ := -10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2
  have l_RiRo : 0 ≤ e_lRiRo := hl_RiRo
  set e_lBiBo : ℝ := -10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2
  have l_BiBo : 0 ≤ e_lBiBo := hl_BiBo
  set e_lLiLo : ℝ := -10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2
  have l_LiLo : 0 ≤ e_lLiLo := hl_LiLo
  set e_lTiRo : ℝ := -10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2
  have l_TiRo : 0 ≤ e_lTiRo := hl_TiRo
  set e_lBiLo : ℝ := -10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2
  have l_BiLo : 0 ≤ e_lBiLo := hl_BiLo
  set e_lTiLi : ℝ := -10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2
  have l_TiLi : 0 ≤ e_lTiLi := hl_TiLi
  set e_lBoCBR : ℝ := 10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2
  have l_BoCBR : 0 ≤ e_lBoCBR := hl_BoCBR
  set e_lRiCBR : ℝ := -10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2
  have l_RiCBR : 0 ≤ e_lRiCBR := hl_RiCBR
  set e_lToTi : ℝ := -10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2
  have l_ToTi : 0 ≤ e_lToTi := hl_ToTi
  set e_lRiLi : ℝ := 10 * v1 + 10 * v3 - 6 * z3 - 6 * z1 + 8 * M ^ 2
  have l_RiLi : 0 ≤ e_lRiLi := hl_RiLi
  set e_lToCTL : ℝ := 10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2
  have l_ToCTL : 0 ≤ e_lToCTL := hl_ToCTL
  set e_lLiCTL : ℝ := -10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2
  have l_LiCTL : 0 ≤ e_lLiCTL := hl_LiCTL
  have c_v1_hi : v1 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - v1 = (71 / 30) * M ^ 2 + (3 / 5) * w0 + a1 + (3 / 5) * a2 + a3 + (1 / 20) * e_lRiRo + (1 / 20) * e_lBiBo + (1 / 20) * e_lLiLo + (1 / 20) * e_lTiRo + (1 / 20) * e_lBiLo + (1 / 20) * e_lTiLi + (1 / 20) * e_lBoCBR + (1 / 20) * e_lRiCBR := by dsimp only [e_lRiRo, e_lBiBo, e_lLiLo, e_lTiRo, e_lBiLo, e_lTiLi, e_lBoCBR, e_lRiCBR]; ring
    have hpos : 0 ≤ (71 / 30) * M ^ 2 + (3 / 5) * w0 + a1 + (3 / 5) * a2 + a3 + (1 / 20) * e_lRiRo + (1 / 20) * e_lBiBo + (1 / 20) * e_lLiLo + (1 / 20) * e_lTiRo + (1 / 20) * e_lBiLo + (1 / 20) * e_lTiLi + (1 / 20) * e_lBoCBR + (1 / 20) * e_lRiCBR := by positivity
    linarith only [h0, hpos]
  have c_z1_hi : z1 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - z1 = (5 / 3) * M ^ 2 + a0 + (5 / 3) * a1 + (1 / 12) * e_lToTi + (1 / 12) * e_lRiRo + (1 / 12) * e_lTiRo + (1 / 12) * e_lRiLi + (1 / 12) * e_lToCTL + (1 / 12) * e_lLiCTL := by dsimp only [e_lToTi, e_lRiRo, e_lTiRo, e_lRiLi, e_lToCTL, e_lLiCTL]; ring
    have hpos : 0 ≤ (5 / 3) * M ^ 2 + a0 + (5 / 3) * a1 + (1 / 12) * e_lToTi + (1 / 12) * e_lRiRo + (1 / 12) * e_lTiRo + (1 / 12) * e_lRiLi + (1 / 12) * e_lToCTL + (1 / 12) * e_lLiCTL := by positivity
    linarith only [h0, hpos]
  exact ⟨c_v1_hi, c_z1_hi⟩

private lemma center_tb_contract4 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 dBR M : ℝ}
    (ha0_0 : 0 ≤ a0)
    (hb0_0 : 0 ≤ b0)
    (hu2_0 : 0 ≤ u2)
    (hw2_0 : 0 ≤ w2)
    (ha2_0 : 0 ≤ a2)
    (hl_BiBo : 0 ≤ (-10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2))
    (hl_RiBi : 0 ≤ (-10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2))
    (hl_BoCBR : 0 ≤ (10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2))
    (hl_RiCBR : 0 ≤ (-10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2))
    (hl_ToTi : 0 ≤ (-10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2))
    (hl_RiRo : 0 ≤ (-10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2))
    (hl_TiRo : 0 ≤ (-10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2)) :
    -((14 / 3) * M ^ 2) ≤ z1 ∧ a1 ≤ (14 / 3) * M ^ 2 := by
  set e_lBiBo : ℝ := -10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2
  have l_BiBo : 0 ≤ e_lBiBo := hl_BiBo
  set e_lRiBi : ℝ := -10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2
  have l_RiBi : 0 ≤ e_lRiBi := hl_RiBi
  set e_lBoCBR : ℝ := 10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2
  have l_BoCBR : 0 ≤ e_lBoCBR := hl_BoCBR
  set e_lRiCBR : ℝ := -10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2
  have l_RiCBR : 0 ≤ e_lRiCBR := hl_RiCBR
  set e_lToTi : ℝ := -10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2
  have l_ToTi : 0 ≤ e_lToTi := hl_ToTi
  set e_lRiRo : ℝ := -10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2
  have l_RiRo : 0 ≤ e_lRiRo := hl_RiRo
  set e_lTiRo : ℝ := -10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2
  have l_TiRo : 0 ≤ e_lTiRo := hl_TiRo
  have c_z1_lo : -((14 / 3) * M ^ 2) ≤ z1 := by
    have h0 : z1 + (14 / 3) * M ^ 2 = 3 * M ^ 2 + (5 / 3) * u2 + a2 + (1 / 12) * e_lBiBo + (1 / 12) * e_lRiBi + (1 / 12) * e_lBoCBR + (1 / 12) * e_lRiCBR := by dsimp only [e_lBiBo, e_lRiBi, e_lBoCBR, e_lRiCBR]; ring
    have hpos : 0 ≤ 3 * M ^ 2 + (5 / 3) * u2 + a2 + (1 / 12) * e_lBiBo + (1 / 12) * e_lRiBi + (1 / 12) * e_lBoCBR + (1 / 12) * e_lRiCBR := by positivity
    linarith only [h0, hpos]
  have c_a1_hi : a1 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - a1 = (211 / 60) * M ^ 2 + (3 / 10) * a0 + (1 / 2) * b0 + (1 / 2) * u2 + (3 / 10) * w2 + (1 / 20) * e_lToTi + (1 / 20) * e_lRiRo + (1 / 20) * e_lTiRo + (1 / 20) * e_lRiBi := by dsimp only [e_lToTi, e_lRiRo, e_lTiRo, e_lRiBi]; ring
    have hpos : 0 ≤ (211 / 60) * M ^ 2 + (3 / 10) * a0 + (1 / 2) * b0 + (1 / 2) * u2 + (3 / 10) * w2 + (1 / 20) * e_lToTi + (1 / 20) * e_lRiRo + (1 / 20) * e_lTiRo + (1 / 20) * e_lRiBi := by positivity
    linarith only [h0, hpos]
  exact ⟨c_z1_lo, c_a1_hi⟩

private lemma center_tb_contract5 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 M : ℝ}
    (ha0_0 : 0 ≤ a0)
    (hb0_0 : 0 ≤ b0)
    (ha1_0 : 0 ≤ a1)
    (hu2_0 : 0 ≤ u2)
    (hw2_0 : 0 ≤ w2)
    (hl_ToTi : 0 ≤ (-10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2))
    (hl_TiRo : 0 ≤ (-10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2))
    (hl_RiRo : 0 ≤ (-10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2))
    (hl_RiBi : 0 ≤ (-10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2)) :
    c1 ≤ (14 / 3) * M ^ 2 ∧ -((14 / 3) * M ^ 2) ≤ c1 := by
  set e_lToTi : ℝ := -10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2
  have l_ToTi : 0 ≤ e_lToTi := hl_ToTi
  set e_lTiRo : ℝ := -10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2
  have l_TiRo : 0 ≤ e_lTiRo := hl_TiRo
  set e_lRiRo : ℝ := -10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2
  have l_RiRo : 0 ≤ e_lRiRo := hl_RiRo
  set e_lRiBi : ℝ := -10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2
  have l_RiBi : 0 ≤ e_lRiBi := hl_RiBi
  have c_c1_hi : c1 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - c1 = 3 * M ^ 2 + a0 + (5 / 3) * b0 + (5 / 3) * a1 + (1 / 6) * e_lToTi + (1 / 6) * e_lTiRo := by dsimp only [e_lToTi, e_lTiRo]; ring
    have hpos : 0 ≤ 3 * M ^ 2 + a0 + (5 / 3) * b0 + (5 / 3) * a1 + (1 / 6) * e_lToTi + (1 / 6) * e_lTiRo := by positivity
    linarith only [h0, hpos]
  have c_c1_lo : -((14 / 3) * M ^ 2) ≤ c1 := by
    have h0 : c1 + (14 / 3) * M ^ 2 = (5 / 2) * M ^ 2 + (5 / 3) * a1 + (5 / 3) * u2 + w2 + (1 / 6) * e_lRiRo + (1 / 6) * e_lRiBi := by dsimp only [e_lRiRo, e_lRiBi]; ring
    have hpos : 0 ≤ (5 / 2) * M ^ 2 + (5 / 3) * a1 + (5 / 3) * u2 + w2 + (1 / 6) * e_lRiRo + (1 / 6) * e_lRiBi := by positivity
    linarith only [h0, hpos]
  exact ⟨c_c1_hi, c_c1_lo⟩

private lemma center_tb_contract6 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 M : ℝ}
    (ha0_0 : 0 ≤ a0)
    (hb0_0 : 0 ≤ b0)
    (hw0_0 : 0 ≤ w0)
    (ha1_0 : 0 ≤ a1)
    (ha2_0 : 0 ≤ a2)
    (hb2_0 : 0 ≤ b2)
    (ha3_0 : 0 ≤ a3)
    (hl_ToTi : 0 ≤ (-10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2))
    (hl_RiRo : 0 ≤ (-10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2))
    (hl_BiBo : 0 ≤ (-10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2))
    (hl_TiRo : 0 ≤ (-10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2))
    (hl_RiBi : 0 ≤ (-10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2))
    (hl_LiLo : 0 ≤ (-10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2))
    (hl_BiLo : 0 ≤ (-10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2))
    (hl_TiLi : 0 ≤ (-10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2)) :
    u2 ≤ (14 / 3) * M ^ 2 ∧ w2 ≤ (14 / 3) * M ^ 2 := by
  set e_lToTi : ℝ := -10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2
  have l_ToTi : 0 ≤ e_lToTi := hl_ToTi
  set e_lRiRo : ℝ := -10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2
  have l_RiRo : 0 ≤ e_lRiRo := hl_RiRo
  set e_lBiBo : ℝ := -10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2
  have l_BiBo : 0 ≤ e_lBiBo := hl_BiBo
  set e_lTiRo : ℝ := -10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2
  have l_TiRo : 0 ≤ e_lTiRo := hl_TiRo
  set e_lRiBi : ℝ := -10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2
  have l_RiBi : 0 ≤ e_lRiBi := hl_RiBi
  set e_lLiLo : ℝ := -10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2
  have l_LiLo : 0 ≤ e_lLiLo := hl_LiLo
  set e_lBiLo : ℝ := -10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2
  have l_BiLo : 0 ≤ e_lBiLo := hl_BiLo
  set e_lTiLi : ℝ := -10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2
  have l_TiLi : 0 ≤ e_lTiLi := hl_TiLi
  have c_u2_hi : u2 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - u2 = (49 / 15) * M ^ 2 + (3 / 10) * a0 + (1 / 2) * b0 + a1 + (3 / 10) * a2 + (1 / 2) * b2 + (1 / 20) * e_lToTi + (1 / 20) * e_lRiRo + (1 / 20) * e_lBiBo + (1 / 20) * e_lTiRo + (1 / 20) * e_lRiBi := by dsimp only [e_lToTi, e_lRiRo, e_lBiBo, e_lTiRo, e_lRiBi]; ring
    have hpos : 0 ≤ (49 / 15) * M ^ 2 + (3 / 10) * a0 + (1 / 2) * b0 + a1 + (3 / 10) * a2 + (1 / 2) * b2 + (1 / 20) * e_lToTi + (1 / 20) * e_lRiRo + (1 / 20) * e_lBiBo + (1 / 20) * e_lTiRo + (1 / 20) * e_lRiBi := by positivity
    linarith only [h0, hpos]
  have c_w2_hi : w2 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - w2 = (5 / 3) * M ^ 2 + w0 + (5 / 3) * a1 + (5 / 3) * a3 + (1 / 12) * e_lRiRo + (1 / 12) * e_lLiLo + (1 / 12) * e_lTiRo + (1 / 12) * e_lBiLo + (1 / 12) * e_lTiLi + (1 / 12) * e_lRiBi := by dsimp only [e_lRiRo, e_lLiLo, e_lTiRo, e_lBiLo, e_lTiLi, e_lRiBi]; ring
    have hpos : 0 ≤ (5 / 3) * M ^ 2 + w0 + (5 / 3) * a1 + (5 / 3) * a3 + (1 / 12) * e_lRiRo + (1 / 12) * e_lLiLo + (1 / 12) * e_lTiRo + (1 / 12) * e_lBiLo + (1 / 12) * e_lTiLi + (1 / 12) * e_lRiBi := by positivity
    linarith only [h0, hpos]
  exact ⟨c_u2_hi, c_w2_hi⟩

private lemma center_tb_contract7 {u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dBR M : ℝ}
    (hu0_0 : 0 ≤ u0)
    (hw0_0 : 0 ≤ w0)
    (hv1_0 : 0 ≤ v1)
    (ha1_0 : 0 ≤ a1)
    (ha2_0 : 0 ≤ a2)
    (ha3_0 : 0 ≤ a3)
    (hl_RiRo : 0 ≤ (-10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2))
    (hl_BiBo : 0 ≤ (-10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2))
    (hl_LiLo : 0 ≤ (-10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2))
    (hl_TiRo : 0 ≤ (-10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2))
    (hl_BiLo : 0 ≤ (-10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2))
    (hl_TiLi : 0 ≤ (-10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2))
    (hl_BoCBR : 0 ≤ (10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2))
    (hl_RiCBR : 0 ≤ (-10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2)) :
    a2 ≤ (14 / 3) * M ^ 2 ∧ b2 ≤ (14 / 3) * M ^ 2 := by
  set e_lRiRo : ℝ := -10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2
  have l_RiRo : 0 ≤ e_lRiRo := hl_RiRo
  set e_lBiBo : ℝ := -10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2
  have l_BiBo : 0 ≤ e_lBiBo := hl_BiBo
  set e_lLiLo : ℝ := -10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2
  have l_LiLo : 0 ≤ e_lLiLo := hl_LiLo
  set e_lTiRo : ℝ := -10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2
  have l_TiRo : 0 ≤ e_lTiRo := hl_TiRo
  set e_lBiLo : ℝ := -10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2
  have l_BiLo : 0 ≤ e_lBiLo := hl_BiLo
  set e_lTiLi : ℝ := -10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2
  have l_TiLi : 0 ≤ e_lTiLi := hl_TiLi
  set e_lBoCBR : ℝ := 10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2
  have l_BoCBR : 0 ≤ e_lBoCBR := hl_BoCBR
  set e_lRiCBR : ℝ := -10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2
  have l_RiCBR : 0 ≤ e_lRiCBR := hl_RiCBR
  have c_a2_hi : a2 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - a2 = (5 / 6) * M ^ 2 + w0 + (5 / 3) * v1 + (5 / 3) * a1 + (5 / 3) * a3 + (1 / 12) * e_lRiRo + (1 / 12) * e_lBiBo + (1 / 12) * e_lLiLo + (1 / 12) * e_lTiRo + (1 / 12) * e_lBiLo + (1 / 12) * e_lTiLi + (1 / 12) * e_lBoCBR + (1 / 12) * e_lRiCBR := by dsimp only [e_lRiRo, e_lBiBo, e_lLiLo, e_lTiRo, e_lBiLo, e_lTiLi, e_lBoCBR, e_lRiCBR]; ring
    have hpos : 0 ≤ (5 / 6) * M ^ 2 + w0 + (5 / 3) * v1 + (5 / 3) * a1 + (5 / 3) * a3 + (1 / 12) * e_lRiRo + (1 / 12) * e_lBiBo + (1 / 12) * e_lLiLo + (1 / 12) * e_lTiRo + (1 / 12) * e_lBiLo + (1 / 12) * e_lTiLi + (1 / 12) * e_lBoCBR + (1 / 12) * e_lRiCBR := by positivity
    linarith only [h0, hpos]
  have c_b2_hi : b2 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - b2 = (71 / 30) * M ^ 2 + u0 + (3 / 5) * w0 + (3 / 5) * a2 + 2 * a3 + (1 / 10) * e_lBiBo + (1 / 10) * e_lLiLo + (1 / 10) * e_lBiLo + (1 / 10) * e_lTiLi := by dsimp only [e_lBiBo, e_lLiLo, e_lBiLo, e_lTiLi]; ring
    have hpos : 0 ≤ (71 / 30) * M ^ 2 + u0 + (3 / 5) * w0 + (3 / 5) * a2 + 2 * a3 + (1 / 10) * e_lBiBo + (1 / 10) * e_lLiLo + (1 / 10) * e_lBiLo + (1 / 10) * e_lTiLi := by positivity
    linarith only [h0, hpos]
  exact ⟨c_a2_hi, c_b2_hi⟩

private lemma center_tb_contract8 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR M : ℝ}
    (ha0_0 : 0 ≤ a0)
    (ha1_0 : 0 ≤ a1)
    (hw2_0 : 0 ≤ w2)
    (ha2_0 : 0 ≤ a2)
    (ha3_0 : 0 ≤ a3)
    (hl_ToTi : 0 ≤ (-10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2))
    (hl_RiRo : 0 ≤ (-10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2))
    (hl_LiLo : 0 ≤ (-10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2))
    (hl_TiRo : 0 ≤ (-10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2))
    (hl_BiLo : 0 ≤ (-10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2))
    (hl_RiBi : 0 ≤ (-10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2))
    (hl_ToCTL : 0 ≤ (10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2))
    (hl_LiCTL : 0 ≤ (-10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2))
    (hl_BiBo : 0 ≤ (-10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2))
    (hl_RiLi : 0 ≤ (10 * v1 + 10 * v3 - 6 * z3 - 6 * z1 + 8 * M ^ 2))
    (hl_BoCBR : 0 ≤ (10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2))
    (hl_RiCBR : 0 ≤ (-10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2)) :
    v3 ≤ (14 / 3) * M ^ 2 ∧ z3 ≤ (14 / 3) * M ^ 2 := by
  set e_lToTi : ℝ := -10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2
  have l_ToTi : 0 ≤ e_lToTi := hl_ToTi
  set e_lRiRo : ℝ := -10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2
  have l_RiRo : 0 ≤ e_lRiRo := hl_RiRo
  set e_lLiLo : ℝ := -10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2
  have l_LiLo : 0 ≤ e_lLiLo := hl_LiLo
  set e_lTiRo : ℝ := -10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2
  have l_TiRo : 0 ≤ e_lTiRo := hl_TiRo
  set e_lBiLo : ℝ := -10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2
  have l_BiLo : 0 ≤ e_lBiLo := hl_BiLo
  set e_lRiBi : ℝ := -10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2
  have l_RiBi : 0 ≤ e_lRiBi := hl_RiBi
  set e_lToCTL : ℝ := 10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2
  have l_ToCTL : 0 ≤ e_lToCTL := hl_ToCTL
  set e_lLiCTL : ℝ := -10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2
  have l_LiCTL : 0 ≤ e_lLiCTL := hl_LiCTL
  set e_lBiBo : ℝ := -10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2
  have l_BiBo : 0 ≤ e_lBiBo := hl_BiBo
  set e_lRiLi : ℝ := 10 * v1 + 10 * v3 - 6 * z3 - 6 * z1 + 8 * M ^ 2
  have l_RiLi : 0 ≤ e_lRiLi := hl_RiLi
  set e_lBoCBR : ℝ := 10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2
  have l_BoCBR : 0 ≤ e_lBoCBR := hl_BoCBR
  set e_lRiCBR : ℝ := -10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2
  have l_RiCBR : 0 ≤ e_lRiCBR := hl_RiCBR
  have c_v3_hi : v3 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - v3 = (71 / 30) * M ^ 2 + (3 / 5) * a0 + a1 + (3 / 5) * w2 + a3 + (1 / 20) * e_lToTi + (1 / 20) * e_lRiRo + (1 / 20) * e_lLiLo + (1 / 20) * e_lTiRo + (1 / 20) * e_lBiLo + (1 / 20) * e_lRiBi + (1 / 20) * e_lToCTL + (1 / 20) * e_lLiCTL := by dsimp only [e_lToTi, e_lRiRo, e_lLiLo, e_lTiRo, e_lBiLo, e_lRiBi, e_lToCTL, e_lLiCTL]; ring
    have hpos : 0 ≤ (71 / 30) * M ^ 2 + (3 / 5) * a0 + a1 + (3 / 5) * w2 + a3 + (1 / 20) * e_lToTi + (1 / 20) * e_lRiRo + (1 / 20) * e_lLiLo + (1 / 20) * e_lTiRo + (1 / 20) * e_lBiLo + (1 / 20) * e_lRiBi + (1 / 20) * e_lToCTL + (1 / 20) * e_lLiCTL := by positivity
    linarith only [h0, hpos]
  have c_z3_hi : z3 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - z3 = (5 / 3) * M ^ 2 + a2 + (5 / 3) * a3 + (1 / 12) * e_lBiBo + (1 / 12) * e_lLiLo + (1 / 12) * e_lBiLo + (1 / 12) * e_lRiLi + (1 / 12) * e_lBoCBR + (1 / 12) * e_lRiCBR := by dsimp only [e_lBiBo, e_lLiLo, e_lBiLo, e_lRiLi, e_lBoCBR, e_lRiCBR]; ring
    have hpos : 0 ≤ (5 / 3) * M ^ 2 + a2 + (5 / 3) * a3 + (1 / 12) * e_lBiBo + (1 / 12) * e_lLiLo + (1 / 12) * e_lBiLo + (1 / 12) * e_lRiLi + (1 / 12) * e_lBoCBR + (1 / 12) * e_lRiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨c_v3_hi, c_z3_hi⟩

private lemma center_tb_contract9 {a0 b0 u0 w0 u2 w2 a2 b2 v3 z3 a3 c3 dTL M : ℝ}
    (ha0_0 : 0 ≤ a0)
    (hu0_0 : 0 ≤ u0)
    (hw0_0 : 0 ≤ w0)
    (ha2_0 : 0 ≤ a2)
    (hb2_0 : 0 ≤ b2)
    (hl_ToTi : 0 ≤ (-10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2))
    (hl_TiLi : 0 ≤ (-10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2))
    (hl_ToCTL : 0 ≤ (10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2))
    (hl_LiCTL : 0 ≤ (-10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2))
    (hl_BiBo : 0 ≤ (-10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2))
    (hl_LiLo : 0 ≤ (-10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2))
    (hl_BiLo : 0 ≤ (-10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2)) :
    -((14 / 3) * M ^ 2) ≤ z3 ∧ a3 ≤ (14 / 3) * M ^ 2 := by
  set e_lToTi : ℝ := -10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2
  have l_ToTi : 0 ≤ e_lToTi := hl_ToTi
  set e_lTiLi : ℝ := -10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2
  have l_TiLi : 0 ≤ e_lTiLi := hl_TiLi
  set e_lToCTL : ℝ := 10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2
  have l_ToCTL : 0 ≤ e_lToCTL := hl_ToCTL
  set e_lLiCTL : ℝ := -10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2
  have l_LiCTL : 0 ≤ e_lLiCTL := hl_LiCTL
  set e_lBiBo : ℝ := -10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2
  have l_BiBo : 0 ≤ e_lBiBo := hl_BiBo
  set e_lLiLo : ℝ := -10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2
  have l_LiLo : 0 ≤ e_lLiLo := hl_LiLo
  set e_lBiLo : ℝ := -10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2
  have l_BiLo : 0 ≤ e_lBiLo := hl_BiLo
  have c_z3_lo : -((14 / 3) * M ^ 2) ≤ z3 := by
    have h0 : z3 + (14 / 3) * M ^ 2 = 3 * M ^ 2 + a0 + (5 / 3) * u0 + (1 / 12) * e_lToTi + (1 / 12) * e_lTiLi + (1 / 12) * e_lToCTL + (1 / 12) * e_lLiCTL := by dsimp only [e_lToTi, e_lTiLi, e_lToCTL, e_lLiCTL]; ring
    have hpos : 0 ≤ 3 * M ^ 2 + a0 + (5 / 3) * u0 + (1 / 12) * e_lToTi + (1 / 12) * e_lTiLi + (1 / 12) * e_lToCTL + (1 / 12) * e_lLiCTL := by positivity
    linarith only [h0, hpos]
  have c_a3_hi : a3 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - a3 = (211 / 60) * M ^ 2 + (1 / 2) * u0 + (3 / 10) * w0 + (3 / 10) * a2 + (1 / 2) * b2 + (1 / 20) * e_lBiBo + (1 / 20) * e_lLiLo + (1 / 20) * e_lBiLo + (1 / 20) * e_lTiLi := by dsimp only [e_lBiBo, e_lLiLo, e_lBiLo, e_lTiLi]; ring
    have hpos : 0 ≤ (211 / 60) * M ^ 2 + (1 / 2) * u0 + (3 / 10) * w0 + (3 / 10) * a2 + (1 / 2) * b2 + (1 / 20) * e_lBiBo + (1 / 20) * e_lLiLo + (1 / 20) * e_lBiLo + (1 / 20) * e_lTiLi := by positivity
    linarith only [h0, hpos]
  exact ⟨c_z3_lo, c_a3_hi⟩

private lemma center_tb_contract10 {u0 w0 u2 w2 a2 b2 v3 z3 a3 c3 M : ℝ}
    (hu0_0 : 0 ≤ u0)
    (hw0_0 : 0 ≤ w0)
    (ha2_0 : 0 ≤ a2)
    (hb2_0 : 0 ≤ b2)
    (ha3_0 : 0 ≤ a3)
    (hl_BiBo : 0 ≤ (-10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2))
    (hl_BiLo : 0 ≤ (-10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2))
    (hl_LiLo : 0 ≤ (-10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2))
    (hl_TiLi : 0 ≤ (-10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2)) :
    c3 ≤ (14 / 3) * M ^ 2 ∧ -((14 / 3) * M ^ 2) ≤ c3 := by
  set e_lBiBo : ℝ := -10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2
  have l_BiBo : 0 ≤ e_lBiBo := hl_BiBo
  set e_lBiLo : ℝ := -10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2
  have l_BiLo : 0 ≤ e_lBiLo := hl_BiLo
  set e_lLiLo : ℝ := -10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2
  have l_LiLo : 0 ≤ e_lLiLo := hl_LiLo
  set e_lTiLi : ℝ := -10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2
  have l_TiLi : 0 ≤ e_lTiLi := hl_TiLi
  have c_c3_hi : c3 ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - c3 = 3 * M ^ 2 + a2 + (5 / 3) * b2 + (5 / 3) * a3 + (1 / 6) * e_lBiBo + (1 / 6) * e_lBiLo := by dsimp only [e_lBiBo, e_lBiLo]; ring
    have hpos : 0 ≤ 3 * M ^ 2 + a2 + (5 / 3) * b2 + (5 / 3) * a3 + (1 / 6) * e_lBiBo + (1 / 6) * e_lBiLo := by positivity
    linarith only [h0, hpos]
  have c_c3_lo : -((14 / 3) * M ^ 2) ≤ c3 := by
    have h0 : c3 + (14 / 3) * M ^ 2 = (5 / 2) * M ^ 2 + (5 / 3) * u0 + w0 + (5 / 3) * a3 + (1 / 6) * e_lLiLo + (1 / 6) * e_lTiLi := by dsimp only [e_lLiLo, e_lTiLi]; ring
    have hpos : 0 ≤ (5 / 2) * M ^ 2 + (5 / 3) * u0 + w0 + (5 / 3) * a3 + (1 / 6) * e_lLiLo + (1 / 6) * e_lTiLi := by positivity
    linarith only [h0, hpos]
  exact ⟨c_c3_hi, c_c3_lo⟩

private lemma center_tb_contract11 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR M : ℝ}
    (ha0_0 : 0 ≤ a0)
    (hu0_0 : 0 ≤ u0)
    (ha1_0 : 0 ≤ a1)
    (hw2_0 : 0 ≤ w2)
    (ha2_0 : 0 ≤ a2)
    (hv3_0 : 0 ≤ v3)
    (ha3_0 : 0 ≤ a3)
    (hl_ToTi : 0 ≤ (-10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2))
    (hl_RiRo : 0 ≤ (-10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2))
    (hl_LiLo : 0 ≤ (-10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2))
    (hl_TiRo : 0 ≤ (-10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2))
    (hl_BiLo : 0 ≤ (-10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2))
    (hl_TiLi : 0 ≤ (-10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2))
    (hl_RiBi : 0 ≤ (-10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2))
    (hl_ToCTL : 0 ≤ (10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2))
    (hl_BiBo : 0 ≤ (-10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2))
    (hl_RiLi : 0 ≤ (10 * v1 + 10 * v3 - 6 * z3 - 6 * z1 + 8 * M ^ 2))
    (hl_LiCTL : 0 ≤ (-10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2))
    (hl_BoCBR : 0 ≤ (10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2))
    (hl_RiCBR : 0 ≤ (-10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2)) :
    dTL ≤ (14 / 3) * M ^ 2 ∧ -((14 / 3) * M ^ 2) ≤ dTL := by
  set e_lToTi : ℝ := -10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2
  have l_ToTi : 0 ≤ e_lToTi := hl_ToTi
  set e_lRiRo : ℝ := -10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2
  have l_RiRo : 0 ≤ e_lRiRo := hl_RiRo
  set e_lLiLo : ℝ := -10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2
  have l_LiLo : 0 ≤ e_lLiLo := hl_LiLo
  set e_lTiRo : ℝ := -10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2
  have l_TiRo : 0 ≤ e_lTiRo := hl_TiRo
  set e_lBiLo : ℝ := -10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2
  have l_BiLo : 0 ≤ e_lBiLo := hl_BiLo
  set e_lTiLi : ℝ := -10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2
  have l_TiLi : 0 ≤ e_lTiLi := hl_TiLi
  set e_lRiBi : ℝ := -10 * u2 + 10 * v1 - 6 * w2 + 6 * z1 + 5 * M ^ 2
  have l_RiBi : 0 ≤ e_lRiBi := hl_RiBi
  set e_lToCTL : ℝ := 10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2
  have l_ToCTL : 0 ≤ e_lToCTL := hl_ToCTL
  set e_lBiBo : ℝ := -10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2
  have l_BiBo : 0 ≤ e_lBiBo := hl_BiBo
  set e_lRiLi : ℝ := 10 * v1 + 10 * v3 - 6 * z3 - 6 * z1 + 8 * M ^ 2
  have l_RiLi : 0 ≤ e_lRiLi := hl_RiLi
  set e_lLiCTL : ℝ := -10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2
  have l_LiCTL : 0 ≤ e_lLiCTL := hl_LiCTL
  set e_lBoCBR : ℝ := 10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2
  have l_BoCBR : 0 ≤ e_lBoCBR := hl_BoCBR
  set e_lRiCBR : ℝ := -10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2
  have l_RiCBR : 0 ≤ e_lRiCBR := hl_RiCBR
  have c_dTL_hi : dTL ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - dTL = 2 * a0 + (5 / 3) * u0 + (5 / 3) * a1 + w2 + (5 / 3) * a3 + (1 / 6) * e_lToTi + (1 / 12) * e_lRiRo + (1 / 12) * e_lLiLo + (1 / 12) * e_lTiRo + (1 / 12) * e_lBiLo + (1 / 12) * e_lTiLi + (1 / 12) * e_lRiBi + (1 / 6) * e_lToCTL := by dsimp only [e_lToTi, e_lRiRo, e_lLiLo, e_lTiRo, e_lBiLo, e_lTiLi, e_lRiBi, e_lToCTL]; ring
    have hpos : 0 ≤ 2 * a0 + (5 / 3) * u0 + (5 / 3) * a1 + w2 + (5 / 3) * a3 + (1 / 6) * e_lToTi + (1 / 12) * e_lRiRo + (1 / 12) * e_lLiLo + (1 / 12) * e_lTiRo + (1 / 12) * e_lBiLo + (1 / 12) * e_lTiLi + (1 / 12) * e_lRiBi + (1 / 6) * e_lToCTL := by positivity
    linarith only [h0, hpos]
  have c_dTL_lo : -((14 / 3) * M ^ 2) ≤ dTL := by
    have h0 : dTL + (14 / 3) * M ^ 2 = (5 / 6) * M ^ 2 + a2 + (5 / 3) * v3 + (5 / 3) * a3 + (1 / 12) * e_lBiBo + (1 / 12) * e_lLiLo + (1 / 12) * e_lBiLo + (1 / 12) * e_lRiLi + (1 / 6) * e_lLiCTL + (1 / 12) * e_lBoCBR + (1 / 12) * e_lRiCBR := by dsimp only [e_lBiBo, e_lLiLo, e_lBiLo, e_lRiLi, e_lLiCTL, e_lBoCBR, e_lRiCBR]; ring
    have hpos : 0 ≤ (5 / 6) * M ^ 2 + a2 + (5 / 3) * v3 + (5 / 3) * a3 + (1 / 12) * e_lBiBo + (1 / 12) * e_lLiLo + (1 / 12) * e_lBiLo + (1 / 12) * e_lRiLi + (1 / 6) * e_lLiCTL + (1 / 12) * e_lBoCBR + (1 / 12) * e_lRiCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨c_dTL_hi, c_dTL_lo⟩

private lemma center_tb_contract12 {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR M : ℝ}
    (ha0_0 : 0 ≤ a0)
    (hu0_0 : 0 ≤ u0)
    (hw0_0 : 0 ≤ w0)
    (hv1_0 : 0 ≤ v1)
    (ha1_0 : 0 ≤ a1)
    (ha2_0 : 0 ≤ a2)
    (ha3_0 : 0 ≤ a3)
    (hl_ToTi : 0 ≤ (-10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2))
    (hl_RiRo : 0 ≤ (-10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2))
    (hl_TiRo : 0 ≤ (-10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2))
    (hl_RiLi : 0 ≤ (10 * v1 + 10 * v3 - 6 * z3 - 6 * z1 + 8 * M ^ 2))
    (hl_ToCTL : 0 ≤ (10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2))
    (hl_LiCTL : 0 ≤ (-10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2))
    (hl_RiCBR : 0 ≤ (-10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2))
    (hl_BiBo : 0 ≤ (-10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2))
    (hl_LiLo : 0 ≤ (-10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2))
    (hl_BiLo : 0 ≤ (-10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2))
    (hl_TiLi : 0 ≤ (-10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2))
    (hl_BoCBR : 0 ≤ (10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2)) :
    dBR ≤ (14 / 3) * M ^ 2 ∧ -((14 / 3) * M ^ 2) ≤ dBR := by
  set e_lToTi : ℝ := -10 * u0 - 10 * b0 - 6 * a0 + 6 * w0 + 5 * M ^ 2
  have l_ToTi : 0 ≤ e_lToTi := hl_ToTi
  set e_lRiRo : ℝ := -10 * a1 - 10 * v1 - 6 * z1 + 6 * c1 + 8 * M ^ 2
  have l_RiRo : 0 ≤ e_lRiRo := hl_RiRo
  set e_lTiRo : ℝ := -10 * a1 + 10 * u0 - 6 * w0 - 6 * c1 + 5 * M ^ 2
  have l_TiRo : 0 ≤ e_lTiRo := hl_TiRo
  set e_lRiLi : ℝ := 10 * v1 + 10 * v3 - 6 * z3 - 6 * z1 + 8 * M ^ 2
  have l_RiLi : 0 ≤ e_lRiLi := hl_RiLi
  set e_lToCTL : ℝ := 10 * b0 - 6 * a0 - 6 * dTL + 5 * M ^ 2
  have l_ToCTL : 0 ≤ e_lToCTL := hl_ToCTL
  set e_lLiCTL : ℝ := -10 * v3 + 6 * dTL + 6 * z3 + 5 * M ^ 2
  have l_LiCTL : 0 ≤ e_lLiCTL := hl_LiCTL
  set e_lRiCBR : ℝ := -10 * v1 + 6 * z1 - 6 * dBR + 5 * M ^ 2
  have l_RiCBR : 0 ≤ e_lRiCBR := hl_RiCBR
  set e_lBiBo : ℝ := -10 * u2 - 10 * b2 - 6 * a2 + 6 * w2 + 5 * M ^ 2
  have l_BiBo : 0 ≤ e_lBiBo := hl_BiBo
  set e_lLiLo : ℝ := -10 * v3 - 10 * a3 - 6 * z3 + 6 * c3 + 8 * M ^ 2
  have l_LiLo : 0 ≤ e_lLiLo := hl_LiLo
  set e_lBiLo : ℝ := -10 * a3 + 10 * u2 - 6 * w2 - 6 * c3 + 5 * M ^ 2
  have l_BiLo : 0 ≤ e_lBiLo := hl_BiLo
  set e_lTiLi : ℝ := -10 * u0 + 10 * v3 - 6 * w0 + 6 * z3 + 5 * M ^ 2
  have l_TiLi : 0 ≤ e_lTiLi := hl_TiLi
  set e_lBoCBR : ℝ := 10 * b2 - 6 * a2 + 6 * dBR + 5 * M ^ 2
  have l_BoCBR : 0 ≤ e_lBoCBR := hl_BoCBR
  have c_dBR_hi : dBR ≤ (14 / 3) * M ^ 2 := by
    have h0 : (14 / 3) * M ^ 2 - dBR = (5 / 6) * M ^ 2 + a0 + (5 / 3) * v1 + (5 / 3) * a1 + (1 / 12) * e_lToTi + (1 / 12) * e_lRiRo + (1 / 12) * e_lTiRo + (1 / 12) * e_lRiLi + (1 / 12) * e_lToCTL + (1 / 12) * e_lLiCTL + (1 / 6) * e_lRiCBR := by dsimp only [e_lToTi, e_lRiRo, e_lTiRo, e_lRiLi, e_lToCTL, e_lLiCTL, e_lRiCBR]; ring
    have hpos : 0 ≤ (5 / 6) * M ^ 2 + a0 + (5 / 3) * v1 + (5 / 3) * a1 + (1 / 12) * e_lToTi + (1 / 12) * e_lRiRo + (1 / 12) * e_lTiRo + (1 / 12) * e_lRiLi + (1 / 12) * e_lToCTL + (1 / 12) * e_lLiCTL + (1 / 6) * e_lRiCBR := by positivity
    linarith only [h0, hpos]
  have c_dBR_lo : -((14 / 3) * M ^ 2) ≤ dBR := by
    have h0 : dBR + (14 / 3) * M ^ 2 = (5 / 3) * u0 + w0 + 2 * a2 + (10 / 3) * a3 + (1 / 6) * e_lBiBo + (1 / 6) * e_lLiLo + (1 / 6) * e_lBiLo + (1 / 6) * e_lTiLi + (1 / 6) * e_lBoCBR := by dsimp only [e_lBiBo, e_lLiLo, e_lBiLo, e_lTiLi, e_lBoCBR]; ring
    have hpos : 0 ≤ (5 / 3) * u0 + w0 + 2 * a2 + (10 / 3) * a3 + (1 / 6) * e_lBiBo + (1 / 6) * e_lLiLo + (1 / 6) * e_lBiLo + (1 / 6) * e_lTiLi + (1 / 6) * e_lBoCBR := by positivity
    linarith only [h0, hpos]
  exact ⟨c_dBR_hi, c_dBR_lo⟩
private lemma center_tb_core
    {a0 b0 u0 w0 v1 z1 a1 c1 u2 w2 a2 b2 v3 z3 a3 c3 dTL dBR : ℝ}
    (ha0_lo : 0 ≤ a0) (ha0_hi : a0 ≤ 3 / 4)
    (hb0_lo : 0 ≤ b0) (hb0_hi : b0 ≤ 11 / 20)
    (hu0_lo : 0 ≤ u0) (hu0_hi : u0 ≤ 11 / 20)
    (hw0_lo : 0 ≤ w0) (hw0_hi : w0 ≤ 3 / 4)
    (hv1_lo : 0 ≤ v1) (hv1_hi : v1 ≤ 5 / 4)
    (hz1_lo : -(9 / 20) ≤ z1) (hz1_hi : z1 ≤ 1 / 20)
    (ha1_lo : 0 ≤ a1) (ha1_hi : a1 ≤ 2)
    (hc1_lo : -1 ≤ c1) (hc1_hi : c1 ≤ 1)
    (hu2_lo : 0 ≤ u2) (hu2_hi : u2 ≤ 11 / 20)
    (hw2_lo : 0 ≤ w2) (hw2_hi : w2 ≤ 3 / 4)
    (ha2_lo : 0 ≤ a2) (ha2_hi : a2 ≤ 3 / 4)
    (hb2_lo : 0 ≤ b2) (hb2_hi : b2 ≤ 11 / 20)
    (hv3_lo : 0 ≤ v3) (hv3_hi : v3 ≤ 5 / 4)
    (hz3_lo : -(9 / 20) ≤ z3) (hz3_hi : z3 ≤ 1 / 20)
    (ha3_lo : 0 ≤ a3) (ha3_hi : a3 ≤ 2)
    (hc3_lo : -1 ≤ c3) (hc3_hi : c3 ≤ 1)
    (hdTL_lo : -2 ≤ dTL) (hdTL_hi : dTL ≤ 5 / 4)
    (hdBR_lo : -(5 / 4) ≤ dBR) (hdBR_hi : dBR ≤ 2)
    (qToTi : 34 ≤ (5 - u0 - b0) ^ 2 + (3 - a0 + w0) ^ 2)
    (qRiRo : 34 ≤ (5 - a1 - v1) ^ 2 + (3 + c1 - z1) ^ 2)
    (qBiBo : 34 ≤ (5 - u2 - b2) ^ 2 + (3 + w2 - a2) ^ 2)
    (qLiLo : 34 ≤ (5 - v3 - a3) ^ 2 + (3 + c3 - z3) ^ 2)
    (qTiRo : 34 ≤ (5 + u0 - a1) ^ 2 + (3 - w0 - c1) ^ 2)
    (qBiLo : 34 ≤ (5 + u2 - a3) ^ 2 + (3 - c3 - w2) ^ 2)
    (qTiLi : 34 ≤ (5 + v3 - u0) ^ 2 + (3 + z3 - w0) ^ 2)
    (qRiBi : 34 ≤ (5 + v1 - u2) ^ 2 + (3 + z1 - w2) ^ 2)
    (qRiLi : 34 ≤ (5 + v1 + v3) ^ 2 + (3 - z3 - z1) ^ 2)
    (qTiRi : 34 ≤ (v1 + u0) ^ 2 + (6 - w0 - z1) ^ 2)
    (qLiBi : 34 ≤ (u2 + v3) ^ 2 + (6 - z3 - w2) ^ 2)
    (qToCTL : 34 ≤ (5 + b0) ^ 2 + (3 - a0 - dTL) ^ 2)
    (qLiCTL : 34 ≤ (5 - v3) ^ 2 + (3 + dTL + z3) ^ 2)
    (qBoCBR : 34 ≤ (5 + b2) ^ 2 + (3 + dBR - a2) ^ 2)
    (qRiCBR : 34 ≤ (5 - v1) ^ 2 + (3 + z1 - dBR) ^ 2) :
    b0 = 0 ∧ u2 = 0 := by
  have hdBR_lo' : 0 ≤ dBR + (5 / 4) := by linarith only [hdBR_lo]
  have hdTL_hi' : 0 ≤ (5 / 4) - dTL := sub_nonneg.mpr hdTL_hi
  have hz1_hi' : 0 ≤ (1 / 20) - z1 := sub_nonneg.mpr hz1_hi
  have hz1_lo' : 0 ≤ z1 + (9 / 20) := by linarith only [hz1_lo]
  have hz3_hi' : 0 ≤ (1 / 20) - z3 := sub_nonneg.mpr hz3_hi
  have hz3_lo' : 0 ≤ z3 + (9 / 20) := by linarith only [hz3_lo]
  obtain ⟨s1_ToTi, s1_RiRo, s1_BiBo, s1_LiLo, s1_TiRo, s1_BiLo, s1_TiLi⟩ := center_tb_sec1_a
    ha0_lo ha0_hi hb0_lo hb0_hi hu0_lo hu0_hi hw0_lo hw0_hi hv1_lo hv1_hi hz1_lo hz1_hi ha1_lo ha1_hi hc1_lo hc1_hi hu2_lo hu2_hi hw2_lo hw2_hi ha2_lo ha2_hi hb2_lo hb2_hi hv3_lo hv3_hi hz3_lo hz3_hi ha3_lo ha3_hi hc3_lo hc3_hi qToTi qRiRo qBiBo qLiLo qTiRo qBiLo qTiLi
  obtain ⟨s1_LiBi, s1_ToCTL, s1_LiCTL, s1_BoCBR, s1_RiCBR, s1_RiBi, s1_TiRi⟩ := center_tb_sec1_b
    ha0_lo ha0_hi hb0_lo hb0_hi hu0_lo hu0_hi hw0_lo hw0_hi hv1_lo hv1_hi hz1_lo hz1_hi hu2_lo hu2_hi hw2_lo hw2_hi ha2_lo ha2_hi hb2_lo hb2_hi hv3_lo hv3_hi hz3_lo hz3_hi hdTL_lo hdTL_hi hdBR_lo hdBR_hi qLiBi qToCTL qLiCTL qBoCBR qRiCBR qRiBi qTiRi
  obtain ⟨b1_v1_hi, b1_a1_hi⟩ := center_tb_iter1_1
    ha0_lo hb0_lo hz1_lo' ha1_lo hu2_lo hw2_lo ha2_lo ha3_lo hdBR_lo' s1_ToTi s1_RiRo s1_BiBo s1_LiLo s1_TiRo s1_BiLo s1_TiLi s1_LiBi s1_ToCTL s1_LiCTL s1_BoCBR s1_RiCBR s1_RiBi
  obtain ⟨b1_c1_hi, b1_c1_lo⟩ := center_tb_iter1_2
    ha0_lo hb0_lo hz1_lo' ha1_lo hu2_lo hw2_lo hz3_hi' s1_ToTi s1_TiRo s1_TiLi s1_ToCTL s1_LiCTL s1_RiRo s1_RiBi
  obtain ⟨b1_v3_hi, b1_a3_hi⟩ := center_tb_iter1_3
    ha0_lo hu0_lo hw0_lo ha1_lo ha2_lo hb2_lo hz3_lo' ha3_lo hdTL_hi' s1_ToTi s1_RiRo s1_BiBo s1_LiLo s1_TiRo s1_BiLo s1_RiBi s1_TiRi s1_ToCTL s1_LiCTL s1_BoCBR s1_RiCBR s1_TiLi
  obtain ⟨b1_c3_hi, b1_c3_lo⟩ := center_tb_iter1_4
    hu0_lo hw0_lo hz1_hi' ha2_lo hb2_lo hz3_lo' ha3_lo s1_BiBo s1_BiLo s1_RiBi s1_BoCBR s1_RiCBR s1_LiLo s1_TiLi
  obtain ⟨b1_dTL_lo, b1_dBR_hi⟩ := center_tb_iter1_5
    hv1_lo hz1_hi' hv3_lo hz3_hi' s1_LiCTL s1_RiCBR
  obtain ⟨s2_ToTi, s2_RiRo, s2_TiRo, s2_TiLi, s2_RiBi, s2_ToCTL, s2_LiCTL⟩ := center_tb_sec2_a
    ha0_lo ha0_hi hb0_lo hb0_hi hu0_lo hu0_hi hw0_lo hw0_hi hv1_lo b1_v1_hi hz1_lo hz1_hi ha1_lo b1_a1_hi b1_c1_hi b1_c1_lo hu2_lo hu2_hi hw2_lo hw2_hi hv3_lo b1_v3_hi hz3_lo hz3_hi hdTL_hi b1_dTL_lo qToTi qRiRo qTiRo qTiLi qRiBi qToCTL qLiCTL
  obtain ⟨s2_TiRi, s2_BiBo, s2_LiLo, s2_BiLo, s2_BoCBR, s2_RiCBR, s2_LiBi⟩ := center_tb_sec2_b
    hu0_lo hu0_hi hw0_lo hw0_hi hv1_lo b1_v1_hi hz1_lo hz1_hi hu2_lo hu2_hi hw2_lo hw2_hi ha2_lo ha2_hi hb2_lo hb2_hi hv3_lo b1_v3_hi hz3_lo hz3_hi ha3_lo b1_a3_hi b1_c3_hi b1_c3_lo hdBR_lo b1_dBR_hi qTiRi qBiBo qLiLo qBiLo qBoCBR qRiCBR qLiBi
  obtain ⟨b2_a0_hi, b2_b0_hi⟩ := center_tb_iter2_1
    ha0_lo hu0_lo hz1_lo' ha1_lo hu2_lo hw2_lo hz3_hi' s2_ToTi s2_RiRo s2_TiRo s2_TiLi s2_RiBi s2_ToCTL s2_LiCTL s2_TiRi
  obtain ⟨b2_u0_hi, b2_w0_hi⟩ := center_tb_iter2_2
    ha0_lo hb0_lo hz1_lo' ha1_lo ha2_lo hb2_lo hz3_lo' ha3_lo s2_ToTi s2_BiBo s2_LiLo s2_BiLo s2_TiLi s2_RiBi s2_TiRi s2_ToCTL s2_LiCTL s2_BoCBR s2_RiCBR s2_RiRo s2_TiRo
  obtain ⟨b2_v1_hi, b2_a1_hi⟩ := center_tb_iter2_3
    ha0_lo hb0_lo hw0_lo hz1_lo' ha1_lo hu2_lo hw2_lo ha2_lo ha3_lo s2_ToTi s2_RiRo s2_BiBo s2_LiLo s2_TiRo s2_BiLo s2_TiLi s2_LiBi s2_ToCTL s2_LiCTL s2_BoCBR s2_RiCBR s2_RiBi
  obtain ⟨b2_c1_hi, b2_c1_lo⟩ := center_tb_iter2_4
    ha0_lo hb0_lo hz1_lo' ha1_lo hu2_lo hw2_lo ha2_lo hb2_lo ha3_lo s2_ToTi s2_BiBo s2_LiLo s2_TiRo s2_BiLo s2_TiLi s2_RiBi s2_TiRi s2_ToCTL s2_LiCTL s2_BoCBR s2_RiCBR s2_RiRo
  obtain ⟨b2_u2_hi, b2_w2_hi⟩ := center_tb_iter2_5
    ha0_lo hb0_lo hz1_lo' ha1_lo ha2_lo hb2_lo hz3_lo' ha3_lo s2_ToTi s2_RiRo s2_BiBo s2_TiRo s2_TiLi s2_RiBi s2_LiBi s2_ToCTL s2_LiCTL s2_BoCBR s2_RiCBR s2_LiLo s2_BiLo
  obtain ⟨b2_a2_hi, b2_b2_hi⟩ := center_tb_iter2_6
    hu0_lo hw0_lo hz1_hi' hu2_lo ha2_lo hz3_lo' ha3_lo s2_BiBo s2_LiLo s2_BiLo s2_TiLi s2_RiBi s2_BoCBR s2_RiCBR s2_LiBi
  obtain ⟨b2_v3_hi, b2_a3_hi⟩ := center_tb_iter2_7
    ha0_lo hu0_lo hw0_lo ha1_lo hw2_lo ha2_lo hb2_lo hz3_lo' ha3_lo s2_ToTi s2_RiRo s2_BiBo s2_LiLo s2_TiRo s2_BiLo s2_RiBi s2_TiRi s2_ToCTL s2_LiCTL s2_BoCBR s2_RiCBR s2_TiLi
  obtain ⟨b2_c3_hi, b2_c3_lo⟩ := center_tb_iter2_8
    ha0_lo hb0_lo hu0_lo hw0_lo ha1_lo ha2_lo hb2_lo hz3_lo' ha3_lo s2_ToTi s2_RiRo s2_BiBo s2_TiRo s2_BiLo s2_TiLi s2_RiBi s2_LiBi s2_ToCTL s2_LiCTL s2_BoCBR s2_RiCBR s2_LiLo
  obtain ⟨b2_dTL_lo, b2_dBR_hi⟩ := center_tb_iter2_9
    hv1_lo hz1_hi' hv3_lo hz3_hi' s2_LiCTL s2_RiCBR
  obtain ⟨s3_ToTi, s3_RiRo, s3_BiBo, s3_LiLo, s3_TiRo, s3_BiLo⟩ := center_tb_sec3_a
    ha0_lo b2_a0_hi hb0_lo b2_b0_hi hu0_lo b2_u0_hi hw0_lo b2_w0_hi hv1_lo b2_v1_hi hz1_lo hz1_hi ha1_lo b2_a1_hi b2_c1_hi b2_c1_lo hu2_lo b2_u2_hi hw2_lo b2_w2_hi ha2_lo b2_a2_hi hb2_lo b2_b2_hi hv3_lo b2_v3_hi hz3_lo hz3_hi ha3_lo b2_a3_hi b2_c3_hi b2_c3_lo qToTi qRiRo qBiBo qLiLo qTiRo qBiLo
  obtain ⟨s3_TiLi, s3_RiBi, s3_ToCTL, s3_LiCTL, s3_BoCBR, s3_RiCBR⟩ := center_tb_sec3_b
    ha0_lo b2_a0_hi hb0_lo b2_b0_hi hu0_lo b2_u0_hi hw0_lo b2_w0_hi hv1_lo b2_v1_hi hz1_lo hz1_hi hu2_lo b2_u2_hi hw2_lo b2_w2_hi ha2_lo b2_a2_hi hb2_lo b2_b2_hi hv3_lo b2_v3_hi hz3_lo hz3_hi hdTL_hi b2_dTL_lo hdBR_lo b2_dBR_hi qTiLi qRiBi qToCTL qLiCTL qBoCBR qRiCBR
  obtain ⟨b3_a0_hi, b3_b0_hi⟩ := center_tb_iter3_1
    ha0_lo hu0_lo ha1_lo hu2_lo hw2_lo ha2_lo hz3_hi' ha3_lo s3_ToTi s3_RiRo s3_BiBo s3_LiLo s3_TiRo s3_BiLo s3_TiLi s3_RiBi s3_ToCTL s3_LiCTL s3_BoCBR s3_RiCBR
  obtain ⟨b3_u0_hi, b3_w0_hi⟩ := center_tb_iter3_2
    ha0_lo hb0_lo ha1_lo hu2_lo hw2_lo ha2_lo hb2_lo ha3_lo s3_ToTi s3_RiRo s3_BiBo s3_LiLo s3_TiRo s3_BiLo s3_TiLi s3_RiBi s3_ToCTL s3_LiCTL s3_BoCBR s3_RiCBR
  obtain ⟨b3_v1_hi, b3_a1_hi⟩ := center_tb_iter3_3
    ha0_lo hb0_lo hu0_lo hw0_lo ha1_lo hu2_lo hw2_lo ha2_lo ha3_lo s3_ToTi s3_RiRo s3_BiBo s3_LiLo s3_TiRo s3_BiLo s3_TiLi s3_RiBi s3_ToCTL s3_LiCTL s3_BoCBR s3_RiCBR
  obtain ⟨b3_c1_hi, b3_c1_lo⟩ := center_tb_iter3_4
    ha0_lo hb0_lo ha1_lo hu2_lo hw2_lo ha2_lo hb2_lo ha3_lo s3_ToTi s3_RiRo s3_BiBo s3_LiLo s3_TiRo s3_BiLo s3_TiLi s3_RiBi s3_ToCTL s3_LiCTL s3_BoCBR s3_RiCBR
  obtain ⟨b3_u2_hi, b3_w2_hi⟩ := center_tb_iter3_5
    ha0_lo hb0_lo hu0_lo hw0_lo ha1_lo ha2_lo hb2_lo ha3_lo s3_ToTi s3_RiRo s3_BiBo s3_LiLo s3_TiRo s3_BiLo s3_TiLi s3_RiBi s3_ToCTL s3_LiCTL s3_BoCBR s3_RiCBR
  obtain ⟨b3_a2_hi, b3_b2_hi⟩ := center_tb_iter3_6
    ha0_lo hu0_lo hw0_lo hz1_hi' ha1_lo hu2_lo ha2_lo ha3_lo s3_ToTi s3_RiRo s3_BiBo s3_LiLo s3_TiRo s3_BiLo s3_TiLi s3_RiBi s3_ToCTL s3_LiCTL s3_BoCBR s3_RiCBR
  obtain ⟨b3_v3_hi, b3_a3_hi⟩ := center_tb_iter3_7
    ha0_lo hu0_lo hw0_lo ha1_lo hu2_lo hw2_lo ha2_lo hb2_lo ha3_lo s3_ToTi s3_RiRo s3_BiBo s3_LiLo s3_TiRo s3_BiLo s3_TiLi s3_RiBi s3_ToCTL s3_LiCTL s3_BoCBR s3_RiCBR
  obtain ⟨b3_c3_hi, b3_c3_lo⟩ := center_tb_iter3_8
    ha0_lo hb0_lo hu0_lo hw0_lo ha1_lo ha2_lo hb2_lo ha3_lo s3_ToTi s3_RiRo s3_BiBo s3_LiLo s3_TiRo s3_BiLo s3_TiLi s3_RiBi s3_ToCTL s3_LiCTL s3_BoCBR s3_RiCBR
  obtain ⟨b3_dTL_hi, b3_dTL_lo⟩ := center_tb_iter3_9
    ha0_lo ha1_lo hu2_lo hw2_lo ha2_lo hv3_lo hz3_hi' ha3_lo s3_ToTi s3_RiRo s3_BiBo s3_LiLo s3_TiRo s3_BiLo s3_TiLi s3_RiBi s3_ToCTL s3_LiCTL s3_BoCBR s3_RiCBR
  obtain ⟨b3_dBR_hi, b3_dBR_lo⟩ := center_tb_iter3_10
    ha0_lo hu0_lo hw0_lo hv1_lo hz1_hi' ha1_lo ha2_lo ha3_lo s3_RiCBR s3_ToTi s3_RiRo s3_BiBo s3_LiLo s3_TiRo s3_BiLo s3_TiLi s3_RiBi s3_ToCTL s3_LiCTL s3_BoCBR
  obtain ⟨s4_ToTi, s4_RiRo, s4_BiBo, s4_LiLo, s4_TiRo, s4_BiLo⟩ := center_tb_sec4_a
    ha0_lo b3_a0_hi hb0_lo b3_b0_hi hu0_lo b3_u0_hi hw0_lo b3_w0_hi hv1_lo b3_v1_hi hz1_lo hz1_hi ha1_lo b3_a1_hi b3_c1_hi b3_c1_lo hu2_lo b3_u2_hi hw2_lo b3_w2_hi ha2_lo b3_a2_hi hb2_lo b3_b2_hi hv3_lo b3_v3_hi hz3_lo hz3_hi ha3_lo b3_a3_hi b3_c3_hi b3_c3_lo qToTi qRiRo qBiBo qLiLo qTiRo qBiLo
  obtain ⟨s4_TiLi, s4_RiBi, s4_ToCTL, s4_LiCTL, s4_BoCBR, s4_RiCBR⟩ := center_tb_sec4_b
    ha0_lo b3_a0_hi hb0_lo b3_b0_hi hu0_lo b3_u0_hi hw0_lo b3_w0_hi hv1_lo b3_v1_hi hz1_lo hz1_hi hu2_lo b3_u2_hi hw2_lo b3_w2_hi ha2_lo b3_a2_hi hb2_lo b3_b2_hi hv3_lo b3_v3_hi hz3_lo hz3_hi b3_dTL_hi b3_dTL_lo b3_dBR_hi b3_dBR_lo qTiLi qRiBi qToCTL qLiCTL qBoCBR qRiCBR
  obtain ⟨b4_a0_hi, b4_b0_hi⟩ := center_tb_iter4_1
    ha0_lo hb0_lo hu0_lo ha1_lo hu2_lo hw2_lo ha2_lo ha3_lo s4_ToTi s4_RiRo s4_BiBo s4_LiLo s4_TiRo s4_BiLo s4_TiLi s4_RiBi s4_ToCTL s4_LiCTL s4_BoCBR s4_RiCBR
  obtain ⟨b4_u0_hi, b4_w0_hi⟩ := center_tb_iter4_2
    ha0_lo hb0_lo ha1_lo hu2_lo hw2_lo ha2_lo hb2_lo ha3_lo s4_ToTi s4_RiRo s4_BiBo s4_LiLo s4_TiRo s4_BiLo s4_TiLi s4_RiBi s4_ToCTL s4_LiCTL s4_BoCBR s4_RiCBR
  obtain ⟨b4_v1_hi, b4_z1_lo⟩ := center_tb_iter4_3
    ha0_lo hu0_lo hw0_lo ha1_lo hu2_lo ha2_lo ha3_lo s4_ToTi s4_RiRo s4_BiBo s4_LiLo s4_TiRo s4_BiLo s4_TiLi s4_RiBi s4_ToCTL s4_LiCTL s4_BoCBR s4_RiCBR
  obtain ⟨b4_a1_hi, b4_c1_hi⟩ := center_tb_iter4_4
    ha0_lo hb0_lo ha1_lo hu2_lo hw2_lo ha2_lo hb2_lo ha3_lo s4_ToTi s4_RiRo s4_BiBo s4_LiLo s4_TiRo s4_BiLo s4_TiLi s4_RiBi s4_ToCTL s4_LiCTL s4_BoCBR s4_RiCBR
  obtain ⟨b4_c1_lo, b4_u2_hi⟩ := center_tb_iter4_5
    ha0_lo hb0_lo ha1_lo hu2_lo hw2_lo ha2_lo hb2_lo ha3_lo s4_RiRo s4_BiBo s4_RiBi s4_BoCBR s4_RiCBR s4_ToTi s4_LiLo s4_TiRo s4_BiLo s4_TiLi s4_ToCTL s4_LiCTL
  obtain ⟨b4_w2_hi, b4_a2_hi⟩ := center_tb_iter4_6
    ha0_lo hu0_lo hw0_lo ha1_lo hu2_lo ha2_lo hb2_lo ha3_lo s4_ToTi s4_RiRo s4_BiBo s4_LiLo s4_TiRo s4_BiLo s4_TiLi s4_RiBi s4_ToCTL s4_LiCTL s4_BoCBR s4_RiCBR
  obtain ⟨b4_b2_hi, b4_v3_hi⟩ := center_tb_iter4_7
    ha0_lo hu0_lo hw0_lo ha1_lo hu2_lo hw2_lo ha2_lo ha3_lo s4_ToTi s4_RiRo s4_BiBo s4_LiLo s4_TiRo s4_BiLo s4_TiLi s4_RiBi s4_ToCTL s4_LiCTL s4_BoCBR s4_RiCBR
  obtain ⟨b4_z3_lo, b4_a3_hi⟩ := center_tb_iter4_8
    ha0_lo hu0_lo hw0_lo ha1_lo hu2_lo hw2_lo ha2_lo hb2_lo s4_ToTi s4_RiRo s4_BiBo s4_TiRo s4_TiLi s4_RiBi s4_ToCTL s4_LiCTL s4_BoCBR s4_RiCBR s4_LiLo s4_BiLo
  obtain ⟨b4_c3_hi, b4_c3_lo⟩ := center_tb_iter4_9
    ha0_lo hb0_lo hu0_lo hw0_lo ha1_lo ha2_lo hb2_lo ha3_lo s4_ToTi s4_RiRo s4_BiBo s4_LiLo s4_TiRo s4_BiLo s4_TiLi s4_RiBi s4_ToCTL s4_LiCTL s4_BoCBR s4_RiCBR
  obtain ⟨b4_dTL_hi, b4_dTL_lo⟩ := center_tb_iter4_10
    ha0_lo ha1_lo hu2_lo hw2_lo ha2_lo hv3_lo hz3_hi' ha3_lo s4_ToTi s4_RiRo s4_BiBo s4_LiLo s4_TiRo s4_BiLo s4_TiLi s4_RiBi s4_ToCTL s4_LiCTL s4_BoCBR s4_RiCBR
  obtain ⟨b4_dBR_hi, b4_dBR_lo⟩ := center_tb_iter4_11
    ha0_lo hu0_lo hw0_lo hv1_lo hz1_hi' ha1_lo ha2_lo ha3_lo s4_RiCBR s4_ToTi s4_RiRo s4_BiBo s4_LiLo s4_TiRo s4_BiLo s4_TiLi s4_RiBi s4_ToCTL s4_LiCTL s4_BoCBR
  obtain ⟨s5_ToTi, s5_RiRo, s5_BiBo, s5_LiLo, s5_TiRo, s5_BiLo⟩ := center_tb_sec5_a
    ha0_lo b4_a0_hi hb0_lo b4_b0_hi hu0_lo b4_u0_hi hw0_lo b4_w0_hi hv1_lo b4_v1_hi hz1_hi b4_z1_lo ha1_lo b4_a1_hi b4_c1_hi b4_c1_lo hu2_lo b4_u2_hi hw2_lo b4_w2_hi ha2_lo b4_a2_hi hb2_lo b4_b2_hi hv3_lo b4_v3_hi hz3_hi b4_z3_lo ha3_lo b4_a3_hi b4_c3_hi b4_c3_lo qToTi qRiRo qBiBo qLiLo qTiRo qBiLo
  obtain ⟨s5_TiLi, s5_RiBi, s5_ToCTL, s5_LiCTL, s5_BoCBR, s5_RiCBR⟩ := center_tb_sec5_b
    ha0_lo b4_a0_hi hb0_lo b4_b0_hi hu0_lo b4_u0_hi hw0_lo b4_w0_hi hv1_lo b4_v1_hi hz1_hi b4_z1_lo hu2_lo b4_u2_hi hw2_lo b4_w2_hi ha2_lo b4_a2_hi hb2_lo b4_b2_hi hv3_lo b4_v3_hi hz3_hi b4_z3_lo b4_dTL_hi b4_dTL_lo b4_dBR_hi b4_dBR_lo qTiLi qRiBi qToCTL qLiCTL qBoCBR qRiCBR
  obtain ⟨b5_a0_hi, b5_b0_hi⟩ := center_tb_iter5_1
    ha0_lo hb0_lo hu0_lo ha1_lo hu2_lo hw2_lo ha2_lo ha3_lo s5_ToTi s5_RiRo s5_BiBo s5_LiLo s5_TiRo s5_BiLo s5_TiLi s5_RiBi s5_ToCTL s5_LiCTL s5_BoCBR s5_RiCBR
  obtain ⟨b5_u0_hi, b5_w0_hi⟩ := center_tb_iter5_2
    ha0_lo hb0_lo ha1_lo hu2_lo hw2_lo ha2_lo hb2_lo ha3_lo s5_ToTi s5_RiRo s5_BiBo s5_LiLo s5_TiRo s5_BiLo s5_TiLi s5_RiBi s5_ToCTL s5_LiCTL s5_BoCBR s5_RiCBR
  obtain ⟨b5_v1_hi, b5_z1_lo⟩ := center_tb_iter5_3
    ha0_lo hu0_lo hw0_lo ha1_lo hu2_lo ha2_lo ha3_lo s5_ToTi s5_RiRo s5_BiBo s5_LiLo s5_TiRo s5_BiLo s5_TiLi s5_RiBi s5_ToCTL s5_LiCTL s5_BoCBR s5_RiCBR
  obtain ⟨b5_c1_hi, b5_c1_lo⟩ := center_tb_iter5_4
    ha0_lo hb0_lo ha1_lo hu2_lo hw2_lo ha2_lo hb2_lo ha3_lo s5_ToTi s5_RiRo s5_BiBo s5_LiLo s5_TiRo s5_BiLo s5_TiLi s5_RiBi s5_ToCTL s5_LiCTL s5_BoCBR s5_RiCBR
  obtain ⟨b5_u2_hi, b5_w2_hi⟩ := center_tb_iter5_5
    ha0_lo hb0_lo hu0_lo hw0_lo ha1_lo ha2_lo hb2_lo ha3_lo s5_ToTi s5_RiRo s5_BiBo s5_LiLo s5_TiRo s5_BiLo s5_TiLi s5_RiBi s5_ToCTL s5_LiCTL s5_BoCBR s5_RiCBR
  obtain ⟨b5_a2_hi, b5_b2_hi⟩ := center_tb_iter5_6
    ha0_lo hu0_lo hw0_lo ha1_lo hu2_lo ha2_lo hb2_lo ha3_lo s5_ToTi s5_RiRo s5_BiBo s5_LiLo s5_TiRo s5_BiLo s5_TiLi s5_RiBi s5_ToCTL s5_LiCTL s5_BoCBR s5_RiCBR
  obtain ⟨b5_v3_hi, b5_z3_lo⟩ := center_tb_iter5_7
    ha0_lo hu0_lo ha1_lo hu2_lo hw2_lo ha2_lo ha3_lo s5_ToTi s5_RiRo s5_BiBo s5_LiLo s5_TiRo s5_BiLo s5_TiLi s5_RiBi s5_ToCTL s5_LiCTL s5_BoCBR s5_RiCBR
  obtain ⟨b5_c3_hi, b5_c3_lo⟩ := center_tb_iter5_8
    ha0_lo hb0_lo hu0_lo hw0_lo ha1_lo ha2_lo hb2_lo ha3_lo s5_ToTi s5_RiRo s5_BiBo s5_LiLo s5_TiRo s5_BiLo s5_TiLi s5_RiBi s5_ToCTL s5_LiCTL s5_BoCBR s5_RiCBR
  obtain ⟨b5_dTL_hi, b5_dTL_lo⟩ := center_tb_iter5_9
    ha0_lo hb0_lo ha1_lo hu2_lo hw2_lo ha2_lo hb2_lo hv3_lo ha3_lo s5_ToTi s5_RiRo s5_BiBo s5_LiLo s5_TiRo s5_BiLo s5_TiLi s5_RiBi s5_ToCTL s5_LiCTL s5_BoCBR s5_RiCBR
  obtain ⟨b5_dBR_hi, b5_dBR_lo⟩ := center_tb_iter5_10
    ha0_lo hb0_lo hu0_lo hw0_lo hv1_lo ha1_lo ha2_lo hb2_lo ha3_lo s5_ToTi s5_RiRo s5_BiBo s5_LiLo s5_TiRo s5_BiLo s5_TiLi s5_RiBi s5_ToCTL s5_LiCTL s5_RiCBR s5_BoCBR
  set M := max a0 (max b0 (max u0 (max w0 (max v1 (max |z1| (max a1 (max |c1| (max u2 (max w2 (max a2 (max b2 (max v3 (max |z3| (max a3 (max |c3| (max |dTL| |dBR|))))))))))))))))
  have hM0 : 0 ≤ M := le_trans ha0_lo (le_max_left _ _)
  have hM_le : M ≤ 1 / 20 := by
    simp only [M, max_le_iff]
    exact ⟨b5_a0_hi, b5_b0_hi, b5_u0_hi, b5_w0_hi, b5_v1_hi, (abs_le.mpr ⟨b5_z1_lo, hz1_hi⟩), b4_a1_hi, (abs_le.mpr ⟨b5_c1_lo, b5_c1_hi⟩), b5_u2_hi, b5_w2_hi, b5_a2_hi, b5_b2_hi, b5_v3_hi, (abs_le.mpr ⟨b5_z3_lo, hz3_hi⟩), b4_a3_hi, (abs_le.mpr ⟨b5_c3_lo, b5_c3_hi⟩), (abs_le.mpr ⟨b5_dTL_lo, b5_dTL_hi⟩), (abs_le.mpr ⟨b5_dBR_lo, b5_dBR_hi⟩)⟩
  have m_a0 : a0 ≤ M := le_max_left _ _
  have m_b0 : b0 ≤ M := ((le_max_left _ _).trans (le_max_right _ _))
  have m_u0 : u0 ≤ M := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_w0 : w0 ≤ M := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_v1 : v1 ≤ M := (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_z1_abs : |z1| ≤ M := ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_z1_lo : -M ≤ z1 := (abs_le.mp m_z1_abs).1
  have m_z1_hi : z1 ≤ M := (abs_le.mp m_z1_abs).2
  have m_a1 : a1 ≤ M := (((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_c1_abs : |c1| ≤ M := ((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_c1_lo : -M ≤ c1 := (abs_le.mp m_c1_abs).1
  have m_c1_hi : c1 ≤ M := (abs_le.mp m_c1_abs).2
  have m_u2 : u2 ≤ M := (((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_w2 : w2 ≤ M := ((((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_a2 : a2 ≤ M := (((((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_b2 : b2 ≤ M := ((((((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_v3 : v3 ≤ M := (((((((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_z3_abs : |z3| ≤ M := ((((((((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_z3_lo : -M ≤ z3 := (abs_le.mp m_z3_abs).1
  have m_z3_hi : z3 ≤ M := (abs_le.mp m_z3_abs).2
  have m_a3 : a3 ≤ M := (((((((((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_c3_abs : |c3| ≤ M := ((((((((((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_c3_lo : -M ≤ c3 := (abs_le.mp m_c3_abs).1
  have m_c3_hi : c3 ≤ M := (abs_le.mp m_c3_abs).2
  have m_dTL_abs : |dTL| ≤ M := (((((((((((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_dTL_lo : -M ≤ dTL := (abs_le.mp m_dTL_abs).1
  have m_dTL_hi : dTL ≤ M := (abs_le.mp m_dTL_abs).2
  have m_dBR_abs : |dBR| ≤ M := (((((((((((((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
  have m_dBR_lo : -M ≤ dBR := (abs_le.mp m_dBR_abs).1
  have m_dBR_hi : dBR ≤ M := (abs_le.mp m_dBR_abs).2
  obtain ⟨lToTi, lRiRo, lBiBo, lLiLo, lTiRo, lBiLo, lTiLi⟩ := center_tb_cslack1
    ha0_lo m_a0 hb0_lo m_b0 hu0_lo m_u0 hw0_lo m_w0 hv1_lo m_v1 m_z1_lo m_z1_hi ha1_lo m_a1 m_c1_lo m_c1_hi hu2_lo m_u2 hw2_lo m_w2 ha2_lo m_a2 hb2_lo m_b2 hv3_lo m_v3 m_z3_lo m_z3_hi ha3_lo m_a3 m_c3_lo m_c3_hi qToTi qRiRo qBiBo qLiLo qTiRo qBiLo qTiLi
  obtain ⟨lRiBi, lRiLi, lToCTL, lLiCTL, lBoCBR, lRiCBR⟩ := center_tb_cslack2
    m_a0 hb0_lo m_b0 hv1_lo m_v1 m_z1_lo m_z1_hi hu2_lo m_u2 m_w2 m_a2 hb2_lo m_b2 hv3_lo m_v3 m_z3_lo m_z3_hi m_dTL_lo m_dTL_hi m_dBR_lo m_dBR_hi qRiBi qRiLi qToCTL qLiCTL qBoCBR qRiCBR
  obtain ⟨c_a0_hi, c_b0_hi⟩ := center_tb_contract1
    ha0_lo hu0_lo ha1_lo hw2_lo hv3_lo ha3_lo lToTi lRiRo lLiLo lTiRo lBiLo lRiBi lToCTL lLiCTL lTiLi
  obtain ⟨c_u0_hi, c_w0_hi⟩ := center_tb_contract2
    ha0_lo hb0_lo ha1_lo hw2_lo ha2_lo hb2_lo ha3_lo lToTi lBiBo lLiLo lBiLo lTiLi lRiRo lTiRo lRiBi
  obtain ⟨c_v1_hi, c_z1_hi⟩ := center_tb_contract3
    ha0_lo hw0_lo ha1_lo ha2_lo ha3_lo lRiRo lBiBo lLiLo lTiRo lBiLo lTiLi lBoCBR lRiCBR lToTi lRiLi lToCTL lLiCTL
  obtain ⟨c_z1_lo, c_a1_hi⟩ := center_tb_contract4
    ha0_lo hb0_lo hu2_lo hw2_lo ha2_lo lBiBo lRiBi lBoCBR lRiCBR lToTi lRiRo lTiRo
  obtain ⟨c_c1_hi, c_c1_lo⟩ := center_tb_contract5
    ha0_lo hb0_lo ha1_lo hu2_lo hw2_lo lToTi lTiRo lRiRo lRiBi
  obtain ⟨c_u2_hi, c_w2_hi⟩ := center_tb_contract6
    ha0_lo hb0_lo hw0_lo ha1_lo ha2_lo hb2_lo ha3_lo lToTi lRiRo lBiBo lTiRo lRiBi lLiLo lBiLo lTiLi
  obtain ⟨c_a2_hi, c_b2_hi⟩ := center_tb_contract7
    hu0_lo hw0_lo hv1_lo ha1_lo ha2_lo ha3_lo lRiRo lBiBo lLiLo lTiRo lBiLo lTiLi lBoCBR lRiCBR
  obtain ⟨c_v3_hi, c_z3_hi⟩ := center_tb_contract8
    ha0_lo ha1_lo hw2_lo ha2_lo ha3_lo lToTi lRiRo lLiLo lTiRo lBiLo lRiBi lToCTL lLiCTL lBiBo lRiLi lBoCBR lRiCBR
  obtain ⟨c_z3_lo, c_a3_hi⟩ := center_tb_contract9
    ha0_lo hu0_lo hw0_lo ha2_lo hb2_lo lToTi lTiLi lToCTL lLiCTL lBiBo lLiLo lBiLo
  obtain ⟨c_c3_hi, c_c3_lo⟩ := center_tb_contract10
    hu0_lo hw0_lo ha2_lo hb2_lo ha3_lo lBiBo lBiLo lLiLo lTiLi
  obtain ⟨c_dTL_hi, c_dTL_lo⟩ := center_tb_contract11
    ha0_lo hu0_lo ha1_lo hw2_lo ha2_lo hv3_lo ha3_lo lToTi lRiRo lLiLo lTiRo lBiLo lTiLi lRiBi lToCTL lBiBo lRiLi lLiCTL lBoCBR lRiCBR
  obtain ⟨c_dBR_hi, c_dBR_lo⟩ := center_tb_contract12
    ha0_lo hu0_lo hw0_lo hv1_lo ha1_lo ha2_lo ha3_lo lToTi lRiRo lTiRo lRiLi lToCTL lLiCTL lRiCBR lBiBo lLiLo lBiLo lTiLi lBoCBR
  have hcontr : M ≤ (14 / 3) * M ^ 2 := by
    simp only [M, max_le_iff]
    exact ⟨c_a0_hi, c_b0_hi, c_u0_hi, c_w0_hi, c_v1_hi, (abs_le.mpr ⟨c_z1_lo, c_z1_hi⟩), c_a1_hi, (abs_le.mpr ⟨c_c1_lo, c_c1_hi⟩), c_u2_hi, c_w2_hi, c_a2_hi, c_b2_hi, c_v3_hi, (abs_le.mpr ⟨c_z3_lo, c_z3_hi⟩), c_a3_hi, (abs_le.mpr ⟨c_c3_lo, c_c3_hi⟩), (abs_le.mpr ⟨c_dTL_lo, c_dTL_hi⟩), (abs_le.mpr ⟨c_dBR_lo, c_dBR_hi⟩)⟩
  have hMzero : M = 0 := by
    by_contra hne
    have hpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hne)
    nlinarith only [hpos, hM_le, hcontr]
  rw [hMzero] at m_b0 m_u2
  exact ⟨by linarith only [hb0_lo, m_b0], by linarith only [hu2_lo, m_u2]⟩

private lemma center_tb_pair3_bounds {a b u w : ℝ}
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (hu0 : 0 ≤ u) (hu2 : u ≤ 2) (hw0 : 0 ≤ w) (hw5 : 5 / 4 ≤ 2 - w)
    (hq : 34 ≤ (5 - u - b) ^ 2 + (3 - a + w) ^ 2) :
    w ≤ 3 / 4 ∧ a ≤ 3 / 4 ∧ u ≤ 11 / 20 ∧ b ≤ 11 / 20 := by
  have dT := double_cell_sum (U := u + b) (V := a + (2 - w))
    (by linarith only [hu0, hb0]) (by linarith only [hu2, hb2])
    (by linarith only [ha0, hw5]) (by linarith only [ha2, hw0])
    (by convert hq using 1; ring)
  have hw_hi : w ≤ 3 / 4 := by linarith only [hw5]
  have ha_hi : a ≤ 3 / 4 := by linarith only [dT.2.1, hw5]
  have hu_hi : u ≤ 11 / 20 := by
    by_contra! hgt
    have hdx : (5 - u - b) ^ 2 ≤ (89 / 20) ^ 2 := by nlinarith only [hgt, hb0, dT.1]
    have hdy : (3 - a + w) ^ 2 ≤ (15 / 4) ^ 2 := by nlinarith only [ha0, hw_hi, ha_hi, hw0]
    nlinarith only [hq, hdx, hdy]
  have hb_hi : b ≤ 11 / 20 := by
    by_contra! hgt
    have hdx : (5 - u - b) ^ 2 ≤ (89 / 20) ^ 2 := by nlinarith only [hgt, hu0, dT.1]
    have hdy : (3 - a + w) ^ 2 ≤ (15 / 4) ^ 2 := by nlinarith only [ha0, hw_hi, ha_hi, hw0]
    nlinarith only [hq, hdx, hdy]
  exact ⟨hw_hi, ha_hi, hu_hi, hb_hi⟩

private lemma center_tb_pair2_vbound {v z a c : ℝ}
    (hv2 : v ≤ 2) (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hz_lo : -(9 / 20) ≤ z) (hz_hi : z ≤ 1 / 20) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1)
    (hq : 34 ≤ (5 - a - v) ^ 2 + (3 + c - z) ^ 2) : v ≤ 5 / 4 := by
  by_contra! hgt
  have hdx : (5 - a - v) ^ 2 ≤ (15 / 4) ^ 2 := by nlinarith only [hgt, ha0, ha2, hv2]
  have hdy : (3 + c - z) ^ 2 ≤ (89 / 20) ^ 2 := by nlinarith only [hc_lo, hc_hi, hz_lo, hz_hi]
  nlinarith only [hq, hdx, hdy]

private lemma center_tb_corner_bounds {a b v xO yO xI xC yC : ℝ}
    (ha0 : 0 ≤ a) (ha3 : a ≤ 3 / 4) (hb0 : 0 ≤ b) (hb3 : b ≤ 11 / 20) (hv3 : v ≤ 5 / 4)
    (hxO : xO = 5 + b) (hyO : yO = 15 - a) (hxI : xI = 5 - v)
    (hxC : 0 ≤ xC ∧ xC ≤ 5) (hyC : 10 ≤ yC ∧ yC ≤ 15)
    (hOC : 34 ≤ (xC - xO) ^ 2 + (yC - yO) ^ 2) :
    xC ≤ xI ∧ yC - 12 ≤ 5 / 4 := by
  constructor
  · by_contra! hgt
    have hdx : (xC - xO) ^ 2 ≤ (9 / 5) ^ 2 := by
      nlinarith only [hgt, hxO, hxI, hb0, hb3, hv3, hxC.2]
    have hdy : (yC - yO) ^ 2 ≤ 25 := by
      nlinarith only [hyC.1, hyC.2, hyO, ha0, ha3]
    nlinarith only [hOC, hdx, hdy]
  · by_contra! hgt
    have hdx : (xC - xO) ^ 2 ≤ (111 / 20) ^ 2 := by
      nlinarith only [hxC.1, hxC.2, hxO, hb0, hb3]
    have hdy : (yC - yO) ^ 2 ≤ (7 / 4) ^ 2 := by
      nlinarith only [hgt, hyC.2, hyO, ha0, ha3]
    nlinarith only [hOC, hdx, hdy]

/-- **Pattern 1 (`121 / 202 / 121`) Rigidity Theorem**: Under the CCW alternating branch where Top
and Bot have high inner points (`5/4 ≤ v0, v2`) and Left and Right have high outer-strip offsets
(`11/20 ≤ u1, u3 ≤ 21/20`), iterative Farkas bounds + `M ≤ (14/3) M^2` contraction pin
both Top's outer point `pTo` and Bot's inner point `pBi` to `x = 5`. -/
theorem center_empty_top_bot_pin
    {pTo pTi pRo pRi pBo pBi pLo pLi pCTL pCBR : ℝ × ℝ}
    (hpTo : 5 ≤ pTo.1 ∧ pTo.1 ≤ 7 ∧ 13 ≤ pTo.2 ∧ pTo.2 ≤ 15)
    (hpTi : 8 ≤ pTi.1 ∧ pTi.1 ≤ 10 ∧ 10 ≤ pTi.2 ∧ pTi.2 ≤ 12)
    (hpRo : 13 ≤ pRo.1 ∧ pRo.1 ≤ 15 ∧ 8 ≤ pRo.2 ∧ pRo.2 ≤ 10)
    (hpRi : 10 ≤ pRi.1 ∧ pRi.1 ≤ 12 ∧ 5 ≤ pRi.2 ∧ pRi.2 ≤ 7)
    (hpBo : 8 ≤ pBo.1 ∧ pBo.1 ≤ 10 ∧ 0 ≤ pBo.2 ∧ pBo.2 ≤ 2)
    (hpBi : 5 ≤ pBi.1 ∧ pBi.1 ≤ 7 ∧ 3 ≤ pBi.2 ∧ pBi.2 ≤ 5)
    (hpLo : 0 ≤ pLo.1 ∧ pLo.1 ≤ 2 ∧ 5 ≤ pLo.2 ∧ pLo.2 ≤ 7)
    (hpLi : 3 ≤ pLi.1 ∧ pLi.1 ≤ 5 ∧ 8 ≤ pLi.2 ∧ pLi.2 ≤ 10)
    (hpCTL : 0 ≤ pCTL.1 ∧ pCTL.1 ≤ 5 ∧ 10 ≤ pCTL.2 ∧ pCTL.2 ≤ 15)
    (hpCBR : 10 ≤ pCBR.1 ∧ pCBR.1 ≤ 15 ∧ 0 ≤ pCBR.2 ∧ pCBR.2 ≤ 5)
    (hv0 : 5 / 4 ≤ pTi.2 - 10)
    (hv2 : 5 / 4 ≤ 5 - pBi.2)
    (hu1_lo : 11 / 20 ≤ 10 - pLi.2) (hu1_hi : 10 - pLi.2 ≤ 21 / 20)
    (hu3_lo : 11 / 20 ≤ pRi.2 - 5) (hu3_hi : pRi.2 - 5 ≤ 21 / 20)
    (hToTi : 34 ≤ (pTi.1 - pTo.1) ^ 2 + (pTi.2 - pTo.2) ^ 2)
    (hRiRo : 34 ≤ (pRo.1 - pRi.1) ^ 2 + (pRo.2 - pRi.2) ^ 2)
    (hBiBo : 34 ≤ (pBo.1 - pBi.1) ^ 2 + (pBo.2 - pBi.2) ^ 2)
    (hLiLo : 34 ≤ (pLo.1 - pLi.1) ^ 2 + (pLo.2 - pLi.2) ^ 2)
    (hTiRo : 34 ≤ (pRo.1 - pTi.1) ^ 2 + (pRo.2 - pTi.2) ^ 2)
    (hBiLo : 34 ≤ (pLo.1 - pBi.1) ^ 2 + (pLo.2 - pBi.2) ^ 2)
    (hTiLi : 34 ≤ (pLi.1 - pTi.1) ^ 2 + (pLi.2 - pTi.2) ^ 2)
    (hRiBi : 34 ≤ (pBi.1 - pRi.1) ^ 2 + (pBi.2 - pRi.2) ^ 2)
    (hRiLi : 34 ≤ (pLi.1 - pRi.1) ^ 2 + (pLi.2 - pRi.2) ^ 2)
    (hTiRi : 34 ≤ (pRi.1 - pTi.1) ^ 2 + (pRi.2 - pTi.2) ^ 2)
    (hLiBi : 34 ≤ (pBi.1 - pLi.1) ^ 2 + (pBi.2 - pLi.2) ^ 2)
    (hToCTL : 34 ≤ (pCTL.1 - pTo.1) ^ 2 + (pCTL.2 - pTo.2) ^ 2)
    (hLiCTL : 34 ≤ (pCTL.1 - pLi.1) ^ 2 + (pCTL.2 - pLi.2) ^ 2)
    (hBoCBR : 34 ≤ (pCBR.1 - pBo.1) ^ 2 + (pCBR.2 - pBo.2) ^ 2)
    (hRiCBR : 34 ≤ (pCBR.1 - pRi.1) ^ 2 + (pCBR.2 - pRi.2) ^ 2) :
    pTo.1 = 5 ∧ pBi.1 = 5 := by
  set a0 := 15 - pTo.2
  set b0 := pTo.1 - 5
  set u0 := 10 - pTi.1
  set w0 := 12 - pTi.2
  set v1 := pRi.1 - 10
  set z1 := pRi.2 - 6
  set a1 := 15 - pRo.1
  set c1 := pRo.2 - 9
  set u2 := pBi.1 - 5
  set w2 := pBi.2 - 3
  set a2 := pBo.2
  set b2 := 10 - pBo.1
  set v3 := 5 - pLi.1
  set z3 := 9 - pLi.2
  set a3 := pLo.1
  set c3 := 6 - pLo.2
  set dTL := pCTL.2 - 12
  set dBR := pCBR.2 - 3
  have ha0_lo : 0 ≤ a0 := by dsimp only [a0]; linarith only [hpTo.2.2.2]
  have hb0_lo : 0 ≤ b0 := by dsimp only [b0]; linarith only [hpTo.1]
  have hu0_lo : 0 ≤ u0 := by dsimp only [u0]; linarith only [hpTi.2.1]
  have hw0_lo : 0 ≤ w0 := by dsimp only [w0]; linarith only [hpTi.2.2.2]
  have hv1_lo : 0 ≤ v1 := by dsimp only [v1]; linarith only [hpRi.1]
  have hz1_lo : -(9 / 20) ≤ z1 := by dsimp only [z1]; linarith only [hu3_lo]
  have hz1_hi : z1 ≤ 1 / 20 := by dsimp only [z1]; linarith only [hu3_hi]
  have ha1_lo : 0 ≤ a1 := by dsimp only [a1]; linarith only [hpRo.2.1]
  have ha1_hi : a1 ≤ 2 := by dsimp only [a1]; linarith only [hpRo.1]
  have hc1_lo : -1 ≤ c1 := by dsimp only [c1]; linarith only [hpRo.2.2.1]
  have hc1_hi : c1 ≤ 1 := by dsimp only [c1]; linarith only [hpRo.2.2.2]
  have hu2_lo : 0 ≤ u2 := by dsimp only [u2]; linarith only [hpBi.1]
  have hw2_lo : 0 ≤ w2 := by dsimp only [w2]; linarith only [hpBi.2.2.1]
  have ha2_lo : 0 ≤ a2 := hpBo.2.2.1
  have hb2_lo : 0 ≤ b2 := by dsimp only [b2]; linarith only [hpBo.2.1]
  have hv3_lo : 0 ≤ v3 := by dsimp only [v3]; linarith only [hpLi.2.1]
  have hz3_lo : -(9 / 20) ≤ z3 := by dsimp only [z3]; linarith only [hu1_lo]
  have hz3_hi : z3 ≤ 1 / 20 := by dsimp only [z3]; linarith only [hu1_hi]
  have ha3_lo : 0 ≤ a3 := hpLo.1
  have ha3_hi : a3 ≤ 2 := hpLo.2.1
  have hc3_lo : -1 ≤ c3 := by dsimp only [c3]; linarith only [hpLo.2.2.2]
  have hc3_hi : c3 ≤ 1 := by dsimp only [c3]; linarith only [hpLo.2.2.1]
  have hdTL_lo : -2 ≤ dTL := by dsimp only [dTL]; linarith only [hpCTL.2.2.1]
  have hdBR_hi : dBR ≤ 2 := by dsimp only [dBR]; linarith only [hpCBR.2.2.2]
  have qToTi : 34 ≤ (5 - u0 - b0) ^ 2 + (3 - a0 + w0) ^ 2 := by convert hToTi using 1; ring
  have qRiRo : 34 ≤ (5 - a1 - v1) ^ 2 + (3 + c1 - z1) ^ 2 := by convert hRiRo using 1; ring
  have qBiBo : 34 ≤ (5 - u2 - b2) ^ 2 + (3 + w2 - a2) ^ 2 := by convert hBiBo using 1; ring
  have qLiLo : 34 ≤ (5 - v3 - a3) ^ 2 + (3 + c3 - z3) ^ 2 := by convert hLiLo using 1; ring
  obtain ⟨hw0_hi, ha0_hi, hu0_hi, hb0_hi⟩ := center_tb_pair3_bounds ha0_lo
    (by dsimp only [a0]; linarith only [hpTo.2.2.1]) hb0_lo (by dsimp only [b0]; linarith only [hpTo.2.1])
    hu0_lo (by dsimp only [u0]; linarith only [hpTi.1]) hw0_lo
    (by dsimp only [w0]; linarith only [hv0]) qToTi
  obtain ⟨hw2_hi, ha2_hi, hu2_hi, hb2_hi⟩ := center_tb_pair3_bounds ha2_lo hpBo.2.2.2
    hb2_lo (by dsimp only [b2]; linarith only [hpBo.1]) hu2_lo (by dsimp only [u2]; linarith only [hpBi.2.1])
    hw2_lo (by dsimp only [w2]; linarith only [hv2])
    (by convert qBiBo using 1; ring)
  have hv1_hi : v1 ≤ 5 / 4 := center_tb_pair2_vbound (by dsimp only [v1]; linarith only [hpRi.2.1])
    ha1_lo ha1_hi hz1_lo hz1_hi hc1_lo hc1_hi qRiRo
  have hv3_hi : v3 ≤ 5 / 4 := center_tb_pair2_vbound (by dsimp only [v3]; linarith only [hpLi.1])
    ha3_lo ha3_hi hz3_lo hz3_hi hc3_lo hc3_hi (by convert qLiLo using 1; ring)
  obtain ⟨hpCTL_le, hdTL_hi⟩ := center_tb_corner_bounds ha0_lo ha0_hi hb0_lo hb0_hi hv3_hi
    (xO := pTo.1) (yO := pTo.2) (xI := pLi.1) (xC := pCTL.1) (yC := pCTL.2)
    (by dsimp only [b0]; ring) (by dsimp only [a0]; ring) (by dsimp only [v3]; ring)
    ⟨hpCTL.1, hpCTL.2.1⟩ ⟨hpCTL.2.2.1, hpCTL.2.2.2⟩ hToCTL
  obtain ⟨hpCBR_ge, hdBR_lo'⟩ := center_tb_corner_bounds ha2_lo ha2_hi hb2_lo hb2_hi hv1_hi
    (xO := 15 - pBo.1) (yO := 15 - pBo.2) (xI := 15 - pRi.1) (xC := 15 - pCBR.1) (yC := 15 - pCBR.2)
    (by dsimp only [b2]; ring) (by dsimp only [a2]) (by dsimp only [v1]; ring)
    ⟨by linarith only [hpCBR.2.1], by linarith only [hpCBR.1]⟩
    ⟨by linarith only [hpCBR.2.2.2], by linarith only [hpCBR.2.2.1]⟩
    (by convert hBoCBR using 1; ring)
  have hdBR_lo : -(5 / 4) ≤ dBR := by dsimp only [dBR]; linarith only [hdBR_lo']
  have qToCTL : 34 ≤ (5 + b0) ^ 2 + (3 - a0 - dTL) ^ 2 := by
    have hdx : (pCTL.1 - pTo.1) ^ 2 ≤ (5 + b0) ^ 2 := by
      dsimp only [b0]; nlinarith only [hpCTL.1, hpCTL.2.1, hpTo.1]
    have heq : (pCTL.2 - pTo.2) ^ 2 = (3 - a0 - dTL) ^ 2 := by ring
    linarith only [hToCTL, hdx, heq]
  have qLiCTL : 34 ≤ (5 - v3) ^ 2 + (3 + dTL + z3) ^ 2 := by
    have hdx : (pCTL.1 - pLi.1) ^ 2 ≤ (5 - v3) ^ 2 := by
      dsimp only [v3]; nlinarith only [hpCTL.1, hpCTL_le, hpLi.2.1]
    have heq : (pCTL.2 - pLi.2) ^ 2 = (3 + dTL + z3) ^ 2 := by ring
    linarith only [hLiCTL, hdx, heq]
  have qBoCBR : 34 ≤ (5 + b2) ^ 2 + (3 + dBR - a2) ^ 2 := by
    have hdx : (pCBR.1 - pBo.1) ^ 2 ≤ (5 + b2) ^ 2 := by
      dsimp only [b2]; nlinarith only [hpCBR.1, hpCBR.2.1, hpBo.2.1]
    have heq : (pCBR.2 - pBo.2) ^ 2 = (3 + dBR - a2) ^ 2 := by ring
    linarith only [hBoCBR, hdx, heq]
  have qRiCBR : 34 ≤ (5 - v1) ^ 2 + (3 + z1 - dBR) ^ 2 := by
    have hdx : (pCBR.1 - pRi.1) ^ 2 ≤ (5 - v1) ^ 2 := by
      dsimp only [v1]; nlinarith only [hpCBR.2.1, hpCBR_ge, hpRi.1]
    have heq : (pCBR.2 - pRi.2) ^ 2 = (3 + z1 - dBR) ^ 2 := by ring
    linarith only [hRiCBR, hdx, heq]
  obtain ⟨hb0z, hu2z⟩ := center_tb_core ha0_lo ha0_hi hb0_lo hb0_hi hu0_lo hu0_hi hw0_lo hw0_hi
    hv1_lo hv1_hi hz1_lo hz1_hi ha1_lo ha1_hi hc1_lo hc1_hi hu2_lo hu2_hi hw2_lo hw2_hi
    ha2_lo ha2_hi hb2_lo hb2_hi hv3_lo hv3_hi hz3_lo hz3_hi ha3_lo ha3_hi hc3_lo hc3_hi
    hdTL_lo hdTL_hi hdBR_lo hdBR_hi
    qToTi qRiRo qBiBo qLiLo
    (by convert hTiRo using 1; ring) (by convert hBiLo using 1; ring)
    (by convert hTiLi using 1; ring) (by convert hRiBi using 1; ring)
    (by convert hRiLi using 1; ring) (by convert hTiRi using 1; ring)
    (by convert hLiBi using 1; ring) qToCTL qLiCTL qBoCBR qRiCBR
  exact ⟨by dsimp only [b0] at hb0z; linarith only [hb0z],
         by dsimp only [u2] at hu2z; linarith only [hu2z]⟩

private lemma center_ccw_steps (x y : Fin 12 → ℝ)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (hTo : 5 ≤ x 4 ∧ x 4 ≤ 7 ∧ 13 ≤ y 4 ∧ y 4 ≤ 15)
    (hTi : 8 ≤ x 5 ∧ x 5 ≤ 10 ∧ 10 ≤ y 5 ∧ y 5 ≤ 12)
    (hRi : 10 ≤ x 6 ∧ x 6 ≤ 12 ∧ 5 ≤ y 6 ∧ y 6 ≤ 7)
    (hRo : 13 ≤ x 7 ∧ x 7 ≤ 15 ∧ 8 ≤ y 7 ∧ y 7 ≤ 10)
    (hBi : 5 ≤ x 8 ∧ x 8 ≤ 7 ∧ 3 ≤ y 8 ∧ y 8 ≤ 5)
    (hBo : 8 ≤ x 9 ∧ x 9 ≤ 10 ∧ 0 ≤ y 9 ∧ y 9 ≤ 2)
    (hLo : 0 ≤ x 10 ∧ x 10 ≤ 2 ∧ 5 ≤ y 10 ∧ y 10 ≤ 7)
    (hLi : 3 ≤ x 11 ∧ x 11 ≤ 5 ∧ 8 ≤ y 11 ∧ y 11 ≤ 10) :
    ValidStep (10 - x 5) (y 5 - 10) (x 4 - 5) (10 - y 11) (5 - x 11) ∧
    ValidStep (10 - y 11) (5 - x 11) (y 10 - 5) (x 8 - 5) (5 - y 8) ∧
    ValidStep (x 8 - 5) (5 - y 8) (10 - x 9) (y 6 - 5) (x 6 - 10) ∧
    ValidStep (y 6 - 5) (x 6 - 10) (10 - y 7) (10 - x 5) (y 5 - 10) := by
  have s01 : ValidStep (10 - x 5) (y 5 - 10) (x 4 - 5) (10 - y 11) (5 - x 11) :=
    { hu0 := by linarith [hTi.2.1]
      hv0 := by linarith [hTi.2.2.1]
      hb0 := by linarith [hTo.1]
      hup0 := by linarith [hLi.2.2.2]
      hvp0 := by linarith [hLi.2.1]
      hu2 := by linarith [hTi.1, hTo.2.1]
      hv5 := by linarith [hTi.2.2.2]
      hup5 := by linarith [hLi.2.2.1]
      hvp5 := by linarith [hLi.1]
      hintra := by
        have hx : (x 5 - x 4) ^ 2 = (5 - (10 - x 5 + (x 4 - 5))) ^ 2 := by ring
        have hy : (y 5 - y 4) ^ 2 ≤ (5 - (y 5 - 10)) ^ 2 := by nlinarith only [hTo.2.2.1, hTo.2.2.2, hTi.2.2.1, hTi.2.2.2]
        linarith only [pairs 4 5 (by decide), hx, hy]
      hintrap := by
        have hx : (x 10 - x 11) ^ 2 ≤ (5 - (5 - x 11)) ^ 2 := by nlinarith only [hLo.1, hLo.2.1, hLi.1, hLi.2.1]
        have hy : (y 10 - y 11) ^ 2 ≤ (5 - (10 - y 11)) ^ 2 := by nlinarith only [hLo.2.2.1, hLo.2.2.2, hLi.2.2.1, hLi.2.2.2]
        linarith only [pairs 11 10 (by decide), hx, hy]
      hcross := by
        have hx : (x 11 - x 4) ^ 2 = (5 - x 11 + (x 4 - 5)) ^ 2 := by ring
        have hy : (y 11 - y 4) ^ 2 ≤ (5 + (10 - y 11)) ^ 2 := by nlinarith only [hTo.2.2.1, hTo.2.2.2, hLi.2.2.1, hLi.2.2.2]
        linarith only [pairs 4 11 (by decide), hx, hy]
      hinner := by
        have hx : (x 11 - x 5) ^ 2 = (5 + (5 - x 11) - (10 - x 5)) ^ 2 := by ring
        have hy : (y 11 - y 5) ^ 2 = (10 - y 11 + (y 5 - 10)) ^ 2 := by ring
        linarith only [pairs 5 11 (by decide), hx, hy] }
  have s12 : ValidStep (10 - y 11) (5 - x 11) (y 10 - 5) (x 8 - 5) (5 - y 8) :=
    { hu0 := by linarith [hLi.2.2.2]
      hv0 := by linarith [hLi.2.1]
      hb0 := by linarith [hLo.2.2.1]
      hup0 := by linarith [hBi.1]
      hvp0 := by linarith [hBi.2.2.2]
      hu2 := by linarith [hLi.2.2.1, hLo.2.2.2]
      hv5 := by linarith [hLi.1]
      hup5 := by linarith [hBi.2.1]
      hvp5 := by linarith [hBi.2.2.1]
      hintra := by
        have hy : (y 10 - y 11) ^ 2 = (5 - (10 - y 11 + (y 10 - 5))) ^ 2 := by ring
        have hx : (x 10 - x 11) ^ 2 ≤ (5 - (5 - x 11)) ^ 2 := by nlinarith only [hLo.1, hLo.2.1, hLi.1, hLi.2.1]
        linarith only [pairs 11 10 (by decide), hx, hy]
      hintrap := by
        have hx : (x 9 - x 8) ^ 2 ≤ (5 - (x 8 - 5)) ^ 2 := by nlinarith only [hBi.1, hBi.2.1, hBo.1, hBo.2.1]
        have hy : (y 9 - y 8) ^ 2 ≤ (5 - (5 - y 8)) ^ 2 := by nlinarith only [hBi.2.2.1, hBi.2.2.2, hBo.2.2.1, hBo.2.2.2]
        linarith only [pairs 8 9 (by decide), hx, hy]
      hcross := by
        have hy : (y 8 - y 10) ^ 2 = (5 - y 8 + (y 10 - 5)) ^ 2 := by ring
        have hx : (x 8 - x 10) ^ 2 ≤ (5 + (x 8 - 5)) ^ 2 := by nlinarith only [hLo.1, hLo.2.1, hBi.1, hBi.2.1]
        linarith only [pairs 10 8 (by decide), hx, hy]
      hinner := by
        have hy : (y 8 - y 11) ^ 2 = (5 + (5 - y 8) - (10 - y 11)) ^ 2 := by ring
        have hx : (x 8 - x 11) ^ 2 = (x 8 - 5 + (5 - x 11)) ^ 2 := by ring
        linarith only [pairs 11 8 (by decide), hx, hy] }
  have s23 : ValidStep (x 8 - 5) (5 - y 8) (10 - x 9) (y 6 - 5) (x 6 - 10) :=
    { hu0 := by linarith [hBi.1]
      hv0 := by linarith [hBi.2.2.2]
      hb0 := by linarith [hBo.2.1]
      hup0 := by linarith [hRi.2.2.1]
      hvp0 := by linarith [hRi.1]
      hu2 := by linarith [hBi.2.1, hBo.1]
      hv5 := by linarith [hBi.2.2.1]
      hup5 := by linarith [hRi.2.2.2]
      hvp5 := by linarith [hRi.2.1]
      hintra := by
        have hx : (x 9 - x 8) ^ 2 = (5 - (x 8 - 5 + (10 - x 9))) ^ 2 := by ring
        have hy : (y 9 - y 8) ^ 2 ≤ (5 - (5 - y 8)) ^ 2 := by nlinarith only [hBi.2.2.1, hBi.2.2.2, hBo.2.2.1, hBo.2.2.2]
        linarith only [pairs 8 9 (by decide), hx, hy]
      hintrap := by
        have hx : (x 7 - x 6) ^ 2 ≤ (5 - (x 6 - 10)) ^ 2 := by nlinarith only [hRi.1, hRi.2.1, hRo.1, hRo.2.1]
        have hy : (y 7 - y 6) ^ 2 ≤ (5 - (y 6 - 5)) ^ 2 := by nlinarith only [hRi.2.2.1, hRi.2.2.2, hRo.2.2.1, hRo.2.2.2]
        linarith only [pairs 6 7 (by decide), hx, hy]
      hcross := by
        have hx : (x 6 - x 9) ^ 2 = (x 6 - 10 + (10 - x 9)) ^ 2 := by ring
        have hy : (y 6 - y 9) ^ 2 ≤ (5 + (y 6 - 5)) ^ 2 := by nlinarith only [hBo.2.2.1, hBo.2.2.2, hRi.2.2.1, hRi.2.2.2]
        linarith only [pairs 9 6 (by decide), hx, hy]
      hinner := by
        have hx : (x 6 - x 8) ^ 2 = (5 + (x 6 - 10) - (x 8 - 5)) ^ 2 := by ring
        have hy : (y 6 - y 8) ^ 2 = (y 6 - 5 + (5 - y 8)) ^ 2 := by ring
        linarith only [pairs 8 6 (by decide), hx, hy] }
  have s30 : ValidStep (y 6 - 5) (x 6 - 10) (10 - y 7) (10 - x 5) (y 5 - 10) :=
    { hu0 := by linarith [hRi.2.2.1]
      hv0 := by linarith [hRi.1]
      hb0 := by linarith [hRo.2.2.2]
      hup0 := by linarith [hTi.2.1]
      hvp0 := by linarith [hTi.2.2.1]
      hu2 := by linarith [hRi.2.2.2, hRo.2.2.1]
      hv5 := by linarith [hRi.2.1]
      hup5 := by linarith [hTi.1]
      hvp5 := by linarith [hTi.2.2.2]
      hintra := by
        have hy : (y 7 - y 6) ^ 2 = (5 - (y 6 - 5 + (10 - y 7))) ^ 2 := by ring
        have hx : (x 7 - x 6) ^ 2 ≤ (5 - (x 6 - 10)) ^ 2 := by nlinarith only [hRi.1, hRi.2.1, hRo.1, hRo.2.1]
        linarith only [pairs 6 7 (by decide), hx, hy]
      hintrap := by
        have hx : (x 5 - x 4) ^ 2 ≤ (5 - (10 - x 5)) ^ 2 := by nlinarith only [hTo.1, hTo.2.1, hTi.1, hTi.2.1]
        have hy : (y 5 - y 4) ^ 2 ≤ (5 - (y 5 - 10)) ^ 2 := by nlinarith only [hTo.2.2.1, hTo.2.2.2, hTi.2.2.1, hTi.2.2.2]
        linarith only [pairs 4 5 (by decide), hx, hy]
      hcross := by
        have hy : (y 5 - y 7) ^ 2 = (y 5 - 10 + (10 - y 7)) ^ 2 := by ring
        have hx : (x 5 - x 7) ^ 2 ≤ (5 + (10 - x 5)) ^ 2 := by nlinarith only [hRo.1, hRo.2.1, hTi.1, hTi.2.1]
        linarith only [pairs 7 5 (by decide), hx, hy]
      hinner := by
        have hy : (y 5 - y 6) ^ 2 = (5 + (y 5 - 10) - (y 6 - 5)) ^ 2 := by ring
        have hx : (x 5 - x 6) ^ 2 = (10 - x 5 + (x 6 - 10)) ^ 2 := by ring
        linarith only [pairs 6 5 (by decide), hx, hy] }
  exact ⟨s01, s12, s23, s30⟩

/-- CCW cyclic orientation `(Top=3, Right=2, Bot=3, Left=2)` of Pattern 1 (`121 / 202 / 121`). -/
private theorem center_empty_ccw_strip (x y : Fin 12 → ℝ)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (hc0 : 0 ≤ x 0 ∧ x 0 ≤ 5 ∧ 0 ≤ y 0 ∧ y 0 ≤ 5)
    (hc1 : 10 ≤ x 1 ∧ x 1 ≤ 15 ∧ 0 ≤ y 1 ∧ y 1 ≤ 5)
    (hc2 : 0 ≤ x 2 ∧ x 2 ≤ 5 ∧ 10 ≤ y 2 ∧ y 2 ≤ 15)
    (hc3 : 10 ≤ x 3 ∧ x 3 ≤ 15 ∧ 10 ≤ y 3 ∧ y 3 ≤ 15)
    (hTo : 5 ≤ x 4 ∧ x 4 ≤ 7 ∧ 13 ≤ y 4 ∧ y 4 ≤ 15)
    (hTi : 8 ≤ x 5 ∧ x 5 ≤ 10 ∧ 10 ≤ y 5 ∧ y 5 ≤ 12)
    (hRi : 10 ≤ x 6 ∧ x 6 ≤ 12 ∧ 5 ≤ y 6 ∧ y 6 ≤ 7)
    (hRo : 13 ≤ x 7 ∧ x 7 ≤ 15 ∧ 8 ≤ y 7 ∧ y 7 ≤ 10)
    (hBi : 5 ≤ x 8 ∧ x 8 ≤ 7 ∧ 3 ≤ y 8 ∧ y 8 ≤ 5)
    (hBo : 8 ≤ x 9 ∧ x 9 ≤ 10 ∧ 0 ≤ y 9 ∧ y 9 ≤ 2)
    (hLo : 0 ≤ x 10 ∧ x 10 ≤ 2 ∧ 5 ≤ y 10 ∧ y 10 ≤ 7)
    (hLi : 3 ≤ x 11 ∧ x 11 ≤ 5 ∧ 8 ≤ y 11 ∧ y 11 ≤ 10) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  obtain ⟨s01, s12, s23, s30⟩ := center_ccw_steps x y pairs hTo hTi hRi hRo hBi hBo hLo hLi
  let P := fun i => (x i, y i)
  rcases cycle4_alternates s01 s12 s23 s30 with ⟨hv0, hv2, hu1, hu3⟩ | ⟨hv1, hv3, hu0, hu2⟩
  · have hu1_hi := step_u_le_105 s12
    have hu3_hi := step_u_le_105 s30
    obtain ⟨hx4, hx8⟩ := center_empty_top_bot_pin
      (pTo := P 4) (pTi := P 5) (pRo := P 7) (pRi := P 6) (pBo := P 9) (pBi := P 8)
      (pLo := P 10) (pLi := P 11) (pCTL := P 2) (pCBR := P 1)
      hTo hTi hRo hRi hBo hBi hLo hLi hc2 hc1
      hv0 hv2 hu1 hu1_hi hu3 hu3_hi
      (pairs 4 5 (by decide)) (pairs 6 7 (by decide)) (pairs 8 9 (by decide)) (pairs 11 10 (by decide))
      (pairs 5 7 (by decide)) (pairs 8 10 (by decide)) (pairs 5 11 (by decide)) (pairs 6 8 (by decide))
      (pairs 6 11 (by decide)) (pairs 5 6 (by decide)) (pairs 11 8 (by decide))
      (pairs 4 2 (by decide)) (pairs 11 2 (by decide)) (pairs 9 1 (by decide)) (pairs 6 1 (by decide))
    refine Or.inl ⟨{0, 2, 4, 8, 10, 11}, 0, by decide, ?_⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hc0.1, by linarith [hc0.2.1]⟩
    · exact ⟨hc2.1, by linarith [hc2.2.1]⟩
    · exact ⟨by linarith [hx4], by linarith [hx4]⟩
    · exact ⟨by linarith [hx8], by linarith [hx8]⟩
    · exact ⟨hLo.1, by linarith [hLo.2.1]⟩
    · exact ⟨by linarith [hLi.1], by linarith [hLi.2.1]⟩
  · have hu0_hi := step_u_le_105 s01
    have hu2_hi := step_u_le_105 s23
    obtain ⟨hy7, hy11⟩ := center_empty_top_bot_pin
      (pTo := (15 - y 7, x 7)) (pTi := (15 - y 6, x 6)) (pRo := (15 - y 9, x 9)) (pRi := (15 - y 8, x 8))
      (pBo := (15 - y 10, x 10)) (pBi := (15 - y 11, x 11)) (pLo := (15 - y 4, x 4)) (pLi := (15 - y 5, x 5))
      (pCTL := (15 - y 3, x 3)) (pCBR := (15 - y 0, x 0))
      ⟨by linarith [hRo.2.2.2], by linarith [hRo.2.2.1], hRo.1, hRo.2.1⟩
      ⟨by linarith [hRi.2.2.2], by linarith [hRi.2.2.1], hRi.1, hRi.2.1⟩
      ⟨by linarith [hBo.2.2.2], by linarith [hBo.2.2.1], hBo.1, hBo.2.1⟩
      ⟨by linarith [hBi.2.2.2], by linarith [hBi.2.2.1], hBi.1, hBi.2.1⟩
      ⟨by linarith [hLo.2.2.2], by linarith [hLo.2.2.1], hLo.1, hLo.2.1⟩
      ⟨by linarith [hLi.2.2.2], by linarith [hLi.2.2.1], hLi.1, hLi.2.1⟩
      ⟨by linarith [hTo.2.2.2], by linarith [hTo.2.2.1], hTo.1, hTo.2.1⟩
      ⟨by linarith [hTi.2.2.2], by linarith [hTi.2.2.1], hTi.1, hTi.2.1⟩
      ⟨by linarith [hc3.2.2.2], by linarith [hc3.2.2.1], hc3.1, hc3.2.1⟩
      ⟨by linarith [hc0.2.2.2], by linarith [hc0.2.2.1], hc0.1, hc0.2.1⟩
      hv3 hv1 hu0 hu0_hi hu2 hu2_hi
      (by convert pairs 7 6 (by decide) using 1; ring)
      (by convert pairs 8 9 (by decide) using 1; ring)
      (by convert pairs 11 10 (by decide) using 1; ring)
      (by convert pairs 5 4 (by decide) using 1; ring)
      (by convert pairs 6 9 (by decide) using 1; ring)
      (by convert pairs 11 4 (by decide) using 1; ring)
      (by convert pairs 6 5 (by decide) using 1; ring)
      (by convert pairs 8 11 (by decide) using 1; ring)
      (by convert pairs 8 5 (by decide) using 1; ring)
      (by convert pairs 6 8 (by decide) using 1; ring)
      (by convert pairs 5 11 (by decide) using 1; ring)
      (by convert pairs 7 3 (by decide) using 1; ring)
      (by convert pairs 5 3 (by decide) using 1; ring)
      (by convert pairs 10 0 (by decide) using 1; ring)
      (by convert pairs 8 0 (by decide) using 1; ring)
    refine Or.inr ⟨{2, 3, 4, 5, 7, 11}, 10, by decide, ?_⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hc2.2.2.1, by linarith [hc2.2.2.2]⟩
    · exact ⟨hc3.2.2.1, by linarith [hc3.2.2.2]⟩
    · exact ⟨by linarith [hTo.2.2.1], by linarith [hTo.2.2.2]⟩
    · exact ⟨hTi.2.2.1, by linarith [hTi.2.2.2]⟩
    · exact ⟨by linarith [hy7], by linarith [hy7]⟩
    · exact ⟨by linarith [hy11], by linarith [hy11]⟩

private def mirrorIdx : Fin 12 → Fin 12
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  | 4 => 5 | 5 => 4 | 6 => 11 | 7 => 10
  | 8 => 9 | 9 => 8 | 10 => 7 | 11 => 6

/-- Complete strip theorem for all 16 corner-box orientations of Pattern 1 (`121 / 202 / 121`). -/
theorem center_empty_strip (x y : Fin 12 → ℝ)
    (_walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    -- Cells: 0=(0,0)1, 1=(2,0)1, 2=(0,2)1, 3=(2,2)1, 4,5=(1,2)Top, 6,7=(2,1)Right, 8,9=(1,0)Bot, 10,11=(0,1)Left
    (hc0 : 0 ≤ x 0 ∧ x 0 ≤ 5 ∧ 0 ≤ y 0 ∧ y 0 ≤ 5)
    (hc1 : 10 ≤ x 1 ∧ x 1 ≤ 15 ∧ 0 ≤ y 1 ∧ y 1 ≤ 5)
    (hc2 : 0 ≤ x 2 ∧ x 2 ≤ 5 ∧ 10 ≤ y 2 ∧ y 2 ≤ 15)
    (hc3 : 10 ≤ x 3 ∧ x 3 ≤ 15 ∧ 10 ≤ y 3 ∧ y 3 ≤ 15)
    (hcTop : (5 ≤ x 4 ∧ x 4 ≤ 7 ∧ 10 ≤ y 4 ∧ y 4 ≤ 12 ∧ 8 ≤ x 5 ∧ x 5 ≤ 10 ∧ 13 ≤ y 5 ∧ y 5 ≤ 15) ∨
             (5 ≤ x 4 ∧ x 4 ≤ 7 ∧ 13 ≤ y 4 ∧ y 4 ≤ 15 ∧ 8 ≤ x 5 ∧ x 5 ≤ 10 ∧ 10 ≤ y 5 ∧ y 5 ≤ 12))
    (hcRight : (10 ≤ x 6 ∧ x 6 ≤ 12 ∧ 5 ≤ y 6 ∧ y 6 ≤ 7 ∧ 13 ≤ x 7 ∧ x 7 ≤ 15 ∧ 8 ≤ y 7 ∧ y 7 ≤ 10) ∨
               (10 ≤ x 6 ∧ x 6 ≤ 12 ∧ 8 ≤ y 6 ∧ y 6 ≤ 10 ∧ 13 ≤ x 7 ∧ x 7 ≤ 15 ∧ 5 ≤ y 7 ∧ y 7 ≤ 7))
    (hcBot : (5 ≤ x 8 ∧ x 8 ≤ 7 ∧ 0 ≤ y 8 ∧ y 8 ≤ 2 ∧ 8 ≤ x 9 ∧ x 9 ≤ 10 ∧ 3 ≤ y 9 ∧ y 9 ≤ 5) ∨
             (5 ≤ x 8 ∧ x 8 ≤ 7 ∧ 3 ≤ y 8 ∧ y 8 ≤ 5 ∧ 8 ≤ x 9 ∧ x 9 ≤ 10 ∧ 0 ≤ y 9 ∧ y 9 ≤ 2))
    (hcLeft : (0 ≤ x 10 ∧ x 10 ≤ 2 ∧ 5 ≤ y 10 ∧ y 10 ≤ 7 ∧ 3 ≤ x 11 ∧ x 11 ≤ 5 ∧ 8 ≤ y 11 ∧ y 11 ≤ 10) ∨
              (0 ≤ x 10 ∧ x 10 ≤ 2 ∧ 8 ≤ y 10 ∧ y 10 ≤ 10 ∧ 3 ≤ x 11 ∧ x 11 ≤ 5 ∧ 5 ≤ y 11 ∧ y 11 ≤ 7)) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  rcases hcTop with bT | bT <;> rcases hcRight with bR | bR <;>
    rcases hcBot with bB | bB <;> rcases hcLeft with bL | bL
  · -- (2,2,2,2): P4=(5,10), P11=(5,10)
    exfalso
    nlinarith only [pairs 4 11 (by decide), bT.1, bT.2.1, bT.2.2.1, bT.2.2.2.1,
      bL.2.2.2.2.1, bL.2.2.2.2.2.1, bL.2.2.2.2.2.2.1, bL.2.2.2.2.2.2.2]
  · -- (2,2,2,3): P6=(10,5), P9=(10,5)
    exfalso
    nlinarith only [pairs 6 9 (by decide), bR.1, bR.2.1, bR.2.2.1, bR.2.2.2.1,
      bB.2.2.2.2.1, bB.2.2.2.2.2.1, bB.2.2.2.2.2.2.1, bB.2.2.2.2.2.2.2]
  · -- (2,2,3,2): P4=(5,10), P11=(5,10)
    exfalso
    nlinarith only [pairs 4 11 (by decide), bT.1, bT.2.1, bT.2.2.1, bT.2.2.2.1,
      bL.2.2.2.2.1, bL.2.2.2.2.2.1, bL.2.2.2.2.2.2.1, bL.2.2.2.2.2.2.2]
  · -- (2,2,3,3): P8=(5,5), P11=(5,5)
    exfalso
    nlinarith only [pairs 8 11 (by decide), bB.1, bB.2.1, bB.2.2.1, bB.2.2.2.1,
      bL.2.2.2.2.1, bL.2.2.2.2.2.1, bL.2.2.2.2.2.2.1, bL.2.2.2.2.2.2.2]
  · -- (2,3,2,2): P4=(5,10), P11=(5,10)
    exfalso
    nlinarith only [pairs 4 11 (by decide), bT.1, bT.2.1, bT.2.2.1, bT.2.2.2.1,
      bL.2.2.2.2.1, bL.2.2.2.2.2.1, bL.2.2.2.2.2.2.1, bL.2.2.2.2.2.2.2]
  · -- (2,3,2,3): CW cyclic! Reflect x ↦ 15 - x to reduce to CCW.
    have hσ : Function.Injective mirrorIdx := by decide
    let x' : Fin 12 → ℝ := fun i => 15 - x (mirrorIdx i)
    let y' : Fin 12 → ℝ := fun i => y (mirrorIdx i)
    have hccw := center_empty_ccw_strip x' y'
      (fun i j hij => by
        dsimp only [x', y']
        convert pairs (mirrorIdx i) (mirrorIdx j) (fun h => hij (hσ h)) using 1
        ring)
      ⟨by dsimp only [x', mirrorIdx]; linarith [hc1.2.1], by dsimp only [x', mirrorIdx]; linarith [hc1.1], hc1.2.2.1, hc1.2.2.2⟩
      ⟨by dsimp only [x', mirrorIdx]; linarith [hc0.2.1], by dsimp only [x', mirrorIdx]; linarith [hc0.1], hc0.2.2.1, hc0.2.2.2⟩
      ⟨by dsimp only [x', mirrorIdx]; linarith [hc3.2.1], by dsimp only [x', mirrorIdx]; linarith [hc3.1], hc3.2.2.1, hc3.2.2.2⟩
      ⟨by dsimp only [x', mirrorIdx]; linarith [hc2.2.1], by dsimp only [x', mirrorIdx]; linarith [hc2.1], hc2.2.2.1, hc2.2.2.2⟩
      ⟨by dsimp only [x', mirrorIdx]; linarith [bT.2.2.2.2.2.1], by dsimp only [x', mirrorIdx]; linarith [bT.2.2.2.2.1], bT.2.2.2.2.2.2.1, bT.2.2.2.2.2.2.2⟩
      ⟨by dsimp only [x', mirrorIdx]; linarith [bT.2.1], by dsimp only [x', mirrorIdx]; linarith [bT.1], bT.2.2.1, bT.2.2.2.1⟩
      ⟨by dsimp only [x', mirrorIdx]; linarith [bL.2.2.2.2.2.1], by dsimp only [x', mirrorIdx]; linarith [bL.2.2.2.2.1], bL.2.2.2.2.2.2.1, bL.2.2.2.2.2.2.2⟩
      ⟨by dsimp only [x', mirrorIdx]; linarith [bL.2.1], by dsimp only [x', mirrorIdx]; linarith [bL.1], bL.2.2.1, bL.2.2.2.1⟩
      ⟨by dsimp only [x', mirrorIdx]; linarith [bB.2.2.2.2.2.1], by dsimp only [x', mirrorIdx]; linarith [bB.2.2.2.2.1], bB.2.2.2.2.2.2.1, bB.2.2.2.2.2.2.2⟩
      ⟨by dsimp only [x', mirrorIdx]; linarith [bB.2.1], by dsimp only [x', mirrorIdx]; linarith [bB.1], bB.2.2.1, bB.2.2.2.1⟩
      ⟨by dsimp only [x', mirrorIdx]; linarith [bR.2.2.2.2.2.1], by dsimp only [x', mirrorIdx]; linarith [bR.2.2.2.2.1], bR.2.2.2.2.2.2.1, bR.2.2.2.2.2.2.2⟩
      ⟨by dsimp only [x', mirrorIdx]; linarith [bR.2.1], by dsimp only [x', mirrorIdx]; linarith [bR.1], bR.2.2.1, bR.2.2.2.1⟩
    rcases hccw with ⟨S, a, hS, hs⟩ | ⟨S, a, hS, hs⟩
    · refine Or.inl ⟨S.map ⟨mirrorIdx, hσ⟩, 10 - a - 1 / 6000, by simp [hS], ?_⟩
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨hl, hr⟩ := hs i hi
      dsimp only [x'] at hl hr
      change 10 - a - 1 / 6000 ≤ x (mirrorIdx i) ∧ x (mirrorIdx i) ≤ 10 - a - 1 / 6000 + 5 + 1 / 6000
      exact ⟨by linarith, by linarith⟩
    · refine Or.inr ⟨S.map ⟨mirrorIdx, hσ⟩, a, by simp [hS], ?_⟩
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact hs i hi
  · -- (2,3,3,2): P4=(5,10), P11=(5,10)
    exfalso
    nlinarith only [pairs 4 11 (by decide), bT.1, bT.2.1, bT.2.2.1, bT.2.2.2.1,
      bL.2.2.2.2.1, bL.2.2.2.2.2.1, bL.2.2.2.2.2.2.1, bL.2.2.2.2.2.2.2]
  · -- (2,3,3,3): P8=(5,5), P11=(5,5)
    exfalso
    nlinarith only [pairs 8 11 (by decide), bB.1, bB.2.1, bB.2.2.1, bB.2.2.2.1,
      bL.2.2.2.2.1, bL.2.2.2.2.2.1, bL.2.2.2.2.2.2.1, bL.2.2.2.2.2.2.2]
  · -- (3,2,2,2): P6=(10,5), P9=(10,5)
    exfalso
    nlinarith only [pairs 6 9 (by decide), bR.1, bR.2.1, bR.2.2.1, bR.2.2.2.1,
      bB.2.2.2.2.1, bB.2.2.2.2.2.1, bB.2.2.2.2.2.2.1, bB.2.2.2.2.2.2.2]
  · -- (3,2,2,3): P6=(10,5), P9=(10,5)
    exfalso
    nlinarith only [pairs 6 9 (by decide), bR.1, bR.2.1, bR.2.2.1, bR.2.2.2.1,
      bB.2.2.2.2.1, bB.2.2.2.2.2.1, bB.2.2.2.2.2.2.1, bB.2.2.2.2.2.2.2]
  · -- (3,2,3,2): CCW cyclic!
    exact center_empty_ccw_strip x y pairs hc0 hc1 hc2 hc3
      ⟨bT.1, bT.2.1, bT.2.2.1, bT.2.2.2.1⟩ ⟨bT.2.2.2.2.1, bT.2.2.2.2.2.1, bT.2.2.2.2.2.2.1, bT.2.2.2.2.2.2.2⟩
      ⟨bR.1, bR.2.1, bR.2.2.1, bR.2.2.2.1⟩ ⟨bR.2.2.2.2.1, bR.2.2.2.2.2.1, bR.2.2.2.2.2.2.1, bR.2.2.2.2.2.2.2⟩
      ⟨bB.1, bB.2.1, bB.2.2.1, bB.2.2.2.1⟩ ⟨bB.2.2.2.2.1, bB.2.2.2.2.2.1, bB.2.2.2.2.2.2.1, bB.2.2.2.2.2.2.2⟩
      ⟨bL.1, bL.2.1, bL.2.2.1, bL.2.2.2.1⟩ ⟨bL.2.2.2.2.1, bL.2.2.2.2.2.1, bL.2.2.2.2.2.2.1, bL.2.2.2.2.2.2.2⟩
  · -- (3,2,3,3): P8=(5,5), P11=(5,5)
    exfalso
    nlinarith only [pairs 8 11 (by decide), bB.1, bB.2.1, bB.2.2.1, bB.2.2.2.1,
      bL.2.2.2.2.1, bL.2.2.2.2.2.1, bL.2.2.2.2.2.2.1, bL.2.2.2.2.2.2.2]
  · -- (3,3,2,2): P5=(10,10), P6=(10,10)
    exfalso
    nlinarith only [pairs 5 6 (by decide), bT.2.2.2.2.1, bT.2.2.2.2.2.1, bT.2.2.2.2.2.2.1, bT.2.2.2.2.2.2.2,
      bR.1, bR.2.1, bR.2.2.1, bR.2.2.2.1]
  · -- (3,3,2,3): P5=(10,10), P6=(10,10)
    exfalso
    nlinarith only [pairs 5 6 (by decide), bT.2.2.2.2.1, bT.2.2.2.2.2.1, bT.2.2.2.2.2.2.1, bT.2.2.2.2.2.2.2,
      bR.1, bR.2.1, bR.2.2.1, bR.2.2.2.1]
  · -- (3,3,3,2): P5=(10,10), P6=(10,10)
    exfalso
    nlinarith only [pairs 5 6 (by decide), bT.2.2.2.2.1, bT.2.2.2.2.2.1, bT.2.2.2.2.2.2.1, bT.2.2.2.2.2.2.2,
      bR.1, bR.2.1, bR.2.2.1, bR.2.2.2.1]
  · -- (3,3,3,3): P5=(10,10), P6=(10,10)
    exfalso
    nlinarith only [pairs 5 6 (by decide), bT.2.2.2.2.1, bT.2.2.2.2.2.1, bT.2.2.2.2.2.2.1, bT.2.2.2.2.2.2.2,
      bR.1, bR.2.1, bR.2.2.1, bR.2.2.2.1]

/-- Complete uniqueness theorem for Pattern 1 (`121 / 202 / 121`). -/
theorem center_empty_unique (x y : Fin 12 → ℝ)
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (hc0 : 0 ≤ x 0 ∧ x 0 ≤ 5 ∧ 0 ≤ y 0 ∧ y 0 ≤ 5)
    (hc1 : 10 ≤ x 1 ∧ x 1 ≤ 15 ∧ 0 ≤ y 1 ∧ y 1 ≤ 5)
    (hc2 : 0 ≤ x 2 ∧ x 2 ≤ 5 ∧ 10 ≤ y 2 ∧ y 2 ≤ 15)
    (hc3 : 10 ≤ x 3 ∧ x 3 ≤ 15 ∧ 10 ≤ y 3 ∧ y 3 ≤ 15)
    (hcTop : (5 ≤ x 4 ∧ x 4 ≤ 7 ∧ 10 ≤ y 4 ∧ y 4 ≤ 12 ∧ 8 ≤ x 5 ∧ x 5 ≤ 10 ∧ 13 ≤ y 5 ∧ y 5 ≤ 15) ∨
             (5 ≤ x 4 ∧ x 4 ≤ 7 ∧ 13 ≤ y 4 ∧ y 4 ≤ 15 ∧ 8 ≤ x 5 ∧ x 5 ≤ 10 ∧ 10 ≤ y 5 ∧ y 5 ≤ 12))
    (hcRight : (10 ≤ x 6 ∧ x 6 ≤ 12 ∧ 5 ≤ y 6 ∧ y 6 ≤ 7 ∧ 13 ≤ x 7 ∧ x 7 ≤ 15 ∧ 8 ≤ y 7 ∧ y 7 ≤ 10) ∨
               (10 ≤ x 6 ∧ x 6 ≤ 12 ∧ 8 ≤ y 6 ∧ y 6 ≤ 10 ∧ 13 ≤ x 7 ∧ x 7 ≤ 15 ∧ 5 ≤ y 7 ∧ y 7 ≤ 7))
    (hcBot : (5 ≤ x 8 ∧ x 8 ≤ 7 ∧ 0 ≤ y 8 ∧ y 8 ≤ 2 ∧ 8 ≤ x 9 ∧ x 9 ≤ 10 ∧ 3 ≤ y 9 ∧ y 9 ≤ 5) ∨
             (5 ≤ x 8 ∧ x 8 ≤ 7 ∧ 3 ≤ y 8 ∧ y 8 ≤ 5 ∧ 8 ≤ x 9 ∧ x 9 ≤ 10 ∧ 0 ≤ y 9 ∧ y 9 ≤ 2))
    (hcLeft : (0 ≤ x 10 ∧ x 10 ≤ 2 ∧ 5 ≤ y 10 ∧ y 10 ≤ 7 ∧ 3 ≤ x 11 ∧ x 11 ≤ 5 ∧ 8 ≤ y 11 ∧ y 11 ≤ 10) ∨
              (0 ≤ x 10 ∧ x 10 ≤ 2 ∧ 8 ≤ y 10 ∧ y 10 ≤ 10 ∧ 3 ≤ x 11 ∧ x 11 ≤ 5 ∧ 5 ≤ y 11 ∧ y 11 ≤ 7)) :
    IsDiamond x y ∨ IsDiamond y x := by
  rcases center_empty_strip x y walls pairs hc0 hc1 hc2 hc3 hcTop hcRight hcBot hcLeft with
      ⟨S, a, hS, hs⟩ | ⟨S, a, hS, hs⟩
  · exact Or.inl (one_strip_unique x y walls pairs S hS hs)
  · refine Or.inr (one_strip_unique y x
      (fun i => ⟨(walls i).2.2.1, (walls i).2.2.2, (walls i).1, (walls i).2.1⟩)
      (fun i j hij => by simpa only [add_comm] using pairs i j hij) S hS hs)

end PackingResearch.Twelve.StripResearch

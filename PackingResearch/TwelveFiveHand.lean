import PackingResearch.TwelveStripHand

/-!
# Twelve-Circle Five-Point Row/Column Strip Proposition (Pen-and-Paper Proof)

This file formalizes the step-by-step pen-and-paper proof of the five-point row/column
case of the `n = 12` equal-circles-in-a-square six-point strip proposition, importing **only**
`PackingResearch.TwelveStripHand`. The proved scope includes the middle row and column, plus bottom-row reductions.

- **Section 0**: Task-brief interfaces (`FiveRowTarget`, `FiveColTarget`, `stripWidth`,
  `five_plus_one_span`, `five_residual`).
- **Section 1**: Closed `5 × 5` cell geometry (`cell_card_le_two`, `CellType2`, `CellType3`,
  `double_cell_corners`, `no_L_triple_2x2`).
- **Section 2**: Elementary geometric leaf lemmas (`vdom22_mid1_fardouble`,
  `vdom33_mid1_fardouble`, `triple_flank_mid`, `hdom_opp_corner_single`).
- **Section 3**: Exact rational Farkas secant-narrowing + quadratic-contraction leaf theorems
  (`p1_strict_impossible`, `p2_strict_impossible`, `p3_strict_impossible`).
- **Section 4**: Main closed middle-row / middle-column theorems (`no_ten_in_15x10`,
  `middle_row_two_five_forces_strip`, `no_nine_in_15x10_strict_cut`,
  `nine_in_15x10_has_six_in_half`, `five_middle_row_forces_strip : FiveRowTarget 5`,
  `five_top_row_of_bottom`, `five_col_of_row`, `five_middle_col_forces_strip : FiveColTarget 5`).
- **Section 5**: Bottom-row verified reductions, task-brief special configuration, horizontal-domino
  upper barrier, and Lean-verified exact rational counterexamples refuting naive local lemmas.
-/

namespace PackingResearch.Twelve

open PackingResearch.Twelve.StripResearch

/-! ## Section 0: Task-Brief Interfaces & Closed Strip Residual -/

def FiveRowTarget (a : ℝ) : Prop :=
  ∀ (x y : Fin 12 → ℝ) (S : Finset (Fin 12)),
    (∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15) →
    (∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) →
    S.card = 5 →
    (∀ i ∈ S, a ≤ y i ∧ y i ≤ a + 5) →
    HasSixInStrip x ∨ HasSixInStrip y

def FiveColTarget (a : ℝ) : Prop :=
  ∀ (x y : Fin 12 → ℝ) (S : Finset (Fin 12)),
    (∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15) →
    (∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) →
    S.card = 5 →
    (∀ i ∈ S, a ≤ x i ∧ x i ≤ a + 5) →
    HasSixInStrip x ∨ HasSixInStrip y

noncomputable def stripWidth : ℝ := 5 + 1 / 6000

/-- The span test uses both closed endpoints, including at the exact strip width. -/
theorem five_plus_one_span {m M t : ℝ} (hm : m ≤ M) (hspan : M - m ≤ 5) :
    max M t - min m t ≤ stripWidth ↔ M - stripWidth ≤ t ∧ t ≤ m + stripWidth := by
  unfold stripWidth
  rcases le_total t m with h | h
  · rw [min_eq_right h, max_eq_left (h.trans hm)]
    constructor
    · intro h'; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h', _⟩; linarith
  rcases le_total t M with h' | h'
  · rw [min_eq_left h, max_eq_left h']
    constructor
    · intro _; exact ⟨by linarith, by linarith⟩
    · intro _; linarith
  · rw [min_eq_left h, max_eq_right h']
    constructor
    · intro ht; exact ⟨by linarith, by linarith⟩
    · rintro ⟨_, ht⟩; linarith

/-- Any remaining point must lie strictly outside the interval of possible sixth points. -/
theorem five_residual {n : ℕ} (z : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.card = 5)
    {m M : ℝ} (hm : m ≤ M) (hspan : M - m ≤ 5)
    (hInside : ∀ i ∈ S, m ≤ z i ∧ z i ≤ M)
    (noStrip : ¬ ∃ T : Finset (Fin n), ∃ a : ℝ, T.card = 6 ∧ ∀ i ∈ T, a ≤ z i ∧ z i ≤ a + stripWidth)
    {j : Fin n} (outside : j ∉ S) :
    z j < M - stripWidth ∨ m + stripWidth < z j := by
  by_contra! h
  have hs := (five_plus_one_span hm hspan).2 h
  refine noStrip ⟨insert j S, min m (z j), by simp [outside, hS], ?_⟩
  intro i hi
  have bounds : min m (z j) ≤ z i ∧ z i ≤ max M (z j) := by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨(min_le_left _ _).trans (hInside _ hi).1,
        (hInside _ hi).2.trans (le_max_left _ _)⟩
  unfold stripWidth at hs ⊢
  exact ⟨bounds.1, by linarith [bounds.1, bounds.2]⟩

/-! ## Section 1: Closed 5x5 Cell Geometry & No-L-Triple -/

/-- Any subset of points inside a closed `5 × 5` cell has cardinality at most `2`. -/
theorem cell_card_le_two {ι : Type*} [DecidableEq ι] {x y : ι → ℝ} {a b : ℝ}
    (T : Finset ι)
    (hbox : ∀ i ∈ T, a ≤ x i ∧ x i ≤ a + 5 ∧ b ≤ y i ∧ y i ≤ b + 5)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    T.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨U, hsub, hcard⟩ := Finset.exists_subset_card_eq hgt
  let f := (U.equivFinOfCardEq hcard).symm
  have hmem : ∀ k : Fin 3, (f k).1 ∈ T := fun k => hsub (f k).2
  have hne : ∀ k l : Fin 3, k ≠ l → (f k).1 ≠ (f l).1 :=
    fun k l hkl => fun h => hkl (f.injective (Subtype.ext h))
  have step : ∀ p q : Fin 3, p ≠ q → 3 ≤ |x (f q).1 - x (f p).1| := by
    intro p q hpq
    have hp := hbox _ (hmem p)
    have hq := hbox _ (hmem q)
    have hdx : |x (f q).1 - x (f p).1| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdy : |y (f q).1 - y (f p).1| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (double_cell hdx hdy (hsep _ (hmem p) _ (hmem q) (hne p q hpq))).1
  have ord3 : ∀ u v w : Fin 3, u ≠ v → v ≠ w → u ≠ w →
      x (f u).1 ≤ x (f v).1 → x (f v).1 ≤ x (f w).1 → False := by
    intro u v w huv hvw huw h1 h2
    have s1 := step u v huv
    have s2 := step v w hvw
    rw [abs_of_nonneg (sub_nonneg.mpr h1)] at s1
    rw [abs_of_nonneg (sub_nonneg.mpr h2)] at s2
    have hu := hbox _ (hmem u)
    have hw := hbox _ (hmem w)
    linarith
  rcases le_total (x (f 0).1) (x (f 1).1) with h01 | h10 <;>
    rcases le_total (x (f 1).1) (x (f 2).1) with h12 | h21 <;>
    rcases le_total (x (f 0).1) (x (f 2).1) with h02 | h20
  · exact ord3 0 1 2 (by decide) (by decide) (by decide) h01 h12
  · exact ord3 0 1 2 (by decide) (by decide) (by decide) h01 h12
  · exact ord3 0 2 1 (by decide) (by decide) (by decide) h02 h21
  · exact ord3 2 0 1 (by decide) (by decide) (by decide) h20 h01
  · exact ord3 1 0 2 (by decide) (by decide) (by decide) h10 h02
  · exact ord3 1 2 0 (by decide) (by decide) (by decide) h12 h20
  · exact ord3 1 0 2 (by decide) (by decide) (by decide) h10 h02
  · exact ord3 2 1 0 (by decide) (by decide) (by decide) h21 h10

def CellType2 (a b : ℝ) (p q : ℝ × ℝ) : Prop :=
  a ≤ p.1 ∧ p.1 ≤ a + 2 ∧ b ≤ p.2 ∧ p.2 ≤ b + 2 ∧
  a + 3 ≤ q.1 ∧ q.1 ≤ a + 5 ∧ b + 3 ≤ q.2 ∧ q.2 ≤ b + 5

def CellType3 (a b : ℝ) (p q : ℝ × ℝ) : Prop :=
  a ≤ p.1 ∧ p.1 ≤ a + 2 ∧ b + 3 ≤ p.2 ∧ p.2 ≤ b + 5 ∧
  a + 3 ≤ q.1 ∧ q.1 ≤ a + 5 ∧ b ≤ q.2 ∧ q.2 ≤ b + 2

/-- Two separated points in a closed `5 × 5` cell lie in opposite `2 × 2` corner boxes. -/
theorem double_cell_corners {a b : ℝ} {p q : ℝ × ℝ}
    (hp : a ≤ p.1 ∧ p.1 ≤ a + 5 ∧ b ≤ p.2 ∧ p.2 ≤ b + 5)
    (hq : a ≤ q.1 ∧ q.1 ≤ a + 5 ∧ b ≤ q.2 ∧ q.2 ≤ b + 5)
    (hsep : 34 ≤ (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) :
    (CellType2 a b p q ∨ CellType2 a b q p) ∨ (CellType3 a b p q ∨ CellType3 a b q p) := by
  have hdx : |q.1 - p.1| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdy : |q.2 - p.2| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨gx, gy⟩ := double_cell hdx hdy hsep
  rw [le_abs'] at gx gy
  rcases gx with hx | hx <;> rcases gy with hy | hy
  · left; right; exact ⟨hq.1, by linarith [hp.1, hp.2.1, hq.1, hq.2.1, hx],
      hq.2.2.1, by linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2, hy],
      by linarith [hp.1, hp.2.1, hq.1, hq.2.1, hx], hp.2.1,
      by linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2, hy], hp.2.2.2⟩
  · right; right; exact ⟨hq.1, by linarith [hp.1, hp.2.1, hq.1, hq.2.1, hx],
      by linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2, hy], hq.2.2.2,
      by linarith [hp.1, hp.2.1, hq.1, hq.2.1, hx], hp.2.1,
      hp.2.2.1, by linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2, hy]⟩
  · right; left; exact ⟨hp.1, by linarith [hp.1, hp.2.1, hq.1, hq.2.1, hx],
      by linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2, hy], hp.2.2.2,
      by linarith [hp.1, hp.2.1, hq.1, hq.2.1, hx], hq.2.1,
      hq.2.2.1, by linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2, hy]⟩
  · left; left; exact ⟨hp.1, by linarith [hp.1, hp.2.1, hq.1, hq.2.1, hx],
      hp.2.2.1, by linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2, hy],
      by linarith [hp.1, hp.2.1, hq.1, hq.2.1, hx], hq.2.1,
      by linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2, hy], hq.2.2.2⟩

/-- No `2 × 2` block of `5 × 5` closed cells can have three double cells in an L-shape
(BL, BR, TL). -/
theorem no_L_triple_2x2 {a b : ℝ} {p0 p1 q0 q1 r0 r1 : ℝ × ℝ}
    (hp : CellType2 a b p0 p1 ∨ CellType3 a b p0 p1)
    (hq : CellType2 (a + 5) b q0 q1 ∨ CellType3 (a + 5) b q0 q1)
    (hr : CellType2 a (b + 5) r0 r1 ∨ CellType3 a (b + 5) r0 r1)
    (hp1q0 : 34 ≤ (q0.1 - p1.1) ^ 2 + (q0.2 - p1.2) ^ 2)
    (hp1r0 : 34 ≤ (r0.1 - p1.1) ^ 2 + (r0.2 - p1.2) ^ 2)
    (hp1r1 : 34 ≤ (r1.1 - p1.1) ^ 2 + (r1.2 - p1.2) ^ 2)
    (hp0r0 : 34 ≤ (r0.1 - p0.1) ^ 2 + (r0.2 - p0.2) ^ 2)
    (hq0r1 : 34 ≤ (r1.1 - q0.1) ^ 2 + (r1.2 - q0.2) ^ 2) : False := by
  rcases hp with ⟨hp01, hp01', hp02, hp02', hp11, hp11', hp12, hp12'⟩ |
      ⟨hp01, hp01', hp02, hp02', hp11, hp11', hp12, hp12'⟩ <;>
  rcases hq with ⟨hq01, hq01', hq02, hq02', hq11, hq11', hq12, hq12'⟩ |
      ⟨hq01, hq01', hq02, hq02', hq11, hq11', hq12, hq12'⟩ <;>
  rcases hr with ⟨hr01, hr01', hr02, hr02', hr11, hr11', hr12, hr12'⟩ |
      ⟨hr01, hr01', hr02, hr02', hr11, hr11', hr12, hr12'⟩
  · have hq' : (q0.1 - p1.1) ^ 2 + (q0.2 - p1.2) ^ 2 ≤ ((a + 7) - p1.1) ^ 2 + (p1.2 - b) ^ 2 := by
      nlinarith only [hp11, hp11', hp12, hp12', hq01, hq01', hq02, hq02']
    have hr' : (r0.1 - p1.1) ^ 2 + (r0.2 - p1.2) ^ 2 ≤ (p1.1 - a) ^ 2 + ((b + 7) - p1.2) ^ 2 := by
      nlinarith only [hp11, hp11', hp12, hp12', hr01, hr01', hr02, hr02']
    have hxlo : a + 2 ≤ p1.1 := by linarith
    have hylo : b + 2 ≤ p1.2 := by linarith
    have hx : ((a + 7) - p1.1) ^ 2 + (p1.1 - a) ^ 2 ≤ 29 := by nlinarith only [hxlo, hp11']
    have hy : (p1.2 - b) ^ 2 + ((b + 7) - p1.2) ^ 2 ≤ 29 := by nlinarith only [hylo, hp12']
    linarith only [hp1q0, hp1r0, hq', hr', hx, hy]
  · have hc := corner_conflict (x := p1.1) (y := p1.2) (X := r1.1) (Y := r1.2) (a := a + 5) (b := b + 5)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    nlinarith only [hp1r1, hc]
  · have hc := corner_conflict (x := p1.1) (y := p1.2) (X := q0.1) (Y := q0.2) (a := a + 5) (b := b + 5)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    nlinarith only [hp1q0, hc]
  · have hc := corner_conflict (x := p1.1) (y := p1.2) (X := q0.1) (Y := q0.2) (a := a + 5) (b := b + 5)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    nlinarith only [hp1q0, hc]
  · have hc := corner_conflict (x := p0.1) (y := p0.2) (X := r0.1) (Y := r0.2) (a := a) (b := b + 5)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    nlinarith only [hp0r0, hc]
  · have hc := corner_conflict (x := p1.1) (y := p1.2) (X := q0.1) (Y := q0.2) (a := a + 5) (b := b)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    nlinarith only [hp1q0, hc]
  · have hc := corner_conflict (x := p0.1) (y := p0.2) (X := r0.1) (Y := r0.2) (a := a) (b := b + 5)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    nlinarith only [hp0r0, hc]
  · have hc := corner_conflict (x := q0.1) (y := q0.2) (X := r1.1) (Y := r1.2) (a := a + 5) (b := b + 5)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    nlinarith only [hq0r1, hc]

private theorem no_L_triple_2x2_at {a b a1 b1 : ℝ} (ha1 : a1 = a + 5) (hb1 : b1 = b + 5)
    {p0 p1 q0 q1 r0 r1 : ℝ × ℝ}
    (hp : CellType2 a b p0 p1 ∨ CellType3 a b p0 p1)
    (hq : CellType2 a1 b q0 q1 ∨ CellType3 a1 b q0 q1)
    (hr : CellType2 a b1 r0 r1 ∨ CellType3 a b1 r0 r1)
    (hp1q0 : 34 ≤ (q0.1 - p1.1) ^ 2 + (q0.2 - p1.2) ^ 2)
    (hp1r0 : 34 ≤ (r0.1 - p1.1) ^ 2 + (r0.2 - p1.2) ^ 2)
    (hp1r1 : 34 ≤ (r1.1 - p1.1) ^ 2 + (r1.2 - p1.2) ^ 2)
    (hp0r0 : 34 ≤ (r0.1 - p0.1) ^ 2 + (r0.2 - p0.2) ^ 2)
    (hq0r1 : 34 ≤ (r1.1 - q0.1) ^ 2 + (r1.2 - q0.2) ^ 2) : False := by
  subst a1
  subst b1
  exact no_L_triple_2x2 hp hq hr hp1q0 hp1r0 hp1r1 hp0r0 hq0r1

/-! ## Section 2: Elementary Geometric Leaf Lemmas -/

/-- A vertical type-2 domino in column 0, a single in `[5, 10] × [0, 5]`, and a left-half
point `r0 ∈ [10, 12] × [0, 5]` are mutually inconsistent. -/
theorem vdom22_mid1_fardouble {p1 p2 p3 p4 m r0 : ℝ × ℝ}
    (hp : CellType2 0 0 p1 p2) (hq : CellType2 0 5 p3 p4)
    (hm : 5 ≤ m.1 ∧ m.1 ≤ 10 ∧ 0 ≤ m.2 ∧ m.2 ≤ 5)
    (hr0 : 10 ≤ r0.1 ∧ r0.1 ≤ 12 ∧ 0 ≤ r0.2 ∧ r0.2 ≤ 5)
    (h12 : 34 ≤ (p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2)
    (h23 : 34 ≤ (p3.1 - p2.1) ^ 2 + (p3.2 - p2.2) ^ 2)
    (h34 : 34 ≤ (p4.1 - p3.1) ^ 2 + (p4.2 - p3.2) ^ 2)
    (hmp2 : 34 ≤ (m.1 - p2.1) ^ 2 + (m.2 - p2.2) ^ 2)
    (hmr0 : 34 ≤ (r0.1 - m.1) ^ 2 + (r0.2 - m.2) ^ 2) : False := by
  obtain ⟨hp11, hp11', hp12, hp12', hp21, hp21', hp22, hp22'⟩ := hp
  obtain ⟨hq31, hq31', hq32, hq32', hq41, hq41', hq42, hq42'⟩ := hq
  have dm := domino_slack ⟨hp11, by linarith⟩ ⟨hp12, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨hq31, by linarith⟩ ⟨hq32, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h12 h23 h34
  rcases lt_or_ge 9 m.1 with hm9 | hm9
  · nlinarith only [hmr0, hm9, hm.2.1, hm.2.2.1, hm.2.2.2, hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2]
  · rcases le_or_gt m.2 3 with hm3 | hm3
    · have hx : 0 ≤ m.1 - p2.1 ∧ m.1 - p2.1 ≤ 9 - p2.1 :=
        ⟨by linarith [hp21', dm.2.1.2.1, hm.1], by linarith⟩
      have hy : 0 ≤ p2.2 - m.2 ∧ p2.2 - m.2 ≤ p2.1 - 1 :=
        ⟨by linarith [dm.2.2.1.2.1, hm3], by linarith [dm.2.2.2.1, hm.2.2.1]⟩
      have hbd : (m.1 - p2.1) ^ 2 + (m.2 - p2.2) ^ 2 ≤ (9 - p2.1) ^ 2 + (p2.1 - 1) ^ 2 := by
        nlinarith only [hx.1, hx.2, hy.1, hy.2]
      have hqbd : (9 - p2.1) ^ 2 + (p2.1 - 1) ^ 2 ≤ 65 / 2 := by
        nlinarith only [dm.2.1.2.1, hp21']
      linarith only [hmp2, hbd, hqbd]
    · have hx : 0 ≤ m.1 - p2.1 ∧ m.1 - p2.1 ≤ 9 / 2 :=
        ⟨by linarith [hp21', dm.2.1.2.1, hm.1], by linarith [dm.2.1.2.1, hm9]⟩
      have hy : -2 ≤ m.2 - p2.2 ∧ m.2 - p2.2 ≤ 2 :=
        ⟨by linarith [dm.2.2.1.2.2.1, hm3], by linarith [dm.2.2.1.2.1, hm.2.2.2]⟩
      nlinarith only [hmp2, hx.1, hx.2, hy.1, hy.2]

/-- A vertical type-3 domino in column 0, a single in `[5, 10] × [0, 5]`, and a left-half
point `r0 ∈ [10, 12] × [0, 5]` are mutually inconsistent. -/
theorem vdom33_mid1_fardouble {p1 p2 p3 p4 m r0 : ℝ × ℝ}
    (hp : CellType3 0 0 p1 p2) (hq : CellType3 0 5 p3 p4)
    (hm : 5 ≤ m.1 ∧ m.1 ≤ 10 ∧ 0 ≤ m.2 ∧ m.2 ≤ 5)
    (hr0 : 10 ≤ r0.1 ∧ r0.1 ≤ 12 ∧ 0 ≤ r0.2 ∧ r0.2 ≤ 5)
    (h12 : 34 ≤ (p2.1 - p1.1) ^ 2 + (p2.2 - p1.2) ^ 2)
    (h14 : 34 ≤ (p4.1 - p1.1) ^ 2 + (p4.2 - p1.2) ^ 2)
    (h43 : 34 ≤ (p3.1 - p4.1) ^ 2 + (p3.2 - p4.2) ^ 2)
    (hmp2 : 34 ≤ (m.1 - p2.1) ^ 2 + (m.2 - p2.2) ^ 2)
    (hmp4 : 34 ≤ (m.1 - p4.1) ^ 2 + (m.2 - p4.2) ^ 2)
    (hmr0 : 34 ≤ (r0.1 - m.1) ^ 2 + (r0.2 - m.2) ^ 2) : False := by
  obtain ⟨hp11, hp11', hp12, hp12', hp21, hp21', hp22, hp22'⟩ := hp
  obtain ⟨hq31, hq31', hq32, hq32', hq41, hq41', hq42, hq42'⟩ := hq
  have dm := domino_slack
    (x1 := 5 - p2.1) (y1 := p2.2) (x2 := 5 - p1.1) (y2 := p1.2)
    (x3 := 5 - p4.1) (y3 := p4.2) (x4 := 5 - p3.1) (y4 := p3.2)
    ⟨by linarith, by linarith⟩ ⟨hp22, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨hq42, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by convert h12 using 1; ring) (by convert h14 using 1; ring) (by convert h43 using 1; ring)
  rcases lt_or_ge 9 m.1 with hm9 | hm9
  · nlinarith only [hmr0, hm9, hm.2.1, hm.2.2.1, hm.2.2.2, hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2]
  · rcases lt_or_ge m.2 3 with hm3 | hm3
    · have hx : 0 ≤ m.1 - p2.1 ∧ m.1 - p2.1 ≤ 5 :=
        ⟨by linarith [hp21', hm.1], by linarith [dm.2.1.1, hm9]⟩
      have hy : -1 ≤ m.2 - p2.2 ∧ m.2 - p2.2 < 3 :=
        ⟨by linarith [dm.2.2.1.1, hm.2.2.1], by linarith [hp22, hm3]⟩
      nlinarith only [hmp2, hx.1, hx.2, hy.1, hy.2]
    · have hx : 0 ≤ m.1 - p4.1 ∧ m.1 - p4.1 ≤ 9 - p4.1 :=
        ⟨by linarith [hq41', hm.1], by linarith⟩
      have hy : 0 ≤ p4.2 - m.2 ∧ p4.2 - m.2 ≤ p4.1 - 1 :=
        ⟨by linarith [dm.2.2.1.2.2.2.1, hm.2.2.2], by linarith [dm.2.2.2.2.1, hm3]⟩
      have hbd : (m.1 - p4.1) ^ 2 + (m.2 - p4.2) ^ 2 ≤ (9 - p4.1) ^ 2 + (p4.1 - 1) ^ 2 := by
        nlinarith only [hx.1, hx.2, hy.1, hy.2]
      have hqbd : (9 - p4.1) ^ 2 + (p4.1 - 1) ^ 2 ≤ 65 / 2 := by
        nlinarith only [dm.2.1.2.2.1, hq41']
      linarith only [hmp4, hbd, hqbd]

/-- A point `m ∈ [5, 10] × [0, 5]` flanked by `[3, 5] × [0, 2]`, `[10, 12] × [0, 2]`,
and `[8, 10] × [5, 7]` cannot be separated from all three. -/
theorem triple_flank_mid {b01 b20 t11 m : ℝ × ℝ}
    (hb01 : 3 ≤ b01.1 ∧ b01.1 ≤ 5 ∧ 0 ≤ b01.2 ∧ b01.2 ≤ 2)
    (hb20 : 10 ≤ b20.1 ∧ b20.1 ≤ 12 ∧ 0 ≤ b20.2 ∧ b20.2 ≤ 2)
    (ht11 : 8 ≤ t11.1 ∧ t11.1 ≤ 10 ∧ 5 ≤ t11.2 ∧ t11.2 ≤ 7)
    (hm : 5 ≤ m.1 ∧ m.1 ≤ 10 ∧ 0 ≤ m.2 ∧ m.2 ≤ 5)
    (h1 : 34 ≤ (m.1 - b01.1) ^ 2 + (m.2 - b01.2) ^ 2)
    (h2 : 34 ≤ (b20.1 - m.1) ^ 2 + (b20.2 - m.2) ^ 2)
    (h3 : 34 ≤ (t11.1 - m.1) ^ 2 + (t11.2 - m.2) ^ 2) : False := by
  rcases le_or_gt m.2 (7 / 2) with hy | hy
  · rcases le_or_gt m.1 (15 / 2) with hx | hx
    · nlinarith only [h1, hb01.1, hb01.2.1, hb01.2.2.1, hb01.2.2.2, hm.1, hx, hm.2.2.1, hy]
    · nlinarith only [h2, hb20.1, hb20.2.1, hb20.2.2.1, hb20.2.2.2, hx, hm.2.1, hm.2.2.1, hy]
  · rcases lt_or_ge m.1 (11 / 2) with hx | hx
    · nlinarith only [h1, hb01.1, hb01.2.1, hb01.2.2.1, hb01.2.2.2, hm.1, hx, hy, hm.2.2.2]
    · nlinarith only [h3, ht11.1, ht11.2.1, ht11.2.2.1, ht11.2.2.2, hx, hm.2.1, hy, hm.2.2.2]

/-- Horizontal type-2 domino on cols 1..2 of bottom row, opposite corner `[3, 5] × [8, 10]`,
and mid-top single `[5, 10] × [5, 10]` are impossible (6 points). -/
theorem hdom_opp_corner_single {b10 b11 b20 b21 t01 t10 : ℝ × ℝ}
    (h1 : CellType2 5 0 b10 b11) (h2 : CellType2 10 0 b20 b21)
    (ht01 : 3 ≤ t01.1 ∧ t01.1 ≤ 5 ∧ 8 ≤ t01.2 ∧ t01.2 ≤ 10)
    (ht10 : 5 ≤ t10.1 ∧ t10.1 ≤ 10 ∧ 5 ≤ t10.2 ∧ t10.2 ≤ 10)
    (hq12 : 34 ≤ (b11.1 - b10.1) ^ 2 + (b11.2 - b10.2) ^ 2)
    (hq23 : 34 ≤ (b20.1 - b11.1) ^ 2 + (b20.2 - b11.2) ^ 2)
    (hq34 : 34 ≤ (b21.1 - b20.1) ^ 2 + (b21.2 - b20.2) ^ 2)
    (hq10t01 : 34 ≤ (t10.1 - t01.1) ^ 2 + (t10.2 - t01.2) ^ 2)
    (hq10b11 : 34 ≤ (t10.1 - b11.1) ^ 2 + (t10.2 - b11.2) ^ 2) : False := by
  obtain ⟨ha0, ha0', ha1, ha1', hb0, hb0', hb1, hb1'⟩ := h1
  obtain ⟨hc0, hc0', hc1, hc1', hd0, hd0', hd1, hd1'⟩ := h2
  have dm := domino_slack
    (x1 := b10.2) (y1 := b10.1 - 5) (x2 := b11.2) (y2 := b11.1 - 5)
    (x3 := b20.2) (y3 := b20.1 - 5) (x4 := b21.2) (y4 := b21.1 - 5)
    ⟨ha1, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨hc1, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by convert hq12 using 1; ring) (by convert hq23 using 1; ring) (by convert hq34 using 1; ring)
  have hdiag : 5 - b11.2 ≤ b11.1 - 8 := by
    apply diag_step_slack (δ := 5 - b11.2) (ε := b11.1 - 8)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hle1 : (b11.2 - b10.2) ^ 2 ≤ (5 - (5 - b11.2)) ^ 2 := by
      nlinarith only [ha1, dm.2.1.1, hb1, hb1']
    have hle2 : (b11.1 - b10.1) ^ 2 ≤ (3 + (b11.1 - 8)) ^ 2 := by
      nlinarith only [ha0, dm.2.2.1.1, hb0, dm.2.2.1.2.2.1]
    linarith only [hq12, hle1, hle2]
  rcases le_or_gt t10.1 8 with hx | hx
  · rcases le_or_gt t10.2 8 with hy | hy
    · nlinarith only [hq10b11, dm.2.1.2.1, hb1', dm.2.2.1.2.1, dm.2.2.1.2.2.1, ht10.1, hx, ht10.2.2.1, hy]
    · nlinarith only [hq10t01, ht01.1, ht01.2.1, ht01.2.2.1, ht01.2.2.2, ht10.1, hx, hy, ht10.2.2.2]
  · have hdx1 : -(2 - (5 - b11.2)) ≤ t10.1 - b11.1 := by linarith [dm.2.1.2.1, dm.2.2.1.2.2.1, hx]
    have hdx2 : t10.1 - b11.1 ≤ 2 - (5 - b11.2) := by linarith [hdiag, ht10.2.1]
    have hdxsq : (t10.1 - b11.1) ^ 2 ≤ (2 - (5 - b11.2)) ^ 2 := by nlinarith only [hdx1, hdx2]
    have hdy : 0 ≤ t10.2 - b11.2 ∧ t10.2 - b11.2 ≤ 5 + (5 - b11.2) :=
      ⟨by linarith [hb1', ht10.2.2.1], by linarith [ht10.2.2.2]⟩
    have hbd : (t10.1 - b11.1) ^ 2 + (t10.2 - b11.2) ^ 2 ≤
        (2 - (5 - b11.2)) ^ 2 + (5 + (5 - b11.2)) ^ 2 := by
      nlinarith only [hdxsq, hdy.1, hdy.2]
    have hqbd : (2 - (5 - b11.2)) ^ 2 + (5 + (5 - b11.2)) ^ 2 ≤ 65 / 2 := by
      nlinarith only [hb1', dm.2.1.2.1]
    linarith only [hq10b11, hbd, hqbd]

/-! ## Section 3: Exact Rational Farkas Narrowing & Quadratic Contraction -/

private lemma p1_farkas_r1_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ 1) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 2)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 2)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ 1) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ 2) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ 2) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ 2) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) :
    y1 ≤ (17 / 20) ∧ y4 ≤ (17 / 20) ∧ y6 ≤ (31 / 20) ∧ dx7 ≤ (3 / 2) := by
  set e_12 : ℝ := (2 + 4) * (3 + u1 - u2) + ((7 / 2) + 5) * (5 - y1 - y2) - (34 + 2 * 4 + (7 / 2) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := 2) (xhi := 4) (ylo := (7 / 2)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := (2 + 4) * (3 + u2 - u3) + (4 + 5) * (5 - y2 - y3) - (34 + 2 * 4 + 4 * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := 2) (xhi := 4) (ylo := 4) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := (2 + 4) * (3 + u3 - u4) + ((7 / 2) + 5) * (5 - y3 - y4) - (34 + 2 * 4 + (7 / 2) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := 2) (xhi := 4) (ylo := (7 / 2)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_56 : ℝ := (1 + 5) * (3 - x5 + dx6) + (1 + 5) * (5 - y5 - y6) - (34 + 1 * 5 + 1 * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := 1) (xhi := 5) (ylo := 1) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := (0 + 5) * (3 - dx6 + dx7) + (1 + 5) * (5 - y6 - y7) - (34 + 0 * 5 + 1 * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := 0) (xhi := 5) (ylo := 1) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := (0 + 4) * (3 - u2 - dx7) + (3 + (11 / 2)) * (5 + y2 - y7) - (34 + 0 * 4 + 3 * (11 / 2))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := 0) (xhi := 4) (ylo := 3) (yhi := (11 / 2)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  have d_u1_hi : 0 ≤ 1 - u1 := sub_nonneg.mpr h_u1_hi
  have d_u3_hi : 0 ≤ 1 - u3 := sub_nonneg.mpr h_u3_hi
  have b_0 : y1 ≤ (17 / 20) := by
    have h0 : (17 / 20) - y1 = (9 / 340) + (2 / 17) * e_12 + (12 / 17) * (1 - u1) + (12 / 17) * u2 + 1 * y2 := by dsimp only [e_12]; ring
    have h1 : 0 ≤ (17 / 20) - y1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y4 ≤ (17 / 20) := by
    have h0 : (17 / 20) - y4 = (9 / 340) + (2 / 17) * e_34 + (12 / 17) * (1 - u3) + 1 * y3 + (12 / 17) * u4 := by dsimp only [e_34]; ring
    have h1 : 0 ≤ (17 / 20) - y4 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y6 ≤ (31 / 20) := by
    have h0 : (31 / 20) - y6 = (191 / 4620) + (5 / 308) * e_12 + (85 / 924) * e_23 + (5 / 66) * e_56 + (1 / 11) * e_67 + (5 / 44) * e_72 + (15 / 154) * (1 - u1) + (85 / 616) * y1 + (85 / 154) * u3 + (255 / 308) * y3 + (5 / 11) * x5 + (5 / 11) * y5 + (133 / 88) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72]; ring
    have h1 : 0 ≤ (31 / 20) - y6 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : dx7 ≤ (3 / 2) := by
    have h0 : (3 / 2) - dx7 = (1 / 21) + (1 / 28) * e_12 + (17 / 84) * e_23 + (1 / 4) * e_72 + (3 / 14) * (1 - u1) + (17 / 56) * y1 + (17 / 14) * u3 + (51 / 28) * y3 + (17 / 8) * y7 := by dsimp only [e_12, e_23, e_72]; ring
    have h1 : 0 ≤ (3 / 2) - dx7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r1_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ 1) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 2)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 2)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ 2) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ 2) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    y7 ≤ (4 / 5) := by
  set e_12 : ℝ := (2 + 4) * (3 + u1 - u2) + ((7 / 2) + 5) * (5 - y1 - y2) - (34 + 2 * 4 + (7 / 2) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := 2) (xhi := 4) (ylo := (7 / 2)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := (2 + 4) * (3 + u2 - u3) + (4 + 5) * (5 - y2 - y3) - (34 + 2 * 4 + 4 * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := 2) (xhi := 4) (ylo := 4) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_67 : ℝ := (0 + 5) * (3 - dx6 + dx7) + (1 + 5) * (5 - y6 - y7) - (34 + 0 * 5 + 1 * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := 0) (xhi := 5) (ylo := 1) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := (0 + 4) * (3 - u2 - dx7) + (3 + (11 / 2)) * (5 + y2 - y7) - (34 + 0 * 4 + 3 * (11 / 2))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := 0) (xhi := 4) (ylo := 3) (yhi := (11 / 2)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := (0 + 3) * (3 - u1 - dx6) + (4 + 7) * (5 - y1 + y6) - (34 + 0 * 3 + 4 * 7)
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := 0) (xhi := 3) (ylo := 4) (yhi := 7) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : y7 ≤ (4 / 5) := by
    have h0 : (4 / 5) - y7 = (332 / 13965) + (10 / 931) * e_12 + (170 / 2793) * e_23 + (8 / 133) * e_67 + (10 / 133) * e_72 + (20 / 931) * e_61 + (305 / 931) * y1 + (340 / 931) * u3 + (510 / 931) * y3 + (340 / 931) * dx6 + (116 / 931) * y6 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (4 / 5) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact b_0

private lemma p1_farkas_r1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ 1) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 2)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 2)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ 1) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ 2) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ 2) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ 2) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    y1 ≤ (17 / 20) ∧ y4 ≤ (17 / 20) ∧ y6 ≤ (31 / 20) ∧ dx7 ≤ (3 / 2) ∧ y7 ≤ (4 / 5) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p1_farkas_r1_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q34 q56 q67 q72
  have h_1_0 := p1_farkas_r1_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q67 q72 q61
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0⟩

private lemma p1_farkas_r2_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (17 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 2)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 2)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (17 / 20)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ 2) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (31 / 20)) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 2)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (4 / 5)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    y1 ≤ (7 / 10) ∧ y2 ≤ (19 / 40) ∧ y3 ≤ (19 / 40) ∧ y4 ≤ (33 / 40) := by
  set e_12 : ℝ := (2 + 4) * (3 + u1 - u2) + ((73 / 20) + 5) * (5 - y1 - y2) - (34 + 2 * 4 + (73 / 20) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := 2) (xhi := 4) (ylo := (73 / 20)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := (2 + 4) * (3 + u2 - u3) + (4 + 5) * (5 - y2 - y3) - (34 + 2 * 4 + 4 * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := 2) (xhi := 4) (ylo := 4) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := (2 + 4) * (3 + u3 - u4) + ((73 / 20) + 5) * (5 - y3 - y4) - (34 + 2 * 4 + (73 / 20) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := 2) (xhi := 4) (ylo := (73 / 20)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_56 : ℝ := (1 + 5) * (3 - x5 + dx6) + ((29 / 20) + 5) * (5 - y5 - y6) - (34 + 1 * 5 + (29 / 20) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := 1) (xhi := 5) (ylo := (29 / 20)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := (0 + (9 / 2)) * (3 - dx6 + dx7) + ((53 / 20) + 5) * (5 - y6 - y7) - (34 + 0 * (9 / 2) + (53 / 20) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := 0) (xhi := (9 / 2)) (ylo := (53 / 20)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((1 / 2) + 4) * (3 - u2 - dx7) + ((21 / 5) + (11 / 2)) * (5 + y2 - y7) - (34 + (1 / 2) * 4 + (21 / 5) * (11 / 2))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (1 / 2)) (xhi := 4) (ylo := (21 / 5)) (yhi := (11 / 2)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := (0 + 3) * (3 - u1 - dx6) + ((83 / 20) + (131 / 20)) * (5 - y1 + y6) - (34 + 0 * 3 + (83 / 20) * (131 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := 0) (xhi := 3) (ylo := (83 / 20)) (yhi := (131 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have d_u1_hi : 0 ≤ 1 - u1 := sub_nonneg.mpr h_u1_hi
  have d_u2_hi : 0 ≤ 1 - u2 := sub_nonneg.mpr h_u2_hi
  have d_u3_hi : 0 ≤ 1 - u3 := sub_nonneg.mpr h_u3_hi
  have b_0 : y1 ≤ (7 / 10) := by
    have h0 : (7 / 10) - y1 = (111479 / 5403591) + (20 / 601) * e_12 + (59197 / 5403591) * e_23 + (12640 / 200133) * e_56 + (23920 / 600399) * e_67 + (23920 / 600399) * e_72 + (40 / 601) * e_61 + (564166 / 1801197) * u2 + (118394 / 1801197) * u3 + (59197 / 600399) * y3 + (25280 / 66711) * x5 + (27176 / 66711) * y5 + (415012 / 600399) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (7 / 10) - y1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y2 ≤ (19 / 40) := by
    have h0 : (19 / 40) - y2 = (307 / 14120) + (20 / 353) * e_12 + (20 / 353) * e_23 + (120 / 353) * (1 - u1) + (173 / 353) * y1 + (120 / 353) * u3 + (180 / 353) * y3 := by dsimp only [e_12, e_23]; ring
    have h1 : 0 ≤ (19 / 40) - y2 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y3 ≤ (19 / 40) := by
    have h0 : (19 / 40) - y3 = (307 / 14120) + (20 / 353) * e_23 + (20 / 353) * e_34 + (120 / 353) * (1 - u2) + (180 / 353) * y2 + (120 / 353) * u4 + (173 / 353) * y4 := by dsimp only [e_23, e_34]; ring
    have h1 : 0 ≤ (19 / 40) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y4 ≤ (33 / 40) := by
    have h0 : (33 / 40) - y4 = (109 / 6920) + (20 / 173) * e_34 + (120 / 173) * (1 - u3) + 1 * y3 + (120 / 173) * u4 := by dsimp only [e_34]; ring
    have h1 : 0 ≤ (33 / 40) - y4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r2_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (17 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 2)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 2)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ 2) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (31 / 20)) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 2)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (4 / 5)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    x5 ≤ (9 / 5) ∧ y5 ≤ (67 / 40) ∧ dx6 ≤ (57 / 40) ∧ y6 ≤ 1 := by
  set e_12 : ℝ := (2 + 4) * (3 + u1 - u2) + ((73 / 20) + 5) * (5 - y1 - y2) - (34 + 2 * 4 + (73 / 20) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := 2) (xhi := 4) (ylo := (73 / 20)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := (2 + 4) * (3 + u2 - u3) + (4 + 5) * (5 - y2 - y3) - (34 + 2 * 4 + 4 * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := 2) (xhi := 4) (ylo := 4) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := (1 + 5) * (3 - x5 + dx6) + ((29 / 20) + 5) * (5 - y5 - y6) - (34 + 1 * 5 + (29 / 20) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := 1) (xhi := 5) (ylo := (29 / 20)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := (0 + (9 / 2)) * (3 - dx6 + dx7) + ((53 / 20) + 5) * (5 - y6 - y7) - (34 + 0 * (9 / 2) + (53 / 20) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := 0) (xhi := (9 / 2)) (ylo := (53 / 20)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((1 / 2) + 4) * (3 - u2 - dx7) + ((21 / 5) + (11 / 2)) * (5 + y2 - y7) - (34 + (1 / 2) * 4 + (21 / 5) * (11 / 2))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (1 / 2)) (xhi := 4) (ylo := (21 / 5)) (yhi := (11 / 2)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := (0 + 3) * (3 - u1 - dx6) + ((83 / 20) + (131 / 20)) * (5 - y1 + y6) - (34 + 0 * 3 + (83 / 20) * (131 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := 0) (xhi := 3) (ylo := (83 / 20)) (yhi := (131 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have d_u1_hi : 0 ≤ 1 - u1 := sub_nonneg.mpr h_u1_hi
  have b_0 : x5 ≤ (9 / 5) := by
    have h0 : (9 / 5) - x5 = (7994671 / 803145600) + (17641 / 1003932) * e_12 + (387205 / 4015728) * e_23 + (1 / 6) * e_56 + (299 / 2844) * e_67 + (299 / 2844) * e_72 + (111 / 632) * e_61 + (282083 / 669288) * u1 + (20392561 / 10039320) * y1 + (387205 / 669288) * u3 + (387205 / 446192) * y3 + (43 / 40) * y5 + (103753 / 56880) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (9 / 5) - x5 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y5 ≤ (67 / 40) := by
    have h0 : (67 / 40) - y5 = (8496637 / 863381520) + (176410 / 10792269) * e_12 + (1936025 / 21584538) * e_23 + (20 / 129) * e_56 + (2990 / 30573) * e_67 + (2990 / 30573) * e_72 + (555 / 3397) * e_61 + (1410415 / 3597423) * u1 + (20392561 / 10792269) * y1 + (1936025 / 3597423) * u3 + (1936025 / 2398282) * y3 + (40 / 43) * x5 + (103753 / 61146) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (67 / 40) - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx6 ≤ (57 / 40) := by
    have h0 : (57 / 40) - dx6 = (1290157 / 200786400) + (6313 / 250983) * e_12 + (138565 / 1003932) * e_23 + (107 / 711) * e_67 + (107 / 711) * e_72 + (17 / 158) * e_61 + (28757 / 167322) * u1 + (1717778 / 1254915) * y1 + (138565 / 167322) * u3 + (138565 / 111548) * y3 + (37129 / 14220) * y7 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (57 / 40) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y6 ≤ 1 := by
    have h0 : 1 - y6 = (11 / 352647) + (4720 / 352647) * e_12 + (700 / 9531) * e_23 + (20 / 333) * e_56 + (80 / 999) * e_67 + (80 / 999) * e_72 + (9440 / 117549) * (1 - u1) + (40828 / 352647) * y1 + (1400 / 3177) * u3 + (700 / 1059) * y3 + (40 / 111) * x5 + (43 / 111) * y5 + (1388 / 999) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72]; ring
    have h1 : 0 ≤ 1 - y6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r2_2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (17 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 2)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 2)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (31 / 20)) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 2)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (4 / 5)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    dx7 ≤ (9 / 8) ∧ y7 ≤ (21 / 40) := by
  set e_12 : ℝ := (2 + 4) * (3 + u1 - u2) + ((73 / 20) + 5) * (5 - y1 - y2) - (34 + 2 * 4 + (73 / 20) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := 2) (xhi := 4) (ylo := (73 / 20)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := (2 + 4) * (3 + u2 - u3) + (4 + 5) * (5 - y2 - y3) - (34 + 2 * 4 + 4 * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := 2) (xhi := 4) (ylo := 4) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_67 : ℝ := (0 + (9 / 2)) * (3 - dx6 + dx7) + ((53 / 20) + 5) * (5 - y6 - y7) - (34 + 0 * (9 / 2) + (53 / 20) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := 0) (xhi := (9 / 2)) (ylo := (53 / 20)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((1 / 2) + 4) * (3 - u2 - dx7) + ((21 / 5) + (11 / 2)) * (5 + y2 - y7) - (34 + (1 / 2) * 4 + (21 / 5) * (11 / 2))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (1 / 2)) (xhi := 4) (ylo := (21 / 5)) (yhi := (11 / 2)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := (0 + 3) * (3 - u1 - dx6) + ((83 / 20) + (131 / 20)) * (5 - y1 + y6) - (34 + 0 * 3 + (83 / 20) * (131 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := 0) (xhi := 3) (ylo := (83 / 20)) (yhi := (131 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have d_u1_hi : 0 ≤ 1 - u1 := sub_nonneg.mpr h_u1_hi
  have b_0 : dx7 ≤ (9 / 8) := by
    have h0 : (9 / 8) - dx7 = (2129 / 127080) + (118 / 3177) * e_12 + (1295 / 6354) * e_23 + (2 / 9) * e_72 + (236 / 1059) * (1 - u1) + (10207 / 31770) * y1 + (1295 / 1059) * u3 + (1295 / 706) * y3 + (97 / 45) * y7 := by dsimp only [e_12, e_23, e_72]; ring
    have h1 : 0 ≤ (9 / 8) - dx7 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y7 ≤ (21 / 40) := by
    have h0 : (21 / 40) - y7 = (51979 / 4899640) + (1180 / 122491) * e_12 + (6475 / 122491) * e_23 + (20 / 347) * e_67 + (20 / 347) * e_72 + (2360 / 122491) * e_61 + (35459 / 122491) * y1 + (38850 / 122491) * u3 + (58275 / 122491) * y3 + (38850 / 122491) * dx6 + (28757 / 122491) * y6 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (21 / 40) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1⟩

private lemma p1_farkas_r2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (17 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 2)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 2)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (17 / 20)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ 2) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (31 / 20)) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 2)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (4 / 5)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    y1 ≤ (7 / 10) ∧ y2 ≤ (19 / 40) ∧ y3 ≤ (19 / 40) ∧ y4 ≤ (33 / 40) ∧ x5 ≤ (9 / 5) ∧ y5 ≤ (67 / 40) ∧ dx6 ≤ (57 / 40) ∧ y6 ≤ 1 ∧ dx7 ≤ (9 / 8) ∧ y7 ≤ (21 / 40) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p1_farkas_r2_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q34 q56 q67 q72 q61
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p1_farkas_r2_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q56 q67 q72 q61
  obtain ⟨h_2_0, h_2_1⟩ := p1_farkas_r2_2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q67 q72 q61
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1⟩

private lemma p1_farkas_r3_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (7 / 10)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (19 / 40)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (19 / 40)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (9 / 5)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (67 / 40)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (57 / 40)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 1) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ (9 / 8)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (21 / 40)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    y1 ≤ (19 / 50) ∧ u2 ≤ (23 / 25) ∧ y2 ≤ (23 / 50) ∧ u3 ≤ (49 / 50) := by
  set e_12 : ℝ := (2 + 4) * (3 + u1 - u2) + ((153 / 40) + 5) * (5 - y1 - y2) - (34 + 2 * 4 + (153 / 40) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := 2) (xhi := 4) (ylo := (153 / 40)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := (2 + 4) * (3 + u2 - u3) + ((81 / 20) + 5) * (5 - y2 - y3) - (34 + 2 * 4 + (81 / 20) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := 2) (xhi := 4) (ylo := (81 / 20)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((6 / 5) + (177 / 40)) * (3 - x5 + dx6) + ((93 / 40) + 5) * (5 - y5 - y6) - (34 + (6 / 5) * (177 / 40) + (93 / 40) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (6 / 5)) (xhi := (177 / 40)) (ylo := (93 / 40)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((23 / 40) + (33 / 8)) * (3 - dx6 + dx7) + ((139 / 40) + 5) * (5 - y6 - y7) - (34 + (23 / 40) * (33 / 8) + (139 / 40) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (23 / 40)) (xhi := (33 / 8)) (ylo := (139 / 40)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((7 / 8) + 4) * (3 - u2 - dx7) + ((179 / 40) + (219 / 40)) * (5 + y2 - y7) - (34 + (7 / 8) * 4 + (179 / 40) * (219 / 40))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (7 / 8)) (xhi := 4) (ylo := (179 / 40)) (yhi := (219 / 40)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := ((23 / 40) + 3) * (3 - u1 - dx6) + ((43 / 10) + 6) * (5 - y1 + y6) - (34 + (23 / 40) * 3 + (43 / 10) * 6)
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := (23 / 40)) (xhi := 3) (ylo := (43 / 10)) (yhi := 6) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have d_u1_hi : 0 ≤ 1 - u1 := sub_nonneg.mpr h_u1_hi
  have b_0 : y1 ≤ (19 / 50) := by
    have h0 : (19 / 50) - y1 = (177786675067 / 12752771772650) + (5720 / 149359) * e_12 + (1208956800 / 19619648881) * e_56 + (487689600 / 19619648881) * e_67 + (6112376320 / 255055435453) * e_72 + (9600 / 149359) * e_61 + (6800382000 / 19619648881) * u2 + (25383178109 / 255055435453) * y2 + (6800382000 / 19619648881) * x5 + (8855608560 / 19619648881) * y5 + (114549346064 / 255055435453) * y7 := by dsimp only [e_12, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (19 / 50) - y1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : u2 ≤ (23 / 25) := by
    have h0 : (23 / 25) - u2 = (721036513 / 127302808800) + (3184 / 32871) * e_12 + (45890 / 514979) * e_67 + (2824 / 32871) * e_72 + (7778355 / 106085674) * e_61 + (270778855 / 848685392) * (1 - u1) + (49747937 / 30898740) * y1 + (577906537 / 848685392) * dx6 + (49747937 / 30898740) * y7 := by dsimp only [e_12, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (23 / 25) - u2 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y2 ≤ (23 / 50) := by
    have h0 : (23 / 50) - y2 = (89 / 7150) + (8 / 143) * e_12 + (8 / 143) * e_23 + (48 / 143) * (1 - u1) + (353 / 715) * y1 + (48 / 143) * u3 + (362 / 715) * y3 := by dsimp only [e_12, e_23]; ring
    have h1 : 0 ≤ (23 / 50) - y2 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : u3 ≤ (49 / 50) := by
    have h0 : (49 / 50) - u3 = (2115226 / 122784675) + (16159 / 251866) * e_12 + (1 / 6) * e_23 + (16480 / 125933) * e_67 + (619648 / 4911387) * e_72 + (13560 / 125933) * e_61 + (16877567 / 10074640) * y1 + (107287281 / 130970320) * y2 + (181 / 120) * y3 + 1 * dx6 + (58062748 / 24556935) * y7 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (49 / 50) - u3 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r3_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (7 / 10)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (19 / 40)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (19 / 40)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (33 / 40)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (9 / 5)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (67 / 40)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (57 / 40)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 1) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ (9 / 8)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (21 / 40)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    y3 ≤ (2 / 5) ∧ y4 ≤ (39 / 50) ∧ x5 ≤ (26 / 25) ∧ y5 ≤ (4 / 5) := by
  set e_12 : ℝ := (2 + 4) * (3 + u1 - u2) + ((153 / 40) + 5) * (5 - y1 - y2) - (34 + 2 * 4 + (153 / 40) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := 2) (xhi := 4) (ylo := (153 / 40)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := (2 + 4) * (3 + u2 - u3) + ((81 / 20) + 5) * (5 - y2 - y3) - (34 + 2 * 4 + (81 / 20) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := 2) (xhi := 4) (ylo := (81 / 20)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := (2 + 4) * (3 + u3 - u4) + ((37 / 10) + 5) * (5 - y3 - y4) - (34 + 2 * 4 + (37 / 10) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := 2) (xhi := 4) (ylo := (37 / 10)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_56 : ℝ := ((6 / 5) + (177 / 40)) * (3 - x5 + dx6) + ((93 / 40) + 5) * (5 - y5 - y6) - (34 + (6 / 5) * (177 / 40) + (93 / 40) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (6 / 5)) (xhi := (177 / 40)) (ylo := (93 / 40)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((23 / 40) + (33 / 8)) * (3 - dx6 + dx7) + ((139 / 40) + 5) * (5 - y6 - y7) - (34 + (23 / 40) * (33 / 8) + (139 / 40) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (23 / 40)) (xhi := (33 / 8)) (ylo := (139 / 40)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((7 / 8) + 4) * (3 - u2 - dx7) + ((179 / 40) + (219 / 40)) * (5 + y2 - y7) - (34 + (7 / 8) * 4 + (179 / 40) * (219 / 40))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (7 / 8)) (xhi := 4) (ylo := (179 / 40)) (yhi := (219 / 40)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := ((23 / 40) + 3) * (3 - u1 - dx6) + ((43 / 10) + 6) * (5 - y1 + y6) - (34 + (23 / 40) * 3 + (43 / 10) * 6)
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := (23 / 40)) (xhi := 3) (ylo := (43 / 10)) (yhi := 6) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : y3 ≤ (2 / 5) := by
    have h0 : (2 / 5) - y3 = (52938646 / 2905903975) + (193908 / 8941243) * e_12 + (4 / 71) * e_23 + (4 / 71) * e_34 + (395520 / 8941243) * e_67 + (4957184 / 116236159) * e_72 + (325440 / 8941243) * e_61 + (50632701 / 89412430) * y1 + (321861843 / 1162361590) * y2 + (24 / 71) * u4 + (174 / 355) * y4 + (24 / 71) * dx6 + (464501984 / 581180795) * y7 := by dsimp only [e_12, e_23, e_34, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (2 / 5) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y4 ≤ (39 / 50) := by
    have h0 : (39 / 50) - y4 = (2554659 / 2373837050) + (161590 / 3652057) * e_12 + (10 / 87) * e_23 + (10 / 87) * e_34 + (329600 / 3652057) * e_67 + (12392960 / 142430223) * e_72 + (271200 / 3652057) * e_61 + (16877567 / 14608228) * y1 + (107287281 / 189906964) * y2 + (355 / 174) * y3 + (20 / 29) * u4 + (20 / 29) * dx6 + (232250992 / 142430223) * y7 := by dsimp only [e_12, e_23, e_34, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (39 / 50) - y4 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : x5 ≤ (26 / 25) := by
    have h0 : (26 / 25) - x5 = (572491028099 / 31604775345000) + (2645512876 / 263373127875) * e_12 + (52322896358 / 790119383625) * e_23 + (8 / 45) * e_56 + (406408 / 5666985) * e_67 + (76404704 / 1105062075) * e_72 + (1050872 / 5666985) * e_61 + (158727335159 / 263373127875) * u1 + (1754637319969 / 877910426250) * y1 + (104645792716 / 263373127875) * u3 + (4735222120399 / 7901193836250) * y3 + (293 / 225) * y5 + (7159334129 / 5525310375) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (26 / 25) - x5 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y5 ≤ (4 / 5) := by
    have h0 : (4 / 5) - y5 = (628677295379 / 41156440782600) + (2645512876 / 342970339855) * e_12 + (52322896358 / 1028911019565) * e_23 + (40 / 293) * e_56 + (2032040 / 36898369) * e_67 + (76404704 / 1439036391) * e_72 + (5254360 / 36898369) * e_61 + (158727335159 / 342970339855) * u1 + (5263911959907 / 3429703398550) * y1 + (104645792716 / 342970339855) * u3 + (4735222120399 / 10289110195650) * y3 + (225 / 293) * x5 + (7159334129 / 7195181955) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (4 / 5) - y5 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r3_2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (7 / 10)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (19 / 40)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (19 / 40)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (9 / 5)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (67 / 40)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (57 / 40)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 1) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ (9 / 8)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (21 / 40)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    dx6 ≤ (22 / 25) ∧ y6 ≤ (16 / 25) ∧ -(3 / 5) ≤ dx7 ∧ dx7 ≤ (9 / 10) := by
  set e_12 : ℝ := (2 + 4) * (3 + u1 - u2) + ((153 / 40) + 5) * (5 - y1 - y2) - (34 + 2 * 4 + (153 / 40) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := 2) (xhi := 4) (ylo := (153 / 40)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := (2 + 4) * (3 + u2 - u3) + ((81 / 20) + 5) * (5 - y2 - y3) - (34 + 2 * 4 + (81 / 20) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := 2) (xhi := 4) (ylo := (81 / 20)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((6 / 5) + (177 / 40)) * (3 - x5 + dx6) + ((93 / 40) + 5) * (5 - y5 - y6) - (34 + (6 / 5) * (177 / 40) + (93 / 40) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (6 / 5)) (xhi := (177 / 40)) (ylo := (93 / 40)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((23 / 40) + (33 / 8)) * (3 - dx6 + dx7) + ((139 / 40) + 5) * (5 - y6 - y7) - (34 + (23 / 40) * (33 / 8) + (139 / 40) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (23 / 40)) (xhi := (33 / 8)) (ylo := (139 / 40)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((7 / 8) + 4) * (3 - u2 - dx7) + ((179 / 40) + (219 / 40)) * (5 + y2 - y7) - (34 + (7 / 8) * 4 + (179 / 40) * (219 / 40))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (7 / 8)) (xhi := 4) (ylo := (179 / 40)) (yhi := (219 / 40)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := ((23 / 40) + 3) * (3 - u1 - dx6) + ((43 / 10) + 6) * (5 - y1 + y6) - (34 + (23 / 40) * 3 + (43 / 10) * 6)
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := (23 / 40)) (xhi := 3) (ylo := (43 / 10)) (yhi := 6) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have d_u1_hi : 0 ≤ 1 - u1 := sub_nonneg.mpr h_u1_hi
  have b_0 : dx6 ≤ (22 / 25) := by
    have h0 : (22 / 25) - dx6 = (311931361 / 35116417050) + (21455312 / 1170547235) * e_12 + (424342696 / 3511641705) * e_23 + (16480 / 125933) * e_67 + (619648 / 4911387) * e_72 + (13560 / 125933) * e_61 + (321861843 / 1170547235) * u1 + (7437785942 / 5852736175) * y1 + (848685392 / 1170547235) * u3 + (19201506994 / 17558208525) * y3 + (58062748 / 24556935) * y7 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (22 / 25) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y6 ≤ (16 / 25) := by
    have h0 : (16 / 25) - y6 = (926123353 / 48839276200) + (2343420 / 244196381) * e_12 + (15449370 / 244196381) * e_23 + (7520 / 131359) * e_56 + (9000 / 131359) * e_67 + (112800 / 1707667) * e_72 + (14060520 / 244196381) * (1 - u1) + (41361363 / 488392762) * y1 + (92696220 / 244196381) * u3 + (279633597 / 488392762) * y3 + (42300 / 131359) * x5 + (55084 / 131359) * y5 + (2113935 / 1707667) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72]; ring
    have h1 : 0 ≤ (16 / 25) - y6 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : -(3 / 5) ≤ dx7 := by
    have h0 : dx7 - -(3 / 5) = (147 / 7520) + (10 / 47) * e_67 + 1 * dx6 + (339 / 188) * y6 + (339 / 188) * y7 := by dsimp only [e_67]; ring
    have h1 : 0 ≤ dx7 - -(3 / 5) := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : dx7 ≤ (9 / 10) := by
    have h0 : (9 / 10) - dx7 = (8783 / 1115400) + (277 / 9295) * e_12 + (10957 / 55770) * e_23 + (8 / 39) * e_72 + (1662 / 9295) * (1 - u1) + (97781 / 371800) * y1 + (10957 / 9295) * u3 + (1983217 / 1115400) * y3 + (398 / 195) * y7 := by dsimp only [e_12, e_23, e_72]; ring
    have h1 : 0 ≤ (9 / 10) - dx7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r3_3 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (7 / 10)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (19 / 40)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (19 / 40)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (57 / 40)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 1) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ (9 / 8)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (21 / 40)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    y7 ≤ (9 / 25) := by
  set e_12 : ℝ := (2 + 4) * (3 + u1 - u2) + ((153 / 40) + 5) * (5 - y1 - y2) - (34 + 2 * 4 + (153 / 40) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := 2) (xhi := 4) (ylo := (153 / 40)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := (2 + 4) * (3 + u2 - u3) + ((81 / 20) + 5) * (5 - y2 - y3) - (34 + 2 * 4 + (81 / 20) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := 2) (xhi := 4) (ylo := (81 / 20)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_67 : ℝ := ((23 / 40) + (33 / 8)) * (3 - dx6 + dx7) + ((139 / 40) + 5) * (5 - y6 - y7) - (34 + (23 / 40) * (33 / 8) + (139 / 40) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (23 / 40)) (xhi := (33 / 8)) (ylo := (139 / 40)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((7 / 8) + 4) * (3 - u2 - dx7) + ((179 / 40) + (219 / 40)) * (5 + y2 - y7) - (34 + (7 / 8) * 4 + (179 / 40) * (219 / 40))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (7 / 8)) (xhi := 4) (ylo := (179 / 40)) (yhi := (219 / 40)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := ((23 / 40) + 3) * (3 - u1 - dx6) + ((43 / 10) + 6) * (5 - y1 + y6) - (34 + (23 / 40) * 3 + (43 / 10) * 6)
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := (23 / 40)) (xhi := 3) (ylo := (43 / 10)) (yhi := 6) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : y7 ≤ (9 / 25) := by
    have h0 : (9 / 25) - y7 = (8266538497 / 576371424200) + (156228 / 20152847) * e_12 + (1029958 / 20152847) * e_23 + (7800 / 140929) * e_67 + (7520 / 140929) * e_72 + (37494720 / 2881857121) * e_61 + (5833514463 / 28818571210) * y1 + (6179748 / 20152847) * u3 + (93211199 / 201528470) * y3 + (6179748 / 20152847) * dx6 + (965585529 / 2881857121) * y6 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (9 / 25) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact b_0

private lemma p1_farkas_r3 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (7 / 10)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (19 / 40)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (19 / 40)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (33 / 40)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (9 / 5)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (67 / 40)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (57 / 40)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 1) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ (9 / 8)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (21 / 40)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    y1 ≤ (19 / 50) ∧ u2 ≤ (23 / 25) ∧ y2 ≤ (23 / 50) ∧ u3 ≤ (49 / 50) ∧ y3 ≤ (2 / 5) ∧ y4 ≤ (39 / 50) ∧ x5 ≤ (26 / 25) ∧ y5 ≤ (4 / 5) ∧ dx6 ≤ (22 / 25) ∧ y6 ≤ (16 / 25) ∧ -(3 / 5) ≤ dx7 ∧ dx7 ≤ (9 / 10) ∧ y7 ≤ (9 / 25) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p1_farkas_r3_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q56 q67 q72 q61
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p1_farkas_r3_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q34 q56 q67 q72 q61
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p1_farkas_r3_2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q56 q67 q72 q61
  have h_3_0 := p1_farkas_r3_3 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q67 q72 q61
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0⟩

private lemma p1_farkas_r4_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (19 / 50)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (23 / 25)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (23 / 50)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (49 / 50)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (2 / 5)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (26 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (4 / 5)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (22 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (16 / 25)) (h_dx7_lo : -(3 / 5) ≤ dx7) (h_dx7_hi : dx7 ≤ (9 / 10)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (9 / 25)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    u1 ≤ (27 / 50) ∧ y1 ≤ (4 / 25) ∧ u2 ≤ (21 / 50) ∧ y2 ≤ (7 / 25) := by
  set e_12 : ℝ := ((52 / 25) + 4) * (3 + u1 - u2) + ((104 / 25) + 5) * (5 - y1 - y2) - (34 + (52 / 25) * 4 + (104 / 25) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (52 / 25)) (xhi := 4) (ylo := (104 / 25)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((101 / 50) + (98 / 25)) * (3 + u2 - u3) + ((207 / 50) + 5) * (5 - y2 - y3) - (34 + (101 / 50) * (98 / 25) + (207 / 50) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (101 / 50)) (xhi := (98 / 25)) (ylo := (207 / 50)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((49 / 25) + (97 / 25)) * (3 - x5 + dx6) + ((89 / 25) + 5) * (5 - y5 - y6) - (34 + (49 / 25) * (97 / 25) + (89 / 25) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (49 / 25)) (xhi := (97 / 25)) (ylo := (89 / 25)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((38 / 25) + (39 / 10)) * (3 - dx6 + dx7) + (4 + 5) * (5 - y6 - y7) - (34 + (38 / 25) * (39 / 10) + 4 * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (38 / 25)) (xhi := (39 / 10)) (ylo := 4) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((59 / 50) + (18 / 5)) * (3 - u2 - dx7) + ((116 / 25) + (273 / 50)) * (5 + y2 - y7) - (34 + (59 / 50) * (18 / 5) + (116 / 25) * (273 / 50))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (59 / 50)) (xhi := (18 / 5)) (ylo := (116 / 25)) (yhi := (273 / 50)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := ((28 / 25) + 3) * (3 - u1 - dx6) + ((231 / 50) + (141 / 25)) * (5 - y1 + y6) - (34 + (28 / 25) * 3 + (231 / 50) * (141 / 25))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := (28 / 25)) (xhi := 3) (ylo := (231 / 50)) (yhi := (141 / 25)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : u1 ≤ (27 / 50) := by
    have h0 : (27 / 50) - u1 = (44958523751183 / 9818616248392950) + (2127418203925 / 196372324967859) * e_12 + (13725349445675 / 196372324967859) * e_23 + (21149231406025 / 87276588874604) * e_56 + (12655696130525 / 196372324967859) * e_67 + (14350182641725 / 196372324967859) * e_72 + (50802676613525 / 196372324967859) * e_61 + (1081445225605439 / 392744649935718) * y1 + (18117461268291 / 43638294437302) * u3 + (250899387866939 / 392744649935718) * y3 + (61755755705593 / 43638294437302) * x5 + (90518710417787 / 43638294437302) * y5 + (517676219712295 / 392744649935718) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (27 / 50) - u1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y1 ≤ (4 / 25) := by
    have h0 : (4 / 25) - y1 = (314287434247 / 23123704249375) + (103 / 2503) * e_12 + (8805474 / 154803041) * e_56 + (2341864 / 154803041) * e_67 + (634645144 / 36997926799) * e_72 + (152 / 2503) * e_61 + (1285599204 / 3870076025) * u2 + (188401761311 / 924948169975) * y2 + (1285599204 / 3870076025) * x5 + (1884371436 / 3870076025) * y5 + (57236327092 / 184989633995) * y7 := by dsimp only [e_12, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (4 / 25) - y1 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u2 ≤ (21 / 50) := by
    have h0 : (21 / 50) - u2 = (15212660289 / 3927229862810) + (12625 / 131491) * e_12 + (34986511125 / 392722986281) * e_56 + (2736550 / 35634061) * e_67 + (11450 / 131491) * e_72 + (1919000 / 13543573) * e_61 + (31600375 / 13543573) * y1 + (204321224970 / 392722986281) * x5 + (2798920890 / 3670308283) * y5 + (188401761311 / 392722986281) * dx6 + (55968745 / 35634061) * y7 := by dsimp only [e_12, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (21 / 50) - u2 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y2 ≤ (7 / 25) := by
    have h0 : (7 / 25) - y2 = (507360320468 / 109095736093255) + (1256052269175 / 21819147218651) * e_12 + (1706990054200 / 21819147218651) * e_23 + (1736219335950 / 21819147218651) * e_56 + (461757034200 / 21819147218651) * e_67 + (523582243800 / 21819147218651) * e_72 + (1853591698200 / 21819147218651) * e_61 + (30523289609175 / 21819147218651) * y1 + (10139520921948 / 21819147218651) * u3 + (15601889095388 / 21819147218651) * y3 + (10139520921948 / 21819147218651) * x5 + (14862037515732 / 21819147218651) * y5 + (9443993970180 / 21819147218651) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (7 / 25) - y2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r4_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (19 / 50)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (23 / 25)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (23 / 50)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (49 / 50)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (2 / 5)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (39 / 50)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (22 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (16 / 25)) (h_dx7_lo : -(3 / 5) ≤ dx7) (h_dx7_hi : dx7 ≤ (9 / 10)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (9 / 25)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    u3 ≤ (14 / 25) ∧ y3 ≤ (6 / 25) ∧ u4 ≤ (18 / 25) ∧ y4 ≤ (12 / 25) := by
  set e_12 : ℝ := ((52 / 25) + 4) * (3 + u1 - u2) + ((104 / 25) + 5) * (5 - y1 - y2) - (34 + (52 / 25) * 4 + (104 / 25) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (52 / 25)) (xhi := 4) (ylo := (104 / 25)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((101 / 50) + (98 / 25)) * (3 + u2 - u3) + ((207 / 50) + 5) * (5 - y2 - y3) - (34 + (101 / 50) * (98 / 25) + (207 / 50) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (101 / 50)) (xhi := (98 / 25)) (ylo := (207 / 50)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := (2 + (199 / 50)) * (3 + u3 - u4) + ((191 / 50) + 5) * (5 - y3 - y4) - (34 + 2 * (199 / 50) + (191 / 50) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := 2) (xhi := (199 / 50)) (ylo := (191 / 50)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_67 : ℝ := ((38 / 25) + (39 / 10)) * (3 - dx6 + dx7) + (4 + 5) * (5 - y6 - y7) - (34 + (38 / 25) * (39 / 10) + 4 * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (38 / 25)) (xhi := (39 / 10)) (ylo := 4) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((59 / 50) + (18 / 5)) * (3 - u2 - dx7) + ((116 / 25) + (273 / 50)) * (5 + y2 - y7) - (34 + (59 / 50) * (18 / 5) + (116 / 25) * (273 / 50))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (59 / 50)) (xhi := (18 / 5)) (ylo := (116 / 25)) (yhi := (273 / 50)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := ((28 / 25) + 3) * (3 - u1 - dx6) + ((231 / 50) + (141 / 25)) * (5 - y1 + y6) - (34 + (28 / 25) * 3 + (231 / 50) * (141 / 25))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := (28 / 25)) (xhi := 3) (ylo := (231 / 50)) (yhi := (141 / 25)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : u3 ≤ (14 / 25) := by
    have h0 : (14 / 25) - u3 = (6521177141 / 347243867190) + (64375 / 978386) * e_12 + (50 / 297) * e_23 + (2850 / 25747) * e_67 + (772350 / 6153533) * e_72 + (2500 / 25747) * e_61 + (1564375 / 978386) * y1 + (60680059393 / 69448773438) * y2 + (457 / 297) * y3 + 1 * dx6 + (13931085 / 6153533) * y7 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (14 / 25) - u3 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y3 ≤ (6 / 25) := by
    have h0 : (6 / 25) - y3 = (9434185085657 / 1564468076387000) + (1143338625 / 52367132264) * e_12 + (1495 / 26762) * e_23 + (1485 / 26762) * e_34 + (25308855 / 689041214) * e_67 + (6858699705 / 164680850146) * e_72 + (11100375 / 344520607) * e_61 + (27784238625 / 52367132264) * y1 + (18143337758507 / 62578723055480) * y2 + (88803 / 267620) * u4 + (130977 / 267620) * y4 + (88803 / 267620) * dx6 + (247424428251 / 329361700292) * y7 := by dsimp only [e_12, e_23, e_34, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (6 / 25) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u4 ≤ (18 / 25) := by
    have h0 : (18 / 25) - u4 = (7735145396093 / 519129581449050) + (64375 / 978386) * e_12 + (50 / 297) * e_23 + (50 / 299) * e_34 + (2850 / 25747) * e_67 + (772350 / 6153533) * e_72 + (2500 / 25747) * e_61 + (1564375 / 978386) * y1 + (60680059393 / 69448773438) * y2 + (267620 / 88803) * y3 + (441 / 299) * y4 + 1 * dx6 + (13931085 / 6153533) * y7 := by dsimp only [e_12, e_23, e_34, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (18 / 25) - u4 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y4 ≤ (12 / 25) := by
    have h0 : (12 / 25) - y4 = (1484755786673 / 765672727153950) + (19248125 / 431468226) * e_12 + (14950 / 130977) * e_23 + (50 / 441) * e_34 + (284050 / 3784809) * e_67 + (76977550 / 904569351) * e_72 + (747500 / 11354427) * e_61 + (467748125 / 431468226) * y1 + (18143337758507 / 30626909086158) * y2 + (267620 / 130977) * y3 + (299 / 441) * u4 + (299 / 441) * dx6 + (198352115 / 129224193) * y7 := by dsimp only [e_12, e_23, e_34, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (12 / 25) - y4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r4_2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (19 / 50)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (23 / 25)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (23 / 50)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (49 / 50)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (2 / 5)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (26 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (4 / 5)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (22 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (16 / 25)) (h_dx7_lo : -(3 / 5) ≤ dx7) (h_dx7_hi : dx7 ≤ (9 / 10)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (9 / 25)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    x5 ≤ (19 / 50) ∧ y5 ≤ (13 / 50) ∧ dx6 ≤ (23 / 50) ∧ y6 ≤ (8 / 25) := by
  set e_12 : ℝ := ((52 / 25) + 4) * (3 + u1 - u2) + ((104 / 25) + 5) * (5 - y1 - y2) - (34 + (52 / 25) * 4 + (104 / 25) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (52 / 25)) (xhi := 4) (ylo := (104 / 25)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((101 / 50) + (98 / 25)) * (3 + u2 - u3) + ((207 / 50) + 5) * (5 - y2 - y3) - (34 + (101 / 50) * (98 / 25) + (207 / 50) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (101 / 50)) (xhi := (98 / 25)) (ylo := (207 / 50)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((49 / 25) + (97 / 25)) * (3 - x5 + dx6) + ((89 / 25) + 5) * (5 - y5 - y6) - (34 + (49 / 25) * (97 / 25) + (89 / 25) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (49 / 25)) (xhi := (97 / 25)) (ylo := (89 / 25)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((38 / 25) + (39 / 10)) * (3 - dx6 + dx7) + (4 + 5) * (5 - y6 - y7) - (34 + (38 / 25) * (39 / 10) + 4 * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (38 / 25)) (xhi := (39 / 10)) (ylo := 4) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((59 / 50) + (18 / 5)) * (3 - u2 - dx7) + ((116 / 25) + (273 / 50)) * (5 + y2 - y7) - (34 + (59 / 50) * (18 / 5) + (116 / 25) * (273 / 50))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (59 / 50)) (xhi := (18 / 5)) (ylo := (116 / 25)) (yhi := (273 / 50)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := ((28 / 25) + 3) * (3 - u1 - dx6) + ((231 / 50) + (141 / 25)) * (5 - y1 + y6) - (34 + (28 / 25) * 3 + (231 / 50) * (141 / 25))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := (28 / 25)) (xhi := 3) (ylo := (231 / 50)) (yhi := (141 / 25)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : x5 ≤ (19 / 50) := by
    have h0 : (19 / 50) - x5 = (46045724894383 / 27790090067516850) + (4254836407850 / 555801801350337) * e_12 + (27450698891350 / 555801801350337) * e_23 + (25 / 146) * e_56 + (770350 / 16915779) * e_67 + (208764850 / 4042871181) * e_72 + (3092350 / 16915779) * e_61 + (43638294437302 / 61755755705593) * u1 + (1081445225605439 / 555801801350337) * y1 + (18117461268291 / 61755755705593) * u3 + (250899387866939 / 555801801350337) * y3 + (107 / 73) * y5 + (3765547835 / 4042871181) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (19 / 50) - x5 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y5 ≤ (13 / 50) := by
    have h0 : (13 / 50) - y5 = (76500618119059 / 40733419688004150) + (4254836407850 / 814668393760083) * e_12 + (27450698891350 / 814668393760083) * e_23 + (25 / 214) * e_56 + (770350 / 24794361) * e_67 + (208764850 / 5925852279) * e_72 + (3092350 / 24794361) * e_61 + (43638294437302 / 90518710417787) * u1 + (1081445225605439 / 814668393760083) * y1 + (18117461268291 / 90518710417787) * u3 + (250899387866939 / 814668393760083) * y3 + (73 / 107) * x5 + (3765547835 / 5925852279) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (13 / 50) - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx6 ≤ (23 / 50) := by
    have h0 : (23 / 50) - dx6 = (242940071119 / 42298462812050) + (15741265350 / 845969256241) * e_12 + (101557073850 / 845969256241) * e_23 + (2850 / 25747) * e_67 + (772350 / 6153533) * e_72 + (2500 / 25747) * e_61 + (242720237572 / 845969256241) * u1 + (986972117556 / 845969256241) * y1 + (603249018669 / 845969256241) * u3 + (928231654989 / 845969256241) * y3 + (13931085 / 6153533) * y7 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (23 / 50) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y6 ≤ (8 / 25) := by
    have h0 : (8 / 25) - y6 = (39160261641898 / 4909308124196475) + (2076466213450 / 196372324967859) * e_12 + (13396625232950 / 196372324967859) * e_23 + (3028004333475 / 43638294437302) * e_56 + (12352590277850 / 196372324967859) * e_67 + (14006493578650 / 196372324967859) * e_72 + (3064299654800 / 196372324967859) * e_61 + (50460144973450 / 196372324967859) * y1 + (8841772653747 / 21819147218651) * u3 + (122445154629163 / 196372324967859) * y3 + (8841772653747 / 21819147218651) * x5 + (12959858547273 / 21819147218651) * y5 + (252638897645015 / 196372324967859) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (8 / 25) - y6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r4_3 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (19 / 50)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (23 / 25)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (23 / 50)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (49 / 50)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (2 / 5)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (26 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (4 / 5)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (22 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (16 / 25)) (h_dx7_lo : -(3 / 5) ≤ dx7) (h_dx7_hi : dx7 ≤ (9 / 10)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (9 / 25)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    -(13 / 50) ≤ dx7 ∧ dx7 ≤ (29 / 50) ∧ y7 ≤ (1 / 5) := by
  set e_12 : ℝ := ((52 / 25) + 4) * (3 + u1 - u2) + ((104 / 25) + 5) * (5 - y1 - y2) - (34 + (52 / 25) * 4 + (104 / 25) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (52 / 25)) (xhi := 4) (ylo := (104 / 25)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((101 / 50) + (98 / 25)) * (3 + u2 - u3) + ((207 / 50) + 5) * (5 - y2 - y3) - (34 + (101 / 50) * (98 / 25) + (207 / 50) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (101 / 50)) (xhi := (98 / 25)) (ylo := (207 / 50)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((49 / 25) + (97 / 25)) * (3 - x5 + dx6) + ((89 / 25) + 5) * (5 - y5 - y6) - (34 + (49 / 25) * (97 / 25) + (89 / 25) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (49 / 25)) (xhi := (97 / 25)) (ylo := (89 / 25)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((38 / 25) + (39 / 10)) * (3 - dx6 + dx7) + (4 + 5) * (5 - y6 - y7) - (34 + (38 / 25) * (39 / 10) + 4 * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (38 / 25)) (xhi := (39 / 10)) (ylo := 4) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((59 / 50) + (18 / 5)) * (3 - u2 - dx7) + ((116 / 25) + (273 / 50)) * (5 + y2 - y7) - (34 + (59 / 50) * (18 / 5) + (116 / 25) * (273 / 50))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (59 / 50)) (xhi := (18 / 5)) (ylo := (116 / 25)) (yhi := (273 / 50)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := ((28 / 25) + 3) * (3 - u1 - dx6) + ((231 / 50) + (141 / 25)) * (5 - y1 + y6) - (34 + (28 / 25) * 3 + (231 / 50) * (141 / 25))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := (28 / 25)) (xhi := 3) (ylo := (231 / 50)) (yhi := (141 / 25)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : -(13 / 50) ≤ dx7 := by
    have h0 : dx7 - -(13 / 50) = (193 / 13550) + (50 / 271) * e_67 + 1 * dx6 + (450 / 271) * y6 + (450 / 271) * y7 := by dsimp only [e_67]; ring
    have h1 : 0 ≤ dx7 - -(13 / 50) := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : dx7 ≤ (29 / 50) := by
    have h0 : (29 / 50) - dx7 = (2749138637473 / 392744649935718) + (6491594091050 / 196372324967859) * e_12 + (41881467966550 / 196372324967859) * e_23 + (997024253300 / 21819147218651) * e_56 + (2386476509200 / 196372324967859) * e_67 + (43788081097850 / 196372324967859) * e_72 + (9579828173200 / 196372324967859) * e_61 + (157752038931050 / 196372324967859) * y1 + (27641768857923 / 21819147218651) * u3 + (382796617214267 / 196372324967859) * y3 + (5822621639272 / 21819147218651) * x5 + (8534527608248 / 21819147218651) * y5 + (463737907671085 / 196372324967859) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (29 / 50) - dx7 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y7 ≤ (1 / 5) := by
    have h0 : (1 / 5) - y7 = (590951730119 / 86520170426375) + (55232510 / 6720013237) * e_12 + (356340610 / 6720013237) * e_23 + (2390 / 48881) * e_67 + (2710 / 48881) * e_72 + (8395341520 / 692161363411) * e_61 + (138246972530 / 692161363411) * y1 + (10583316117 / 33600066185) * u3 + (16284765877 / 33600066185) * y3 + (10583316117 / 33600066185) * dx6 + (1092241069074 / 3460806817055) * y6 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 5) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2⟩

private lemma p1_farkas_r4 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (19 / 50)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (23 / 25)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (23 / 50)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (49 / 50)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (2 / 5)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (39 / 50)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (26 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (4 / 5)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (22 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (16 / 25)) (h_dx7_lo : -(3 / 5) ≤ dx7) (h_dx7_hi : dx7 ≤ (9 / 10)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (9 / 25)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    u1 ≤ (27 / 50) ∧ y1 ≤ (4 / 25) ∧ u2 ≤ (21 / 50) ∧ y2 ≤ (7 / 25) ∧ u3 ≤ (14 / 25) ∧ y3 ≤ (6 / 25) ∧ u4 ≤ (18 / 25) ∧ y4 ≤ (12 / 25) ∧ x5 ≤ (19 / 50) ∧ y5 ≤ (13 / 50) ∧ dx6 ≤ (23 / 50) ∧ y6 ≤ (8 / 25) ∧ -(13 / 50) ≤ dx7 ∧ dx7 ≤ (29 / 50) ∧ y7 ≤ (1 / 5) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p1_farkas_r4_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q56 q67 q72 q61
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p1_farkas_r4_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q34 q67 q72 q61
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p1_farkas_r4_2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q56 q67 q72 q61
  obtain ⟨h_3_0, h_3_1, h_3_2⟩ := p1_farkas_r4_3 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q56 q67 q72 q61
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0, h_3_1, h_3_2⟩

private lemma p1_farkas_r5_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (27 / 50)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (4 / 25)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (21 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (7 / 25)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (14 / 25)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (6 / 25)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (19 / 50)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (13 / 50)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (23 / 50)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (8 / 25)) (h_dx7_lo : -(13 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (29 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (1 / 5)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    u1 ≤ (2 / 25) ∧ y1 ≤ (1 / 25) ∧ u2 ≤ (1 / 10) ∧ y2 ≤ (3 / 50) := by
  set e_12 : ℝ := ((129 / 50) + (177 / 50)) * (3 + u1 - u2) + ((114 / 25) + 5) * (5 - y1 - y2) - (34 + (129 / 50) * (177 / 50) + (114 / 25) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (129 / 50)) (xhi := (177 / 50)) (ylo := (114 / 25)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((61 / 25) + (171 / 50)) * (3 + u2 - u3) + ((112 / 25) + 5) * (5 - y2 - y3) - (34 + (61 / 25) * (171 / 50) + (112 / 25) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (61 / 25)) (xhi := (171 / 50)) (ylo := (112 / 25)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((131 / 50) + (173 / 50)) * (3 - x5 + dx6) + ((221 / 50) + 5) * (5 - y5 - y6) - (34 + (131 / 50) * (173 / 50) + (221 / 50) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (131 / 50)) (xhi := (173 / 50)) (ylo := (221 / 50)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((57 / 25) + (179 / 50)) * (3 - dx6 + dx7) + ((112 / 25) + 5) * (5 - y6 - y7) - (34 + (57 / 25) * (179 / 50) + (112 / 25) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (57 / 25)) (xhi := (179 / 50)) (ylo := (112 / 25)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := (2 + (163 / 50)) * (3 - u2 - dx7) + ((24 / 5) + (132 / 25)) * (5 + y2 - y7) - (34 + 2 * (163 / 50) + (24 / 5) * (132 / 25))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := 2) (xhi := (163 / 50)) (ylo := (24 / 5)) (yhi := (132 / 25)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := (2 + 3) * (3 - u1 - dx6) + ((121 / 25) + (133 / 25)) * (5 - y1 + y6) - (34 + 2 * 3 + (121 / 25) * (133 / 25))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := 2) (xhi := 3) (ylo := (121 / 25)) (yhi := (133 / 25)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : u1 ≤ (2 / 25) := by
    have h0 : (2 / 25) - u1 = (545091092299471 / 65154053167761750) + (206089563550 / 86872070890349) * e_12 + (7521812286970 / 260616212671047) * e_23 + (50114150110640 / 260616212671047) * e_56 + (6876111879670 / 260616212671047) * e_67 + (7660459242370 / 260616212671047) * e_72 + (17626667803855 / 86872070890349) * e_61 + (905285805573524 / 434360354451745) * y1 + (220389100008221 / 1303081063355235) * u3 + (118844634134126 / 434360354451745) * y3 + (1523470163363456 / 1303081063355235) * x5 + (786792156737048 / 434360354451745) * y5 + (237338282970602 / 434360354451745) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (2 / 25) - u1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y1 ≤ (1 / 25) := by
    have h0 : (1 / 25) - y1 = (2048812196723 / 169991268242300) + (3125 / 68737) * e_12 + (340863600 / 6463546321) * e_56 + (46769550 / 6463546321) * e_67 + (13703478150 / 1699912682423) * e_72 + (3825 / 68737) * e_61 + (2072450688 / 6463546321) * u2 + (600697975373 / 1699912682423) * y2 + (2072450688 / 6463546321) * x5 + (3210935112 / 6463546321) * y5 + (254738772594 / 1699912682423) * y7 := by dsimp only [e_12, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 25) - y1 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u2 ≤ (1 / 10) := by
    have h0 : (1 / 10) - u2 = (233235592157 / 18168484364800) + (293853125 / 2072450688) * e_12 + (25 / 152) * e_56 + (458525 / 20318144) * e_67 + (134347825 / 5343671872) * e_72 + (7052475 / 40636288) * e_61 + (6463546321 / 2072450688) * y1 + (600697975373 / 545054530944) * y2 + 1 * x5 + (471 / 304) * y5 + (2497438947 / 5343671872) * y7 := by dsimp only [e_12, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 10) - u2 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y2 ≤ (3 / 50) := by
    have h0 : (3 / 50) - y2 = (573182308160409 / 43436035445174500) + (4528805591875 / 86872070890349) * e_12 + (5450545309440 / 86872070890349) * e_23 + (5253321630480 / 86872070890349) * e_56 + (720802950690 / 86872070890349) * e_67 + (803023819590 / 86872070890349) * e_72 + (5543258044455 / 86872070890349) * e_61 + (498074415949939 / 434360354451745) * y1 + (159700977566592 / 434360354451745) * u3 + (258355847667456 / 434360354451745) * y3 + (159700977566592 / 434360354451745) * x5 + (247431448795608 / 434360354451745) * y5 + (74638460370042 / 434360354451745) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (3 / 50) - y2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r5_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (27 / 50)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (4 / 25)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (21 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (7 / 25)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (14 / 25)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (6 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (18 / 25)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (12 / 25)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (19 / 50)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (13 / 50)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (23 / 50)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (8 / 25)) (h_dx7_lo : -(13 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (29 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (1 / 5)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    u3 ≤ (7 / 50) ∧ y3 ≤ (2 / 25) ∧ u4 ≤ (1 / 5) ∧ y4 ≤ (7 / 50) := by
  set e_12 : ℝ := ((129 / 50) + (177 / 50)) * (3 + u1 - u2) + ((114 / 25) + 5) * (5 - y1 - y2) - (34 + (129 / 50) * (177 / 50) + (114 / 25) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (129 / 50)) (xhi := (177 / 50)) (ylo := (114 / 25)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((61 / 25) + (171 / 50)) * (3 + u2 - u3) + ((112 / 25) + 5) * (5 - y2 - y3) - (34 + (61 / 25) * (171 / 50) + (112 / 25) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (61 / 25)) (xhi := (171 / 50)) (ylo := (112 / 25)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := ((57 / 25) + (89 / 25)) * (3 + u3 - u4) + ((107 / 25) + 5) * (5 - y3 - y4) - (34 + (57 / 25) * (89 / 25) + (107 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := (57 / 25)) (xhi := (89 / 25)) (ylo := (107 / 25)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_56 : ℝ := ((131 / 50) + (173 / 50)) * (3 - x5 + dx6) + ((221 / 50) + 5) * (5 - y5 - y6) - (34 + (131 / 50) * (173 / 50) + (221 / 50) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (131 / 50)) (xhi := (173 / 50)) (ylo := (221 / 50)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((57 / 25) + (179 / 50)) * (3 - dx6 + dx7) + ((112 / 25) + 5) * (5 - y6 - y7) - (34 + (57 / 25) * (179 / 50) + (112 / 25) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (57 / 25)) (xhi := (179 / 50)) (ylo := (112 / 25)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := (2 + (163 / 50)) * (3 - u2 - dx7) + ((24 / 5) + (132 / 25)) * (5 + y2 - y7) - (34 + 2 * (163 / 50) + (24 / 5) * (132 / 25))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := 2) (xhi := (163 / 50)) (ylo := (24 / 5)) (yhi := (132 / 25)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := (2 + 3) * (3 - u1 - dx6) + ((121 / 25) + (133 / 25)) * (5 - y1 + y6) - (34 + 2 * 3 + (121 / 25) * (133 / 25))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := 2) (xhi := 3) (ylo := (121 / 25)) (yhi := (133 / 25)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : u3 ≤ (7 / 50) := by
    have h0 : (7 / 50) - u3 = (67611289127409 / 5323365918886400) + (293853125 / 2072450688) * e_12 + (50 / 293) * e_23 + (25 / 152) * e_56 + (458525 / 20318144) * e_67 + (134347825 / 5343671872) * e_72 + (7052475 / 40636288) * e_61 + (6463546321 / 2072450688) * y1 + (434360354451745 / 159700977566592) * y2 + (474 / 293) * y3 + 1 * x5 + (471 / 304) * y5 + (2497438947 / 5343671872) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (7 / 50) - u3 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y3 ≤ (2 / 25) := by
    have h0 : (2 / 25) - y3 = (23395167590624953 / 1246176342581632000) + (1257044898125 / 28429878537984) * e_12 + (365 / 6859) * e_23 + (1465 / 27436) * e_34 + (106945 / 2085136) * e_56 + (1961478245 / 278724299392) * e_67 + (574713125785 / 73304490740096) * e_72 + (30169077555 / 557448598784) * e_61 + (138248792259869 / 142149392689920) * y1 + (6341661174995477 / 7477058055489792) * y2 + (21389 / 68590) * u4 + (16994 / 34295) * y4 + (21389 / 68590) * x5 + (10074219 / 20851360) * y5 + (53417721637383 / 366522453700480) * y7 := by dsimp only [e_12, e_23, e_34, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (2 / 25) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u4 ≤ (1 / 5) := by
    have h0 : (1 / 5) - u4 = (1422202599835833 / 388605712078707200) + (293853125 / 2072450688) * e_12 + (50 / 293) * e_23 + (25 / 146) * e_34 + (25 / 152) * e_56 + (458525 / 20318144) * e_67 + (134347825 / 5343671872) * e_72 + (7052475 / 40636288) * e_61 + (6463546321 / 2072450688) * y1 + (434360354451745 / 159700977566592) * y2 + (68590 / 21389) * y3 + (116 / 73) * y4 + 1 * x5 + (471 / 304) * y5 + (2497438947 / 5343671872) * y7 := by dsimp only [e_12, e_23, e_34, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 5) - u4 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y4 ≤ (7 / 50) := by
    have h0 : (7 / 50) - y4 = (10152522706809529 / 617510446590822400) + (21451278125 / 240404279808) * e_12 + (1825 / 16994) * e_23 + (25 / 232) * e_34 + (1825 / 17632) * e_56 + (33472325 / 2356904704) * e_67 + (9807391225 / 619865937152) * e_72 + (514830675 / 4713809408) * e_61 + (471838881433 / 240404279808) * y1 + (31708305874977385 / 18525313397724672) * y2 + (34295 / 16994) * y3 + (73 / 116) * u4 + (73 / 116) * x5 + (34383 / 35264) * y5 + (182313043131 / 619865937152) * y7 := by dsimp only [e_12, e_23, e_34, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (7 / 50) - y4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r5_2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (27 / 50)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (4 / 25)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (21 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (7 / 25)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (14 / 25)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (6 / 25)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (19 / 50)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (13 / 50)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (23 / 50)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (8 / 25)) (h_dx7_lo : -(13 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (29 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (1 / 5)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    x5 ≤ (2 / 25) ∧ y5 ≤ (1 / 25) ∧ dx6 ≤ (3 / 25) ∧ y6 ≤ (2 / 25) := by
  set e_12 : ℝ := ((129 / 50) + (177 / 50)) * (3 + u1 - u2) + ((114 / 25) + 5) * (5 - y1 - y2) - (34 + (129 / 50) * (177 / 50) + (114 / 25) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (129 / 50)) (xhi := (177 / 50)) (ylo := (114 / 25)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((61 / 25) + (171 / 50)) * (3 + u2 - u3) + ((112 / 25) + 5) * (5 - y2 - y3) - (34 + (61 / 25) * (171 / 50) + (112 / 25) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (61 / 25)) (xhi := (171 / 50)) (ylo := (112 / 25)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((131 / 50) + (173 / 50)) * (3 - x5 + dx6) + ((221 / 50) + 5) * (5 - y5 - y6) - (34 + (131 / 50) * (173 / 50) + (221 / 50) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (131 / 50)) (xhi := (173 / 50)) (ylo := (221 / 50)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((57 / 25) + (179 / 50)) * (3 - dx6 + dx7) + ((112 / 25) + 5) * (5 - y6 - y7) - (34 + (57 / 25) * (179 / 50) + (112 / 25) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (57 / 25)) (xhi := (179 / 50)) (ylo := (112 / 25)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := (2 + (163 / 50)) * (3 - u2 - dx7) + ((24 / 5) + (132 / 25)) * (5 + y2 - y7) - (34 + 2 * (163 / 50) + (24 / 5) * (132 / 25))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := 2) (xhi := (163 / 50)) (ylo := (24 / 5)) (yhi := (132 / 25)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := (2 + 3) * (3 - u1 - dx6) + ((121 / 25) + (133 / 25)) * (5 - y1 + y6) - (34 + 2 * 3 + (121 / 25) * (133 / 25))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := 2) (xhi := 3) (ylo := (121 / 25)) (yhi := (133 / 25)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : x5 ≤ (2 / 25) := by
    have h0 : (2 / 25) - x5 = (1212203950107 / 63856878870400) + (1209130425 / 45612056336) * e_12 + (25 / 152) * e_56 + (458525 / 20318144) * e_67 + (134347825 / 5343671872) * e_72 + (7052475 / 40636288) * e_61 + (1802093926119 / 2554275154816) * u1 + (10776614775 / 5343671872) * y1 + (752181228697 / 2554275154816) * u2 + (471 / 304) * y5 + (2497438947 / 5343671872) * y7 := by dsimp only [e_12, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (2 / 25) - x5 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y5 ≤ (1 / 25) := by
    have h0 : (1 / 25) - y5 = (61099686259 / 98936151144600) + (403043475 / 23556226463) * e_12 + (50 / 471) * e_56 + (458525 / 31479756) * e_67 + (134347825 / 8279175828) * e_72 + (2350825 / 20986504) * e_61 + (600697975373 / 1319148681928) * u1 + (3592204925 / 2759725276) * y1 + (752181228697 / 3957446045784) * u2 + (304 / 471) * x5 + (832479649 / 2759725276) * y7 := by dsimp only [e_12, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 25) - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx6 ≤ (3 / 25) := by
    have h0 : (3 / 25) - dx6 = (117702020771 / 7082123017200) + (246875 / 3408636) * e_12 + (8393966725 / 212463690516) * e_23 + (3175 / 33418) * e_67 + (930275 / 8788934) * e_72 + (5925 / 66836) * e_61 + (5430223 / 3408636) * y1 + (326550091015 / 424927381032) * u2 + (98377290017 / 424927381032) * u3 + (335758669 / 896471268) * y3 + (17293209 / 8788934) * y7 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (3 / 25) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y6 ≤ (2 / 25) := by
    have h0 : (2 / 25) - y6 = (32229272697883 / 2606162126710470) + (426988900000 / 86872070890349) * e_12 + (15584148460000 / 260616212671047) * e_23 + (15020248351250 / 260616212671047) * e_56 + (14246347060000 / 260616212671047) * e_67 + (15871405660000 / 260616212671047) * e_72 + (522634413600 / 86872070890349) * e_61 + (9391979526176 / 86872070890349) * y1 + (91323109975600 / 260616212671047) * u3 + (49245909133600 / 86872070890349) * y3 + (91323109975600 / 260616212671047) * x5 + (47163579822925 / 86872070890349) * y5 + (98346379727200 / 86872070890349) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (2 / 25) - y6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r5_3 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (27 / 50)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (4 / 25)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (21 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (7 / 25)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (14 / 25)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (6 / 25)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (19 / 50)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (13 / 50)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (23 / 50)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (8 / 25)) (h_dx7_lo : -(13 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (29 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (1 / 5)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    -(2 / 25) ≤ dx7 ∧ dx7 ≤ (3 / 25) ∧ y7 ≤ (3 / 50) := by
  set e_12 : ℝ := ((129 / 50) + (177 / 50)) * (3 + u1 - u2) + ((114 / 25) + 5) * (5 - y1 - y2) - (34 + (129 / 50) * (177 / 50) + (114 / 25) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (129 / 50)) (xhi := (177 / 50)) (ylo := (114 / 25)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((61 / 25) + (171 / 50)) * (3 + u2 - u3) + ((112 / 25) + 5) * (5 - y2 - y3) - (34 + (61 / 25) * (171 / 50) + (112 / 25) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (61 / 25)) (xhi := (171 / 50)) (ylo := (112 / 25)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((131 / 50) + (173 / 50)) * (3 - x5 + dx6) + ((221 / 50) + 5) * (5 - y5 - y6) - (34 + (131 / 50) * (173 / 50) + (221 / 50) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (131 / 50)) (xhi := (173 / 50)) (ylo := (221 / 50)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((57 / 25) + (179 / 50)) * (3 - dx6 + dx7) + ((112 / 25) + 5) * (5 - y6 - y7) - (34 + (57 / 25) * (179 / 50) + (112 / 25) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (57 / 25)) (xhi := (179 / 50)) (ylo := (112 / 25)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := (2 + (163 / 50)) * (3 - u2 - dx7) + ((24 / 5) + (132 / 25)) * (5 + y2 - y7) - (34 + 2 * (163 / 50) + (24 / 5) * (132 / 25))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := 2) (xhi := (163 / 50)) (ylo := (24 / 5)) (yhi := (132 / 25)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := (2 + 3) * (3 - u1 - dx6) + ((121 / 25) + (133 / 25)) * (5 - y1 + y6) - (34 + 2 * 3 + (121 / 25) * (133 / 25))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := 2) (xhi := 3) (ylo := (121 / 25)) (yhi := (133 / 25)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : -(2 / 25) ≤ dx7 := by
    have h0 : dx7 - -(2 / 25) = (64 / 7325) + (50 / 293) * e_67 + 1 * dx6 + (474 / 293) * y6 + (474 / 293) * y7 := by dsimp only [e_67]; ring
    have h1 : 0 ≤ dx7 - -(2 / 25) := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : dx7 ≤ (3 / 25) := by
    have h0 : (3 / 25) - dx7 = (25243516295261 / 4343603544517450) + (1352312081250 / 86872070890349) * e_12 + (16452131221250 / 86872070890349) * e_23 + (1568654287200 / 86872070890349) * e_56 + (215233469100 / 86872070890349) * e_67 + (16755387646250 / 86872070890349) * e_72 + (1655229987450 / 86872070890349) * e_61 + (29745240169242 / 86872070890349) * y1 + (96409488956525 / 86872070890349) * u3 + (155966203977450 / 86872070890349) * y3 + (9537418066176 / 86872070890349) * x5 + (14776723385424 / 86872070890349) * y5 + (170934720761268 / 86872070890349) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (3 / 25) - dx7 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y7 ≤ (3 / 50) := by
    have h0 : (3 / 50) - y7 = (444328621513 / 48526174207500) + (28091375 / 6470156561) * e_12 + (1025272925 / 19410469683) * e_23 + (6575 / 136167) * e_67 + (7325 / 136167) * e_72 + (34383843 / 6470156561) * e_61 + (15447334747 / 161753914025) * y1 + (12016198681 / 38820939366) * u3 + (3239862443 / 6470156561) * y3 + (12016198681 / 38820939366) * dx6 + (65310018203 / 161753914025) * y6 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (3 / 50) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2⟩

private lemma p1_farkas_r5 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (27 / 50)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (4 / 25)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (21 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (7 / 25)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (14 / 25)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (6 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (18 / 25)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (12 / 25)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (19 / 50)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (13 / 50)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (23 / 50)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (8 / 25)) (h_dx7_lo : -(13 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (29 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (1 / 5)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    u1 ≤ (2 / 25) ∧ y1 ≤ (1 / 25) ∧ u2 ≤ (1 / 10) ∧ y2 ≤ (3 / 50) ∧ u3 ≤ (7 / 50) ∧ y3 ≤ (2 / 25) ∧ u4 ≤ (1 / 5) ∧ y4 ≤ (7 / 50) ∧ x5 ≤ (2 / 25) ∧ y5 ≤ (1 / 25) ∧ dx6 ≤ (3 / 25) ∧ y6 ≤ (2 / 25) ∧ -(2 / 25) ≤ dx7 ∧ dx7 ≤ (3 / 25) ∧ y7 ≤ (3 / 50) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p1_farkas_r5_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q56 q67 q72 q61
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p1_farkas_r5_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q34 q56 q67 q72 q61
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p1_farkas_r5_2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q56 q67 q72 q61
  obtain ⟨h_3_0, h_3_1, h_3_2⟩ := p1_farkas_r5_3 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q56 q67 q72 q61
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0, h_3_1, h_3_2⟩

private lemma p1_farkas_r6_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (2 / 25)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (1 / 25)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 50)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (7 / 50)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (2 / 25)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (2 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 25)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (2 / 25)) (h_dx7_lo : -(2 / 25) ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (3 / 50)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    u1 ≤ (1 / 20) ∧ u2 ≤ (1 / 20) ∧ y2 ≤ (1 / 20) ∧ u3 ≤ (1 / 20) := by
  set e_12 : ℝ := ((29 / 10) + (77 / 25)) * (3 + u1 - u2) + ((49 / 10) + 5) * (5 - y1 - y2) - (34 + (29 / 10) * (77 / 25) + (49 / 10) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (29 / 10)) (xhi := (77 / 25)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((143 / 50) + (31 / 10)) * (3 + u2 - u3) + ((243 / 50) + 5) * (5 - y2 - y3) - (34 + (143 / 50) * (31 / 10) + (243 / 50) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (143 / 50)) (xhi := (31 / 10)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((73 / 25) + (78 / 25)) * (3 - x5 + dx6) + ((122 / 25) + 5) * (5 - y5 - y6) - (34 + (73 / 25) * (78 / 25) + (122 / 25) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (73 / 25)) (xhi := (78 / 25)) (ylo := (122 / 25)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((14 / 5) + (78 / 25)) * (3 - dx6 + dx7) + ((243 / 50) + 5) * (5 - y6 - y7) - (34 + (14 / 5) * (78 / 25) + (243 / 50) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (14 / 5)) (xhi := (78 / 25)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((139 / 50) + (77 / 25)) * (3 - u2 - dx7) + ((247 / 50) + (253 / 50)) * (5 + y2 - y7) - (34 + (139 / 50) * (77 / 25) + (247 / 50) * (253 / 50))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (139 / 50)) (xhi := (77 / 25)) (ylo := (247 / 50)) (yhi := (253 / 50)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := ((14 / 5) + 3) * (3 - u1 - dx6) + ((124 / 25) + (127 / 25)) * (5 - y1 + y6) - (34 + (14 / 5) * 3 + (124 / 25) * (127 / 25))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := (14 / 5)) (xhi := 3) (ylo := (124 / 25)) (yhi := (127 / 25)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : u1 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u1 = (418175229899899 / 8799796963971100) + (6690576800 / 87997969639711) * e_12 + (1299017164000 / 263993908919133) * e_23 + (44989412453075 / 263993908919133) * e_56 + (1287519146900 / 263993908919133) * e_67 + (1300701936800 / 263993908919133) * e_72 + (15178961946375 / 87997969639711) * e_61 + (152463014651925 / 87997969639711) * y1 + (7742142297440 / 263993908919133) * u3 + (12808309237040 / 263993908919133) * y3 + (271736051216573 / 263993908919133) * x5 + (444495395036381 / 263993908919133) * y5 + (8567319385478 / 87997969639711) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 20) - u1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : u2 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u2 = (8940250556193 / 192848684611700) + (1069773750 / 6581866369) * e_12 + (25 / 151) * e_56 + (104300 / 22012931) * e_67 + (30872800 / 6449788783) * e_72 + (3688875 / 22012931) * e_61 + (21664615320 / 6581866369) * y1 + (3010783044625 / 1928486846117) * y2 + 1 * x5 + (247 / 151) * y5 + (610048614 / 6449788783) * y7 := by dsimp only [e_12, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 20) - u2 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y2 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y2 = (2965180665990883 / 61598578747797700) + (31135408402500 / 615985787477977) * e_12 + (96424342305850 / 1847957362433931) * e_23 + (95147198699150 / 1847957362433931) * e_56 + (388992601400 / 263993908919133) * e_67 + (392975460800 / 263993908919133) * e_72 + (32101679697750 / 615985787477977) * e_61 + (630541407350160 / 615985787477977) * y1 + (574689080142866 / 1847957362433931) * u3 + (950744015135681 / 1847957362433931) * y3 + (574689080142866 / 1847957362433931) * x5 + (940054323147602 / 1847957362433931) * y5 + (2588407219268 / 87997969639711) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 20) - y2 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : u3 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u3 = (632300146629331 / 14367227003571650) + (1069773750 / 6581866369) * e_12 + (25 / 149) * e_23 + (25 / 151) * e_56 + (104300 / 22012931) * e_67 + (30872800 / 6449788783) * e_72 + (3688875 / 22012931) * e_61 + (21664615320 / 6581866369) * y1 + (1847957362433931 / 574689080142866) * y2 + (493 / 298) * y3 + 1 * x5 + (247 / 151) * y5 + (610048614 / 6449788783) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 20) - u3 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r6_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (2 / 25)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (1 / 25)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 50)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (7 / 50)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (2 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 5)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (7 / 50)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (2 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 25)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (2 / 25)) (h_dx7_lo : -(2 / 25) ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (3 / 50)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    y3 ≤ (1 / 20) ∧ u4 ≤ (1 / 20) ∧ y4 ≤ (1 / 20) ∧ x5 ≤ (1 / 20) := by
  set e_12 : ℝ := ((29 / 10) + (77 / 25)) * (3 + u1 - u2) + ((49 / 10) + 5) * (5 - y1 - y2) - (34 + (29 / 10) * (77 / 25) + (49 / 10) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (29 / 10)) (xhi := (77 / 25)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((143 / 50) + (31 / 10)) * (3 + u2 - u3) + ((243 / 50) + 5) * (5 - y2 - y3) - (34 + (143 / 50) * (31 / 10) + (243 / 50) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (143 / 50)) (xhi := (31 / 10)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := ((14 / 5) + (157 / 50)) * (3 + u3 - u4) + ((239 / 50) + 5) * (5 - y3 - y4) - (34 + (14 / 5) * (157 / 50) + (239 / 50) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := (14 / 5)) (xhi := (157 / 50)) (ylo := (239 / 50)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_56 : ℝ := ((73 / 25) + (78 / 25)) * (3 - x5 + dx6) + ((122 / 25) + 5) * (5 - y5 - y6) - (34 + (73 / 25) * (78 / 25) + (122 / 25) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (73 / 25)) (xhi := (78 / 25)) (ylo := (122 / 25)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((14 / 5) + (78 / 25)) * (3 - dx6 + dx7) + ((243 / 50) + 5) * (5 - y6 - y7) - (34 + (14 / 5) * (78 / 25) + (243 / 50) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (14 / 5)) (xhi := (78 / 25)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((139 / 50) + (77 / 25)) * (3 - u2 - dx7) + ((247 / 50) + (253 / 50)) * (5 + y2 - y7) - (34 + (139 / 50) * (77 / 25) + (247 / 50) * (253 / 50))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (139 / 50)) (xhi := (77 / 25)) (ylo := (247 / 50)) (yhi := (253 / 50)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := ((14 / 5) + 3) * (3 - u1 - dx6) + ((124 / 25) + (127 / 25)) * (5 - y1 + y6) - (34 + (14 / 5) * 3 + (124 / 25) * (127 / 25))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := (14 / 5)) (xhi := 3) (ylo := (124 / 25)) (yhi := (127 / 25)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : y3 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y3 = (2634272482389281633 / 56339393268515873100) + (31560465172500 / 640948728879589) * e_12 + (4950 / 97381) * e_23 + (14900 / 292143) * e_34 + (737550 / 14704531) * e_56 + (3077058600 / 2143641233711) * e_67 + (910809345600 / 628086881477323) * e_72 + (108829190250 / 2143641233711) * e_61 + (639149481170640 / 640948728879589) * y1 + (182947778880959169 / 187797977561719577) * y2 + (29502 / 97381) * u4 + (48574 / 97381) * y4 + (29502 / 97381) * x5 + (7286994 / 14704531) * y5 + (17997654210228 / 628086881477323) * y7 := by dsimp only [e_12, e_23, e_34, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 20) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : u4 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u4 = (167679025743910997 / 4267066420060780050) + (1069773750 / 6581866369) * e_12 + (25 / 149) * e_23 + (50 / 297) * e_34 + (25 / 151) * e_56 + (104300 / 22012931) * e_67 + (30872800 / 6449788783) * e_72 + (3688875 / 22012931) * e_61 + (21664615320 / 6581866369) * y1 + (1847957362433931 / 574689080142866) * y2 + (97381 / 29502) * y3 + (163 / 99) * y4 + 1 * x5 + (247 / 151) * y5 + (610048614 / 6449788783) * y7 := by dsimp only [e_12, e_23, e_34, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 20) - u4 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y4 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y4 = (1874873650172999 / 43101681010714950) + (105907601250 / 1072844218147) * e_12 + (2475 / 24287) * e_23 + (50 / 489) * e_34 + (2475 / 24613) * e_56 + (10325700 / 3588107753) * e_67 + (3056407200 / 1051315571629) * e_72 + (365198625 / 3588107753) * e_61 + (2144796916680 / 1072844218147) * y1 + (182947778880959169 / 93674320063287158) * y2 + (97381 / 48574) * y3 + (99 / 163) * u4 + (99 / 163) * x5 + (24453 / 24613) * y5 + (60394812786 / 1051315571629) * y7 := by dsimp only [e_12, e_23, e_34, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 20) - y4 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : x5 ≤ (1 / 20) := by
    have h0 : (1 / 20) - x5 = (3040705917793 / 63852908951700) + (3087280000 / 638529089517) * e_12 + (25 / 151) * e_56 + (104300 / 22012931) * e_67 + (30872800 / 6449788783) * e_72 + (3688875 / 22012931) * e_61 + (602156608925 / 638529089517) * u1 + (11160365365 / 6449788783) * y1 + (36372480592 / 638529089517) * u2 + (247 / 151) * y5 + (610048614 / 6449788783) * y7 := by dsimp only [e_12, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 20) - x5 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r6_2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (2 / 25)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (1 / 25)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 50)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (7 / 50)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (2 / 25)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (2 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 25)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (2 / 25)) (h_dx7_lo : -(2 / 25) ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (3 / 50)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    dx6 ≤ (1 / 20) ∧ y6 ≤ (1 / 20) ∧ -(1 / 20) ≤ dx7 ∧ dx7 ≤ (1 / 20) := by
  set e_12 : ℝ := ((29 / 10) + (77 / 25)) * (3 + u1 - u2) + ((49 / 10) + 5) * (5 - y1 - y2) - (34 + (29 / 10) * (77 / 25) + (49 / 10) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (29 / 10)) (xhi := (77 / 25)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((143 / 50) + (31 / 10)) * (3 + u2 - u3) + ((243 / 50) + 5) * (5 - y2 - y3) - (34 + (143 / 50) * (31 / 10) + (243 / 50) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (143 / 50)) (xhi := (31 / 10)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((73 / 25) + (78 / 25)) * (3 - x5 + dx6) + ((122 / 25) + 5) * (5 - y5 - y6) - (34 + (73 / 25) * (78 / 25) + (122 / 25) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (73 / 25)) (xhi := (78 / 25)) (ylo := (122 / 25)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_67 : ℝ := ((14 / 5) + (78 / 25)) * (3 - dx6 + dx7) + ((243 / 50) + 5) * (5 - y6 - y7) - (34 + (14 / 5) * (78 / 25) + (243 / 50) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (14 / 5)) (xhi := (78 / 25)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((139 / 50) + (77 / 25)) * (3 - u2 - dx7) + ((247 / 50) + (253 / 50)) * (5 + y2 - y7) - (34 + (139 / 50) * (77 / 25) + (247 / 50) * (253 / 50))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (139 / 50)) (xhi := (77 / 25)) (ylo := (247 / 50)) (yhi := (253 / 50)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := ((14 / 5) + 3) * (3 - u1 - dx6) + ((124 / 25) + (127 / 25)) * (5 - y1 + y6) - (34 + (14 / 5) * 3 + (124 / 25) * (127 / 25))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := (14 / 5)) (xhi := 3) (ylo := (124 / 25)) (yhi := (127 / 25)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : dx6 ≤ (1 / 20) := by
    have h0 : (1 / 20) - dx6 = (28384674422709 / 629631798103100) + (3574250 / 43588519) * e_12 + (36971251250 / 6296317981031) * e_23 + (12550 / 145781) * e_67 + (3714800 / 42713833) * e_72 + (12325 / 145781) * e_61 + (72384232 / 43588519) * y1 + (6075969323581 / 6296317981031) * u2 + (220348657450 / 6296317981031) * u3 + (739425025 / 12771436067) * y3 + (73404699 / 42713833) * y7 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 20) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y6 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y6 = (2861484018000261 / 61598578747797700) + (491577782000 / 615985787477977) * e_12 + (95442888610000 / 1847957362433931) * e_23 + (94178744390000 / 1847957362433931) * e_56 + (13514013289250 / 263993908919133) * e_67 + (13652382026000 / 263993908919133) * e_72 + (506833644200 / 615985787477977) * e_61 + (9955229829568 / 615985787477977) * y1 + (568839616115600 / 1847957362433931) * u3 + (941066881694600 / 1847957362433931) * y3 + (568839616115600 / 1847957362433931) * x5 + (930485994573200 / 1847957362433931) * y5 + (89923997097335 / 87997969639711) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 20) - y6 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : -(1 / 20) ≤ dx7 := by
    have h0 : dx7 - -(1 / 20) = (17 / 370) + (25 / 148) * e_67 + 1 * dx6 + (493 / 296) * y6 + (493 / 296) * y7 := by dsimp only [e_67]; ring
    have h1 : 0 ≤ dx7 - -(1 / 20) := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : dx7 ≤ (1 / 20) := by
    have h0 : (1 / 20) - dx7 = (2706405253454153 / 61598578747797700) + (1622846778750 / 615985787477977) * e_12 + (105028603818750 / 615985787477977) * e_23 + (1653094583075 / 615985787477977) * e_56 + (6758386700 / 87997969639711) * e_67 + (15023545953750 / 87997969639711) * e_72 + (1673210989125 / 615985787477977) * e_61 + (32865221440440 / 615985787477977) * y1 + (625970478759750 / 615985787477977) * u3 + (1035582033652875 / 615985787477977) * y3 + (9984691281773 / 615985787477977) * x5 + (16332574480781 / 615985787477977) * y5 + (150302097230362 / 87997969639711) * y7 := by dsimp only [e_12, e_23, e_56, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 20) - dx7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p1_farkas_r6_3 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (2 / 25)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (1 / 25)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 50)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (7 / 50)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (2 / 25)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (2 / 25)) (h_dx7_lo : -(2 / 25) ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (3 / 50)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    y7 ≤ (1 / 20) := by
  set e_12 : ℝ := ((29 / 10) + (77 / 25)) * (3 + u1 - u2) + ((49 / 10) + 5) * (5 - y1 - y2) - (34 + (29 / 10) * (77 / 25) + (49 / 10) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (29 / 10)) (xhi := (77 / 25)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((143 / 50) + (31 / 10)) * (3 + u2 - u3) + ((243 / 50) + 5) * (5 - y2 - y3) - (34 + (143 / 50) * (31 / 10) + (243 / 50) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (143 / 50)) (xhi := (31 / 10)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_67 : ℝ := ((14 / 5) + (78 / 25)) * (3 - dx6 + dx7) + ((243 / 50) + 5) * (5 - y6 - y7) - (34 + (14 / 5) * (78 / 25) + (243 / 50) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (14 / 5)) (xhi := (78 / 25)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_72 : ℝ := ((139 / 50) + (77 / 25)) * (3 - u2 - dx7) + ((247 / 50) + (253 / 50)) * (5 + y2 - y7) - (34 + (139 / 50) * (77 / 25) + (247 / 50) * (253 / 50))
  have s_72 : 0 ≤ e_72 := circle_secant_nonneg (x := 3 - u2 - dx7) (y := 5 + y2 - y7) (xlo := (139 / 50)) (xhi := (77 / 25)) (ylo := (247 / 50)) (yhi := (253 / 50)) (by linarith only [h_u2_hi, h_dx7_hi]) (by linarith only [h_u2_lo, h_dx7_lo]) (by linarith only [h_y2_lo, h_y7_hi]) (by linarith only [h_y2_hi, h_y7_lo]) q72
  set e_61 : ℝ := ((14 / 5) + 3) * (3 - u1 - dx6) + ((124 / 25) + (127 / 25)) * (5 - y1 + y6) - (34 + (14 / 5) * 3 + (124 / 25) * (127 / 25))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 - y1 + y6) (xlo := (14 / 5)) (xhi := 3) (ylo := (124 / 25)) (yhi := (127 / 25)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_hi, h_y6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) q61
  have b_0 : y7 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y7 = (51004916845019 / 1082036646549300) + (1047255250 / 21948005001) * e_12 + (36971251250 / 10820366465493) * e_23 + (14650 / 292449) * e_67 + (14800 / 292449) * e_72 + (3611225 / 73404699) * e_61 + (21208579976 / 21948005001) * y1 + (6075969323581 / 10820366465493) * u2 + (220348657450 / 10820366465493) * u3 + (739425025 / 21948005001) * y3 + (42713833 / 73404699) * dx6 := by dsimp only [e_12, e_23, e_67, e_72, e_61]; ring
    have h1 : 0 ≤ (1 / 20) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact b_0

private lemma p1_farkas_r6 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (2 / 25)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (1 / 25)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 50)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (7 / 50)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (2 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 5)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (7 / 50)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (2 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 25)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (2 / 25)) (h_dx7_lo : -(2 / 25) ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (3 / 50)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    u1 ≤ (1 / 20) ∧ u2 ≤ (1 / 20) ∧ y2 ≤ (1 / 20) ∧ u3 ≤ (1 / 20) ∧ y3 ≤ (1 / 20) ∧ u4 ≤ (1 / 20) ∧ y4 ≤ (1 / 20) ∧ x5 ≤ (1 / 20) ∧ dx6 ≤ (1 / 20) ∧ y6 ≤ (1 / 20) ∧ -(1 / 20) ≤ dx7 ∧ dx7 ≤ (1 / 20) ∧ y7 ≤ (1 / 20) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p1_farkas_r6_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q56 q67 q72 q61
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p1_farkas_r6_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q34 q56 q67 q72 q61
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p1_farkas_r6_2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q56 q67 q72 q61
  have h_3_0 := p1_farkas_r6_3 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q67 q72 q61
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0⟩

private lemma p1_farkas_narrow {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ 1) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 2)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 2)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ 1) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ 2) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (h_dx7_lo : -1 ≤ dx7) (h_dx7_hi : dx7 ≤ 2) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ 2) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    0 ≤ u1 ∧ u1 ≤ (1 / 20) ∧ 0 ≤ y1 ∧ y1 ≤ (1 / 25) ∧ 0 ≤ u2 ∧ u2 ≤ (1 / 20) ∧ 0 ≤ y2 ∧ y2 ≤ (1 / 20) ∧ 0 ≤ u3 ∧ u3 ≤ (1 / 20) ∧ 0 ≤ y3 ∧ y3 ≤ (1 / 20) ∧ 0 ≤ u4 ∧ u4 ≤ (1 / 20) ∧ 0 ≤ y4 ∧ y4 ≤ (1 / 20) ∧ 0 ≤ x5 ∧ x5 ≤ (1 / 20) ∧ 0 ≤ y5 ∧ y5 ≤ (1 / 25) ∧ 0 ≤ dx6 ∧ dx6 ≤ (1 / 20) ∧ 0 ≤ y6 ∧ y6 ≤ (1 / 20) ∧ -(1 / 20) ≤ dx7 ∧ dx7 ≤ (1 / 20) ∧ 0 ≤ y7 ∧ y7 ≤ (1 / 20) := by
  obtain ⟨h_y1_hi, h_y4_hi, h_y6_hi, h_dx7_hi, h_y7_hi⟩ := p1_farkas_r1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q34 q56 q67 q72 q61
  obtain ⟨h_y1_hi, h_y2_hi, h_y3_hi, h_y4_hi, h_x5_hi, h_y5_hi, h_dx6_hi, h_y6_hi, h_dx7_hi, h_y7_hi⟩ := p1_farkas_r2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q34 q56 q67 q72 q61
  obtain ⟨h_y1_hi, h_u2_hi, h_y2_hi, h_u3_hi, h_y3_hi, h_y4_hi, h_x5_hi, h_y5_hi, h_dx6_hi, h_y6_hi, h_dx7_lo, h_dx7_hi, h_y7_hi⟩ := p1_farkas_r3 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q34 q56 q67 q72 q61
  obtain ⟨h_u1_hi, h_y1_hi, h_u2_hi, h_y2_hi, h_u3_hi, h_y3_hi, h_u4_hi, h_y4_hi, h_x5_hi, h_y5_hi, h_dx6_hi, h_y6_hi, h_dx7_lo, h_dx7_hi, h_y7_hi⟩ := p1_farkas_r4 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q34 q56 q67 q72 q61
  obtain ⟨h_u1_hi, h_y1_hi, h_u2_hi, h_y2_hi, h_u3_hi, h_y3_hi, h_u4_hi, h_y4_hi, h_x5_hi, h_y5_hi, h_dx6_hi, h_y6_hi, h_dx7_lo, h_dx7_hi, h_y7_hi⟩ := p1_farkas_r5 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q34 q56 q67 q72 q61
  obtain ⟨h_u1_hi, h_u2_hi, h_y2_hi, h_u3_hi, h_y3_hi, h_u4_hi, h_y4_hi, h_x5_hi, h_dx6_hi, h_y6_hi, h_dx7_lo, h_dx7_hi, h_y7_hi⟩ := p1_farkas_r6 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q23 q34 q56 q67 q72 q61
  exact ⟨h_u1_lo, h_u1_hi, h_y1_lo, h_y1_hi, h_u2_lo, h_u2_hi, h_y2_lo, h_y2_hi, h_u3_lo, h_u3_hi, h_y3_lo, h_y3_hi, h_u4_lo, h_u4_hi, h_y4_lo, h_y4_hi, h_x5_lo, h_x5_hi, h_y5_lo, h_y5_hi, h_dx6_lo, h_dx6_hi, h_y6_lo, h_y6_hi, h_dx7_lo, h_dx7_hi, h_y7_lo, h_y7_hi⟩

private lemma p1_farkas_contract_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ} {M : ℝ}
    (h_u1_0 : 0 ≤ u1) (h_y1_0 : 0 ≤ y1) (h_u2_0 : 0 ≤ u2) (h_y2_0 : 0 ≤ y2) (h_u3_0 : 0 ≤ u3) (h_y3_0 : 0 ≤ y3) (h_x5_0 : 0 ≤ x5) (h_y5_0 : 0 ≤ y5) (h_dx6_0 : 0 ≤ dx6) (h_y6_0 : 0 ≤ y6) (h_y7_0 : 0 ≤ y7) (b_u1 : u1 ≤ M) (b_y1 : y1 ≤ M) (b_u2 : u2 ≤ M) (b_y2 : y2 ≤ M) (b_u3 : u3 ≤ M) (b_y3 : y3 ≤ M) (b_x5 : x5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6 : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx7_lo : -M ≤ dx7) (b_dx7_hi : dx7 ≤ M) (b_y7 : y7 ≤ M) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    u1 ≤ 7 * M ^ 2 ∧ y1 ≤ 7 * M ^ 2 ∧ u2 ≤ 7 * M ^ 2 ∧ y2 ≤ 7 * M ^ 2 := by
  set e_l0 : ℝ := 6 * u1 - 10 * y1 - 6 * u2 - 10 * y2 + 8 * M ^ 2
  have l0 : 0 ≤ e_l0 := by nlinarith only [q12, h_u1_0, b_u1, h_y1_0, b_y1, h_u2_0, b_u2, h_y2_0, b_y2]
  set e_l1 : ℝ := 6 * u2 - 10 * y2 - 6 * u3 - 10 * y3 + 8 * M ^ 2
  have l1 : 0 ≤ e_l1 := by nlinarith only [q23, h_u2_0, b_u2, h_y2_0, b_y2, h_u3_0, b_u3, h_y3_0, b_y3]
  set e_l3 : ℝ := - 6 * x5 - 10 * y5 + 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l3 : 0 ≤ e_l3 := by nlinarith only [q56, h_x5_0, b_x5, h_y5_0, b_y5, h_dx6_0, b_dx6, h_y6_0, b_y6]
  set e_l4 : ℝ := - 6 * dx6 - 10 * y6 + 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l4 : 0 ≤ e_l4 := by nlinarith only [q67, h_dx6_0, b_dx6, h_y6_0, b_y6, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l5 : ℝ := - 6 * u2 + 10 * y2 - 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q72, h_u2_0, b_u2, h_y2_0, b_y2, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l6 : ℝ := - 6 * u1 - 10 * y1 - 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l6 : 0 ≤ e_l6 := by nlinarith only [q61, h_u1_0, b_u1, h_y1_0, b_y1, h_dx6_0, b_dx6, h_y6_0, b_y6]
  have c_0 : u1 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - u1 = (13 / 3) * M ^ 2 + (1 / 6) * e_l3 + (1 / 6) * e_l6 + (5 / 3) * y1 + 1 * x5 + (5 / 3) * y5 := by dsimp only [e_l3, e_l6]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - u1 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : y1 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - y1 = (29 / 5) * M ^ 2 + (1 / 20) * e_l0 + (1 / 20) * e_l3 + (1 / 20) * e_l6 + (3 / 10) * u2 + (1 / 2) * y2 + (3 / 10) * x5 + (1 / 2) * y5 := by dsimp only [e_l0, e_l3, e_l6]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - y1 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : u2 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - u2 = (13 / 3) * M ^ 2 + (1 / 12) * e_l0 + (1 / 12) * e_l4 + (1 / 12) * e_l5 + (1 / 12) * e_l6 + (5 / 3) * y1 + 1 * dx6 + (5 / 3) * y7 := by dsimp only [e_l0, e_l4, e_l5, e_l6]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - u2 := by rw [h0]; positivity
    linarith only [h1]
  have c_3 : y2 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - y2 = (27 / 5) * M ^ 2 + (1 / 20) * e_l0 + (1 / 20) * e_l1 + (1 / 20) * e_l3 + (1 / 20) * e_l6 + 1 * y1 + (3 / 10) * u3 + (1 / 2) * y3 + (3 / 10) * x5 + (1 / 2) * y5 := by dsimp only [e_l0, e_l1, e_l3, e_l6]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - y2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2, c_3⟩

private lemma p1_farkas_contract_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ} {M : ℝ}
    (h_u1_0 : 0 ≤ u1) (h_y1_0 : 0 ≤ y1) (h_u2_0 : 0 ≤ u2) (h_y2_0 : 0 ≤ y2) (h_u3_0 : 0 ≤ u3) (h_y3_0 : 0 ≤ y3) (h_u4_0 : 0 ≤ u4) (h_y4_0 : 0 ≤ y4) (h_dx6_0 : 0 ≤ dx6) (h_y6_0 : 0 ≤ y6) (h_y7_0 : 0 ≤ y7) (b_u1 : u1 ≤ M) (b_y1 : y1 ≤ M) (b_u2 : u2 ≤ M) (b_y2 : y2 ≤ M) (b_u3 : u3 ≤ M) (b_y3 : y3 ≤ M) (b_u4 : u4 ≤ M) (b_y4 : y4 ≤ M) (b_dx6 : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx7_lo : -M ≤ dx7) (b_dx7_hi : dx7 ≤ M) (b_y7 : y7 ≤ M) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    u3 ≤ 7 * M ^ 2 ∧ y3 ≤ 7 * M ^ 2 ∧ u4 ≤ 7 * M ^ 2 ∧ y4 ≤ 7 * M ^ 2 := by
  set e_l0 : ℝ := 6 * u1 - 10 * y1 - 6 * u2 - 10 * y2 + 8 * M ^ 2
  have l0 : 0 ≤ e_l0 := by nlinarith only [q12, h_u1_0, b_u1, h_y1_0, b_y1, h_u2_0, b_u2, h_y2_0, b_y2]
  set e_l1 : ℝ := 6 * u2 - 10 * y2 - 6 * u3 - 10 * y3 + 8 * M ^ 2
  have l1 : 0 ≤ e_l1 := by nlinarith only [q23, h_u2_0, b_u2, h_y2_0, b_y2, h_u3_0, b_u3, h_y3_0, b_y3]
  set e_l2 : ℝ := 6 * u3 - 10 * y3 - 6 * u4 - 10 * y4 + 8 * M ^ 2
  have l2 : 0 ≤ e_l2 := by nlinarith only [q34, h_u3_0, b_u3, h_y3_0, b_y3, h_u4_0, b_u4, h_y4_0, b_y4]
  set e_l4 : ℝ := - 6 * dx6 - 10 * y6 + 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l4 : 0 ≤ e_l4 := by nlinarith only [q67, h_dx6_0, b_dx6, h_y6_0, b_y6, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l5 : ℝ := - 6 * u2 + 10 * y2 - 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q72, h_u2_0, b_u2, h_y2_0, b_y2, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l6 : ℝ := - 6 * u1 - 10 * y1 - 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l6 : 0 ≤ e_l6 := by nlinarith only [q61, h_u1_0, b_u1, h_y1_0, b_y1, h_dx6_0, b_dx6, h_y6_0, b_y6]
  have c_0 : u3 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - u3 = 3 * M ^ 2 + (1 / 12) * e_l0 + (1 / 6) * e_l1 + (1 / 12) * e_l4 + (1 / 12) * e_l5 + (1 / 12) * e_l6 + (5 / 3) * y1 + (5 / 3) * y2 + (5 / 3) * y3 + 1 * dx6 + (5 / 3) * y7 := by dsimp only [e_l0, e_l1, e_l4, e_l5, e_l6]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - u3 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : y3 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - y3 = (27 / 5) * M ^ 2 + (1 / 40) * e_l0 + (1 / 20) * e_l1 + (1 / 20) * e_l2 + (1 / 40) * e_l4 + (1 / 40) * e_l5 + (1 / 40) * e_l6 + (1 / 2) * y1 + (1 / 2) * y2 + (3 / 10) * u4 + (1 / 2) * y4 + (3 / 10) * dx6 + (1 / 2) * y7 := by dsimp only [e_l0, e_l1, e_l2, e_l4, e_l5, e_l6]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - y3 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : u4 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - u4 = (5 / 3) * M ^ 2 + (1 / 12) * e_l0 + (1 / 6) * e_l1 + (1 / 6) * e_l2 + (1 / 12) * e_l4 + (1 / 12) * e_l5 + (1 / 12) * e_l6 + (5 / 3) * y1 + (5 / 3) * y2 + (10 / 3) * y3 + (5 / 3) * y4 + 1 * dx6 + (5 / 3) * y7 := by dsimp only [e_l0, e_l1, e_l2, e_l4, e_l5, e_l6]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - u4 := by rw [h0]; positivity
    linarith only [h1]
  have c_3 : y4 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - y4 = (19 / 5) * M ^ 2 + (1 / 20) * e_l0 + (1 / 10) * e_l1 + (1 / 10) * e_l2 + (1 / 20) * e_l4 + (1 / 20) * e_l5 + (1 / 20) * e_l6 + 1 * y1 + 1 * y2 + 2 * y3 + (3 / 5) * u4 + (3 / 5) * dx6 + 1 * y7 := by dsimp only [e_l0, e_l1, e_l2, e_l4, e_l5, e_l6]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - y4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2, c_3⟩

private lemma p1_farkas_contract_2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ} {M : ℝ}
    (h_u1_0 : 0 ≤ u1) (h_y1_0 : 0 ≤ y1) (h_u2_0 : 0 ≤ u2) (h_y2_0 : 0 ≤ y2) (h_u3_0 : 0 ≤ u3) (h_y3_0 : 0 ≤ y3) (h_x5_0 : 0 ≤ x5) (h_y5_0 : 0 ≤ y5) (h_dx6_0 : 0 ≤ dx6) (h_y6_0 : 0 ≤ y6) (h_y7_0 : 0 ≤ y7) (b_u1 : u1 ≤ M) (b_y1 : y1 ≤ M) (b_u2 : u2 ≤ M) (b_y2 : y2 ≤ M) (b_u3 : u3 ≤ M) (b_y3 : y3 ≤ M) (b_x5 : x5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6 : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx7_lo : -M ≤ dx7) (b_dx7_hi : dx7 ≤ M) (b_y7 : y7 ≤ M) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    x5 ≤ 7 * M ^ 2 ∧ y5 ≤ 7 * M ^ 2 ∧ dx6 ≤ 7 * M ^ 2 ∧ y6 ≤ 7 * M ^ 2 := by
  set e_l1 : ℝ := 6 * u2 - 10 * y2 - 6 * u3 - 10 * y3 + 8 * M ^ 2
  have l1 : 0 ≤ e_l1 := by nlinarith only [q23, h_u2_0, b_u2, h_y2_0, b_y2, h_u3_0, b_u3, h_y3_0, b_y3]
  set e_l3 : ℝ := - 6 * x5 - 10 * y5 + 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l3 : 0 ≤ e_l3 := by nlinarith only [q56, h_x5_0, b_x5, h_y5_0, b_y5, h_dx6_0, b_dx6, h_y6_0, b_y6]
  set e_l4 : ℝ := - 6 * dx6 - 10 * y6 + 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l4 : 0 ≤ e_l4 := by nlinarith only [q67, h_dx6_0, b_dx6, h_y6_0, b_y6, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l5 : ℝ := - 6 * u2 + 10 * y2 - 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q72, h_u2_0, b_u2, h_y2_0, b_y2, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l6 : ℝ := - 6 * u1 - 10 * y1 - 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l6 : 0 ≤ e_l6 := by nlinarith only [q61, h_u1_0, b_u1, h_y1_0, b_y1, h_dx6_0, b_dx6, h_y6_0, b_y6]
  have c_0 : x5 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - x5 = (13 / 3) * M ^ 2 + (1 / 6) * e_l3 + (1 / 6) * e_l6 + 1 * u1 + (5 / 3) * y1 + (5 / 3) * y5 := by dsimp only [e_l3, e_l6]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - x5 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : y5 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - y5 = (27 / 5) * M ^ 2 + (1 / 10) * e_l3 + (1 / 10) * e_l6 + (3 / 5) * u1 + 1 * y1 + (3 / 5) * x5 := by dsimp only [e_l3, e_l6]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - y5 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : dx6 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - dx6 = (13 / 3) * M ^ 2 + (1 / 12) * e_l1 + (1 / 12) * e_l4 + (1 / 12) * e_l5 + (1 / 12) * e_l6 + (1 / 2) * u1 + (5 / 6) * y1 + (1 / 2) * u3 + (5 / 6) * y3 + (5 / 3) * y7 := by dsimp only [e_l1, e_l4, e_l5, e_l6]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have c_3 : y6 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - y6 = (27 / 5) * M ^ 2 + (1 / 20) * e_l1 + (1 / 20) * e_l3 + (1 / 20) * e_l4 + (1 / 20) * e_l5 + (3 / 10) * u3 + (1 / 2) * y3 + (3 / 10) * x5 + (1 / 2) * y5 + 1 * y7 := by dsimp only [e_l1, e_l3, e_l4, e_l5]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - y6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2, c_3⟩

private lemma p1_farkas_contract_3 {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ} {M : ℝ}
    (h_u2_0 : 0 ≤ u2) (h_y2_0 : 0 ≤ y2) (h_u3_0 : 0 ≤ u3) (h_y3_0 : 0 ≤ y3) (h_dx6_0 : 0 ≤ dx6) (h_y6_0 : 0 ≤ y6) (h_y7_0 : 0 ≤ y7) (b_u2 : u2 ≤ M) (b_y2 : y2 ≤ M) (b_u3 : u3 ≤ M) (b_y3 : y3 ≤ M) (b_dx6 : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx7_lo : -M ≤ dx7) (b_dx7_hi : dx7 ≤ M) (b_y7 : y7 ≤ M) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) :
    dx7 ≤ 7 * M ^ 2 ∧ -(7 * M ^ 2) ≤ dx7 ∧ y7 ≤ 7 * M ^ 2 := by
  set e_l1 : ℝ := 6 * u2 - 10 * y2 - 6 * u3 - 10 * y3 + 8 * M ^ 2
  have l1 : 0 ≤ e_l1 := by nlinarith only [q23, h_u2_0, b_u2, h_y2_0, b_y2, h_u3_0, b_u3, h_y3_0, b_y3]
  set e_l4 : ℝ := - 6 * dx6 - 10 * y6 + 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l4 : 0 ≤ e_l4 := by nlinarith only [q67, h_dx6_0, b_dx6, h_y6_0, b_y6, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l5 : ℝ := - 6 * u2 + 10 * y2 - 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q72, h_u2_0, b_u2, h_y2_0, b_y2, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  have c_0 : dx7 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - dx7 = (13 / 3) * M ^ 2 + (1 / 6) * e_l1 + (1 / 6) * e_l5 + 1 * u3 + (5 / 3) * y3 + (5 / 3) * y7 := by dsimp only [e_l1, e_l5]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - dx7 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : -(7 * M ^ 2) ≤ dx7 := by
    have h0 : dx7 + 7 * M ^ 2 = (17 / 3) * M ^ 2 + (1 / 6) * e_l4 + 1 * dx6 + (5 / 3) * y6 + (5 / 3) * y7 := by dsimp only [e_l4]; ring
    have h1 : 0 ≤ dx7 + 7 * M ^ 2 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : y7 ≤ 7 * M ^ 2 := by
    have h0 : 7 * M ^ 2 - y7 = (29 / 5) * M ^ 2 + (1 / 20) * e_l1 + (1 / 20) * e_l4 + (1 / 20) * e_l5 + (3 / 10) * u3 + (1 / 2) * y3 + (3 / 10) * dx6 + (1 / 2) * y6 := by dsimp only [e_l1, e_l4, e_l5]; ring
    have h1 : 0 ≤ 7 * M ^ 2 - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2⟩

private lemma p1_farkas_contract {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ} {M : ℝ}
    (h_u1_0 : 0 ≤ u1) (h_y1_0 : 0 ≤ y1) (h_u2_0 : 0 ≤ u2) (h_y2_0 : 0 ≤ y2) (h_u3_0 : 0 ≤ u3) (h_y3_0 : 0 ≤ y3) (h_u4_0 : 0 ≤ u4) (h_y4_0 : 0 ≤ y4) (h_x5_0 : 0 ≤ x5) (h_y5_0 : 0 ≤ y5) (h_dx6_0 : 0 ≤ dx6) (h_y6_0 : 0 ≤ y6) (h_y7_0 : 0 ≤ y7) (b_u1 : u1 ≤ M) (b_y1 : y1 ≤ M) (b_u2 : u2 ≤ M) (b_y2 : y2 ≤ M) (b_u3 : u3 ≤ M) (b_y3 : y3 ≤ M) (b_u4 : u4 ≤ M) (b_y4 : y4 ≤ M) (b_x5 : x5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6 : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx7_lo : -M ≤ dx7) (b_dx7_hi : dx7 ≤ M) (b_y7 : y7 ≤ M) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q72 : 34 ≤ (3 - u2 - dx7) ^ 2 + (5 + y2 - y7) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 - y1 + y6) ^ 2) :
    u1 ≤ 7 * M ^ 2 ∧ y1 ≤ 7 * M ^ 2 ∧ u2 ≤ 7 * M ^ 2 ∧ y2 ≤ 7 * M ^ 2 ∧ u3 ≤ 7 * M ^ 2 ∧ y3 ≤ 7 * M ^ 2 ∧ u4 ≤ 7 * M ^ 2 ∧ y4 ≤ 7 * M ^ 2 ∧ x5 ≤ 7 * M ^ 2 ∧ y5 ≤ 7 * M ^ 2 ∧ dx6 ≤ 7 * M ^ 2 ∧ y6 ≤ 7 * M ^ 2 ∧ dx7 ≤ 7 * M ^ 2 ∧ -(7 * M ^ 2) ≤ dx7 ∧ y7 ≤ 7 * M ^ 2 := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p1_farkas_contract_0 h_u1_0 h_y1_0 h_u2_0 h_y2_0 h_u3_0 h_y3_0 h_x5_0 h_y5_0 h_dx6_0 h_y6_0 h_y7_0 b_u1 b_y1 b_u2 b_y2 b_u3 b_y3 b_x5 b_y5 b_dx6 b_y6 b_dx7_lo b_dx7_hi b_y7 q12 q23 q56 q67 q72 q61
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p1_farkas_contract_1 h_u1_0 h_y1_0 h_u2_0 h_y2_0 h_u3_0 h_y3_0 h_u4_0 h_y4_0 h_dx6_0 h_y6_0 h_y7_0 b_u1 b_y1 b_u2 b_y2 b_u3 b_y3 b_u4 b_y4 b_dx6 b_y6 b_dx7_lo b_dx7_hi b_y7 q12 q23 q34 q67 q72 q61
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p1_farkas_contract_2 h_u1_0 h_y1_0 h_u2_0 h_y2_0 h_u3_0 h_y3_0 h_x5_0 h_y5_0 h_dx6_0 h_y6_0 h_y7_0 b_u1 b_y1 b_u2 b_y2 b_u3 b_y3 b_x5 b_y5 b_dx6 b_y6 b_dx7_lo b_dx7_hi b_y7 q23 q56 q67 q72 q61
  obtain ⟨h_3_0, h_3_1, h_3_2⟩ := p1_farkas_contract_3 h_u2_0 h_y2_0 h_u3_0 h_y3_0 h_dx6_0 h_y6_0 h_y7_0 b_u2 b_y2 b_u3 b_y3 b_dx6 b_y6 b_dx7_lo b_dx7_hi b_y7 q23 q67 q72
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0, h_3_1, h_3_2⟩

private lemma p2a_farkas_r1_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ 1) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 2)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 2)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ 2) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    y1 ≤ (17 / 20) ∧ u2 ≤ (7 / 10) ∧ y2 ≤ (3 / 10) ∧ u3 ≤ (17 / 20) := by
  set e_12 : ℝ := (2 + 4) * (3 + u1 - u2) + ((7 / 2) + 5) * (5 - y1 - y2) - (34 + 2 * 4 + (7 / 2) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := 2) (xhi := 4) (ylo := (7 / 2)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := (2 + 4) * (3 + u2 - u3) + (4 + 5) * (5 - y2 - y3) - (34 + 2 * 4 + 4 * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := 2) (xhi := 4) (ylo := 4) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := (1 + 5) * (3 - x5 + dx6) + (1 + 5) * (5 - y5 - y6) - (34 + 1 * 5 + 1 * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := 1) (xhi := 5) (ylo := 1) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := (0 + 3) * (3 - u1 - dx6) + (3 + 6) * (5 + y1 - y6) - (34 + 0 * 3 + 3 * 6)
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := 0) (xhi := 3) (ylo := 3) (yhi := 6) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := (3 + 6) * (6 - u1 - x5) + (0 + 3) * (y1 + y5) - (34 + 3 * 6 + 0 * 3)
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := 3) (xhi := 6) (ylo := 0) (yhi := 3) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have d_u1_hi : 0 ≤ 1 - u1 := sub_nonneg.mpr h_u1_hi
  have b_0 : y1 ≤ (17 / 20) := by
    have h0 : (17 / 20) - y1 = (9 / 340) + (2 / 17) * e_12 + (12 / 17) * (1 - u1) + (12 / 17) * u2 + 1 * y2 := by dsimp only [e_12]; ring
    have h1 : 0 ≤ (17 / 20) - y1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : u2 ≤ (7 / 10) := by
    have h0 : (7 / 10) - u2 = (1 / 30) + (1 / 6) * e_12 + (1 / 24) * e_56 + (1 / 12) * e_61 + (1 / 12) * e_51 + (5 / 12) * y1 + (17 / 12) * y2 + 1 * x5 + 1 * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (7 / 10) - u2 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y2 ≤ (3 / 10) := by
    have h0 : (3 / 10) - y2 = (1 / 70) + (2 / 35) * e_12 + (2 / 35) * e_23 + (1 / 70) * e_56 + (1 / 35) * e_61 + (1 / 35) * e_51 + (1 / 7) * y1 + (12 / 35) * u3 + (18 / 35) * y3 + (12 / 35) * x5 + (12 / 35) * y6 := by dsimp only [e_12, e_23, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (3 / 10) - y2 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : u3 ≤ (17 / 20) := by
    have h0 : (17 / 20) - u3 = (1 / 60) + (1 / 6) * e_12 + (1 / 6) * e_23 + (1 / 24) * e_56 + (1 / 12) * e_61 + (1 / 12) * e_51 + (5 / 12) * y1 + (35 / 12) * y2 + (3 / 2) * y3 + 1 * x5 + 1 * y6 := by dsimp only [e_12, e_23, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (17 / 20) - u3 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2a_farkas_r1_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ 1) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 2)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 2)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ 1) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ 2) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    y3 ≤ (7 / 20) ∧ y4 ≤ (3 / 4) ∧ x5 ≤ (13 / 20) ∧ y6 ≤ (1 / 2) := by
  set e_12 : ℝ := (2 + 4) * (3 + u1 - u2) + ((7 / 2) + 5) * (5 - y1 - y2) - (34 + 2 * 4 + (7 / 2) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := 2) (xhi := 4) (ylo := (7 / 2)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := (2 + 4) * (3 + u2 - u3) + (4 + 5) * (5 - y2 - y3) - (34 + 2 * 4 + 4 * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := 2) (xhi := 4) (ylo := 4) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := (2 + 4) * (3 + u3 - u4) + ((7 / 2) + 5) * (5 - y3 - y4) - (34 + 2 * 4 + (7 / 2) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := 2) (xhi := 4) (ylo := (7 / 2)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_56 : ℝ := (1 + 5) * (3 - x5 + dx6) + (1 + 5) * (5 - y5 - y6) - (34 + 1 * 5 + 1 * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := 1) (xhi := 5) (ylo := 1) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := (0 + 3) * (3 - u1 - dx6) + (3 + 6) * (5 + y1 - y6) - (34 + 0 * 3 + 3 * 6)
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := 0) (xhi := 3) (ylo := 3) (yhi := 6) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := (3 + 6) * (6 - u1 - x5) + (0 + 3) * (y1 + y5) - (34 + 3 * 6 + 0 * 3)
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := 3) (xhi := 6) (ylo := 0) (yhi := 3) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have b_0 : y3 ≤ (7 / 20) := by
    have h0 : (7 / 20) - y3 = (1 / 140) + (2 / 35) * e_12 + (2 / 35) * e_23 + (2 / 35) * e_34 + (1 / 70) * e_56 + (1 / 35) * e_61 + (1 / 35) * e_51 + (1 / 7) * y1 + 1 * y2 + (12 / 35) * u4 + (17 / 35) * y4 + (12 / 35) * x5 + (12 / 35) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (7 / 20) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y4 ≤ (3 / 4) := by
    have h0 : (3 / 4) - y4 = (3 / 68) + (2 / 17) * e_12 + (2 / 17) * e_23 + (2 / 17) * e_34 + (1 / 34) * e_56 + (1 / 17) * e_61 + (1 / 17) * e_51 + (5 / 17) * y1 + (35 / 17) * y2 + (35 / 17) * y3 + (12 / 17) * u4 + (12 / 17) * x5 + (12 / 17) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (3 / 4) - y4 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : x5 ≤ (13 / 20) := by
    have h0 : (13 / 20) - x5 = (11 / 340) + (2 / 17) * e_12 + (1 / 24) * e_56 + (1 / 12) * e_61 + (1 / 12) * e_51 + (5 / 17) * u1 + (12 / 17) * u2 + 1 * y2 + 1 * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (13 / 20) - x5 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y6 ≤ (1 / 2) := by
    have h0 : (1 / 2) - y6 = (1 / 204) + (2 / 17) * e_12 + (19 / 816) * e_56 + (13 / 136) * e_61 + (19 / 408) * e_51 + (12 / 17) * u2 + 1 * y2 + (19 / 34) * x5 + (5 / 34) * dx6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 2) - y6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2a_farkas_r1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ 1) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 2)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 2)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ 1) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ 2) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    y1 ≤ (17 / 20) ∧ u2 ≤ (7 / 10) ∧ y2 ≤ (3 / 10) ∧ u3 ≤ (17 / 20) ∧ y3 ≤ (7 / 20) ∧ y4 ≤ (3 / 4) ∧ x5 ≤ (13 / 20) ∧ y6 ≤ (1 / 2) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p2a_farkas_r1_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q56 q61 q51
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p2a_farkas_r1_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q34 q56 q61 q51
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3⟩

private lemma p2a_farkas_r2_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (17 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (7 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 10)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (17 / 20)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 20)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (13 / 20)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 2)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    u1 ≤ (37 / 40) ∧ y1 ≤ (3 / 4) ∧ u2 ≤ (13 / 40) ∧ y2 ≤ (3 / 20) := by
  set e_12 : ℝ := ((23 / 10) + 4) * (3 + u1 - u2) + ((77 / 20) + 5) * (5 - y1 - y2) - (34 + (23 / 10) * 4 + (77 / 20) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (23 / 10)) (xhi := 4) (ylo := (77 / 20)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((43 / 20) + (37 / 10)) * (3 + u2 - u3) + ((87 / 20) + 5) * (5 - y2 - y3) - (34 + (43 / 20) * (37 / 10) + (87 / 20) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (43 / 20)) (xhi := (37 / 10)) (ylo := (87 / 20)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((47 / 20) + 5) * (3 - x5 + dx6) + ((5 / 2) + 5) * (5 - y5 - y6) - (34 + (47 / 20) * 5 + (5 / 2) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (47 / 20)) (xhi := 5) (ylo := (5 / 2)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := (0 + 3) * (3 - u1 - dx6) + ((9 / 2) + (117 / 20)) * (5 + y1 - y6) - (34 + 0 * 3 + (9 / 2) * (117 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := 0) (xhi := 3) (ylo := (9 / 2)) (yhi := (117 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := ((87 / 20) + 6) * (6 - u1 - x5) + (0 + (57 / 20)) * (y1 + y5) - (34 + (87 / 20) * 6 + 0 * (57 / 20))
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := (87 / 20)) (xhi := 6) (ylo := 0) (yhi := (57 / 20)) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have b_0 : u1 ≤ (37 / 40) := by
    have h0 : (37 / 40) - u1 = (1378331 / 100412520) + (190 / 573) * e_12 + (224200 / 2510313) * e_56 + (549290 / 2510313) * e_61 + (590000 / 2510313) * e_51 + (399 / 191) * u2 + (1121 / 382) * y2 + (590 / 191) * x5 + (1121 / 382) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (37 / 40) - u1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y1 ≤ (3 / 4) := by
    have h0 : (3 / 4) - y1 = (222925 / 10041252) + (200 / 573) * e_12 + (53200 / 836771) * e_56 + (130340 / 836771) * e_61 + (140000 / 836771) * e_51 + (420 / 191) * u2 + (590 / 191) * y2 + (420 / 191) * x5 + (399 / 191) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (3 / 4) - y1 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u2 ≤ (13 / 40) := by
    have h0 : (13 / 40) - u2 = (151787 / 18400200) + (10 / 63) * e_12 + (32642 / 1380015) * e_56 + (10910 / 92001) * e_61 + (17180 / 276003) * e_51 + (59 / 42) * y2 + (859 / 1050) * x5 + (191 / 1050) * dx6 + (59 / 42) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (13 / 40) - u2 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y2 ≤ (3 / 20) := by
    have h0 : (3 / 20) - y2 = (1766291 / 165770300) + (260 / 4919) * e_12 + (280 / 4919) * e_23 + (65284 / 8288515) * e_56 + (65460 / 1657703) * e_61 + (34360 / 1657703) * e_51 + (1638 / 4919) * u3 + (2618 / 4919) * y3 + (33501 / 122975) * x5 + (7449 / 122975) * dx6 + (2301 / 4919) * y6 := by dsimp only [e_12, e_23, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (3 / 20) - y2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2a_farkas_r2_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (17 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (7 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 10)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (17 / 20)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 4)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (13 / 20)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 2)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    u3 ≤ (17 / 40) ∧ y3 ≤ (1 / 5) ∧ u4 ≤ (23 / 40) ∧ y4 ≤ (3 / 8) := by
  set e_12 : ℝ := ((23 / 10) + 4) * (3 + u1 - u2) + ((77 / 20) + 5) * (5 - y1 - y2) - (34 + (23 / 10) * 4 + (77 / 20) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (23 / 10)) (xhi := 4) (ylo := (77 / 20)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((43 / 20) + (37 / 10)) * (3 + u2 - u3) + ((87 / 20) + 5) * (5 - y2 - y3) - (34 + (43 / 20) * (37 / 10) + (87 / 20) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (43 / 20)) (xhi := (37 / 10)) (ylo := (87 / 20)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := (2 + (77 / 20)) * (3 + u3 - u4) + ((39 / 10) + 5) * (5 - y3 - y4) - (34 + 2 * (77 / 20) + (39 / 10) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := 2) (xhi := (77 / 20)) (ylo := (39 / 10)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_56 : ℝ := ((47 / 20) + 5) * (3 - x5 + dx6) + ((5 / 2) + 5) * (5 - y5 - y6) - (34 + (47 / 20) * 5 + (5 / 2) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (47 / 20)) (xhi := 5) (ylo := (5 / 2)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := (0 + 3) * (3 - u1 - dx6) + ((9 / 2) + (117 / 20)) * (5 + y1 - y6) - (34 + 0 * 3 + (9 / 2) * (117 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := 0) (xhi := 3) (ylo := (9 / 2)) (yhi := (117 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := ((87 / 20) + 6) * (6 - u1 - x5) + (0 + (57 / 20)) * (y1 + y5) - (34 + (87 / 20) * 6 + 0 * (57 / 20))
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := (87 / 20)) (xhi := 6) (ylo := 0) (yhi := (57 / 20)) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have b_0 : u3 ≤ (17 / 40) := by
    have h0 : (17 / 40) - u3 = (361001 / 55200600) + (10 / 63) * e_12 + (20 / 117) * e_23 + (32642 / 1380015) * e_56 + (10910 / 92001) * e_61 + (17180 / 276003) * e_51 + (4919 / 1638) * y2 + (187 / 117) * y3 + (859 / 1050) * x5 + (191 / 1050) * dx6 + (59 / 42) * y6 := by dsimp only [e_12, e_23, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (17 / 40) - u3 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y3 ≤ (1 / 5) := by
    have h0 : (1 / 5) - y3 = (1660773 / 86103500) + (26 / 511) * e_12 + (4 / 73) * e_23 + (4 / 73) * e_34 + (32642 / 4305175) * e_56 + (6546 / 172207) * e_61 + (3436 / 172207) * e_51 + (4919 / 5110) * y2 + (117 / 365) * u4 + (178 / 365) * y4 + (33501 / 127750) * x5 + (7449 / 127750) * dx6 + (2301 / 5110) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 5) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u4 ≤ (23 / 40) := by
    have h0 : (23 / 40) - u4 = (620491 / 55200600) + (10 / 63) * e_12 + (20 / 117) * e_23 + (20 / 117) * e_34 + (32642 / 1380015) * e_56 + (10910 / 92001) * e_61 + (17180 / 276003) * e_51 + (4919 / 1638) * y2 + (365 / 117) * y3 + (178 / 117) * y4 + (859 / 1050) * x5 + (191 / 1050) * dx6 + (59 / 42) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (23 / 40) - u4 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y4 ≤ (3 / 8) := by
    have h0 : (3 / 8) - y4 = (93199 / 20995100) + (65 / 623) * e_12 + (10 / 89) * e_23 + (10 / 89) * e_34 + (16321 / 1049755) * e_56 + (16365 / 209951) * e_61 + (8590 / 209951) * e_51 + (4919 / 2492) * y2 + (365 / 178) * y3 + (117 / 178) * u4 + (33501 / 62300) * x5 + (7449 / 62300) * dx6 + (2301 / 2492) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (3 / 8) - y4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2a_farkas_r2_2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (17 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (7 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 10)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (13 / 20)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 2)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    x5 ≤ (3 / 10) ∧ y5 ≤ (19 / 10) ∧ dx6 ≤ (7 / 4) ∧ y6 ≤ (9 / 40) := by
  set e_12 : ℝ := ((23 / 10) + 4) * (3 + u1 - u2) + ((77 / 20) + 5) * (5 - y1 - y2) - (34 + (23 / 10) * 4 + (77 / 20) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (23 / 10)) (xhi := 4) (ylo := (77 / 20)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_56 : ℝ := ((47 / 20) + 5) * (3 - x5 + dx6) + ((5 / 2) + 5) * (5 - y5 - y6) - (34 + (47 / 20) * 5 + (5 / 2) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (47 / 20)) (xhi := 5) (ylo := (5 / 2)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := (0 + 3) * (3 - u1 - dx6) + ((9 / 2) + (117 / 20)) * (5 + y1 - y6) - (34 + 0 * 3 + (9 / 2) * (117 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := 0) (xhi := 3) (ylo := (9 / 2)) (yhi := (117 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := ((87 / 20) + 6) * (6 - u1 - x5) + (0 + (57 / 20)) * (y1 + y5) - (34 + (87 / 20) * 6 + 0 * (57 / 20))
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := (87 / 20)) (xhi := 6) (ylo := 0) (yhi := (57 / 20)) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have b_0 : x5 ≤ (3 / 10) := by
    have h0 : (3 / 10) - x5 = (154919 / 31017480) + (19 / 177) * e_12 + (380 / 13143) * e_56 + (931 / 13143) * e_61 + (1000 / 13143) * e_51 + (191 / 590) * u1 + (399 / 590) * u2 + (19 / 20) * y2 + (19 / 20) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (3 / 10) - x5 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y5 ≤ (19 / 10) := by
    have h0 : (19 / 10) - y5 = (1013789 / 50206260) + (490 / 573) * e_12 + (218200 / 836771) * e_56 + (534590 / 836771) * e_61 + (841820 / 2510313) * e_51 + (1029 / 191) * u2 + (2891 / 382) * y2 + (1029 / 191) * x5 + (3273 / 382) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (19 / 10) - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx6 ≤ (7 / 4) := by
    have h0 : (7 / 4) - dx6 = (29119 / 3347084) + (500 / 573) * e_12 + (326420 / 2510313) * e_56 + (545500 / 836771) * e_61 + (859000 / 2510313) * e_51 + (1050 / 191) * u2 + (1475 / 191) * y2 + (859 / 191) * x5 + (1475 / 191) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (7 / 4) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y6 ≤ (9 / 40) := by
    have h0 : (9 / 40) - y6 = (9640931 / 1720681560) + (980 / 9819) * e_12 + (400 / 13143) * e_56 + (980 / 13143) * e_61 + (1683640 / 43017039) * e_51 + (686 / 1091) * u2 + (2891 / 3273) * y2 + (686 / 1091) * x5 + (382 / 3273) * y5 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (9 / 40) - y6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2a_farkas_r2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (17 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (7 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 10)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (17 / 20)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 4)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (13 / 20)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 2)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    u1 ≤ (37 / 40) ∧ y1 ≤ (3 / 4) ∧ u2 ≤ (13 / 40) ∧ y2 ≤ (3 / 20) ∧ u3 ≤ (17 / 40) ∧ y3 ≤ (1 / 5) ∧ u4 ≤ (23 / 40) ∧ y4 ≤ (3 / 8) ∧ x5 ≤ (3 / 10) ∧ y5 ≤ (19 / 10) ∧ dx6 ≤ (7 / 4) ∧ y6 ≤ (9 / 40) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p2a_farkas_r2_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q56 q61 q51
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p2a_farkas_r2_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q34 q56 q61 q51
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p2a_farkas_r2_2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q56 q61 q51
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3⟩

private lemma p2a_farkas_r3_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (37 / 40)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 4)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (13 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 20)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (17 / 40)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 5)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (3 / 10)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (19 / 10)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (7 / 4)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (9 / 40)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    u1 ≤ (19 / 40) ∧ y1 ≤ (2 / 5) ∧ u2 ≤ (1 / 5) ∧ y2 ≤ (3 / 40) := by
  set e_12 : ℝ := ((107 / 40) + (157 / 40)) * (3 + u1 - u2) + ((41 / 10) + 5) * (5 - y1 - y2) - (34 + (107 / 40) * (157 / 40) + (41 / 10) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (107 / 40)) (xhi := (157 / 40)) (ylo := (41 / 10)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((103 / 40) + (133 / 40)) * (3 + u2 - u3) + ((93 / 20) + 5) * (5 - y2 - y3) - (34 + (103 / 40) * (133 / 40) + (93 / 20) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (103 / 40)) (xhi := (133 / 40)) (ylo := (93 / 20)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((27 / 10) + (19 / 4)) * (3 - x5 + dx6) + ((23 / 8) + 5) * (5 - y5 - y6) - (34 + (27 / 10) * (19 / 4) + (23 / 8) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (27 / 10)) (xhi := (19 / 4)) (ylo := (23 / 8)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((13 / 40) + 3) * (3 - u1 - dx6) + ((191 / 40) + (23 / 4)) * (5 + y1 - y6) - (34 + (13 / 40) * 3 + (191 / 40) * (23 / 4))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (13 / 40)) (xhi := 3) (ylo := (191 / 40)) (yhi := (23 / 4)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := ((191 / 40) + 6) * (6 - u1 - x5) + (0 + (53 / 20)) * (y1 + y5) - (34 + (191 / 40) * 6 + 0 * (53 / 20))
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := (191 / 40)) (xhi := 6) (ylo := 0) (yhi := (53 / 20)) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have b_0 : u1 ≤ (19 / 40) := by
    have h0 : (19 / 40) - u1 = (104012709 / 68373741680) + (1060 / 5107) * e_12 + (51316720 / 854671771) * e_56 + (114980320 / 854671771) * e_61 + (152497800 / 854671771) * e_51 + (6996 / 5107) * u2 + (9646 / 5107) * y2 + (12103 / 5107) * x5 + (9646 / 5107) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (19 / 40) - u1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y1 ≤ (2 / 5) := by
    have h0 : (2 / 5) - y1 = (644411751 / 27349496672) + (1330 / 5107) * e_12 + (37218720 / 854671771) * e_56 + (83392320 / 854671771) * e_61 + (110602800 / 854671771) * e_51 + (8778 / 5107) * u2 + (12103 / 5107) * y2 + (8778 / 5107) * x5 + (6996 / 5107) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (2 / 5) - y1 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u2 ≤ (1 / 5) := by
    have h0 : (1 / 5) - u2 = (59025293 / 5301743040) + (5 / 33) * e_12 + (6649592 / 347926887) * e_56 + (644500 / 5522649) * e_61 + (313660 / 5522649) * e_51 + (91 / 66) * y2 + (15683 / 20790) * x5 + (5107 / 20790) * dx6 + (91 / 66) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 5) - u2 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y2 ≤ (3 / 40) := by
    have h0 : (3 / 40) - y2 = (863382869 / 188581393344) + (295 / 5869) * e_12 + (330 / 5869) * e_23 + (392325928 / 61878269691) * e_56 + (38025500 / 982194757) * e_61 + (18505940 / 982194757) * e_51 + (1947 / 5869) * u3 + (6369 / 11738) * y3 + (925297 / 3697470) * x5 + (301313 / 3697470) * dx6 + (5369 / 11738) * y6 := by dsimp only [e_12, e_23, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (3 / 40) - y2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2a_farkas_r3_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (37 / 40)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 4)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (13 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 20)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (17 / 40)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 5)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (23 / 40)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 8)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (3 / 10)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (19 / 10)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (7 / 4)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (9 / 40)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    u3 ≤ (9 / 40) ∧ y3 ≤ (1 / 10) ∧ u4 ≤ (11 / 40) ∧ y4 ≤ (7 / 40) := by
  set e_12 : ℝ := ((107 / 40) + (157 / 40)) * (3 + u1 - u2) + ((41 / 10) + 5) * (5 - y1 - y2) - (34 + (107 / 40) * (157 / 40) + (41 / 10) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (107 / 40)) (xhi := (157 / 40)) (ylo := (41 / 10)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((103 / 40) + (133 / 40)) * (3 + u2 - u3) + ((93 / 20) + 5) * (5 - y2 - y3) - (34 + (103 / 40) * (133 / 40) + (93 / 20) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (103 / 40)) (xhi := (133 / 40)) (ylo := (93 / 20)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := ((97 / 40) + (137 / 40)) * (3 + u3 - u4) + ((177 / 40) + 5) * (5 - y3 - y4) - (34 + (97 / 40) * (137 / 40) + (177 / 40) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := (97 / 40)) (xhi := (137 / 40)) (ylo := (177 / 40)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_56 : ℝ := ((27 / 10) + (19 / 4)) * (3 - x5 + dx6) + ((23 / 8) + 5) * (5 - y5 - y6) - (34 + (27 / 10) * (19 / 4) + (23 / 8) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (27 / 10)) (xhi := (19 / 4)) (ylo := (23 / 8)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((13 / 40) + 3) * (3 - u1 - dx6) + ((191 / 40) + (23 / 4)) * (5 + y1 - y6) - (34 + (13 / 40) * 3 + (191 / 40) * (23 / 4))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (13 / 40)) (xhi := 3) (ylo := (191 / 40)) (yhi := (23 / 4)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := ((191 / 40) + 6) * (6 - u1 - x5) + (0 + (53 / 20)) * (y1 + y5) - (34 + (191 / 40) * 6 + 0 * (53 / 20))
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := (191 / 40)) (xhi := 6) (ylo := 0) (yhi := (53 / 20)) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have b_0 : u3 ≤ (9 / 40) := by
    have h0 : (9 / 40) - u3 = (3979530697 / 312802839360) + (5 / 33) * e_12 + (10 / 59) * e_23 + (6649592 / 347926887) * e_56 + (644500 / 5522649) * e_61 + (313660 / 5522649) * e_51 + (5869 / 1947) * y2 + (193 / 118) * y3 + (15683 / 20790) * x5 + (5107 / 20790) * dx6 + (91 / 66) * y6 := by dsimp only [e_12, e_23, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (9 / 40) - u3 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y3 ≤ (1 / 10) := by
    have h0 : (1 / 10) - y3 = (287168107697 / 13202518334720) + (885 / 18964) * e_12 + (45 / 862) * e_23 + (295 / 5603) * e_34 + (98081482 / 16661832033) * e_56 + (28519125 / 793420573) * e_61 + (13879455 / 793420573) * e_51 + (17607 / 18964) * y2 + (531 / 1724) * u4 + (1711 / 3448) * y4 + (925297 / 3982440) * x5 + (301313 / 3982440) * dx6 + (16107 / 37928) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 10) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u4 ≤ (11 / 40) := by
    have h0 : (11 / 40) - u4 = (28395474979 / 1355478970560) + (5 / 33) * e_12 + (10 / 59) * e_23 + (20 / 117) * e_34 + (6649592 / 347926887) * e_56 + (644500 / 5522649) * e_61 + (313660 / 5522649) * e_51 + (5869 / 1947) * y2 + (1724 / 531) * y3 + (29 / 18) * y4 + (15683 / 20790) * x5 + (5107 / 20790) * dx6 + (91 / 66) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (11 / 40) - u4 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y4 ≤ (7 / 40) := by
    have h0 : (7 / 40) - y4 = (113425570157 / 6551481691040) + (30 / 319) * e_12 + (180 / 1711) * e_23 + (40 / 377) * e_34 + (13299184 / 1121097747) * e_56 + (3867000 / 53385607) * e_61 + (1881960 / 53385607) * e_51 + (35214 / 18821) * y2 + (3448 / 1711) * y3 + (18 / 29) * u4 + (15683 / 33495) * x5 + (5107 / 33495) * dx6 + (273 / 319) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (7 / 40) - y4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2a_farkas_r3_2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (37 / 40)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 4)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (13 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 20)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (3 / 10)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (19 / 10)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (7 / 4)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (9 / 40)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    x5 ≤ (1 / 5) ∧ y5 ≤ (4 / 5) ∧ dx6 ≤ (31 / 40) ∧ y6 ≤ (3 / 20) := by
  set e_12 : ℝ := ((107 / 40) + (157 / 40)) * (3 + u1 - u2) + ((41 / 10) + 5) * (5 - y1 - y2) - (34 + (107 / 40) * (157 / 40) + (41 / 10) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (107 / 40)) (xhi := (157 / 40)) (ylo := (41 / 10)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_56 : ℝ := ((27 / 10) + (19 / 4)) * (3 - x5 + dx6) + ((23 / 8) + 5) * (5 - y5 - y6) - (34 + (27 / 10) * (19 / 4) + (23 / 8) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (27 / 10)) (xhi := (19 / 4)) (ylo := (23 / 8)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((13 / 40) + 3) * (3 - u1 - dx6) + ((191 / 40) + (23 / 4)) * (5 + y1 - y6) - (34 + (13 / 40) * 3 + (191 / 40) * (23 / 4))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (13 / 40)) (xhi := 3) (ylo := (191 / 40)) (yhi := (23 / 4)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := ((191 / 40) + 6) * (6 - u1 - x5) + (0 + (53 / 20)) * (y1 + y5) - (34 + (191 / 40) * 6 + 0 * (53 / 20))
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := (191 / 40)) (xhi := 6) (ylo := 0) (yhi := (53 / 20)) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have b_0 : x5 ≤ (1 / 5) := by
    have h0 : (1 / 5) - x5 = (523987 / 2492890288) + (1060 / 12103) * e_12 + (4240 / 167353) * e_56 + (1263520 / 22257949) * e_61 + (12600 / 167353) * e_51 + (5107 / 12103) * u1 + (6996 / 12103) * u2 + (106 / 133) * y2 + (106 / 133) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 5) - x5 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y5 ≤ (4 / 5) := by
    have h0 : (4 / 5) - y5 = (408352587 / 68373741680) + (2980 / 5107) * e_12 + (171437000 / 854671771) * e_56 + (384122000 / 854671771) * e_61 + (186941360 / 854671771) * e_51 + (19668 / 5107) * u2 + (27118 / 5107) * y2 + (19668 / 5107) * x5 + (32225 / 5107) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (4 / 5) - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx6 ≤ (31 / 40) := by
    have h0 : (31 / 40) - dx6 = (840351529 / 136747483360) + (3150 / 5107) * e_12 + (66495920 / 854671771) * e_56 + (406035000 / 854671771) * e_61 + (197605800 / 854671771) * e_51 + (20790 / 5107) * u2 + (28665 / 5107) * y2 + (15683 / 5107) * x5 + (28665 / 5107) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (31 / 40) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y6 ≤ (3 / 20) := by
    have h0 : (3 / 20) - y6 = (10424764343 / 431436034000) + (596 / 6445) * e_12 + (5320 / 167353) * e_56 + (11920 / 167353) * e_61 + (37388272 / 1078590085) * e_51 + (19668 / 32225) * u2 + (27118 / 32225) * y2 + (19668 / 32225) * x5 + (5107 / 32225) * y5 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (3 / 20) - y6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2a_farkas_r3 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (37 / 40)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 4)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (13 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 20)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (17 / 40)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 5)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (23 / 40)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 8)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (3 / 10)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (19 / 10)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (7 / 4)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (9 / 40)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    u1 ≤ (19 / 40) ∧ y1 ≤ (2 / 5) ∧ u2 ≤ (1 / 5) ∧ y2 ≤ (3 / 40) ∧ u3 ≤ (9 / 40) ∧ y3 ≤ (1 / 10) ∧ u4 ≤ (11 / 40) ∧ y4 ≤ (7 / 40) ∧ x5 ≤ (1 / 5) ∧ y5 ≤ (4 / 5) ∧ dx6 ≤ (31 / 40) ∧ y6 ≤ (3 / 20) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p2a_farkas_r3_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q56 q61 q51
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p2a_farkas_r3_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q34 q56 q61 q51
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p2a_farkas_r3_2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q56 q61 q51
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3⟩

private lemma p2a_farkas_r4_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (19 / 40)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (2 / 5)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 5)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 40)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (9 / 40)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 10)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 5)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (4 / 5)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (31 / 40)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (3 / 20)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    u1 ≤ (1 / 4) ∧ y1 ≤ (3 / 20) ∧ u2 ≤ (1 / 10) ∧ y2 ≤ (1 / 20) := by
  set e_12 : ℝ := ((14 / 5) + (139 / 40)) * (3 + u1 - u2) + ((181 / 40) + 5) * (5 - y1 - y2) - (34 + (14 / 5) * (139 / 40) + (181 / 40) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (14 / 5)) (xhi := (139 / 40)) (ylo := (181 / 40)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((111 / 40) + (16 / 5)) * (3 + u2 - u3) + ((193 / 40) + 5) * (5 - y2 - y3) - (34 + (111 / 40) * (16 / 5) + (193 / 40) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (111 / 40)) (xhi := (16 / 5)) (ylo := (193 / 40)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((14 / 5) + (151 / 40)) * (3 - x5 + dx6) + ((81 / 20) + 5) * (5 - y5 - y6) - (34 + (14 / 5) * (151 / 40) + (81 / 20) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (14 / 5)) (xhi := (151 / 40)) (ylo := (81 / 20)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((7 / 4) + 3) * (3 - u1 - dx6) + ((97 / 20) + (27 / 5)) * (5 + y1 - y6) - (34 + (7 / 4) * 3 + (97 / 20) * (27 / 5))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (7 / 4)) (xhi := 3) (ylo := (97 / 20)) (yhi := (27 / 5)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := ((213 / 40) + 6) * (6 - u1 - x5) + (0 + (6 / 5)) * (y1 + y5) - (34 + (213 / 40) * 6 + 0 * (6 / 5))
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := (213 / 40)) (xhi := 6) (ylo := 0) (yhi := (6 / 5)) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have b_0 : u1 ≤ (1 / 4) := by
    have h0 : (1 / 4) - u1 = (837559069 / 17761667700) + (320 / 10057) * e_12 + (772160 / 59205559) * e_56 + (1068832 / 59205559) * e_61 + (17470120 / 177616677) * e_51 + (2008 / 10057) * u2 + (3048 / 10057) * y2 + (12065 / 10057) * x5 + (3048 / 10057) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 4) - u1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y1 ≤ (3 / 20) := by
    have h0 : (3 / 20) - y1 = (340690157 / 53285003100) + (3800 / 30171) * e_12 + (1526080 / 177616677) * e_56 + (2112416 / 177616677) * e_61 + (34527560 / 532850031) * e_51 + (23845 / 30171) * u2 + (12065 / 10057) * y2 + (23845 / 30171) * x5 + (2008 / 10057) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (3 / 20) - y1 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u2 ≤ (1 / 10) := by
    have h0 : (1 / 10) - u2 = (23524687 / 1146224130) + (40 / 251) * e_12 + (139520 / 38207471) * e_56 + (30580 / 211091) * e_61 + (17440 / 633273) * e_51 + (381 / 251) * y2 + (15260 / 45431) * x5 + (30171 / 45431) * dx6 + (381 / 251) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 10) - u2 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y2 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y2 = (3895876453 / 173259768852) + (4780 / 94851) * e_12 + (5020 / 94851) * e_23 + (16672640 / 14438314071) * e_56 + (3654310 / 79769691) * e_61 + (2084080 / 239309073) * e_51 + (59989 / 189702) * u3 + (32881 / 63234) * y3 + (1823570 / 17168031) * x5 + (2403623 / 11445354) * dx6 + (30353 / 63234) * y6 := by dsimp only [e_12, e_23, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 20) - y2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2a_farkas_r4_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (19 / 40)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (2 / 5)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 5)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 40)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (9 / 40)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 10)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (11 / 40)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (7 / 40)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 5)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (4 / 5)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (31 / 40)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (3 / 20)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    u3 ≤ (1 / 10) ∧ y3 ≤ (1 / 20) ∧ u4 ≤ (1 / 10) ∧ y4 ≤ (1 / 10) := by
  set e_12 : ℝ := ((14 / 5) + (139 / 40)) * (3 + u1 - u2) + ((181 / 40) + 5) * (5 - y1 - y2) - (34 + (14 / 5) * (139 / 40) + (181 / 40) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (14 / 5)) (xhi := (139 / 40)) (ylo := (181 / 40)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((111 / 40) + (16 / 5)) * (3 + u2 - u3) + ((193 / 40) + 5) * (5 - y2 - y3) - (34 + (111 / 40) * (16 / 5) + (193 / 40) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (111 / 40)) (xhi := (16 / 5)) (ylo := (193 / 40)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := ((109 / 40) + (129 / 40)) * (3 + u3 - u4) + ((189 / 40) + 5) * (5 - y3 - y4) - (34 + (109 / 40) * (129 / 40) + (189 / 40) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := (109 / 40)) (xhi := (129 / 40)) (ylo := (189 / 40)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_56 : ℝ := ((14 / 5) + (151 / 40)) * (3 - x5 + dx6) + ((81 / 20) + 5) * (5 - y5 - y6) - (34 + (14 / 5) * (151 / 40) + (81 / 20) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (14 / 5)) (xhi := (151 / 40)) (ylo := (81 / 20)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((7 / 4) + 3) * (3 - u1 - dx6) + ((97 / 20) + (27 / 5)) * (5 + y1 - y6) - (34 + (7 / 4) * 3 + (97 / 20) * (27 / 5))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (7 / 4)) (xhi := 3) (ylo := (97 / 20)) (yhi := (27 / 5)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := ((213 / 40) + 6) * (6 - u1 - x5) + (0 + (6 / 5)) * (y1 + y5) - (34 + (213 / 40) * 6 + 0 * (6 / 5))
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := (213 / 40)) (xhi := 6) (ylo := 0) (yhi := (6 / 5)) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have b_0 : u3 ≤ (1 / 10) := by
    have h0 : (1 / 10) - u3 = (3559196759 / 273947567070) + (40 / 251) * e_12 + (40 / 239) * e_23 + (139520 / 38207471) * e_56 + (30580 / 211091) * e_61 + (17440 / 633273) * e_51 + (189702 / 59989) * y2 + (393 / 239) * y3 + (15260 / 45431) * x5 + (30171 / 45431) * dx6 + (381 / 251) * y6 := by dsimp only [e_12, e_23, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 10) - u3 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y3 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y3 = (17351772288641 / 855106125462600) + (455056 / 9362551) * e_12 + (1904 / 37301) * e_23 + (1912 / 37301) * e_34 + (1587235328 / 1425176875771) * e_56 + (31626392 / 715809581) * e_61 + (198404416 / 23621716173) * e_51 + (45149076 / 46812755) * y2 + (56882 / 186505) * u4 + (92971 / 186505) * y4 + (173603864 / 1694621731) * x5 + (1716186822 / 8473108655) * dx6 + (21672042 / 46812755) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 20) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u4 ≤ (1 / 10) := by
    have h0 : (1 / 10) - u4 = (135254880115 / 52159616770128) + (40 / 251) * e_12 + (40 / 239) * e_23 + (20 / 119) * e_34 + (139520 / 38207471) * e_56 + (30580 / 211091) * e_61 + (17440 / 633273) * e_51 + (189702 / 59989) * y2 + (186505 / 56882) * y3 + (389 / 238) * y4 + (15260 / 45431) * x5 + (30171 / 45431) * dx6 + (381 / 251) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 10) - u4 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y4 ≤ (1 / 10) := by
    have h0 : (1 / 10) - y4 = (17222707451603 / 426262414360920) + (9520 / 97639) * e_12 + (9520 / 92971) * e_23 + (40 / 389) * e_34 + (33205760 / 14862706219) * e_56 + (7278040 / 82114399) * e_61 + (4150720 / 246343197) * e_51 + (45149076 / 23335721) * y2 + (186505 / 92971) * y3 + (238 / 389) * u4 + (3631880 / 17672659) * x5 + (7180698 / 17672659) * dx6 + (90678 / 97639) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 10) - y4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2a_farkas_r4_2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (19 / 40)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (2 / 5)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 5)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 40)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 5)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (4 / 5)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (31 / 40)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (3 / 20)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    x5 ≤ (1 / 10) ∧ y5 ≤ (3 / 20) ∧ dx6 ≤ (3 / 20) ∧ y6 ≤ (1 / 20) := by
  set e_12 : ℝ := ((14 / 5) + (139 / 40)) * (3 + u1 - u2) + ((181 / 40) + 5) * (5 - y1 - y2) - (34 + (14 / 5) * (139 / 40) + (181 / 40) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (14 / 5)) (xhi := (139 / 40)) (ylo := (181 / 40)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_56 : ℝ := ((14 / 5) + (151 / 40)) * (3 - x5 + dx6) + ((81 / 20) + 5) * (5 - y5 - y6) - (34 + (14 / 5) * (151 / 40) + (81 / 20) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (14 / 5)) (xhi := (151 / 40)) (ylo := (81 / 20)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((7 / 4) + 3) * (3 - u1 - dx6) + ((97 / 20) + (27 / 5)) * (5 + y1 - y6) - (34 + (7 / 4) * 3 + (97 / 20) * (27 / 5))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (7 / 4)) (xhi := 3) (ylo := (97 / 20)) (yhi := (27 / 5)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := ((213 / 40) + 6) * (6 - u1 - x5) + (0 + (6 / 5)) * (y1 + y5) - (34 + (213 / 40) * 6 + 0 * (6 / 5))
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := (213 / 40)) (xhi := 6) (ylo := 0) (yhi := (6 / 5)) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have b_0 : x5 ≤ (1 / 10) := by
    have h0 : (1 / 10) - x5 = (1621507 / 333101598) + (40 / 251) * e_12 + (5810200 / 55516933) * e_56 + (30580 / 211091) * e_61 + (17440 / 633273) * e_51 + 1 * u2 + (381 / 251) * y2 + (60342 / 66013) * y5 + (160545 / 66013) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 10) - x5 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y5 ≤ (3 / 20) := by
    have h0 : (3 / 20) - y5 = (13984207 / 304485732) + (5260 / 30171) * e_12 + (2905100 / 25373811) * e_56 + (4021270 / 25373811) * e_61 + (2293360 / 76121433) * e_51 + (66013 / 60342) * u2 + (33401 / 20114) * y2 + (66013 / 60342) * x5 + (53515 / 20114) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (3 / 20) - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx6 ≤ (3 / 20) := by
    have h0 : (3 / 20) - dx6 = (46168847 / 1522428660) + (7240 / 30171) * e_12 + (139520 / 25373811) * e_56 + (5534980 / 25373811) * e_61 + (3156640 / 76121433) * e_51 + (45431 / 30171) * u2 + (22987 / 10057) * y2 + (15260 / 30171) * x5 + (22987 / 10057) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (3 / 20) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y6 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y6 = (12595501 / 1157300100) + (2104 / 32109) * e_12 + (760 / 17661) * e_56 + (1052 / 17661) * e_61 + (917344 / 81011007) * e_51 + (66013 / 160545) * u2 + (33401 / 53515) * y2 + (66013 / 160545) * x5 + (20114 / 53515) * y5 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 20) - y6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2a_farkas_r4 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (19 / 40)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (2 / 5)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 5)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 40)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (9 / 40)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 10)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (11 / 40)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (7 / 40)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 5)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (4 / 5)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (31 / 40)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (3 / 20)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    u1 ≤ (1 / 4) ∧ y1 ≤ (3 / 20) ∧ u2 ≤ (1 / 10) ∧ y2 ≤ (1 / 20) ∧ u3 ≤ (1 / 10) ∧ y3 ≤ (1 / 20) ∧ u4 ≤ (1 / 10) ∧ y4 ≤ (1 / 10) ∧ x5 ≤ (1 / 10) ∧ y5 ≤ (3 / 20) ∧ dx6 ≤ (3 / 20) ∧ y6 ≤ (1 / 20) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p2a_farkas_r4_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q56 q61 q51
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p2a_farkas_r4_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q34 q56 q61 q51
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p2a_farkas_r4_2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q56 q61 q51
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3⟩

private lemma p2a_farkas_narrow {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ 1) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ 1) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ 1) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 2)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ 1) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 2)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ 1) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ 1) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ 2) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ 2) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    0 ≤ u1 ∧ u1 ≤ (1 / 4) ∧ 0 ≤ y1 ∧ y1 ≤ (3 / 20) ∧ 0 ≤ u2 ∧ u2 ≤ (1 / 10) ∧ 0 ≤ y2 ∧ y2 ≤ (1 / 20) ∧ 0 ≤ u3 ∧ u3 ≤ (1 / 10) ∧ 0 ≤ y3 ∧ y3 ≤ (1 / 20) ∧ 0 ≤ u4 ∧ u4 ≤ (1 / 10) ∧ 0 ≤ y4 ∧ y4 ≤ (1 / 10) ∧ 0 ≤ x5 ∧ x5 ≤ (1 / 10) ∧ 0 ≤ y5 ∧ y5 ≤ (3 / 20) ∧ 0 ≤ dx6 ∧ dx6 ≤ (3 / 20) ∧ 0 ≤ y6 ∧ y6 ≤ (1 / 20) := by
  obtain ⟨h_y1_hi, h_u2_hi, h_y2_hi, h_u3_hi, h_y3_hi, h_y4_hi, h_x5_hi, h_y6_hi⟩ := p2a_farkas_r1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q34 q56 q61 q51
  obtain ⟨h_u1_hi, h_y1_hi, h_u2_hi, h_y2_hi, h_u3_hi, h_y3_hi, h_u4_hi, h_y4_hi, h_x5_hi, h_y5_hi, h_dx6_hi, h_y6_hi⟩ := p2a_farkas_r2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q34 q56 q61 q51
  obtain ⟨h_u1_hi, h_y1_hi, h_u2_hi, h_y2_hi, h_u3_hi, h_y3_hi, h_u4_hi, h_y4_hi, h_x5_hi, h_y5_hi, h_dx6_hi, h_y6_hi⟩ := p2a_farkas_r3 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q34 q56 q61 q51
  obtain ⟨h_u1_hi, h_y1_hi, h_u2_hi, h_y2_hi, h_u3_hi, h_y3_hi, h_u4_hi, h_y4_hi, h_x5_hi, h_y5_hi, h_dx6_hi, h_y6_hi⟩ := p2a_farkas_r4 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q34 q56 q61 q51
  exact ⟨h_u1_lo, h_u1_hi, h_y1_lo, h_y1_hi, h_u2_lo, h_u2_hi, h_y2_lo, h_y2_hi, h_u3_lo, h_u3_hi, h_y3_lo, h_y3_hi, h_u4_lo, h_u4_hi, h_y4_lo, h_y4_hi, h_x5_lo, h_x5_hi, h_y5_lo, h_y5_hi, h_dx6_lo, h_dx6_hi, h_y6_lo, h_y6_hi⟩

private lemma p2b_farkas_r1_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 4)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 20)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (1 / 10)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 10)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (1 / 10)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 10)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (3 / 20)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 20)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 20)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    u1 ≤ (1 / 5) ∧ u2 ≤ (1 / 20) ∧ u3 ≤ (1 / 20) ∧ u4 ≤ (1 / 20) := by
  set e_12 : ℝ := ((29 / 10) + (13 / 4)) * (3 + u1 - u2) + ((24 / 5) + 5) * (5 - y1 - y2) - (34 + (29 / 10) * (13 / 4) + (24 / 5) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (29 / 10)) (xhi := (13 / 4)) (ylo := (24 / 5)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((29 / 10) + (31 / 10)) * (3 + u2 - u3) + ((49 / 10) + 5) * (5 - y2 - y3) - (34 + (29 / 10) * (31 / 10) + (49 / 10) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (29 / 10)) (xhi := (31 / 10)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := ((29 / 10) + (31 / 10)) * (3 + u3 - u4) + ((97 / 20) + 5) * (5 - y3 - y4) - (34 + (29 / 10) * (31 / 10) + (97 / 20) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := (29 / 10)) (xhi := (31 / 10)) (ylo := (97 / 20)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_56 : ℝ := ((29 / 10) + (63 / 20)) * (3 - x5 + dx6) + ((24 / 5) + 5) * (5 - y5 - y6) - (34 + (29 / 10) * (63 / 20) + (24 / 5) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (29 / 10)) (xhi := (63 / 20)) (ylo := (24 / 5)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((13 / 5) + 3) * (3 - u1 - dx6) + ((99 / 20) + (103 / 20)) * (5 + y1 - y6) - (34 + (13 / 5) * 3 + (99 / 20) * (103 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (13 / 5)) (xhi := 3) (ylo := (99 / 20)) (yhi := (103 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := ((113 / 20) + 6) * (6 - u1 - x5) + (0 + (3 / 10)) * (y1 + y5) - (34 + (113 / 20) * 6 + 0 * (3 / 10))
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := (113 / 20)) (xhi := 6) (ylo := 0) (yhi := (3 / 10)) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have b_0 : u1 ≤ (1 / 5) := by
    have h0 : (1 / 5) - u1 = (30670929 / 1230252895) + (60 / 10607) * e_12 + (658560 / 246050579) * e_56 + (711480 / 246050579) * e_61 + (21512960 / 246050579) * e_51 + (369 / 10607) * u2 + (588 / 10607) * y2 + (10976 / 10607) * x5 + (588 / 10607) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 5) - u1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : u2 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u2 = (22801337 / 932055460) + (20 / 123) * e_12 + (14470 / 46602773) * e_56 + (449300 / 2853231) * e_61 + (28940 / 2853231) * e_51 + (196 / 123) * y2 + (1447 / 12054) * x5 + (10607 / 12054) * dx6 + (196 / 123) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 20) - u2 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u3 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u3 = (637437337 / 27961663800) + (20 / 123) * e_12 + (1 / 6) * e_23 + (14470 / 46602773) * e_56 + (449300 / 2853231) * e_61 + (28940 / 2853231) * e_51 + (7979 / 2460) * y2 + (33 / 20) * y3 + (1447 / 12054) * x5 + (10607 / 12054) * dx6 + (196 / 123) * y6 := by dsimp only [e_12, e_23, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 20) - u3 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : u4 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u4 = (147708641 / 6990415950) + (20 / 123) * e_12 + (1 / 6) * e_23 + (1 / 6) * e_34 + (14470 / 46602773) * e_56 + (449300 / 2853231) * e_61 + (28940 / 2853231) * e_51 + (7979 / 2460) * y2 + (79 / 24) * y3 + (197 / 120) * y4 + (1447 / 12054) * x5 + (10607 / 12054) * dx6 + (196 / 123) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 20) - u4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2b_farkas_r1_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 4)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 20)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (1 / 10)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 10)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (1 / 10)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 10)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (3 / 20)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 20)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 20)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) :
    y4 ≤ (1 / 20) ∧ x5 ≤ (1 / 20) ∧ y5 ≤ (1 / 20) ∧ dx6 ≤ (1 / 20) := by
  set e_12 : ℝ := ((29 / 10) + (13 / 4)) * (3 + u1 - u2) + ((24 / 5) + 5) * (5 - y1 - y2) - (34 + (29 / 10) * (13 / 4) + (24 / 5) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (29 / 10)) (xhi := (13 / 4)) (ylo := (24 / 5)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((29 / 10) + (31 / 10)) * (3 + u2 - u3) + ((49 / 10) + 5) * (5 - y2 - y3) - (34 + (29 / 10) * (31 / 10) + (49 / 10) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (29 / 10)) (xhi := (31 / 10)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := ((29 / 10) + (31 / 10)) * (3 + u3 - u4) + ((97 / 20) + 5) * (5 - y3 - y4) - (34 + (29 / 10) * (31 / 10) + (97 / 20) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := (29 / 10)) (xhi := (31 / 10)) (ylo := (97 / 20)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_56 : ℝ := ((29 / 10) + (63 / 20)) * (3 - x5 + dx6) + ((24 / 5) + 5) * (5 - y5 - y6) - (34 + (29 / 10) * (63 / 20) + (24 / 5) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (29 / 10)) (xhi := (63 / 20)) (ylo := (24 / 5)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((13 / 5) + 3) * (3 - u1 - dx6) + ((99 / 20) + (103 / 20)) * (5 + y1 - y6) - (34 + (13 / 5) * 3 + (99 / 20) * (103 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (13 / 5)) (xhi := 3) (ylo := (99 / 20)) (yhi := (103 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := ((113 / 20) + 6) * (6 - u1 - x5) + (0 + (3 / 10)) * (y1 + y5) - (34 + (113 / 20) * 6 + 0 * (3 / 10))
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := (113 / 20)) (xhi := 6) (ylo := 0) (yhi := (3 / 10)) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  have b_0 : y4 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y4 = (5951751777 / 183614925620) + (800 / 8077) * e_12 + (20 / 197) * e_23 + (20 / 197) * e_34 + (1736400 / 9180746281) * e_56 + (17972000 / 187362169) * e_61 + (1157600 / 187362169) * e_51 + (15958 / 8077) * y2 + (395 / 197) * y3 + (120 / 197) * u4 + (28940 / 395773) * x5 + (212140 / 395773) * dx6 + (7840 / 8077) * y6 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 20) - y4 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : x5 ≤ (1 / 20) := by
    have h0 : (1 / 20) - x5 = (25641951 / 1150803170) + (20 / 123) * e_12 + (50321600 / 345240951) * e_56 + (449300 / 2853231) * e_61 + (28940 / 2853231) * e_51 + 1 * u2 + (196 / 123) * y2 + (21214 / 14883) * y5 + (44930 / 14883) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 20) - x5 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y5 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y5 = (300711913 / 9842023160) + (1210 / 10607) * e_12 + (25160800 / 246050579) * e_56 + (27182650 / 246050579) * e_61 + (1750870 / 246050579) * e_51 + (14883 / 21214) * u2 + (11858 / 10607) * y2 + (14883 / 21214) * x5 + (22465 / 10607) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 20) - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : dx6 ≤ (1 / 20) := by
    have h0 : (1 / 20) - dx6 = (103241963 / 4921011580) + (1960 / 10607) * e_12 + (86820 / 246050579) * e_56 + (44031400 / 246050579) * e_61 + (2836120 / 246050579) * e_51 + (12054 / 10607) * u2 + (19208 / 10607) * y2 + (1447 / 10607) * x5 + (19208 / 10607) * y6 := by dsimp only [e_12, e_56, e_61, e_51]; ring
    have h1 : 0 ≤ (1 / 20) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2b_farkas_r1_2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 4)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 20)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 10)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (3 / 20)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 20)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 20)) (h_dx0_lo : -(3 / 2) ≤ dx0) (h_dx0_hi : dx0 ≤ 2) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ 2) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    -(3 / 5) ≤ dx0 ∧ dx0 ≤ (13 / 20) ∧ y0 ≤ (9 / 20) := by
  set e_12 : ℝ := ((29 / 10) + (13 / 4)) * (3 + u1 - u2) + ((24 / 5) + 5) * (5 - y1 - y2) - (34 + (29 / 10) * (13 / 4) + (24 / 5) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (29 / 10)) (xhi := (13 / 4)) (ylo := (24 / 5)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_56 : ℝ := ((29 / 10) + (63 / 20)) * (3 - x5 + dx6) + ((24 / 5) + 5) * (5 - y5 - y6) - (34 + (29 / 10) * (63 / 20) + (24 / 5) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (29 / 10)) (xhi := (63 / 20)) (ylo := (24 / 5)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((13 / 5) + 3) * (3 - u1 - dx6) + ((99 / 20) + (103 / 20)) * (5 + y1 - y6) - (34 + (13 / 5) * 3 + (99 / 20) * (103 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (13 / 5)) (xhi := 3) (ylo := (99 / 20)) (yhi := (103 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_51 : ℝ := ((113 / 20) + 6) * (6 - u1 - x5) + (0 + (3 / 10)) * (y1 + y5) - (34 + (113 / 20) * 6 + 0 * (3 / 10))
  have s_51 : 0 ≤ e_51 := circle_secant_nonneg (x := 6 - u1 - x5) (y := y1 + y5) (xlo := (113 / 20)) (xhi := 6) (ylo := 0) (yhi := (3 / 10)) (by linarith only [h_u1_hi, h_x5_hi]) (by linarith only [h_u1_lo, h_x5_lo]) (by linarith only [h_y1_lo, h_y5_lo]) (by linarith only [h_y1_hi, h_y5_hi]) q51
  set e_01 : ℝ := ((3 / 4) + (9 / 2)) * (3 - u1 - dx0) + ((57 / 20) + 5) * (5 - y1 - y0) - (34 + (3 / 4) * (9 / 2) + (57 / 20) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - u1 - dx0) (y := 5 - y1 - y0) (xlo := (3 / 4)) (xhi := (9 / 2)) (ylo := (57 / 20)) (yhi := 5) (by linarith only [h_u1_hi, h_dx0_hi]) (by linarith only [h_u1_lo, h_dx0_lo]) (by linarith only [h_y1_hi, h_y0_hi]) (by linarith only [h_y1_lo, h_y0_lo]) q01
  set e_50 : ℝ := ((7 / 5) + 5) * (3 - x5 + dx0) + (3 + (103 / 20)) * (5 + y5 - y0) - (34 + (7 / 5) * 5 + 3 * (103 / 20))
  have s_50 : 0 ≤ e_50 := circle_secant_nonneg (x := 3 - x5 + dx0) (y := 5 + y5 - y0) (xlo := (7 / 5)) (xhi := 5) (ylo := 3) (yhi := (103 / 20)) (by linarith only [h_x5_hi, h_dx0_lo]) (by linarith only [h_x5_lo, h_dx0_hi]) (by linarith only [h_y5_lo, h_y0_hi]) (by linarith only [h_y5_hi, h_y0_lo]) q50
  have b_0 : -(3 / 5) ≤ dx0 := by
    have h0 : dx0 - -(3 / 5) = (35729310553 / 1259778964480) + (98615 / 678848) * e_12 + (128162825 / 984202316) * e_56 + (2215385975 / 15747237056) * e_61 + (142695905 / 15747237056) * e_51 + (5 / 32) * e_50 + (2425929 / 2715392) * u2 + (966427 / 678848) * y2 + (5141321 / 2715392) * x5 + (3661795 / 1357696) * y6 + (163 / 128) * y0 := by dsimp only [e_12, e_56, e_61, e_51, e_50]; ring
    have h1 : 0 ≤ dx0 - -(3 / 5) := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : dx0 ≤ (13 / 20) := by
    have h0 : (13 / 20) - dx0 = (1 / 140) + (4 / 21) * e_01 + 1 * u1 + (157 / 105) * y1 + (157 / 105) * y0 := by dsimp only [e_01]; ring
    have h1 : 0 ≤ (13 / 20) - dx0 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y0 ≤ (9 / 20) := by
    have h0 : (9 / 20) - y0 = (44819889 / 2333873920) + (12225 / 260477) * e_56 + (1479225 / 29173424) * e_61 + (2560 / 37211) * e_01 + (2100 / 37211) * e_50 + (672165 / 1041908) * u1 + (1630183 / 58346848) * y1 + (672165 / 1041908) * x5 + (56716665 / 58346848) * y6 := by dsimp only [e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (9 / 20) - y0 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2⟩

private lemma p2b_farkas_r1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 4)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 20)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (1 / 10)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 10)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (1 / 10)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 10)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (3 / 20)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 20)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 20)) (h_dx0_lo : -(3 / 2) ≤ dx0) (h_dx0_hi : dx0 ≤ 2) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ 2) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    u1 ≤ (1 / 5) ∧ u2 ≤ (1 / 20) ∧ u3 ≤ (1 / 20) ∧ u4 ≤ (1 / 20) ∧ y4 ≤ (1 / 20) ∧ x5 ≤ (1 / 20) ∧ y5 ≤ (1 / 20) ∧ dx6 ≤ (1 / 20) ∧ -(3 / 5) ≤ dx0 ∧ dx0 ≤ (13 / 20) ∧ y0 ≤ (9 / 20) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p2b_farkas_r1_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q34 q56 q61 q51
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p2b_farkas_r1_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi q12 q23 q34 q56 q61 q51
  obtain ⟨h_2_0, h_2_1, h_2_2⟩ := p2b_farkas_r1_2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx0_lo h_dx0_hi h_y0_lo h_y0_hi q12 q56 q61 q51 q01 q50
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2⟩

private lemma p2b_farkas_r2_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 20)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 20)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (1 / 20)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 20)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 20)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 20)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (1 / 20)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 20)) (h_dx0_lo : -(3 / 5) ≤ dx0) (h_dx0_hi : dx0 ≤ (13 / 20)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (9 / 20)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    u1 ≤ (1 / 10) ∧ y1 ≤ (3 / 40) ∧ u2 ≤ (1 / 40) ∧ y2 ≤ (1 / 40) := by
  set e_12 : ℝ := ((59 / 20) + (16 / 5)) * (3 + u1 - u2) + ((24 / 5) + 5) * (5 - y1 - y2) - (34 + (59 / 20) * (16 / 5) + (24 / 5) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (59 / 20)) (xhi := (16 / 5)) (ylo := (24 / 5)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((59 / 20) + (61 / 20)) * (3 + u2 - u3) + ((49 / 10) + 5) * (5 - y2 - y3) - (34 + (59 / 20) * (61 / 20) + (49 / 10) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (59 / 20)) (xhi := (61 / 20)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_56 : ℝ := ((59 / 20) + (61 / 20)) * (3 - x5 + dx6) + ((49 / 10) + 5) * (5 - y5 - y6) - (34 + (59 / 20) * (61 / 20) + (49 / 10) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (59 / 20)) (xhi := (61 / 20)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((11 / 4) + 3) * (3 - u1 - dx6) + ((99 / 20) + (103 / 20)) * (5 + y1 - y6) - (34 + (11 / 4) * 3 + (99 / 20) * (103 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (11 / 4)) (xhi := 3) (ylo := (99 / 20)) (yhi := (103 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_01 : ℝ := ((43 / 20) + (18 / 5)) * (3 - u1 - dx0) + ((22 / 5) + 5) * (5 - y1 - y0) - (34 + (43 / 20) * (18 / 5) + (22 / 5) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - u1 - dx0) (y := 5 - y1 - y0) (xlo := (43 / 20)) (xhi := (18 / 5)) (ylo := (22 / 5)) (yhi := 5) (by linarith only [h_u1_hi, h_dx0_hi]) (by linarith only [h_u1_lo, h_dx0_lo]) (by linarith only [h_y1_hi, h_y0_hi]) (by linarith only [h_y1_lo, h_y0_lo]) q01
  set e_50 : ℝ := ((47 / 20) + (73 / 20)) * (3 - x5 + dx0) + ((91 / 20) + (101 / 20)) * (5 + y5 - y0) - (34 + (47 / 20) * (73 / 20) + (91 / 20) * (101 / 20))
  have s_50 : 0 ≤ e_50 := circle_secant_nonneg (x := 3 - x5 + dx0) (y := 5 + y5 - y0) (xlo := (47 / 20)) (xhi := (73 / 20)) (ylo := (91 / 20)) (yhi := (101 / 20)) (by linarith only [h_x5_hi, h_dx0_lo]) (by linarith only [h_x5_lo, h_dx0_hi]) (by linarith only [h_y5_lo, h_y0_hi]) (by linarith only [h_y5_hi, h_y0_lo]) q50
  have b_0 : u1 ≤ (1 / 10) := by
    have h0 : (1 / 10) - u1 = (250541 / 17197440) + (5 / 1378) * e_12 + (2254 / 26871) * e_56 + (784 / 8957) * e_61 + (1617 / 17914) * e_01 + (12397 / 143312) * e_50 + (123 / 5512) * u2 + (49 / 1378) * y2 + (5635 / 5512) * x5 + (76783 / 44785) * y6 + (150381 / 89570) * y0 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 10) - u1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y1 ≤ (3 / 40) := by
    have h0 : (3 / 40) - y1 = (467013 / 22929920) + (575 / 5512) * e_12 + (943 / 17914) * e_56 + (492 / 8957) * e_61 + (4059 / 71656) * e_01 + (31119 / 573248) * e_50 + (14145 / 22048) * u2 + (5635 / 5512) * y2 + (14145 / 22048) * x5 + (192741 / 179140) * y6 + (377487 / 358280) * y0 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (3 / 40) - y1 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u2 ≤ (1 / 40) := by
    have h0 : (1 / 40) - u2 = (12481531 / 873821520) + (20 / 123) * e_12 + (18448 / 2374515) * e_56 + (91328 / 551655) * e_61 + (4612 / 551655) * e_01 + (1153 / 143910) * e_50 + (196 / 123) * y2 + (1153 / 12177) * x5 + (11024 / 12177) * dx6 + (536024 / 306475) * y6 + (142972 / 919425) * y0 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 40) - u2 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y2 ≤ (1 / 40) := by
    have h0 : (1 / 40) - y2 = (76409768 / 3542795685) + (400 / 7979) * e_12 + (410 / 7979) * e_23 + (73792 / 30806919) * e_56 + (365312 / 7157163) * e_61 + (18448 / 7157163) * e_01 + (2306 / 933543) * e_50 + (2460 / 7979) * u3 + (4059 / 7979) * y3 + (23060 / 789921) * x5 + (220480 / 789921) * dx6 + (6432288 / 11928605) * y6 + (571888 / 11928605) * y0 := by dsimp only [e_12, e_23, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 40) - y2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2b_farkas_r2_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 20)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 20)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (1 / 20)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 20)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (1 / 20)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 20)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 20)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (1 / 20)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 20)) (h_dx0_lo : -(3 / 5) ≤ dx0) (h_dx0_hi : dx0 ≤ (13 / 20)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (9 / 20)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    u3 ≤ (1 / 40) ∧ y3 ≤ (1 / 40) ∧ u4 ≤ (1 / 40) ∧ y4 ≤ (1 / 40) := by
  set e_12 : ℝ := ((59 / 20) + (16 / 5)) * (3 + u1 - u2) + ((24 / 5) + 5) * (5 - y1 - y2) - (34 + (59 / 20) * (16 / 5) + (24 / 5) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (59 / 20)) (xhi := (16 / 5)) (ylo := (24 / 5)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_23 : ℝ := ((59 / 20) + (61 / 20)) * (3 + u2 - u3) + ((49 / 10) + 5) * (5 - y2 - y3) - (34 + (59 / 20) * (61 / 20) + (49 / 10) * 5)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 3 + u2 - u3) (y := 5 - y2 - y3) (xlo := (59 / 20)) (xhi := (61 / 20)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_u2_lo, h_u3_hi]) (by linarith only [h_u2_hi, h_u3_lo]) (by linarith only [h_y2_hi, h_y3_hi]) (by linarith only [h_y2_lo, h_y3_lo]) q23
  set e_34 : ℝ := ((59 / 20) + (61 / 20)) * (3 + u3 - u4) + ((49 / 10) + 5) * (5 - y3 - y4) - (34 + (59 / 20) * (61 / 20) + (49 / 10) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 + u3 - u4) (y := 5 - y3 - y4) (xlo := (59 / 20)) (xhi := (61 / 20)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_u3_lo, h_u4_hi]) (by linarith only [h_u3_hi, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_56 : ℝ := ((59 / 20) + (61 / 20)) * (3 - x5 + dx6) + ((49 / 10) + 5) * (5 - y5 - y6) - (34 + (59 / 20) * (61 / 20) + (49 / 10) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (59 / 20)) (xhi := (61 / 20)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((11 / 4) + 3) * (3 - u1 - dx6) + ((99 / 20) + (103 / 20)) * (5 + y1 - y6) - (34 + (11 / 4) * 3 + (99 / 20) * (103 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (11 / 4)) (xhi := 3) (ylo := (99 / 20)) (yhi := (103 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_01 : ℝ := ((43 / 20) + (18 / 5)) * (3 - u1 - dx0) + ((22 / 5) + 5) * (5 - y1 - y0) - (34 + (43 / 20) * (18 / 5) + (22 / 5) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - u1 - dx0) (y := 5 - y1 - y0) (xlo := (43 / 20)) (xhi := (18 / 5)) (ylo := (22 / 5)) (yhi := 5) (by linarith only [h_u1_hi, h_dx0_hi]) (by linarith only [h_u1_lo, h_dx0_lo]) (by linarith only [h_y1_hi, h_y0_hi]) (by linarith only [h_y1_lo, h_y0_lo]) q01
  set e_50 : ℝ := ((47 / 20) + (73 / 20)) * (3 - x5 + dx0) + ((91 / 20) + (101 / 20)) * (5 + y5 - y0) - (34 + (47 / 20) * (73 / 20) + (91 / 20) * (101 / 20))
  have s_50 : 0 ≤ e_50 := circle_secant_nonneg (x := 3 - x5 + dx0) (y := 5 + y5 - y0) (xlo := (47 / 20)) (xhi := (73 / 20)) (ylo := (91 / 20)) (yhi := (101 / 20)) (by linarith only [h_x5_hi, h_dx0_lo]) (by linarith only [h_x5_lo, h_dx0_hi]) (by linarith only [h_y5_lo, h_y0_hi]) (by linarith only [h_y5_hi, h_y0_lo]) q50
  have b_0 : u3 ≤ (1 / 40) := by
    have h0 : (1 / 40) - u3 = (121174387 / 8738215200) + (20 / 123) * e_12 + (1 / 6) * e_23 + (18448 / 2374515) * e_56 + (91328 / 551655) * e_61 + (4612 / 551655) * e_01 + (1153 / 143910) * e_50 + (7979 / 2460) * y2 + (33 / 20) * y3 + (1153 / 12177) * x5 + (11024 / 12177) * dx6 + (536024 / 306475) * y6 + (142972 / 919425) * y0 := by dsimp only [e_12, e_23, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 40) - u3 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y3 ≤ (1 / 40) := by
    have h0 : (1 / 40) - y3 = (309990419 / 14418055080) + (200 / 4059) * e_12 + (5 / 99) * e_23 + (5 / 99) * e_34 + (36896 / 15671799) * e_56 + (182656 / 3640923) * e_61 + (9224 / 3640923) * e_01 + (1153 / 474903) * e_50 + (7979 / 8118) * y2 + (10 / 33) * u4 + (1 / 2) * y4 + (11530 / 401841) * x5 + (110240 / 401841) * dx6 + (1072048 / 2022735) * y6 + (285944 / 6068205) * y0 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 40) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : u4 ≤ (1 / 40) := by
    have h0 : (1 / 40) - u4 = (14691683 / 1092276900) + (20 / 123) * e_12 + (1 / 6) * e_23 + (1 / 6) * e_34 + (18448 / 2374515) * e_56 + (91328 / 551655) * e_61 + (4612 / 551655) * e_01 + (1153 / 143910) * e_50 + (7979 / 2460) * y2 + (33 / 10) * y3 + (33 / 20) * y4 + (1153 / 12177) * x5 + (11024 / 12177) * dx6 + (536024 / 306475) * y6 + (142972 / 919425) * y0 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 40) - u4 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y4 ≤ (1 / 40) := by
    have h0 : (1 / 40) - y4 = (259529461 / 14418055080) + (400 / 4059) * e_12 + (10 / 99) * e_23 + (10 / 99) * e_34 + (73792 / 15671799) * e_56 + (365312 / 3640923) * e_61 + (18448 / 3640923) * e_01 + (2306 / 474903) * e_50 + (7979 / 4059) * y2 + 2 * y3 + (20 / 33) * u4 + (23060 / 401841) * x5 + (220480 / 401841) * dx6 + (2144096 / 2022735) * y6 + (571888 / 6068205) * y0 := by dsimp only [e_12, e_23, e_34, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 40) - y4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2b_farkas_r2_2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 20)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 20)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 20)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 20)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (1 / 20)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 20)) (h_dx0_lo : -(3 / 5) ≤ dx0) (h_dx0_hi : dx0 ≤ (13 / 20)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (9 / 20)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    x5 ≤ (1 / 40) ∧ y5 ≤ (1 / 40) ∧ dx6 ≤ (1 / 40) ∧ y6 ≤ (1 / 40) := by
  set e_12 : ℝ := ((59 / 20) + (16 / 5)) * (3 + u1 - u2) + ((24 / 5) + 5) * (5 - y1 - y2) - (34 + (59 / 20) * (16 / 5) + (24 / 5) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (59 / 20)) (xhi := (16 / 5)) (ylo := (24 / 5)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_56 : ℝ := ((59 / 20) + (61 / 20)) * (3 - x5 + dx6) + ((49 / 10) + 5) * (5 - y5 - y6) - (34 + (59 / 20) * (61 / 20) + (49 / 10) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (59 / 20)) (xhi := (61 / 20)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((11 / 4) + 3) * (3 - u1 - dx6) + ((99 / 20) + (103 / 20)) * (5 + y1 - y6) - (34 + (11 / 4) * 3 + (99 / 20) * (103 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (11 / 4)) (xhi := 3) (ylo := (99 / 20)) (yhi := (103 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_01 : ℝ := ((43 / 20) + (18 / 5)) * (3 - u1 - dx0) + ((22 / 5) + 5) * (5 - y1 - y0) - (34 + (43 / 20) * (18 / 5) + (22 / 5) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - u1 - dx0) (y := 5 - y1 - y0) (xlo := (43 / 20)) (xhi := (18 / 5)) (ylo := (22 / 5)) (yhi := 5) (by linarith only [h_u1_hi, h_dx0_hi]) (by linarith only [h_u1_lo, h_dx0_lo]) (by linarith only [h_y1_hi, h_y0_hi]) (by linarith only [h_y1_lo, h_y0_lo]) q01
  set e_50 : ℝ := ((47 / 20) + (73 / 20)) * (3 - x5 + dx0) + ((91 / 20) + (101 / 20)) * (5 + y5 - y0) - (34 + (47 / 20) * (73 / 20) + (91 / 20) * (101 / 20))
  have s_50 : 0 ≤ e_50 := circle_secant_nonneg (x := 3 - x5 + dx0) (y := 5 + y5 - y0) (xlo := (47 / 20)) (xhi := (73 / 20)) (ylo := (91 / 20)) (yhi := (101 / 20)) (by linarith only [h_x5_hi, h_dx0_lo]) (by linarith only [h_x5_lo, h_dx0_hi]) (by linarith only [h_y5_lo, h_y0_hi]) (by linarith only [h_y5_hi, h_y0_lo]) q50
  have b_0 : x5 ≤ (1 / 40) := by
    have h0 : (1 / 40) - x5 = (613733 / 44132400) + (20 / 123) * e_12 + (11416 / 71955) * e_56 + (91328 / 551655) * e_61 + (4612 / 551655) * e_01 + (1153 / 143910) * e_50 + 1 * u2 + (196 / 123) * y2 + (2756 / 1845) * y5 + (8944436 / 2758275) * y6 + (142972 / 919425) * y0 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 40) - x5 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y5 ≤ (1 / 40) := by
    have h0 : (1 / 40) - y5 = (1158511 / 65923520) + (75 / 689) * e_12 + (2854 / 26871) * e_56 + (22832 / 206011) * e_61 + (1153 / 206011) * e_01 + (1153 / 214968) * e_50 + (1845 / 2756) * u2 + (735 / 689) * y2 + (1845 / 2756) * x5 + (2236109 / 1030055) * y6 + (107229 / 1030055) * y0 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 40) - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx6 ≤ (1 / 40) := by
    have h0 : (1 / 40) - dx6 = (10413049 / 791082240) + (495 / 2756) * e_12 + (1153 / 134355) * e_56 + (188364 / 1030055) * e_61 + (38049 / 4120220) * e_01 + (12683 / 1433120) * e_50 + (12177 / 11024) * u2 + (4851 / 2756) * y2 + (1153 / 11024) * x5 + (19899891 / 10300550) * y6 + (3538557 / 20601100) * y0 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 40) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y6 ≤ (1 / 40) := by
    have h0 : (1 / 40) - y6 = (15440987 / 715554880) + (112125 / 2236109) * e_12 + (230 / 4701) * e_56 + (80 / 1567) * e_61 + (5765 / 2236109) * e_01 + (132595 / 53666616) * e_50 + (2758275 / 8944436) * u2 + (1098825 / 2236109) * y2 + (2758275 / 8944436) * x5 + (1030055 / 2236109) * y5 + (107229 / 2236109) * y0 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 40) - y6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2b_farkas_r2_3 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 20)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 20)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 20)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 20)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (1 / 20)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 20)) (h_dx0_lo : -(3 / 5) ≤ dx0) (h_dx0_hi : dx0 ≤ (13 / 20)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (9 / 20)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    -(1 / 10) ≤ dx0 ∧ dx0 ≤ (1 / 10) ∧ y0 ≤ (3 / 40) := by
  set e_12 : ℝ := ((59 / 20) + (16 / 5)) * (3 + u1 - u2) + ((24 / 5) + 5) * (5 - y1 - y2) - (34 + (59 / 20) * (16 / 5) + (24 / 5) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (59 / 20)) (xhi := (16 / 5)) (ylo := (24 / 5)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_56 : ℝ := ((59 / 20) + (61 / 20)) * (3 - x5 + dx6) + ((49 / 10) + 5) * (5 - y5 - y6) - (34 + (59 / 20) * (61 / 20) + (49 / 10) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (59 / 20)) (xhi := (61 / 20)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((11 / 4) + 3) * (3 - u1 - dx6) + ((99 / 20) + (103 / 20)) * (5 + y1 - y6) - (34 + (11 / 4) * 3 + (99 / 20) * (103 / 20))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (11 / 4)) (xhi := 3) (ylo := (99 / 20)) (yhi := (103 / 20)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_01 : ℝ := ((43 / 20) + (18 / 5)) * (3 - u1 - dx0) + ((22 / 5) + 5) * (5 - y1 - y0) - (34 + (43 / 20) * (18 / 5) + (22 / 5) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - u1 - dx0) (y := 5 - y1 - y0) (xlo := (43 / 20)) (xhi := (18 / 5)) (ylo := (22 / 5)) (yhi := 5) (by linarith only [h_u1_hi, h_dx0_hi]) (by linarith only [h_u1_lo, h_dx0_lo]) (by linarith only [h_y1_hi, h_y0_hi]) (by linarith only [h_y1_lo, h_y0_lo]) q01
  set e_50 : ℝ := ((47 / 20) + (73 / 20)) * (3 - x5 + dx0) + ((91 / 20) + (101 / 20)) * (5 + y5 - y0) - (34 + (47 / 20) * (73 / 20) + (91 / 20) * (101 / 20))
  have s_50 : 0 ≤ e_50 := circle_secant_nonneg (x := 3 - x5 + dx0) (y := 5 + y5 - y0) (xlo := (47 / 20)) (xhi := (73 / 20)) (ylo := (91 / 20)) (yhi := (101 / 20)) (by linarith only [h_x5_hi, h_dx0_lo]) (by linarith only [h_x5_lo, h_dx0_hi]) (by linarith only [h_y5_lo, h_y0_hi]) (by linarith only [h_y5_hi, h_y0_lo]) q50
  have b_0 : -(1 / 10) ≤ dx0 := by
    have h0 : dx0 - -(1 / 10) = (3448879 / 247213200) + (120 / 689) * e_12 + (22832 / 134355) * e_56 + (182656 / 1030055) * e_61 + (9224 / 1030055) * e_01 + (15697 / 89570) * e_50 + (738 / 689) * u2 + (1176 / 689) * y2 + (1427 / 689) * x5 + (17888872 / 5150275) * y6 + (9098272 / 5150275) * y0 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ dx0 - -(1 / 10) := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : dx0 ≤ (1 / 10) := by
    have h0 : (1 / 10) - dx0 = (13 / 1150) + (4 / 23) * e_01 + 1 * u1 + (188 / 115) * y1 + (188 / 115) * y0 := by dsimp only [e_01]; ring
    have h1 : 0 ≤ (1 / 10) - dx0 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y0 ≤ (3 / 40) := by
    have h0 : (3 / 40) - y0 = (3481417 / 144365760) + (325 / 150381) * e_12 + (460 / 9207) * e_56 + (160 / 3069) * e_61 + (5 / 93) * e_01 + (115 / 2232) * e_50 + (89570 / 150381) * u1 + (2665 / 200508) * u2 + (65 / 3069) * y2 + (7475 / 12276) * x5 + (3134 / 3069) * y6 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (3 / 40) - y0 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2⟩

private lemma p2b_farkas_r2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 20)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 20)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (1 / 20)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 20)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (1 / 20)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 20)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 20)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (1 / 20)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 20)) (h_dx0_lo : -(3 / 5) ≤ dx0) (h_dx0_hi : dx0 ≤ (13 / 20)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (9 / 20)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    u1 ≤ (1 / 10) ∧ y1 ≤ (3 / 40) ∧ u2 ≤ (1 / 40) ∧ y2 ≤ (1 / 40) ∧ u3 ≤ (1 / 40) ∧ y3 ≤ (1 / 40) ∧ u4 ≤ (1 / 40) ∧ y4 ≤ (1 / 40) ∧ x5 ≤ (1 / 40) ∧ y5 ≤ (1 / 40) ∧ dx6 ≤ (1 / 40) ∧ y6 ≤ (1 / 40) ∧ -(1 / 10) ≤ dx0 ∧ dx0 ≤ (1 / 10) ∧ y0 ≤ (3 / 40) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p2b_farkas_r2_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx0_lo h_dx0_hi h_y0_lo h_y0_hi q12 q23 q56 q61 q01 q50
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p2b_farkas_r2_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx0_lo h_dx0_hi h_y0_lo h_y0_hi q12 q23 q34 q56 q61 q01 q50
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p2b_farkas_r2_2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx0_lo h_dx0_hi h_y0_lo h_y0_hi q12 q56 q61 q01 q50
  obtain ⟨h_3_0, h_3_1, h_3_2⟩ := p2b_farkas_r2_3 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx0_lo h_dx0_hi h_y0_lo h_y0_hi q12 q56 q61 q01 q50
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0, h_3_1, h_3_2⟩

private lemma p2b_farkas_r3_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 10)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 40)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 40)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 40)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 40)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (1 / 40)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 40)) (h_dx0_lo : -(1 / 10) ≤ dx0) (h_dx0_hi : dx0 ≤ (1 / 10)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 40)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    u1 ≤ (1 / 20) ∧ y1 ≤ (1 / 20) ∧ -(1 / 20) ≤ dx0 ∧ dx0 ≤ (1 / 20) := by
  set e_12 : ℝ := ((119 / 40) + (31 / 10)) * (3 + u1 - u2) + ((49 / 10) + 5) * (5 - y1 - y2) - (34 + (119 / 40) * (31 / 10) + (49 / 10) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (119 / 40)) (xhi := (31 / 10)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_56 : ℝ := ((119 / 40) + (121 / 40)) * (3 - x5 + dx6) + ((99 / 20) + 5) * (5 - y5 - y6) - (34 + (119 / 40) * (121 / 40) + (99 / 20) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (119 / 40)) (xhi := (121 / 40)) (ylo := (99 / 20)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((23 / 8) + 3) * (3 - u1 - dx6) + ((199 / 40) + (203 / 40)) * (5 + y1 - y6) - (34 + (23 / 8) * 3 + (199 / 40) * (203 / 40))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (23 / 8)) (xhi := 3) (ylo := (199 / 40)) (yhi := (203 / 40)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_01 : ℝ := ((14 / 5) + (31 / 10)) * (3 - u1 - dx0) + ((97 / 20) + 5) * (5 - y1 - y0) - (34 + (14 / 5) * (31 / 10) + (97 / 20) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - u1 - dx0) (y := 5 - y1 - y0) (xlo := (14 / 5)) (xhi := (31 / 10)) (ylo := (97 / 20)) (yhi := 5) (by linarith only [h_u1_hi, h_dx0_hi]) (by linarith only [h_u1_lo, h_dx0_lo]) (by linarith only [h_y1_hi, h_y0_hi]) (by linarith only [h_y1_lo, h_y0_lo]) q01
  set e_50 : ℝ := ((23 / 8) + (31 / 10)) * (3 - x5 + dx0) + ((197 / 40) + (201 / 40)) * (5 + y5 - y0) - (34 + (23 / 8) * (31 / 10) + (197 / 40) * (201 / 40))
  have s_50 : 0 ≤ e_50 := circle_secant_nonneg (x := 3 - x5 + dx0) (y := 5 + y5 - y0) (xlo := (23 / 8)) (xhi := (31 / 10)) (ylo := (197 / 40)) (yhi := (201 / 40)) (by linarith only [h_x5_hi, h_dx0_lo]) (by linarith only [h_x5_lo, h_dx0_hi]) (by linarith only [h_y5_lo, h_y0_hi]) (by linarith only [h_y5_hi, h_y0_lo]) q50
  have b_0 : u1 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u1 = (970995697 / 20728578060) + (2561080 / 1036428903) * e_12 + (9760960 / 115158767) * e_56 + (9968640 / 115158767) * e_61 + (9885040 / 115158767) * e_01 + (9760960 / 115158767) * e_50 + (1728729 / 115158767) * u2 + (2817188 / 115158767) * y2 + (116887496 / 115158767) * x5 + (197306384 / 115158767) * y6 + (194489196 / 115158767) * y0 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 20) - u1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y1 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y1 = (991042219 / 20728578060) + (106261360 / 1036428903) * e_12 + (5989680 / 115158767) * e_56 + (6117120 / 115158767) * e_61 + (6065820 / 115158767) * e_01 + (5989680 / 115158767) * e_50 + (71726418 / 115158767) * u2 + (116887496 / 115158767) * y2 + (71726418 / 115158767) * x5 + (121074372 / 115158767) * y6 + (119345643 / 115158767) * y0 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 20) - y1 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : -(1 / 20) ≤ dx0 := by
    have h0 : dx0 - -(1 / 20) = (321829793 / 6909526020) + (59987840 / 345476301) * e_12 + (19760680 / 115158767) * e_56 + (20181120 / 115158767) * e_61 + (493440 / 115158767) * e_01 + (19760680 / 115158767) * e_50 + (121475376 / 115158767) * u2 + (197959872 / 115158767) * y2 + (236634143 / 115158767) * x5 + (399439022 / 115158767) * y6 + (201479150 / 115158767) * y0 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ dx0 - -(1 / 20) := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : dx0 ≤ (1 / 20) := by
    have h0 : (1 / 20) - dx0 = (11 / 236) + (10 / 59) * e_01 + 1 * u1 + (197 / 118) * y1 + (197 / 118) * y0 := by dsimp only [e_01]; ring
    have h1 : 0 ≤ (1 / 20) - dx0 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p2b_farkas_r3_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 10)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 40)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 40)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 40)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 40)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (1 / 40)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 40)) (h_dx0_lo : -(1 / 10) ≤ dx0) (h_dx0_hi : dx0 ≤ (1 / 10)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 40)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    y0 ≤ (1 / 20) := by
  set e_12 : ℝ := ((119 / 40) + (31 / 10)) * (3 + u1 - u2) + ((49 / 10) + 5) * (5 - y1 - y2) - (34 + (119 / 40) * (31 / 10) + (49 / 10) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 + u1 - u2) (y := 5 - y1 - y2) (xlo := (119 / 40)) (xhi := (31 / 10)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_u1_lo, h_u2_hi]) (by linarith only [h_u1_hi, h_u2_lo]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_56 : ℝ := ((119 / 40) + (121 / 40)) * (3 - x5 + dx6) + ((99 / 20) + 5) * (5 - y5 - y6) - (34 + (119 / 40) * (121 / 40) + (99 / 20) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - x5 + dx6) (y := 5 - y5 - y6) (xlo := (119 / 40)) (xhi := (121 / 40)) (ylo := (99 / 20)) (yhi := 5) (by linarith only [h_x5_hi, h_dx6_lo]) (by linarith only [h_x5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_61 : ℝ := ((23 / 8) + 3) * (3 - u1 - dx6) + ((199 / 40) + (203 / 40)) * (5 + y1 - y6) - (34 + (23 / 8) * 3 + (199 / 40) * (203 / 40))
  have s_61 : 0 ≤ e_61 := circle_secant_nonneg (x := 3 - u1 - dx6) (y := 5 + y1 - y6) (xlo := (23 / 8)) (xhi := 3) (ylo := (199 / 40)) (yhi := (203 / 40)) (by linarith only [h_u1_hi, h_dx6_hi]) (by linarith only [h_u1_lo, h_dx6_lo]) (by linarith only [h_y1_lo, h_y6_hi]) (by linarith only [h_y1_hi, h_y6_lo]) q61
  set e_01 : ℝ := ((14 / 5) + (31 / 10)) * (3 - u1 - dx0) + ((97 / 20) + 5) * (5 - y1 - y0) - (34 + (14 / 5) * (31 / 10) + (97 / 20) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - u1 - dx0) (y := 5 - y1 - y0) (xlo := (14 / 5)) (xhi := (31 / 10)) (ylo := (97 / 20)) (yhi := 5) (by linarith only [h_u1_hi, h_dx0_hi]) (by linarith only [h_u1_lo, h_dx0_lo]) (by linarith only [h_y1_hi, h_y0_hi]) (by linarith only [h_y1_lo, h_y0_lo]) q01
  set e_50 : ℝ := ((23 / 8) + (31 / 10)) * (3 - x5 + dx0) + ((197 / 40) + (201 / 40)) * (5 + y5 - y0) - (34 + (23 / 8) * (31 / 10) + (197 / 40) * (201 / 40))
  have s_50 : 0 ≤ e_50 := circle_secant_nonneg (x := 3 - x5 + dx0) (y := 5 + y5 - y0) (xlo := (23 / 8)) (xhi := (31 / 10)) (ylo := (197 / 40)) (yhi := (201 / 40)) (by linarith only [h_x5_hi, h_dx0_lo]) (by linarith only [h_x5_lo, h_dx0_hi]) (by linarith only [h_y5_lo, h_y0_hi]) (by linarith only [h_y5_hi, h_y0_lo]) q50
  have b_0 : y0 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y0 = (36629773 / 761044680) + (640270 / 437600691) * e_12 + (4720 / 94047) * e_56 + (75520 / 1473403) * e_61 + (4780 / 94047) * e_01 + (4720 / 94047) * e_50 + (115158767 / 194489196) * u1 + (576243 / 64829732) * u2 + (64027 / 4420209) * y2 + (56522 / 94047) * x5 + (4484236 / 4420209) * y6 := by dsimp only [e_12, e_56, e_61, e_01, e_50]; ring
    have h1 : 0 ≤ (1 / 20) - y0 := by rw [h0]; positivity
    linarith only [h1]
  exact b_0

private lemma p2b_farkas_r3 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 10)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 40)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 40)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 40)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 40)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (1 / 40)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 40)) (h_dx0_lo : -(1 / 10) ≤ dx0) (h_dx0_hi : dx0 ≤ (1 / 10)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 40)) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    u1 ≤ (1 / 20) ∧ y1 ≤ (1 / 20) ∧ -(1 / 20) ≤ dx0 ∧ dx0 ≤ (1 / 20) ∧ y0 ≤ (1 / 20) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p2b_farkas_r3_0 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx0_lo h_dx0_hi h_y0_lo h_y0_hi q12 q56 q61 q01 q50
  have h_1_0 := p2b_farkas_r3_1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx0_lo h_dx0_hi h_y0_lo h_y0_hi q12 q56 q61 q01 q50
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0⟩

private lemma p2b_farkas_narrow {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ}
    (h_u1_lo : 0 ≤ u1) (h_u1_hi : u1 ≤ (1 / 4)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_u2_lo : 0 ≤ u2) (h_u2_hi : u2 ≤ (1 / 10)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (1 / 20)) (h_u3_lo : 0 ≤ u3) (h_u3_hi : u3 ≤ (1 / 10)) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 10)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (1 / 10)) (h_x5_lo : 0 ≤ x5) (h_x5_hi : x5 ≤ (1 / 10)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (3 / 20)) (h_dx6_lo : 0 ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 20)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (1 / 20)) (h_dx0_lo : -(3 / 2) ≤ dx0) (h_dx0_hi : dx0 ≤ 2) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ 2) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q51 : 34 ≤ (6 - u1 - x5) ^ 2 + (y1 + y5) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    0 ≤ u1 ∧ u1 ≤ (1 / 20) ∧ 0 ≤ y1 ∧ y1 ≤ (1 / 20) ∧ 0 ≤ u2 ∧ u2 ≤ (1 / 40) ∧ 0 ≤ y2 ∧ y2 ≤ (1 / 40) ∧ 0 ≤ u3 ∧ u3 ≤ (1 / 40) ∧ 0 ≤ y3 ∧ y3 ≤ (1 / 40) ∧ 0 ≤ u4 ∧ u4 ≤ (1 / 40) ∧ 0 ≤ y4 ∧ y4 ≤ (1 / 40) ∧ 0 ≤ x5 ∧ x5 ≤ (1 / 40) ∧ 0 ≤ y5 ∧ y5 ≤ (1 / 40) ∧ 0 ≤ dx6 ∧ dx6 ≤ (1 / 40) ∧ 0 ≤ y6 ∧ y6 ≤ (1 / 40) ∧ -(1 / 20) ≤ dx0 ∧ dx0 ≤ (1 / 20) ∧ 0 ≤ y0 ∧ y0 ≤ (1 / 20) := by
  obtain ⟨h_u1_hi, h_u2_hi, h_u3_hi, h_u4_hi, h_y4_hi, h_x5_hi, h_y5_hi, h_dx6_hi, h_dx0_lo, h_dx0_hi, h_y0_hi⟩ := p2b_farkas_r1 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx0_lo h_dx0_hi h_y0_lo h_y0_hi q12 q23 q34 q56 q61 q51 q01 q50
  obtain ⟨h_u1_hi, h_y1_hi, h_u2_hi, h_y2_hi, h_u3_hi, h_y3_hi, h_u4_hi, h_y4_hi, h_x5_hi, h_y5_hi, h_dx6_hi, h_y6_hi, h_dx0_lo, h_dx0_hi, h_y0_hi⟩ := p2b_farkas_r2 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_u3_lo h_u3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx0_lo h_dx0_hi h_y0_lo h_y0_hi q12 q23 q34 q56 q61 q01 q50
  obtain ⟨h_u1_hi, h_y1_hi, h_dx0_lo, h_dx0_hi, h_y0_hi⟩ := p2b_farkas_r3 h_u1_lo h_u1_hi h_y1_lo h_y1_hi h_u2_lo h_u2_hi h_y2_lo h_y2_hi h_x5_lo h_x5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx0_lo h_dx0_hi h_y0_lo h_y0_hi q12 q56 q61 q01 q50
  exact ⟨h_u1_lo, h_u1_hi, h_y1_lo, h_y1_hi, h_u2_lo, h_u2_hi, h_y2_lo, h_y2_hi, h_u3_lo, h_u3_hi, h_y3_lo, h_y3_hi, h_u4_lo, h_u4_hi, h_y4_lo, h_y4_hi, h_x5_lo, h_x5_hi, h_y5_lo, h_y5_hi, h_dx6_lo, h_dx6_hi, h_y6_lo, h_y6_hi, h_dx0_lo, h_dx0_hi, h_y0_lo, h_y0_hi⟩

private lemma p2b_farkas_contract_0 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ} {M : ℝ}
    (h_u1_0 : 0 ≤ u1) (h_y1_0 : 0 ≤ y1) (h_u2_0 : 0 ≤ u2) (h_y2_0 : 0 ≤ y2) (h_u3_0 : 0 ≤ u3) (h_y3_0 : 0 ≤ y3) (h_x5_0 : 0 ≤ x5) (h_y5_0 : 0 ≤ y5) (h_dx6_0 : 0 ≤ dx6) (h_y6_0 : 0 ≤ y6) (h_y0_0 : 0 ≤ y0) (b_u1 : u1 ≤ M) (b_y1 : y1 ≤ M) (b_u2 : u2 ≤ M) (b_y2 : y2 ≤ M) (b_u3 : u3 ≤ M) (b_y3 : y3 ≤ M) (b_x5 : x5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6 : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx0_lo : -M ≤ dx0) (b_dx0_hi : dx0 ≤ M) (b_y0 : y0 ≤ M) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    u1 ≤ 8 * M ^ 2 ∧ y1 ≤ 8 * M ^ 2 ∧ u2 ≤ 8 * M ^ 2 ∧ y2 ≤ 8 * M ^ 2 := by
  set e_l0 : ℝ := 6 * u1 - 10 * y1 - 6 * u2 - 10 * y2 + 8 * M ^ 2
  have l0 : 0 ≤ e_l0 := by nlinarith only [q12, h_u1_0, b_u1, h_y1_0, b_y1, h_u2_0, b_u2, h_y2_0, b_y2]
  set e_l1 : ℝ := 6 * u2 - 10 * y2 - 6 * u3 - 10 * y3 + 8 * M ^ 2
  have l1 : 0 ≤ e_l1 := by nlinarith only [q23, h_u2_0, b_u2, h_y2_0, b_y2, h_u3_0, b_u3, h_y3_0, b_y3]
  set e_l3 : ℝ := - 6 * x5 - 10 * y5 + 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l3 : 0 ≤ e_l3 := by nlinarith only [q56, h_x5_0, b_x5, h_y5_0, b_y5, h_dx6_0, b_dx6, h_y6_0, b_y6]
  set e_l4 : ℝ := - 6 * u1 + 10 * y1 - 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l4 : 0 ≤ e_l4 := by nlinarith only [q61, h_u1_0, b_u1, h_y1_0, b_y1, h_dx6_0, b_dx6, h_y6_0, b_y6]
  set e_l5 : ℝ := - 6 * u1 - 10 * y1 - 6 * dx0 - 10 * y0 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q01, h_u1_0, b_u1, h_y1_0, b_y1, b_dx0_lo, b_dx0_hi, h_y0_0, b_y0]
  set e_l6 : ℝ := - 6 * x5 + 10 * y5 + 6 * dx0 - 10 * y0 + 8 * M ^ 2
  have l6 : 0 ≤ e_l6 := by nlinarith only [q50, h_x5_0, b_x5, h_y5_0, b_y5, b_dx0_lo, b_dx0_hi, h_y0_0, b_y0]
  have c_0 : u1 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - u1 = (16 / 3) * M ^ 2 + (1 / 12) * e_l3 + (1 / 12) * e_l4 + (1 / 12) * e_l5 + (1 / 12) * e_l6 + 1 * x5 + (5 / 3) * y6 + (5 / 3) * y0 := by dsimp only [e_l3, e_l4, e_l5, e_l6]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - u1 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : y1 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - y1 = (28 / 5) * M ^ 2 + (1 / 10) * e_l0 + (1 / 20) * e_l3 + (1 / 20) * e_l4 + (1 / 20) * e_l5 + (1 / 20) * e_l6 + (3 / 5) * u2 + 1 * y2 + (3 / 5) * x5 + 1 * y6 + 1 * y0 := by dsimp only [e_l0, e_l3, e_l4, e_l5, e_l6]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - y1 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : u2 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - u2 = (16 / 3) * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l4 + (5 / 3) * y2 + 1 * dx6 + (5 / 3) * y6 := by dsimp only [e_l0, e_l4]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - u2 := by rw [h0]; positivity
    linarith only [h1]
  have c_3 : y2 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - y2 = (34 / 5) * M ^ 2 + (1 / 20) * e_l0 + (1 / 20) * e_l1 + (1 / 20) * e_l4 + (3 / 10) * u3 + (1 / 2) * y3 + (3 / 10) * dx6 + (1 / 2) * y6 := by dsimp only [e_l0, e_l1, e_l4]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - y2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2, c_3⟩

private lemma p2b_farkas_contract_1 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx6 : ℝ} {y6 : ℝ} {M : ℝ}
    (h_u1_0 : 0 ≤ u1) (h_y1_0 : 0 ≤ y1) (h_u2_0 : 0 ≤ u2) (h_y2_0 : 0 ≤ y2) (h_u3_0 : 0 ≤ u3) (h_y3_0 : 0 ≤ y3) (h_u4_0 : 0 ≤ u4) (h_y4_0 : 0 ≤ y4) (h_dx6_0 : 0 ≤ dx6) (h_y6_0 : 0 ≤ y6) (b_u1 : u1 ≤ M) (b_y1 : y1 ≤ M) (b_u2 : u2 ≤ M) (b_y2 : y2 ≤ M) (b_u3 : u3 ≤ M) (b_y3 : y3 ≤ M) (b_u4 : u4 ≤ M) (b_y4 : y4 ≤ M) (b_dx6 : dx6 ≤ M) (b_y6 : y6 ≤ M) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) :
    u3 ≤ 8 * M ^ 2 ∧ y3 ≤ 8 * M ^ 2 ∧ u4 ≤ 8 * M ^ 2 ∧ y4 ≤ 8 * M ^ 2 := by
  set e_l0 : ℝ := 6 * u1 - 10 * y1 - 6 * u2 - 10 * y2 + 8 * M ^ 2
  have l0 : 0 ≤ e_l0 := by nlinarith only [q12, h_u1_0, b_u1, h_y1_0, b_y1, h_u2_0, b_u2, h_y2_0, b_y2]
  set e_l1 : ℝ := 6 * u2 - 10 * y2 - 6 * u3 - 10 * y3 + 8 * M ^ 2
  have l1 : 0 ≤ e_l1 := by nlinarith only [q23, h_u2_0, b_u2, h_y2_0, b_y2, h_u3_0, b_u3, h_y3_0, b_y3]
  set e_l2 : ℝ := 6 * u3 - 10 * y3 - 6 * u4 - 10 * y4 + 8 * M ^ 2
  have l2 : 0 ≤ e_l2 := by nlinarith only [q34, h_u3_0, b_u3, h_y3_0, b_y3, h_u4_0, b_u4, h_y4_0, b_y4]
  set e_l4 : ℝ := - 6 * u1 + 10 * y1 - 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l4 : 0 ≤ e_l4 := by nlinarith only [q61, h_u1_0, b_u1, h_y1_0, b_y1, h_dx6_0, b_dx6, h_y6_0, b_y6]
  have c_0 : u3 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - u3 = 4 * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l1 + (1 / 6) * e_l4 + (10 / 3) * y2 + (5 / 3) * y3 + 1 * dx6 + (5 / 3) * y6 := by dsimp only [e_l0, e_l1, e_l4]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - u3 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : y3 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - y3 = (32 / 5) * M ^ 2 + (1 / 20) * e_l0 + (1 / 20) * e_l1 + (1 / 20) * e_l2 + (1 / 20) * e_l4 + 1 * y2 + (3 / 10) * u4 + (1 / 2) * y4 + (3 / 10) * dx6 + (1 / 2) * y6 := by dsimp only [e_l0, e_l1, e_l2, e_l4]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - y3 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : u4 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - u4 = (8 / 3) * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l1 + (1 / 6) * e_l2 + (1 / 6) * e_l4 + (10 / 3) * y2 + (10 / 3) * y3 + (5 / 3) * y4 + 1 * dx6 + (5 / 3) * y6 := by dsimp only [e_l0, e_l1, e_l2, e_l4]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - u4 := by rw [h0]; positivity
    linarith only [h1]
  have c_3 : y4 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - y4 = (24 / 5) * M ^ 2 + (1 / 10) * e_l0 + (1 / 10) * e_l1 + (1 / 10) * e_l2 + (1 / 10) * e_l4 + 2 * y2 + 2 * y3 + (3 / 5) * u4 + (3 / 5) * dx6 + 1 * y6 := by dsimp only [e_l0, e_l1, e_l2, e_l4]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - y4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2, c_3⟩

private lemma p2b_farkas_contract_2 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ} {M : ℝ}
    (h_u1_0 : 0 ≤ u1) (h_y1_0 : 0 ≤ y1) (h_u2_0 : 0 ≤ u2) (h_y2_0 : 0 ≤ y2) (h_x5_0 : 0 ≤ x5) (h_y5_0 : 0 ≤ y5) (h_dx6_0 : 0 ≤ dx6) (h_y6_0 : 0 ≤ y6) (h_y0_0 : 0 ≤ y0) (b_u1 : u1 ≤ M) (b_y1 : y1 ≤ M) (b_u2 : u2 ≤ M) (b_y2 : y2 ≤ M) (b_x5 : x5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6 : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx0_lo : -M ≤ dx0) (b_dx0_hi : dx0 ≤ M) (b_y0 : y0 ≤ M) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    x5 ≤ 8 * M ^ 2 ∧ y5 ≤ 8 * M ^ 2 ∧ dx6 ≤ 8 * M ^ 2 ∧ y6 ≤ 8 * M ^ 2 := by
  set e_l0 : ℝ := 6 * u1 - 10 * y1 - 6 * u2 - 10 * y2 + 8 * M ^ 2
  have l0 : 0 ≤ e_l0 := by nlinarith only [q12, h_u1_0, b_u1, h_y1_0, b_y1, h_u2_0, b_u2, h_y2_0, b_y2]
  set e_l3 : ℝ := - 6 * x5 - 10 * y5 + 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l3 : 0 ≤ e_l3 := by nlinarith only [q56, h_x5_0, b_x5, h_y5_0, b_y5, h_dx6_0, b_dx6, h_y6_0, b_y6]
  set e_l4 : ℝ := - 6 * u1 + 10 * y1 - 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l4 : 0 ≤ e_l4 := by nlinarith only [q61, h_u1_0, b_u1, h_y1_0, b_y1, h_dx6_0, b_dx6, h_y6_0, b_y6]
  set e_l5 : ℝ := - 6 * u1 - 10 * y1 - 6 * dx0 - 10 * y0 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q01, h_u1_0, b_u1, h_y1_0, b_y1, b_dx0_lo, b_dx0_hi, h_y0_0, b_y0]
  set e_l6 : ℝ := - 6 * x5 + 10 * y5 + 6 * dx0 - 10 * y0 + 8 * M ^ 2
  have l6 : 0 ≤ e_l6 := by nlinarith only [q50, h_x5_0, b_x5, h_y5_0, b_y5, b_dx0_lo, b_dx0_hi, h_y0_0, b_y0]
  have c_0 : x5 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - x5 = (16 / 3) * M ^ 2 + (1 / 12) * e_l3 + (1 / 12) * e_l4 + (1 / 12) * e_l5 + (1 / 12) * e_l6 + 1 * u1 + (5 / 3) * y6 + (5 / 3) * y0 := by dsimp only [e_l3, e_l4, e_l5, e_l6]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - x5 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : y5 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - y5 = (28 / 5) * M ^ 2 + (1 / 10) * e_l0 + (1 / 10) * e_l3 + (1 / 10) * e_l4 + (3 / 5) * u2 + 1 * y2 + (3 / 5) * x5 + 2 * y6 := by dsimp only [e_l0, e_l3, e_l4]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - y5 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : dx6 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - dx6 = (16 / 3) * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l4 + 1 * u2 + (5 / 3) * y2 + (5 / 3) * y6 := by dsimp only [e_l0, e_l4]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have c_3 : y6 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - y6 = (34 / 5) * M ^ 2 + (1 / 20) * e_l0 + (1 / 20) * e_l3 + (1 / 20) * e_l4 + (3 / 10) * u2 + (1 / 2) * y2 + (3 / 10) * x5 + (1 / 2) * y5 := by dsimp only [e_l0, e_l3, e_l4]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - y6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2, c_3⟩

private lemma p2b_farkas_contract_3 {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ} {M : ℝ}
    (h_u1_0 : 0 ≤ u1) (h_y1_0 : 0 ≤ y1) (h_u2_0 : 0 ≤ u2) (h_y2_0 : 0 ≤ y2) (h_x5_0 : 0 ≤ x5) (h_y5_0 : 0 ≤ y5) (h_dx6_0 : 0 ≤ dx6) (h_y6_0 : 0 ≤ y6) (h_y0_0 : 0 ≤ y0) (b_u1 : u1 ≤ M) (b_y1 : y1 ≤ M) (b_u2 : u2 ≤ M) (b_y2 : y2 ≤ M) (b_x5 : x5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6 : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx0_lo : -M ≤ dx0) (b_dx0_hi : dx0 ≤ M) (b_y0 : y0 ≤ M) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    dx0 ≤ 8 * M ^ 2 ∧ -(8 * M ^ 2) ≤ dx0 ∧ y0 ≤ 8 * M ^ 2 := by
  set e_l0 : ℝ := 6 * u1 - 10 * y1 - 6 * u2 - 10 * y2 + 8 * M ^ 2
  have l0 : 0 ≤ e_l0 := by nlinarith only [q12, h_u1_0, b_u1, h_y1_0, b_y1, h_u2_0, b_u2, h_y2_0, b_y2]
  set e_l3 : ℝ := - 6 * x5 - 10 * y5 + 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l3 : 0 ≤ e_l3 := by nlinarith only [q56, h_x5_0, b_x5, h_y5_0, b_y5, h_dx6_0, b_dx6, h_y6_0, b_y6]
  set e_l4 : ℝ := - 6 * u1 + 10 * y1 - 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l4 : 0 ≤ e_l4 := by nlinarith only [q61, h_u1_0, b_u1, h_y1_0, b_y1, h_dx6_0, b_dx6, h_y6_0, b_y6]
  set e_l5 : ℝ := - 6 * u1 - 10 * y1 - 6 * dx0 - 10 * y0 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q01, h_u1_0, b_u1, h_y1_0, b_y1, b_dx0_lo, b_dx0_hi, h_y0_0, b_y0]
  set e_l6 : ℝ := - 6 * x5 + 10 * y5 + 6 * dx0 - 10 * y0 + 8 * M ^ 2
  have l6 : 0 ≤ e_l6 := by nlinarith only [q50, h_x5_0, b_x5, h_y5_0, b_y5, b_dx0_lo, b_dx0_hi, h_y0_0, b_y0]
  have c_0 : dx0 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - dx0 = (20 / 3) * M ^ 2 + (1 / 6) * e_l5 + 1 * u1 + (5 / 3) * y1 + (5 / 3) * y0 := by dsimp only [e_l5]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - dx0 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : -(8 * M ^ 2) ≤ dx0 := by
    have h0 : dx0 + 8 * M ^ 2 = (8 / 3) * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l3 + (1 / 6) * e_l4 + (1 / 6) * e_l6 + 1 * u2 + (5 / 3) * y2 + 2 * x5 + (10 / 3) * y6 + (5 / 3) * y0 := by dsimp only [e_l0, e_l3, e_l4, e_l6]; ring
    have h1 : 0 ≤ dx0 + 8 * M ^ 2 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : y0 ≤ 8 * M ^ 2 := by
    have h0 : 8 * M ^ 2 - y0 = (32 / 5) * M ^ 2 + (1 / 20) * e_l3 + (1 / 20) * e_l4 + (1 / 20) * e_l5 + (1 / 20) * e_l6 + (3 / 5) * u1 + (3 / 5) * x5 + 1 * y6 := by dsimp only [e_l3, e_l4, e_l5, e_l6]; ring
    have h1 : 0 ≤ 8 * M ^ 2 - y0 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2⟩

private lemma p2b_farkas_contract {u1 : ℝ} {y1 : ℝ} {u2 : ℝ} {y2 : ℝ} {u3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {x5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx0 : ℝ} {y0 : ℝ} {M : ℝ}
    (h_u1_0 : 0 ≤ u1) (h_y1_0 : 0 ≤ y1) (h_u2_0 : 0 ≤ u2) (h_y2_0 : 0 ≤ y2) (h_u3_0 : 0 ≤ u3) (h_y3_0 : 0 ≤ y3) (h_u4_0 : 0 ≤ u4) (h_y4_0 : 0 ≤ y4) (h_x5_0 : 0 ≤ x5) (h_y5_0 : 0 ≤ y5) (h_dx6_0 : 0 ≤ dx6) (h_y6_0 : 0 ≤ y6) (h_y0_0 : 0 ≤ y0) (b_u1 : u1 ≤ M) (b_y1 : y1 ≤ M) (b_u2 : u2 ≤ M) (b_y2 : y2 ≤ M) (b_u3 : u3 ≤ M) (b_y3 : y3 ≤ M) (b_u4 : u4 ≤ M) (b_y4 : y4 ≤ M) (b_x5 : x5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6 : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx0_lo : -M ≤ dx0) (b_dx0_hi : dx0 ≤ M) (b_y0 : y0 ≤ M) (q12 : 34 ≤ (3 + u1 - u2) ^ 2 + (5 - y1 - y2) ^ 2) (q23 : 34 ≤ (3 + u2 - u3) ^ 2 + (5 - y2 - y3) ^ 2) (q34 : 34 ≤ (3 + u3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q56 : 34 ≤ (3 - x5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q61 : 34 ≤ (3 - u1 - dx6) ^ 2 + (5 + y1 - y6) ^ 2) (q01 : 34 ≤ (3 - u1 - dx0) ^ 2 + (5 - y1 - y0) ^ 2) (q50 : 34 ≤ (3 - x5 + dx0) ^ 2 + (5 + y5 - y0) ^ 2) :
    u1 ≤ 8 * M ^ 2 ∧ y1 ≤ 8 * M ^ 2 ∧ u2 ≤ 8 * M ^ 2 ∧ y2 ≤ 8 * M ^ 2 ∧ u3 ≤ 8 * M ^ 2 ∧ y3 ≤ 8 * M ^ 2 ∧ u4 ≤ 8 * M ^ 2 ∧ y4 ≤ 8 * M ^ 2 ∧ x5 ≤ 8 * M ^ 2 ∧ y5 ≤ 8 * M ^ 2 ∧ dx6 ≤ 8 * M ^ 2 ∧ y6 ≤ 8 * M ^ 2 ∧ dx0 ≤ 8 * M ^ 2 ∧ -(8 * M ^ 2) ≤ dx0 ∧ y0 ≤ 8 * M ^ 2 := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p2b_farkas_contract_0 h_u1_0 h_y1_0 h_u2_0 h_y2_0 h_u3_0 h_y3_0 h_x5_0 h_y5_0 h_dx6_0 h_y6_0 h_y0_0 b_u1 b_y1 b_u2 b_y2 b_u3 b_y3 b_x5 b_y5 b_dx6 b_y6 b_dx0_lo b_dx0_hi b_y0 q12 q23 q56 q61 q01 q50
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p2b_farkas_contract_1 h_u1_0 h_y1_0 h_u2_0 h_y2_0 h_u3_0 h_y3_0 h_u4_0 h_y4_0 h_dx6_0 h_y6_0 b_u1 b_y1 b_u2 b_y2 b_u3 b_y3 b_u4 b_y4 b_dx6 b_y6 q12 q23 q34 q61
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p2b_farkas_contract_2 h_u1_0 h_y1_0 h_u2_0 h_y2_0 h_x5_0 h_y5_0 h_dx6_0 h_y6_0 h_y0_0 b_u1 b_y1 b_u2 b_y2 b_x5 b_y5 b_dx6 b_y6 b_dx0_lo b_dx0_hi b_y0 q12 q56 q61 q01 q50
  obtain ⟨h_3_0, h_3_1, h_3_2⟩ := p2b_farkas_contract_3 h_u1_0 h_y1_0 h_u2_0 h_y2_0 h_x5_0 h_y5_0 h_dx6_0 h_y6_0 h_y0_0 b_u1 b_y1 b_u2 b_y2 b_x5 b_y5 b_dx6 b_y6 b_dx0_lo b_dx0_hi b_y0 q12 q56 q61 q01 q50
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0, h_3_1, h_3_2⟩

private lemma p3_farkas_r1_0 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (3 / 4)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 5)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 2)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 5)) (h_dx2_lo : -1 ≤ dx2) (h_dx2_hi : dx2 ≤ (3 / 4)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 5)) (h_dx3_lo : -(3 / 4) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ 2) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (3 / 4)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 5)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    dx1 ≤ (9 / 10) ∧ y1 ≤ (7 / 20) ∧ -(9 / 20) ≤ dx2 ∧ dx2 ≤ (9 / 20) := by
  set e_01 : ℝ := ((9 / 4) + (9 / 2)) * (3 - x0 + dx1) + ((19 / 5) + 5) * (5 - y0 - y1) - (34 + (9 / 4) * (9 / 2) + (19 / 5) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (9 / 4)) (xhi := (9 / 2)) (ylo := (19 / 5)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((1 / 2) + (15 / 4)) * (3 - dx1 + dx2) + ((19 / 5) + 5) * (5 - y1 - y2) - (34 + (1 / 2) * (15 / 4) + (19 / 5) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (1 / 2)) (xhi := (15 / 4)) (ylo := (19 / 5)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_34 : ℝ := ((9 / 4) + (15 / 4)) * (3 - dx3 - u4) + ((12 / 5) + 5) * (5 - y3 - y4) - (34 + (9 / 4) * (15 / 4) + (12 / 5) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (9 / 4)) (xhi := (15 / 4)) (ylo := (12 / 5)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((9 / 2) + 7) * (6 - dx2 + dx3) + (-(3 / 5) + 2) * (- y2 + y3) - (34 + (9 / 2) * 7 + -(3 / 5) * 2)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (9 / 2)) (xhi := 7) (ylo := -(3 / 5)) (yhi := 2) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : dx1 ≤ (9 / 10) := by
    have h0 : (9 / 10) - dx1 = (23653 / 578680) + (4 / 17) * e_12 + (14 / 851) * e_34 + (2 / 23) * e_23 + (176 / 85) * y1 + (4286 / 1955) * y2 + (767 / 851) * (-dx3) + (84 / 851) * u4 + (14 / 115) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (9 / 10) - dx1 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y1 ≤ (7 / 20) := by
    have h0 : (7 / 20) - y1 = (12125251 / 263605760) + (85 / 1936) * e_01 + (135 / 1936) * e_12 + (16065 / 3295072) * e_34 + (2295 / 89056) * e_23 + (2295 / 7744) * x0 + (17 / 44) * y0 + (57861 / 89056) * y2 + (1760265 / 6590144) * (-dx3) + (48195 / 1647536) * u4 + (3213 / 89056) * y4 := by dsimp only [e_01, e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (7 / 20) - y1 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : -(9 / 20) ≤ dx2 := by
    have h0 : dx2 - -(9 / 20) = (3 / 340) + (4 / 17) * e_12 + 1 * dx1 + (176 / 85) * y1 + (176 / 85) * y2 := by dsimp only [e_12]; ring
    have h1 : 0 ≤ dx2 - -(9 / 20) := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : dx2 ≤ (9 / 20) := by
    have h0 : (9 / 20) - dx2 = (1091 / 34040) + (14 / 851) * e_34 + (2 / 23) * e_23 + (14 / 115) * y2 + (767 / 851) * (-dx3) + (84 / 851) * u4 + (14 / 115) * y4 := by dsimp only [e_34, e_23]; ring
    have h1 : 0 ≤ (9 / 20) - dx2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r1_1 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (3 / 4)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 5)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 2)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 5)) (h_dx2_lo : -1 ≤ dx2) (h_dx2_hi : dx2 ≤ (3 / 4)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 5)) (h_dx3_lo : -(3 / 4) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ 2) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (3 / 4)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 5)) (h_dx5_lo : -1 ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : -1 ≤ dx6) (h_dx6_hi : dx6 ≤ 1) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (h_dx7_lo : -2 ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 2)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ 2) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    y2 ≤ (2 / 5) ∧ y3 ≤ (7 / 10) ∧ y5 ≤ 1 ∧ y7 ≤ (33 / 20) := by
  set e_01 : ℝ := ((9 / 4) + (9 / 2)) * (3 - x0 + dx1) + ((19 / 5) + 5) * (5 - y0 - y1) - (34 + (9 / 4) * (9 / 2) + (19 / 5) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (9 / 4)) (xhi := (9 / 2)) (ylo := (19 / 5)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((1 / 2) + (15 / 4)) * (3 - dx1 + dx2) + ((19 / 5) + 5) * (5 - y1 - y2) - (34 + (1 / 2) * (15 / 4) + (19 / 5) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (1 / 2)) (xhi := (15 / 4)) (ylo := (19 / 5)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((1 / 2) + 4) * (3 - dx1 + dx5) + (3 + (28 / 5)) * (5 + y1 - y5) - (34 + (1 / 2) * 4 + 3 * (28 / 5))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (1 / 2)) (xhi := 4) (ylo := 3) (yhi := (28 / 5)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := (1 + 5) * (3 - dx5 + dx6) + (1 + 5) * (5 - y5 - y6) - (34 + 1 * 5 + 1 * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := 1) (xhi := 5) (ylo := 1) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_63 : ℝ := ((5 / 4) + 4) * (3 + dx3 - dx6) + (3 + 7) * (5 - y3 + y6) - (34 + (5 / 4) * 4 + 3 * 7)
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (5 / 4)) (xhi := 4) (ylo := 3) (yhi := 7) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := (0 + (11 / 2)) * (3 - dx6 + dx7) + (1 + 5) * (5 - y6 - y7) - (34 + 0 * (11 / 2) + 1 * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := 0) (xhi := (11 / 2)) (ylo := 1) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((3 / 4) + 5) * (3 - u4 - dx7) + (3 + (28 / 5)) * (5 + y4 - y7) - (34 + (3 / 4) * 5 + 3 * (28 / 5))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (3 / 4)) (xhi := 5) (ylo := 3) (yhi := (28 / 5)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((9 / 4) + (15 / 4)) * (3 - dx3 - u4) + ((12 / 5) + 5) * (5 - y3 - y4) - (34 + (9 / 4) * (15 / 4) + (12 / 5) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (9 / 4)) (xhi := (15 / 4)) (ylo := (12 / 5)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((9 / 2) + 7) * (6 - dx2 + dx3) + (-(3 / 5) + 2) * (- y2 + y3) - (34 + (9 / 2) * 7 + -(3 / 5) * 2)
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (9 / 2)) (xhi := 7) (ylo := -(3 / 5)) (yhi := 2) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_lo : 0 ≤ dx3 - -(3 / 4) := sub_nonneg.mpr h_dx3_lo
  have d_dx6_lo : 0 ≤ dx6 - -1 := sub_nonneg.mpr h_dx6_lo
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have d_y4_hi : 0 ≤ (3 / 5) - y4 := sub_nonneg.mpr h_y4_hi
  have d_dx6_hi : 0 ≤ 1 - dx6 := sub_nonneg.mpr h_dx6_hi
  have b_0 : y2 ≤ (2 / 5) := by
    have h0 : (2 / 5) - y2 = (51517 / 6343280) + (230 / 2143) * e_12 + (595 / 79291) * e_34 + (85 / 2143) * e_23 + (1955 / 4286) * dx1 + (2024 / 2143) * y1 + (65195 / 158582) * (-dx3) + (3570 / 79291) * u4 + (119 / 2143) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (2 / 5) - y2 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y3 ≤ (7 / 10) := by
    have h0 : (7 / 10) - y3 = (47 / 2960) + (5 / 37) * e_34 + (30 / 37) * (dx3 - -(3 / 4)) + (30 / 37) * u4 + 1 * y4 := by dsimp only [e_34]; ring
    have h1 : 0 ≤ (7 / 10) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y5 ≤ 1 := by
    have h0 : 1 - y5 = (2864269 / 116663360) + (7615 / 126808) * e_01 + (1845 / 126808) * e_12 + (10 / 131) * e_15 + (15 / 262) * e_56 + (43911 / 58331680) * e_63 + (31365 / 5833168) * e_23 + (205605 / 507232) * x0 + (1523 / 2882) * y0 + (790767 / 5833168) * y2 + (15350031 / 233326720) * (-dx3) + (79228269 / 233326720) * (1 - dx6) + (1959849 / 5833168) * y6 := by dsimp only [e_01, e_12, e_15, e_56, e_63, e_23]; ring
    have h1 : 0 ≤ 1 - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y7 ≤ (33 / 20) := by
    have h0 : (33 / 20) - y7 = (49 / 8180) + (115 / 1636) * e_67 + (55 / 818) * e_74 + (1265 / 3272) * u4 + (473 / 818) * ((3 / 5) - y4) + (1265 / 3272) * (dx6 - -1) + (345 / 818) * y6 := by dsimp only [e_67, e_74]; ring
    have h1 : 0 ≤ (33 / 20) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r1 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (3 / 4)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 5)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 2)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 5)) (h_dx2_lo : -1 ≤ dx2) (h_dx2_hi : dx2 ≤ (3 / 4)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 5)) (h_dx3_lo : -(3 / 4) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ 2) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (3 / 4)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 5)) (h_dx5_lo : -1 ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : -1 ≤ dx6) (h_dx6_hi : dx6 ≤ 1) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (h_dx7_lo : -2 ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 2)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ 2) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    dx1 ≤ (9 / 10) ∧ y1 ≤ (7 / 20) ∧ -(9 / 20) ≤ dx2 ∧ dx2 ≤ (9 / 20) ∧ y2 ≤ (2 / 5) ∧ y3 ≤ (7 / 10) ∧ y5 ≤ 1 ∧ y7 ≤ (33 / 20) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p3_farkas_r1_0 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi q01 q12 q34 q23
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p3_farkas_r1_1 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q63 q67 q74 q34 q23
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3⟩

private lemma p3_farkas_r2_0 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (3 / 4)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 5)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (9 / 10)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (7 / 20)) (h_dx2_lo : -(9 / 20) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 20)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (2 / 5)) (h_dx3_lo : -(3 / 4) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 10)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (3 / 4)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 5)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    x0 ≤ (1 / 2) ∧ y0 ≤ (7 / 20) ∧ dx1 ≤ (3 / 8) ∧ y1 ≤ (3 / 20) := by
  set e_01 : ℝ := ((9 / 4) + (39 / 10)) * (3 - x0 + dx1) + ((81 / 20) + 5) * (5 - y0 - y1) - (34 + (9 / 4) * (39 / 10) + (81 / 20) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (9 / 4)) (xhi := (39 / 10)) (ylo := (81 / 20)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((33 / 20) + (69 / 20)) * (3 - dx1 + dx2) + ((17 / 4) + 5) * (5 - y1 - y2) - (34 + (33 / 20) * (69 / 20) + (17 / 4) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (33 / 20)) (xhi := (69 / 20)) (ylo := (17 / 4)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_34 : ℝ := ((9 / 4) + (15 / 4)) * (3 - dx3 - u4) + ((37 / 10) + 5) * (5 - y3 - y4) - (34 + (9 / 4) * (15 / 4) + (37 / 10) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (9 / 4)) (xhi := (15 / 4)) (ylo := (37 / 10)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((24 / 5) + (129 / 20)) * (6 - dx2 + dx3) + (-(2 / 5) + (7 / 10)) * (- y2 + y3) - (34 + (24 / 5) * (129 / 20) + -(2 / 5) * (7 / 10))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (24 / 5)) (xhi := (129 / 20)) (ylo := -(2 / 5)) (yhi := (7 / 10)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : x0 ≤ (1 / 2) := by
    have h0 : (1 / 2) - x0 = (1136099 / 60639000) + (20 / 123) * e_01 + (10 / 51) * e_12 + (4 / 1305) * e_34 + (4 / 45) * e_23 + (181 / 123) * y0 + (13739 / 4182) * y1 + (4693 / 2550) * y2 + (427 / 435) * (-dx3) + (8 / 435) * u4 + (2 / 75) * y4 := by dsimp only [e_01, e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (1 / 2) - x0 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y0 ≤ (7 / 20) := by
    have h0 : (7 / 20) - y0 = (2048149 / 89233000) + (20 / 181) * e_01 + (410 / 3077) * e_12 + (164 / 78735) * e_34 + (164 / 2715) * e_23 + (123 / 181) * x0 + (13739 / 6154) * y1 + (192413 / 153850) * y2 + (17507 / 26245) * (-dx3) + (328 / 26245) * u4 + (82 / 4525) * y4 := by dsimp only [e_01, e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (7 / 20) - y0 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx1 ≤ (3 / 8) := by
    have h0 : (3 / 8) - dx1 = (1291 / 369750) + (10 / 51) * e_12 + (4 / 1305) * e_34 + (4 / 45) * e_23 + (185 / 102) * y1 + (4693 / 2550) * y2 + (427 / 435) * (-dx3) + (8 / 435) * u4 + (2 / 75) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (3 / 8) - dx1 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y1 ≤ (3 / 20) := by
    have h0 : (3 / 20) - y1 = (174731 / 49803875) + (680 / 13739) * e_01 + (820 / 13739) * e_12 + (5576 / 5976465) * e_34 + (5576 / 206085) * e_23 + (4182 / 13739) * x0 + (6154 / 13739) * y0 + (192413 / 343475) * y2 + (595238 / 1992155) * (-dx3) + (11152 / 1992155) * u4 + (2788 / 343475) * y4 := by dsimp only [e_01, e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (3 / 20) - y1 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r2_1 {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ}
    (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (9 / 10)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (7 / 20)) (h_dx2_lo : -(9 / 20) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 20)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (2 / 5)) (h_dx3_lo : -(3 / 4) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 10)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (3 / 4)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 5)) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    -(1 / 8) ≤ dx2 ∧ dx2 ≤ (11 / 40) ∧ y2 ≤ (9 / 40) ∧ -(2 / 5) ≤ dx3 := by
  set e_12 : ℝ := ((33 / 20) + (69 / 20)) * (3 - dx1 + dx2) + ((17 / 4) + 5) * (5 - y1 - y2) - (34 + (33 / 20) * (69 / 20) + (17 / 4) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (33 / 20)) (xhi := (69 / 20)) (ylo := (17 / 4)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_34 : ℝ := ((9 / 4) + (15 / 4)) * (3 - dx3 - u4) + ((37 / 10) + 5) * (5 - y3 - y4) - (34 + (9 / 4) * (15 / 4) + (37 / 10) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (9 / 4)) (xhi := (15 / 4)) (ylo := (37 / 10)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((24 / 5) + (129 / 20)) * (6 - dx2 + dx3) + (-(2 / 5) + (7 / 10)) * (- y2 + y3) - (34 + (24 / 5) * (129 / 20) + -(2 / 5) * (7 / 10))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (24 / 5)) (xhi := (129 / 20)) (ylo := -(2 / 5)) (yhi := (7 / 10)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : -(1 / 8) ≤ dx2 := by
    have h0 : dx2 - -(1 / 8) = (1 / 170) + (10 / 51) * e_12 + 1 * dx1 + (185 / 102) * y1 + (185 / 102) * y2 := by dsimp only [e_12]; ring
    have h1 : 0 ≤ dx2 - -(1 / 8) := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : dx2 ≤ (11 / 40) := by
    have h0 : (11 / 40) - dx2 = (1967 / 87000) + (4 / 1305) * e_34 + (4 / 45) * e_23 + (2 / 75) * y2 + (427 / 435) * (-dx3) + (8 / 435) * u4 + (2 / 75) * y4 := by dsimp only [e_34, e_23]; ring
    have h1 : 0 ≤ (11 / 40) - dx2 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y2 ≤ (9 / 40) := by
    have h0 : (9 / 40) - y2 = (6629 / 286520) + (500 / 4693) * e_12 + (680 / 408291) * e_34 + (680 / 14079) * e_23 + (2550 / 4693) * dx1 + (4625 / 4693) * y1 + (72590 / 136097) * (-dx3) + (1360 / 136097) * u4 + (68 / 4693) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (9 / 40) - y2 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : -(2 / 5) ≤ dx3 := by
    have h0 : dx3 - -(2 / 5) = (31259 / 1451800) + (1450 / 7259) * e_12 + (4 / 1281) * e_34 + (116 / 1281) * e_23 + (435 / 427) * dx1 + (26825 / 14518) * y1 + (136097 / 72590) * y2 + (8 / 427) * u4 + (58 / 2135) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ dx3 - -(2 / 5) := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r2_2 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (3 / 4)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 5)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (9 / 10)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (7 / 20)) (h_dx2_lo : -(9 / 20) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 20)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (2 / 5)) (h_dx3_lo : -(3 / 4) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 10)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (3 / 4)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 5)) (h_dx5_lo : -1 ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 1) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    y3 ≤ (7 / 20) ∧ u4 ≤ (19 / 40) ∧ y4 ≤ (13 / 40) ∧ -(5 / 8) ≤ dx5 := by
  set e_01 : ℝ := ((9 / 4) + (39 / 10)) * (3 - x0 + dx1) + ((81 / 20) + 5) * (5 - y0 - y1) - (34 + (9 / 4) * (39 / 10) + (81 / 20) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (9 / 4)) (xhi := (39 / 10)) (ylo := (81 / 20)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((33 / 20) + (69 / 20)) * (3 - dx1 + dx2) + ((17 / 4) + 5) * (5 - y1 - y2) - (34 + (33 / 20) * (69 / 20) + (17 / 4) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (33 / 20)) (xhi := (69 / 20)) (ylo := (17 / 4)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((11 / 10) + 4) * (3 - dx1 + dx5) + (4 + (107 / 20)) * (5 + y1 - y5) - (34 + (11 / 10) * 4 + 4 * (107 / 20))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (11 / 10)) (xhi := 4) (ylo := 4) (yhi := (107 / 20)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_34 : ℝ := ((9 / 4) + (15 / 4)) * (3 - dx3 - u4) + ((37 / 10) + 5) * (5 - y3 - y4) - (34 + (9 / 4) * (15 / 4) + (37 / 10) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (9 / 4)) (xhi := (15 / 4)) (ylo := (37 / 10)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((24 / 5) + (129 / 20)) * (6 - dx2 + dx3) + (-(2 / 5) + (7 / 10)) * (- y2 + y3) - (34 + (24 / 5) * (129 / 20) + -(2 / 5) * (7 / 10))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (24 / 5)) (xhi := (129 / 20)) (ylo := -(2 / 5)) (yhi := (7 / 10)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : y3 ≤ (7 / 20) := by
    have h0 : (7 / 20) - y3 = (1413 / 58072) + (1000 / 7259) * e_12 + (50 / 427) * e_34 + (80 / 1281) * e_23 + (300 / 427) * dx1 + (9250 / 7259) * y1 + (9386 / 7259) * y2 + (300 / 427) * u4 + (435 / 427) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (7 / 20) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : u4 ≤ (19 / 40) := by
    have h0 : (19 / 40) - u4 = (2339 / 204000) + (10 / 51) * e_12 + (1 / 6) * e_34 + (4 / 45) * e_23 + 1 * dx1 + (185 / 102) * y1 + (4693 / 2550) * y2 + (427 / 300) * y3 + (29 / 20) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (19 / 40) - u4 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y4 ≤ (13 / 40) := by
    have h0 : (13 / 40) - y4 = (787 / 147900) + (200 / 1479) * e_12 + (10 / 87) * e_34 + (16 / 261) * e_23 + (20 / 29) * dx1 + (1850 / 1479) * y1 + (9386 / 7395) * y2 + (427 / 435) * y3 + (20 / 29) * u4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (13 / 40) - y4 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : -(5 / 8) ≤ dx5 := by
    have h0 : dx5 - -(5 / 8) = (107027533 / 5079995250) + (2480 / 13739) * e_01 + (890 / 41217) * e_12 + (10 / 51) * e_15 + (6052 / 17929395) * e_34 + (6052 / 618255) * e_23 + (15252 / 13739) * x0 + (22444 / 13739) * y0 + (417677 / 2060850) * y2 + (646051 / 5976465) * (-dx3) + (12104 / 5976465) * u4 + (3026 / 1030425) * y4 + (11 / 6) * y5 := by dsimp only [e_01, e_12, e_15, e_34, e_23]; ring
    have h1 : 0 ≤ dx5 - -(5 / 8) := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r2_3 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (3 / 4)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 5)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (9 / 10)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (7 / 20)) (h_dx2_lo : -(9 / 20) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 20)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (2 / 5)) (h_dx3_lo : -(3 / 4) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 10)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (3 / 4)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 5)) (h_dx5_lo : -1 ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 1) (h_dx6_lo : -1 ≤ dx6) (h_dx6_hi : dx6 ≤ 1) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (h_dx7_lo : -2 ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 2)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (33 / 20)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    y5 ≤ (7 / 10) ∧ -(39 / 40) ≤ dx6 ∧ y6 ≤ (17 / 10) ∧ dx7 ≤ (59 / 40) := by
  set e_01 : ℝ := ((9 / 4) + (39 / 10)) * (3 - x0 + dx1) + ((81 / 20) + 5) * (5 - y0 - y1) - (34 + (9 / 4) * (39 / 10) + (81 / 20) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (9 / 4)) (xhi := (39 / 10)) (ylo := (81 / 20)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((33 / 20) + (69 / 20)) * (3 - dx1 + dx2) + ((17 / 4) + 5) * (5 - y1 - y2) - (34 + (33 / 20) * (69 / 20) + (17 / 4) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (33 / 20)) (xhi := (69 / 20)) (ylo := (17 / 4)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((11 / 10) + 4) * (3 - dx1 + dx5) + (4 + (107 / 20)) * (5 + y1 - y5) - (34 + (11 / 10) * 4 + 4 * (107 / 20))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (11 / 10)) (xhi := 4) (ylo := 4) (yhi := (107 / 20)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := (1 + 5) * (3 - dx5 + dx6) + (2 + 5) * (5 - y5 - y6) - (34 + 1 * 5 + 2 * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := 1) (xhi := 5) (ylo := 2) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((31 / 20) + (89 / 20)) * (3 - dx2 + dx6) + ((23 / 5) + 7) * (5 - y2 + y6) - (34 + (31 / 20) * (89 / 20) + (23 / 5) * 7)
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (31 / 20)) (xhi := (89 / 20)) (ylo := (23 / 5)) (yhi := 7) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := ((5 / 4) + 4) * (3 + dx3 - dx6) + ((43 / 10) + 7) * (5 - y3 + y6) - (34 + (5 / 4) * 4 + (43 / 10) * 7)
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (5 / 4)) (xhi := 4) (ylo := (43 / 10)) (yhi := 7) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := (0 + (11 / 2)) * (3 - dx6 + dx7) + ((27 / 20) + 5) * (5 - y6 - y7) - (34 + 0 * (11 / 2) + (27 / 20) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := 0) (xhi := (11 / 2)) (ylo := (27 / 20)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((3 / 4) + 5) * (3 - u4 - dx7) + ((67 / 20) + (28 / 5)) * (5 + y4 - y7) - (34 + (3 / 4) * 5 + (67 / 20) * (28 / 5))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (3 / 4)) (xhi := 5) (ylo := (67 / 20)) (yhi := (28 / 5)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((9 / 4) + (15 / 4)) * (3 - dx3 - u4) + ((37 / 10) + 5) * (5 - y3 - y4) - (34 + (9 / 4) * (15 / 4) + (37 / 10) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (9 / 4)) (xhi := (15 / 4)) (ylo := (37 / 10)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((24 / 5) + (129 / 20)) * (6 - dx2 + dx3) + (-(2 / 5) + (7 / 10)) * (- y2 + y3) - (34 + (24 / 5) * (129 / 20) + -(2 / 5) * (7 / 10))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (24 / 5)) (xhi := (129 / 20)) (ylo := -(2 / 5)) (yhi := (7 / 10)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have d_dx6_hi : 0 ≤ 1 - dx6 := sub_nonneg.mpr h_dx6_hi
  have b_0 : y5 ≤ (7 / 10) := by
    have h0 : (7 / 10) - y5 = (1224770443 / 79177857000) + (2480 / 41217) * e_01 + (890 / 123651) * e_12 + (10 / 153) * e_15 + (1 / 18) * e_56 + (35 / 1017) * e_63 + (6052 / 1854765) * e_23 + (5084 / 13739) * x0 + (22444 / 41217) * y0 + (417677 / 6182550) * y2 + (1349977 / 6210028) * (-dx3) + (2398273 / 6182550) * y3 + (69 / 452) * (1 - dx6) := by dsimp only [e_01, e_12, e_15, e_56, e_63, e_23]; ring
    have h1 : 0 ≤ (7 / 10) - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : -(39 / 40) ≤ dx6 := by
    have h0 : dx6 - -(39 / 40) = (3136349 / 137357280) + (470 / 9231) * e_01 + (350 / 4743) * e_12 + (580 / 4743) * e_15 + (29 / 279) * e_56 + (35 / 558) * e_62 + (1927 / 6154) * x0 + (47 / 102) * y0 + (4227 / 6154) * dx1 + (4459 / 3162) * y2 + (58 / 31) * y5 := by dsimp only [e_01, e_12, e_15, e_56, e_62]; ring
    have h1 : 0 ≤ dx6 - -(39 / 40) := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y6 ≤ (17 / 10) := by
    have h0 : (17 / 10) - y6 = (8311231 / 868567400) + (393800 / 4342837) * e_12 + (550 / 6511) * e_15 + (55 / 766) * e_56 + (30 / 383) * e_67 + (660 / 8809) * e_74 + (19690 / 255461) * e_34 + (31504 / 766383) * e_23 + (228195 / 255461) * dx1 + (425205 / 8685674) * y1 + (18481034 / 21714185) * y2 + (840763 / 1277305) * y3 + (228195 / 255461) * u4 + (495 / 383) * y5 + (20577 / 17618) * y7 := by dsimp only [e_12, e_15, e_56, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (17 / 10) - y6 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : dx7 ≤ (59 / 40) := by
    have h0 : (59 / 40) - dx7 = (96227 / 4252125) + (7160 / 34017) * e_12 + (4 / 23) * e_74 + (358 / 2001) * e_34 + (2864 / 30015) * e_23 + (716 / 667) * dx1 + (66230 / 34017) * y1 + (1680094 / 850425) * y2 + (76433 / 50025) * y3 + (1383 / 667) * u4 + (179 / 115) * y7 := by dsimp only [e_12, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (59 / 40) - dx7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r2_4 {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (9 / 10)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (7 / 20)) (h_dx2_lo : -(9 / 20) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 20)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (2 / 5)) (h_dx3_lo : -(3 / 4) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 10)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (3 / 4)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 5)) (h_dx5_lo : -1 ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 1) (h_dx6_lo : -1 ≤ dx6) (h_dx6_hi : dx6 ≤ 1) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (h_dx7_lo : -2 ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 2)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (33 / 20)) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    y7 ≤ (53 / 40) := by
  set e_12 : ℝ := ((33 / 20) + (69 / 20)) * (3 - dx1 + dx2) + ((17 / 4) + 5) * (5 - y1 - y2) - (34 + (33 / 20) * (69 / 20) + (17 / 4) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (33 / 20)) (xhi := (69 / 20)) (ylo := (17 / 4)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((11 / 10) + 4) * (3 - dx1 + dx5) + (4 + (107 / 20)) * (5 + y1 - y5) - (34 + (11 / 10) * 4 + 4 * (107 / 20))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (11 / 10)) (xhi := 4) (ylo := 4) (yhi := (107 / 20)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := (1 + 5) * (3 - dx5 + dx6) + (2 + 5) * (5 - y5 - y6) - (34 + 1 * 5 + 2 * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := 1) (xhi := 5) (ylo := 2) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((31 / 20) + (89 / 20)) * (3 - dx2 + dx6) + ((23 / 5) + 7) * (5 - y2 + y6) - (34 + (31 / 20) * (89 / 20) + (23 / 5) * 7)
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (31 / 20)) (xhi := (89 / 20)) (ylo := (23 / 5)) (yhi := 7) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_67 : ℝ := (0 + (11 / 2)) * (3 - dx6 + dx7) + ((27 / 20) + 5) * (5 - y6 - y7) - (34 + 0 * (11 / 2) + (27 / 20) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := 0) (xhi := (11 / 2)) (ylo := (27 / 20)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((3 / 4) + 5) * (3 - u4 - dx7) + ((67 / 20) + (28 / 5)) * (5 + y4 - y7) - (34 + (3 / 4) * 5 + (67 / 20) * (28 / 5))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (3 / 4)) (xhi := 5) (ylo := (67 / 20)) (yhi := (28 / 5)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((9 / 4) + (15 / 4)) * (3 - dx3 - u4) + ((37 / 10) + 5) * (5 - y3 - y4) - (34 + (9 / 4) * (15 / 4) + (37 / 10) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (9 / 4)) (xhi := (15 / 4)) (ylo := (37 / 10)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((24 / 5) + (129 / 20)) * (6 - dx2 + dx3) + (-(2 / 5) + (7 / 10)) * (- y2 + y3) - (34 + (24 / 5) * (129 / 20) + -(2 / 5) * (7 / 10))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (24 / 5)) (xhi := (129 / 20)) (ylo := -(2 / 5)) (yhi := (7 / 10)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have b_0 : y7 ≤ (53 / 40) := by
    have h0 : (53 / 40) - y7 = (1615716673 / 94343487300) + (124339000 / 943434873) * e_12 + (591100 / 32532237) * e_15 + (29555 / 1913661) * e_56 + (88090 / 1913661) * e_62 + (460 / 6859) * e_67 + (440 / 6859) * e_74 + (39380 / 596733) * e_34 + (63008 / 1790199) * e_23 + (152130 / 198911) * dx1 + (10643645 / 10144461) * y1 + (924370226 / 524130485) * y2 + (1681526 / 2983665) * y3 + (152130 / 198911) * u4 + (59110 / 212629) * y5 := by dsimp only [e_12, e_15, e_56, e_62, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (53 / 40) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact b_0

private lemma p3_farkas_r2 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (3 / 4)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 5)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (9 / 10)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (7 / 20)) (h_dx2_lo : -(9 / 20) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 20)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (2 / 5)) (h_dx3_lo : -(3 / 4) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 10)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (3 / 4)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 5)) (h_dx5_lo : -1 ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 1) (h_dx6_lo : -1 ≤ dx6) (h_dx6_hi : dx6 ≤ 1) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (h_dx7_lo : -2 ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 2)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (33 / 20)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    x0 ≤ (1 / 2) ∧ y0 ≤ (7 / 20) ∧ dx1 ≤ (3 / 8) ∧ y1 ≤ (3 / 20) ∧ -(1 / 8) ≤ dx2 ∧ dx2 ≤ (11 / 40) ∧ y2 ≤ (9 / 40) ∧ -(2 / 5) ≤ dx3 ∧ y3 ≤ (7 / 20) ∧ u4 ≤ (19 / 40) ∧ y4 ≤ (13 / 40) ∧ -(5 / 8) ≤ dx5 ∧ y5 ≤ (7 / 10) ∧ -(39 / 40) ≤ dx6 ∧ y6 ≤ (17 / 10) ∧ dx7 ≤ (59 / 40) ∧ y7 ≤ (53 / 40) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p3_farkas_r2_0 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi q01 q12 q34 q23
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p3_farkas_r2_1 h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi q12 q34 q23
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p3_farkas_r2_2 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi q01 q12 q15 q34 q23
  obtain ⟨h_3_0, h_3_1, h_3_2, h_3_3⟩ := p3_farkas_r2_3 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  have h_4_0 := p3_farkas_r2_4 h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q15 q56 q62 q67 q74 q34 q23
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0, h_3_1, h_3_2, h_3_3, h_4_0⟩

private lemma p3_farkas_r3_0 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 2)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (7 / 20)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 8)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_dx2_lo : -(1 / 8) ≤ dx2) (h_dx2_hi : dx2 ≤ (11 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (9 / 40)) (h_dx3_lo : -(2 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (19 / 40)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (13 / 40)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    x0 ≤ (13 / 50) ∧ y0 ≤ (4 / 25) ∧ dx1 ≤ (11 / 50) ∧ y1 ≤ (2 / 25) := by
  set e_01 : ℝ := ((5 / 2) + (27 / 8)) * (3 - x0 + dx1) + ((9 / 2) + 5) * (5 - y0 - y1) - (34 + (5 / 2) * (27 / 8) + (9 / 2) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (5 / 2)) (xhi := (27 / 8)) (ylo := (9 / 2)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((5 / 2) + (131 / 40)) * (3 - dx1 + dx2) + ((37 / 8) + 5) * (5 - y1 - y2) - (34 + (5 / 2) * (131 / 40) + (37 / 8) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (5 / 2)) (xhi := (131 / 40)) (ylo := (37 / 8)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_34 : ℝ := ((101 / 40) + (17 / 5)) * (3 - dx3 - u4) + ((173 / 40) + 5) * (5 - y3 - y4) - (34 + (101 / 40) * (17 / 5) + (173 / 40) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (101 / 40)) (xhi := (17 / 5)) (ylo := (173 / 40)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((213 / 40) + (49 / 8)) * (6 - dx2 + dx3) + (-(9 / 40) + (7 / 20)) * (- y2 + y3) - (34 + (213 / 40) * (49 / 8) + -(9 / 40) * (7 / 20))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (213 / 40)) (xhi := (49 / 8)) (ylo := -(9 / 40)) (yhi := (7 / 20)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : x0 ≤ (13 / 50) := by
    have h0 : (13 / 50) - x0 = (510355961 / 33722631600) + (8 / 47) * e_01 + (40 / 231) * e_12 + (100 / 85417) * e_34 + (20 / 229) * e_23 + (76 / 47) * y0 + (463 / 141) * y1 + (2305 / 1374) * y2 + (169649 / 170834) * (-dx3) + (1185 / 170834) * u4 + (5 / 458) * y4 := by dsimp only [e_01, e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (13 / 50) - x0 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y0 ≤ (4 / 25) := by
    have h0 : (4 / 25) - y0 = (467305793 / 54530212800) + (2 / 19) * e_01 + (470 / 4389) * e_12 + (1175 / 1622923) * e_34 + (235 / 4351) * e_23 + (47 / 76) * x0 + (463 / 228) * y1 + (108335 / 104424) * y2 + (7973503 / 12983384) * (-dx3) + (55695 / 12983384) * u4 + (235 / 34808) * y4 := by dsimp only [e_01, e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (4 / 25) - y0 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx1 ≤ (11 / 50) := by
    have h0 : (11 / 50) - dx1 = (5057551 / 717502800) + (40 / 231) * e_12 + (100 / 85417) * e_34 + (20 / 229) * e_23 + (5 / 3) * y1 + (2305 / 1374) * y2 + (169649 / 170834) * (-dx3) + (1185 / 170834) * u4 + (5 / 458) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (11 / 50) - dx1 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y1 ≤ (2 / 25) := by
    have h0 : (2 / 25) - y1 = (601239649 / 110734598800) + (24 / 463) * e_01 + (1880 / 35651) * e_12 + (14100 / 39548071) * e_34 + (2820 / 106027) * e_23 + (141 / 463) * x0 + (228 / 463) * y0 + (108335 / 212054) * y2 + (23920509 / 79096142) * (-dx3) + (167085 / 79096142) * u4 + (705 / 212054) * y4 := by dsimp only [e_01, e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (2 / 25) - y1 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r3_1 {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ}
    (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 8)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_dx2_lo : -(1 / 8) ≤ dx2) (h_dx2_hi : dx2 ≤ (11 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (9 / 40)) (h_dx3_lo : -(2 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (19 / 40)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (13 / 40)) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    -(1 / 25) ≤ dx2 ∧ dx2 ≤ (1 / 5) ∧ y2 ≤ (7 / 50) ∧ -(11 / 50) ≤ dx3 := by
  set e_12 : ℝ := ((5 / 2) + (131 / 40)) * (3 - dx1 + dx2) + ((37 / 8) + 5) * (5 - y1 - y2) - (34 + (5 / 2) * (131 / 40) + (37 / 8) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (5 / 2)) (xhi := (131 / 40)) (ylo := (37 / 8)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_34 : ℝ := ((101 / 40) + (17 / 5)) * (3 - dx3 - u4) + ((173 / 40) + 5) * (5 - y3 - y4) - (34 + (101 / 40) * (17 / 5) + (173 / 40) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (101 / 40)) (xhi := (17 / 5)) (ylo := (173 / 40)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((213 / 40) + (49 / 8)) * (6 - dx2 + dx3) + (-(9 / 40) + (7 / 20)) * (- y2 + y3) - (34 + (213 / 40) * (49 / 8) + -(9 / 40) * (7 / 20))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (213 / 40)) (xhi := (49 / 8)) (ylo := -(9 / 40)) (yhi := (7 / 20)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : -(1 / 25) ≤ dx2 := by
    have h0 : dx2 - -(1 / 25) = (17 / 1050) + (40 / 231) * e_12 + 1 * dx1 + (5 / 3) * y1 + (5 / 3) * y2 := by dsimp only [e_12]; ring
    have h1 : 0 ≤ dx2 - -(1 / 25) := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : dx2 ≤ (1 / 5) := by
    have h0 : (1 / 5) - dx2 = (74199 / 6833360) + (100 / 85417) * e_34 + (20 / 229) * e_23 + (5 / 458) * y2 + (169649 / 170834) * (-dx3) + (1185 / 170834) * u4 + (5 / 458) * y4 := by dsimp only [e_34, e_23]; ring
    have h1 : 0 ≤ (1 / 5) - dx2 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y2 ≤ (7 / 50) := by
    have h0 : (7 / 50) - y2 = (125767 / 9629368) + (3664 / 35497) * e_12 + (120 / 171953) * e_34 + (24 / 461) * e_23 + (1374 / 2305) * dx1 + (458 / 461) * y1 + (508947 / 859765) * (-dx3) + (711 / 171953) * u4 + (3 / 461) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (7 / 50) - y2 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : -(11 / 50) ≤ dx3 := by
    have h0 : dx3 - -(11 / 50) = (3962611 / 712525800) + (6833360 / 39188919) * e_12 + (200 / 169649) * e_34 + (14920 / 169649) * e_23 + (170834 / 169649) * dx1 + (854170 / 508947) * y1 + (859765 / 508947) * y2 + (1185 / 169649) * u4 + (1865 / 169649) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ dx3 - -(11 / 50) := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r3_2 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 2)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (7 / 20)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 8)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_dx2_lo : -(1 / 8) ≤ dx2) (h_dx2_hi : dx2 ≤ (11 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (9 / 40)) (h_dx3_lo : -(2 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (19 / 40)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (13 / 40)) (h_dx5_lo : -(5 / 8) ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (7 / 10)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    y3 ≤ (4 / 25) ∧ u4 ≤ (13 / 50) ∧ y4 ≤ (4 / 25) ∧ -(11 / 50) ≤ dx5 := by
  set e_01 : ℝ := ((5 / 2) + (27 / 8)) * (3 - x0 + dx1) + ((9 / 2) + 5) * (5 - y0 - y1) - (34 + (5 / 2) * (27 / 8) + (9 / 2) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (5 / 2)) (xhi := (27 / 8)) (ylo := (9 / 2)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((5 / 2) + (131 / 40)) * (3 - dx1 + dx2) + ((37 / 8) + 5) * (5 - y1 - y2) - (34 + (5 / 2) * (131 / 40) + (37 / 8) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (5 / 2)) (xhi := (131 / 40)) (ylo := (37 / 8)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := (2 + 4) * (3 - dx1 + dx5) + ((43 / 10) + (103 / 20)) * (5 + y1 - y5) - (34 + 2 * 4 + (43 / 10) * (103 / 20))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := 2) (xhi := 4) (ylo := (43 / 10)) (yhi := (103 / 20)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_34 : ℝ := ((101 / 40) + (17 / 5)) * (3 - dx3 - u4) + ((173 / 40) + 5) * (5 - y3 - y4) - (34 + (101 / 40) * (17 / 5) + (173 / 40) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (101 / 40)) (xhi := (17 / 5)) (ylo := (173 / 40)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((213 / 40) + (49 / 8)) * (6 - dx2 + dx3) + (-(9 / 40) + (7 / 20)) * (- y2 + y3) - (34 + (213 / 40) * (49 / 8) + -(9 / 40) * (7 / 20))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (213 / 40)) (xhi := (49 / 8)) (ylo := -(9 / 40)) (yhi := (7 / 20)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have b_0 : y3 ≤ (4 / 25) := by
    have h0 : (4 / 25) - y3 = (801061 / 237508600) + (1447280 / 13062973) * e_12 + (18320 / 169649) * e_34 + (9480 / 169649) * e_23 + (108546 / 169649) * dx1 + (180910 / 169649) * y1 + (182095 / 169649) * y2 + (108546 / 169649) * u4 + (170834 / 169649) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (4 / 25) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : u4 ≤ (13 / 50) := by
    have h0 : (13 / 50) - u4 = (770143 / 50654800) + (40 / 231) * e_12 + (40 / 237) * e_34 + (20 / 229) * e_23 + 1 * dx1 + (5 / 3) * y1 + (2305 / 1374) * y2 + (169649 / 108546) * y3 + (373 / 237) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (13 / 50) - u4 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y4 ≤ (4 / 25) := by
    have h0 : (4 / 25) - y4 = (1066501 / 239167600) + (3160 / 28721) * e_12 + (40 / 373) * e_34 + (4740 / 85417) * e_23 + (237 / 373) * dx1 + (395 / 373) * y1 + (182095 / 170834) * y2 + (169649 / 170834) * y3 + (237 / 373) * u4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (4 / 25) - y4 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : -(11 / 50) ≤ dx5 := by
    have h0 : dx5 - -(11 / 50) = (433 / 91200) + (63 / 380) * e_01 + (1 / 6) * e_15 + (2961 / 3040) * x0 + (63 / 40) * y0 + (79 / 3040) * dx1 + (63 / 40) * y5 := by dsimp only [e_01, e_15]; ring
    have h1 : 0 ≤ dx5 - -(11 / 50) := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r3_3 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 2)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (7 / 20)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 8)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_dx2_lo : -(1 / 8) ≤ dx2) (h_dx2_hi : dx2 ≤ (11 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (9 / 40)) (h_dx3_lo : -(2 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (19 / 40)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (13 / 40)) (h_dx5_lo : -(5 / 8) ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (7 / 10)) (h_dx6_lo : -(39 / 40) ≤ dx6) (h_dx6_hi : dx6 ≤ 1) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (17 / 10)) (h_dx7_lo : -2 ≤ dx7) (h_dx7_hi : dx7 ≤ (59 / 40)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (53 / 40)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    y5 ≤ (12 / 25) ∧ -(3 / 5) ≤ dx6 ∧ y6 ≤ (59 / 50) ∧ -(89 / 50) ≤ dx7 := by
  set e_01 : ℝ := ((5 / 2) + (27 / 8)) * (3 - x0 + dx1) + ((9 / 2) + 5) * (5 - y0 - y1) - (34 + (5 / 2) * (27 / 8) + (9 / 2) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (5 / 2)) (xhi := (27 / 8)) (ylo := (9 / 2)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((5 / 2) + (131 / 40)) * (3 - dx1 + dx2) + ((37 / 8) + 5) * (5 - y1 - y2) - (34 + (5 / 2) * (131 / 40) + (37 / 8) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (5 / 2)) (xhi := (131 / 40)) (ylo := (37 / 8)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := (2 + 4) * (3 - dx1 + dx5) + ((43 / 10) + (103 / 20)) * (5 + y1 - y5) - (34 + 2 * 4 + (43 / 10) * (103 / 20))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := 2) (xhi := 4) (ylo := (43 / 10)) (yhi := (103 / 20)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((41 / 40) + (37 / 8)) * (3 - dx5 + dx6) + ((13 / 5) + 5) * (5 - y5 - y6) - (34 + (41 / 40) * (37 / 8) + (13 / 5) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (41 / 40)) (xhi := (37 / 8)) (ylo := (13 / 5)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((7 / 4) + (33 / 8)) * (3 - dx2 + dx6) + ((191 / 40) + (67 / 10)) * (5 - y2 + y6) - (34 + (7 / 4) * (33 / 8) + (191 / 40) * (67 / 10))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (7 / 4)) (xhi := (33 / 8)) (ylo := (191 / 40)) (yhi := (67 / 10)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := ((8 / 5) + (159 / 40)) * (3 + dx3 - dx6) + ((93 / 20) + (67 / 10)) * (5 - y3 + y6) - (34 + (8 / 5) * (159 / 40) + (93 / 20) * (67 / 10))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (8 / 5)) (xhi := (159 / 40)) (ylo := (93 / 20)) (yhi := (67 / 10)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := (0 + (109 / 20)) * (3 - dx6 + dx7) + ((79 / 40) + 5) * (5 - y6 - y7) - (34 + 0 * (109 / 20) + (79 / 40) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := 0) (xhi := (109 / 20)) (ylo := (79 / 40)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((21 / 20) + 5) * (3 - u4 - dx7) + ((147 / 40) + (213 / 40)) * (5 + y4 - y7) - (34 + (21 / 20) * 5 + (147 / 40) * (213 / 40))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (21 / 20)) (xhi := 5) (ylo := (147 / 40)) (yhi := (213 / 40)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((101 / 40) + (17 / 5)) * (3 - dx3 - u4) + ((173 / 40) + 5) * (5 - y3 - y4) - (34 + (101 / 40) * (17 / 5) + (173 / 40) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (101 / 40)) (xhi := (17 / 5)) (ylo := (173 / 40)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((213 / 40) + (49 / 8)) * (6 - dx2 + dx3) + (-(9 / 40) + (7 / 20)) * (- y2 + y3) - (34 + (213 / 40) * (49 / 8) + -(9 / 40) * (7 / 20))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (213 / 40)) (xhi := (49 / 8)) (ylo := -(9 / 40)) (yhi := (7 / 20)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have d_dx6_hi : 0 ≤ 1 - dx6 := sub_nonneg.mpr h_dx6_hi
  have b_0 : y5 ≤ (12 / 25) := by
    have h0 : (12 / 25) - y5 = (547509851 / 34156372200) + (14238 / 250781) * e_01 + (2260 / 39597) * e_15 + (800 / 13199) * e_56 + (121600 / 2996173) * e_63 + (334593 / 1003124) * x0 + (7119 / 13199) * y0 + (8927 / 1003124) * dx1 + (677920 / 2996173) * (-dx3) + (6080 / 13199) * y3 + (348120 / 2996173) * (1 - dx6) := by dsimp only [e_01, e_15, e_56, e_63]; ring
    have h1 : 0 ≤ (12 / 25) - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : -(3 / 5) ≤ dx6 := by
    have h0 : dx6 - -(3 / 5) = (877529201 / 55915540800) + (2658863 / 99849180) * e_01 + (1428800 / 20232597) * e_12 + (17289 / 175174) * e_15 + (9180 / 87587) * e_56 + (6080 / 87587) * e_62 + (124966561 / 798793440) * x0 + (2658863 / 10510440) * y0 + (673826879 / 798793440) * dx1 + (387904 / 262761) * y2 + (6058341 / 3503480) * y5 := by dsimp only [e_01, e_12, e_15, e_56, e_62]; ring
    have h1 : 0 ≤ dx6 - -(3 / 5) := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y6 ≤ (59 / 50) := by
    have h0 : (59 / 50) - y6 = (52857102437273 / 2806950955162200) + (14011819200 / 224719508783) * e_12 + (12317 / 193989) * e_15 + (4360 / 64663) * e_56 + (4520 / 64663) * e_67 + (492680 / 7824223) * e_74 + (177364800 / 2918435179) * e_34 + (21017728800 / 668321655991) * e_23 + (2162692762 / 2918435179) * dx1 + (7648857 / 58368703580) * y1 + (403715540700 / 668321655991) * y2 + (376122011940 / 668321655991) * y3 + (2162692762 / 2918435179) * u4 + (1438691 / 1293260) * y5 + (8248887 / 7824223) * y7 := by dsimp only [e_12, e_15, e_56, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (59 / 50) - y6 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : -(89 / 50) ≤ dx7 := by
    have h0 : dx7 - -(89 / 50) = (265483213 / 16038931440) + (303916100 / 2205353073) * e_12 + (1299387 / 38187932) * e_15 + (344970 / 9546983) * e_56 + (1293260 / 9546983) * e_62 + (20 / 109) * e_67 + 1 * dx1 + (2302408571 / 2291275920) * y1 + (82509988 / 28640949) * y2 + (455325903 / 763758640) * y5 + (279 / 218) * y7 := by dsimp only [e_12, e_15, e_56, e_62, e_67]; ring
    have h1 : 0 ≤ dx7 - -(89 / 50) := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r3_4 {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 8)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_dx2_lo : -(1 / 8) ≤ dx2) (h_dx2_hi : dx2 ≤ (11 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (9 / 40)) (h_dx3_lo : -(2 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (19 / 40)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (13 / 40)) (h_dx5_lo : -(5 / 8) ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (7 / 10)) (h_dx6_lo : -(39 / 40) ≤ dx6) (h_dx6_hi : dx6 ≤ 1) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (17 / 10)) (h_dx7_lo : -2 ≤ dx7) (h_dx7_hi : dx7 ≤ (59 / 40)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (53 / 40)) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    dx7 ≤ (24 / 25) ∧ y7 ≤ (49 / 50) := by
  set e_12 : ℝ := ((5 / 2) + (131 / 40)) * (3 - dx1 + dx2) + ((37 / 8) + 5) * (5 - y1 - y2) - (34 + (5 / 2) * (131 / 40) + (37 / 8) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (5 / 2)) (xhi := (131 / 40)) (ylo := (37 / 8)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := (2 + 4) * (3 - dx1 + dx5) + ((43 / 10) + (103 / 20)) * (5 + y1 - y5) - (34 + 2 * 4 + (43 / 10) * (103 / 20))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := 2) (xhi := 4) (ylo := (43 / 10)) (yhi := (103 / 20)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((41 / 40) + (37 / 8)) * (3 - dx5 + dx6) + ((13 / 5) + 5) * (5 - y5 - y6) - (34 + (41 / 40) * (37 / 8) + (13 / 5) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (41 / 40)) (xhi := (37 / 8)) (ylo := (13 / 5)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((7 / 4) + (33 / 8)) * (3 - dx2 + dx6) + ((191 / 40) + (67 / 10)) * (5 - y2 + y6) - (34 + (7 / 4) * (33 / 8) + (191 / 40) * (67 / 10))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (7 / 4)) (xhi := (33 / 8)) (ylo := (191 / 40)) (yhi := (67 / 10)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_67 : ℝ := (0 + (109 / 20)) * (3 - dx6 + dx7) + ((79 / 40) + 5) * (5 - y6 - y7) - (34 + 0 * (109 / 20) + (79 / 40) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := 0) (xhi := (109 / 20)) (ylo := (79 / 40)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((21 / 20) + 5) * (3 - u4 - dx7) + ((147 / 40) + (213 / 40)) * (5 + y4 - y7) - (34 + (21 / 20) * 5 + (147 / 40) * (213 / 40))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (21 / 20)) (xhi := 5) (ylo := (147 / 40)) (yhi := (213 / 40)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((101 / 40) + (17 / 5)) * (3 - dx3 - u4) + ((173 / 40) + 5) * (5 - y3 - y4) - (34 + (101 / 40) * (17 / 5) + (173 / 40) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (101 / 40)) (xhi := (17 / 5)) (ylo := (173 / 40)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((213 / 40) + (49 / 8)) * (6 - dx2 + dx3) + (-(9 / 40) + (7 / 20)) * (- y2 + y3) - (34 + (213 / 40) * (49 / 8) + -(9 / 40) * (7 / 20))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (213 / 40)) (xhi := (49 / 8)) (ylo := -(9 / 40)) (yhi := (7 / 20)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have b_0 : dx7 ≤ (24 / 25) := by
    have h0 : (24 / 25) - dx7 = (370747961 / 28939279600) + (568800 / 3475241) * e_12 + (20 / 121) * e_74 + (7200 / 45133) * e_34 + (853200 / 10335457) * e_23 + (42660 / 45133) * dx1 + (71100 / 45133) * y1 + (16388550 / 10335457) * y2 + (15268410 / 10335457) * y3 + (87793 / 45133) * u4 + (180 / 121) * y7 := by dsimp only [e_12, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (24 / 25) - dx7 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y7 ≤ (49 / 50) := by
    have h0 : (49 / 50) - y7 = (84962000208331 / 163840826834466300) + (8573604895000 / 78700833850617) * e_12 + (52408609 / 4262508942) * e_15 + (9275860 / 710418157) * e_56 + (312968920 / 6393763413) * e_62 + (4840 / 72999) * e_67 + (4360 / 72999) * e_74 + (174400 / 3025403) * e_34 + (20666400 / 692817287) * e_23 + (19138874 / 27228627) * dx1 + (266824323946943 / 286184850365880) * y1 + (2644324115556932 / 1638408268344663) * y2 + (369834820 / 692817287) * y3 + (19138874 / 27228627) * u4 + (6121603807 / 28416726280) * y5 := by dsimp only [e_12, e_15, e_56, e_62, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (49 / 50) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1⟩

private lemma p3_farkas_r3 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 2)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (7 / 20)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 8)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 20)) (h_dx2_lo : -(1 / 8) ≤ dx2) (h_dx2_hi : dx2 ≤ (11 / 40)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (9 / 40)) (h_dx3_lo : -(2 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (7 / 20)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (19 / 40)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (13 / 40)) (h_dx5_lo : -(5 / 8) ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (7 / 10)) (h_dx6_lo : -(39 / 40) ≤ dx6) (h_dx6_hi : dx6 ≤ 1) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (17 / 10)) (h_dx7_lo : -2 ≤ dx7) (h_dx7_hi : dx7 ≤ (59 / 40)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (53 / 40)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    x0 ≤ (13 / 50) ∧ y0 ≤ (4 / 25) ∧ dx1 ≤ (11 / 50) ∧ y1 ≤ (2 / 25) ∧ -(1 / 25) ≤ dx2 ∧ dx2 ≤ (1 / 5) ∧ y2 ≤ (7 / 50) ∧ -(11 / 50) ≤ dx3 ∧ y3 ≤ (4 / 25) ∧ u4 ≤ (13 / 50) ∧ y4 ≤ (4 / 25) ∧ -(11 / 50) ≤ dx5 ∧ y5 ≤ (12 / 25) ∧ -(3 / 5) ≤ dx6 ∧ y6 ≤ (59 / 50) ∧ -(89 / 50) ≤ dx7 ∧ dx7 ≤ (24 / 25) ∧ y7 ≤ (49 / 50) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p3_farkas_r3_0 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi q01 q12 q34 q23
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p3_farkas_r3_1 h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi q12 q34 q23
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p3_farkas_r3_2 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi q01 q12 q15 q34 q23
  obtain ⟨h_3_0, h_3_1, h_3_2, h_3_3⟩ := p3_farkas_r3_3 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  obtain ⟨h_4_0, h_4_1⟩ := p3_farkas_r3_4 h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q15 q56 q62 q67 q74 q34 q23
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0, h_3_1, h_3_2, h_3_3, h_4_0, h_4_1⟩

private lemma p3_farkas_r4_0 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (13 / 50)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (4 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (11 / 50)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (2 / 25)) (h_dx2_lo : -(1 / 25) ≤ dx2) (h_dx2_hi : dx2 ≤ (1 / 5)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (7 / 50)) (h_dx3_lo : -(11 / 50) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (4 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (13 / 50)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (4 / 25)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    x0 ≤ (1 / 5) ∧ y0 ≤ (3 / 25) ∧ dx1 ≤ (1 / 5) ∧ y1 ≤ (3 / 50) := by
  set e_01 : ℝ := ((137 / 50) + (161 / 50)) * (3 - x0 + dx1) + ((119 / 25) + 5) * (5 - y0 - y1) - (34 + (137 / 50) * (161 / 50) + (119 / 25) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (137 / 50)) (xhi := (161 / 50)) (ylo := (119 / 25)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((137 / 50) + (16 / 5)) * (3 - dx1 + dx2) + ((239 / 50) + 5) * (5 - y1 - y2) - (34 + (137 / 50) * (16 / 5) + (239 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (137 / 50)) (xhi := (16 / 5)) (ylo := (239 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_34 : ℝ := ((137 / 50) + (161 / 50)) * (3 - dx3 - u4) + ((117 / 25) + 5) * (5 - y3 - y4) - (34 + (137 / 50) * (161 / 50) + (117 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (137 / 50)) (xhi := (161 / 50)) (ylo := (117 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((279 / 50) + (151 / 25)) * (6 - dx2 + dx3) + (-(7 / 50) + (4 / 25)) * (- y2 + y3) - (34 + (279 / 50) * (151 / 25) + -(7 / 50) * (4 / 25))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (279 / 50)) (xhi := (151 / 25)) (ylo := -(7 / 50)) (yhi := (4 / 25)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : x0 ≤ (1 / 5) := by
    have h0 : (1 / 5) - x0 = (31613063 / 5142198600) + (25 / 149) * e_01 + (50 / 297) * e_12 + (25 / 140602) * e_34 + (50 / 581) * e_23 + (244 / 149) * y0 + (48443 / 14751) * y1 + (94802 / 57519) * y2 + (140453 / 140602) * (-dx3) + (149 / 140602) * u4 + (1 / 581) * y4 := by dsimp only [e_01, e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (1 / 5) - x0 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y0 ≤ (3 / 25) := by
    have h0 : (3 / 25) - y0 = (2733427 / 1684156320) + (25 / 244) * e_01 + (3725 / 36234) * e_12 + (3725 / 34306888) * e_34 + (3725 / 70882) * e_23 + (149 / 244) * x0 + (48443 / 24156) * y1 + (7062749 / 7017318) * y2 + (20927497 / 34306888) * (-dx3) + (22201 / 34306888) * u4 + (149 / 141764) * y4 := by dsimp only [e_01, e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (3 / 25) - y0 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx1 ≤ (1 / 5) := by
    have h0 : (1 / 5) - dx1 = (108677 / 6902280) + (50 / 297) * e_12 + (25 / 140602) * e_34 + (50 / 581) * e_23 + (163 / 99) * y1 + (94802 / 57519) * y2 + (140453 / 140602) * (-dx3) + (149 / 140602) * u4 + (1 / 581) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (1 / 5) - dx1 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y1 ≤ (3 / 50) := by
    have h0 : (3 / 50) - y1 = (16407131 / 16887229800) + (2475 / 48443) * e_01 + (7450 / 145329) * e_12 + (33525 / 619198426) * e_34 + (737550 / 28145383) * e_23 + (14751 / 48443) * x0 + (24156 / 48443) * y0 + (14125498 / 28145383) * y2 + (188347473 / 619198426) * (-dx3) + (199809 / 619198426) * u4 + (14751 / 28145383) * y4 := by dsimp only [e_01, e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (3 / 50) - y1 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r4_1 {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ}
    (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (11 / 50)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (2 / 25)) (h_dx2_lo : -(1 / 25) ≤ dx2) (h_dx2_hi : dx2 ≤ (1 / 5)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (7 / 50)) (h_dx3_lo : -(11 / 50) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (4 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (13 / 50)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (4 / 25)) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    -(1 / 50) ≤ dx2 ∧ dx2 ≤ (9 / 50) ∧ y2 ≤ (3 / 25) ∧ -(1 / 5) ≤ dx3 := by
  set e_12 : ℝ := ((137 / 50) + (16 / 5)) * (3 - dx1 + dx2) + ((239 / 50) + 5) * (5 - y1 - y2) - (34 + (137 / 50) * (16 / 5) + (239 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (137 / 50)) (xhi := (16 / 5)) (ylo := (239 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_34 : ℝ := ((137 / 50) + (161 / 50)) * (3 - dx3 - u4) + ((117 / 25) + 5) * (5 - y3 - y4) - (34 + (137 / 50) * (161 / 50) + (117 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (137 / 50)) (xhi := (161 / 50)) (ylo := (117 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((279 / 50) + (151 / 25)) * (6 - dx2 + dx3) + (-(7 / 50) + (4 / 25)) * (- y2 + y3) - (34 + (279 / 50) * (151 / 25) + -(7 / 50) * (4 / 25))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (279 / 50)) (xhi := (151 / 25)) (ylo := -(7 / 50)) (yhi := (4 / 25)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : -(1 / 50) ≤ dx2 := by
    have h0 : dx2 - -(1 / 50) = (167 / 14850) + (50 / 297) * e_12 + 1 * dx1 + (163 / 99) * y1 + (163 / 99) * y2 := by dsimp only [e_12]; ring
    have h1 : 0 ≤ dx2 - -(1 / 50) := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : dx2 ≤ (9 / 50) := by
    have h0 : (9 / 50) - dx2 = (5751 / 1278200) + (25 / 140602) * e_34 + (50 / 581) * e_23 + (1 / 581) * y2 + (140453 / 140602) * (-dx3) + (149 / 140602) * u4 + (1 / 581) * y4 := by dsimp only [e_34, e_23]; ring
    have h1 : 0 ≤ (9 / 50) - dx2 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y2 ≤ (3 / 25) := by
    have h0 : (3 / 25) - y2 = (466849 / 56881200) + (14525 / 142203) * e_12 + (225 / 2085644) * e_34 + (2475 / 47401) * e_23 + (57519 / 94802) * dx1 + (94703 / 94802) * y1 + (1264077 / 2085644) * (-dx3) + (1341 / 2085644) * u4 + (99 / 94802) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (3 / 25) - y2 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : -(1 / 5) ≤ dx3 := by
    have h0 : dx3 - -(1 / 5) = (235871 / 15168924) + (639100 / 3792231) * e_12 + (25 / 140453) * e_34 + (12100 / 140453) * e_23 + (140602 / 140453) * dx1 + (2083466 / 1264077) * y1 + (2085644 / 1264077) * y2 + (149 / 140453) * u4 + (242 / 140453) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ dx3 - -(1 / 5) := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r4_2 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (13 / 50)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (4 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (11 / 50)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (2 / 25)) (h_dx2_lo : -(1 / 25) ≤ dx2) (h_dx2_hi : dx2 ≤ (1 / 5)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (7 / 50)) (h_dx3_lo : -(11 / 50) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (4 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (13 / 50)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (4 / 25)) (h_dx5_lo : -(11 / 50) ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (12 / 25)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    y3 ≤ (3 / 25) ∧ u4 ≤ (1 / 5) ∧ y4 ≤ (3 / 25) ∧ -(1 / 10) ≤ dx5 := by
  set e_01 : ℝ := ((137 / 50) + (161 / 50)) * (3 - x0 + dx1) + ((119 / 25) + 5) * (5 - y0 - y1) - (34 + (137 / 50) * (161 / 50) + (119 / 25) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (137 / 50)) (xhi := (161 / 50)) (ylo := (119 / 25)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((137 / 50) + (16 / 5)) * (3 - dx1 + dx2) + ((239 / 50) + 5) * (5 - y1 - y2) - (34 + (137 / 50) * (16 / 5) + (239 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (137 / 50)) (xhi := (16 / 5)) (ylo := (239 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((64 / 25) + 4) * (3 - dx1 + dx5) + ((113 / 25) + (127 / 25)) * (5 + y1 - y5) - (34 + (64 / 25) * 4 + (113 / 25) * (127 / 25))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (64 / 25)) (xhi := 4) (ylo := (113 / 25)) (yhi := (127 / 25)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_34 : ℝ := ((137 / 50) + (161 / 50)) * (3 - dx3 - u4) + ((117 / 25) + 5) * (5 - y3 - y4) - (34 + (137 / 50) * (161 / 50) + (117 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (137 / 50)) (xhi := (161 / 50)) (ylo := (117 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((279 / 50) + (151 / 25)) * (6 - dx2 + dx3) + (-(7 / 50) + (4 / 25)) * (- y2 + y3) - (34 + (279 / 50) * (151 / 25) + -(7 / 50) * (4 / 25))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (279 / 50)) (xhi := (151 / 25)) (ylo := -(7 / 50)) (yhi := (4 / 25)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have b_0 : y3 ≤ (3 / 25) := by
    have h0 : (3 / 25) - y3 = (2187313 / 4171454100) + (4328450 / 41714541) * e_12 + (14525 / 140453) * e_34 + (7450 / 140453) * e_23 + (86569 / 140453) * dx1 + (14110747 / 13904847) * y1 + (14125498 / 13904847) * y2 + (86569 / 140453) * u4 + (140602 / 140453) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (3 / 25) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : u4 ≤ (1 / 5) := by
    have h0 : (1 / 5) - u4 = (15832681 / 2571099300) + (50 / 297) * e_12 + (25 / 149) * e_34 + (50 / 581) * e_23 + 1 * dx1 + (163 / 99) * y1 + (94802 / 57519) * y2 + (140453 / 86569) * y3 + (242 / 149) * y4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (1 / 5) - u4 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y4 ≤ (3 / 25) := by
    have h0 : (3 / 25) - y4 = (2718349 / 4175879400) + (3725 / 35937) * e_12 + (25 / 242) * e_34 + (3725 / 70301) * e_23 + (149 / 242) * dx1 + (24287 / 23958) * y1 + (7062749 / 6959799) * y2 + (140453 / 140602) * y3 + (149 / 242) * u4 := by dsimp only [e_12, e_34, e_23]; ring
    have h1 : 0 ≤ (3 / 25) - y4 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : -(1 / 10) ≤ dx5 := by
    have h0 : dx5 - -(1 / 10) = (2313 / 125050) + (375 / 2501) * e_01 + (25 / 164) * e_15 + (2235 / 2501) * x0 + (60 / 41) * y0 + (266 / 2501) * dx1 + (60 / 41) * y5 := by dsimp only [e_01, e_15]; ring
    have h1 : 0 ≤ dx5 - -(1 / 10) := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r4_3 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (13 / 50)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (4 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (11 / 50)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (2 / 25)) (h_dx2_lo : -(1 / 25) ≤ dx2) (h_dx2_hi : dx2 ≤ (1 / 5)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (7 / 50)) (h_dx3_lo : -(11 / 50) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (4 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (13 / 50)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (4 / 25)) (h_dx5_lo : -(11 / 50) ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (12 / 25)) (h_dx6_lo : -(3 / 5) ≤ dx6) (h_dx6_hi : dx6 ≤ 1) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (59 / 50)) (h_dx7_lo : -(89 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (24 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (49 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    dx5 ≤ (7 / 10) ∧ y5 ≤ (7 / 25) ∧ -(8 / 25) ≤ dx6 ∧ dx6 ≤ (4 / 5) := by
  set e_01 : ℝ := ((137 / 50) + (161 / 50)) * (3 - x0 + dx1) + ((119 / 25) + 5) * (5 - y0 - y1) - (34 + (137 / 50) * (161 / 50) + (119 / 25) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (137 / 50)) (xhi := (161 / 50)) (ylo := (119 / 25)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((137 / 50) + (16 / 5)) * (3 - dx1 + dx2) + ((239 / 50) + 5) * (5 - y1 - y2) - (34 + (137 / 50) * (16 / 5) + (239 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (137 / 50)) (xhi := (16 / 5)) (ylo := (239 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((64 / 25) + 4) * (3 - dx1 + dx5) + ((113 / 25) + (127 / 25)) * (5 + y1 - y5) - (34 + (64 / 25) * 4 + (113 / 25) * (127 / 25))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (64 / 25)) (xhi := 4) (ylo := (113 / 25)) (yhi := (127 / 25)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((7 / 5) + (211 / 50)) * (3 - dx5 + dx6) + ((167 / 50) + 5) * (5 - y5 - y6) - (34 + (7 / 5) * (211 / 50) + (167 / 50) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (7 / 5)) (xhi := (211 / 50)) (ylo := (167 / 50)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((11 / 5) + (101 / 25)) * (3 - dx2 + dx6) + ((243 / 50) + (309 / 50)) * (5 - y2 + y6) - (34 + (11 / 5) * (101 / 25) + (243 / 50) * (309 / 50))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (11 / 5)) (xhi := (101 / 25)) (ylo := (243 / 50)) (yhi := (309 / 50)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := ((89 / 50) + (18 / 5)) * (3 + dx3 - dx6) + ((121 / 25) + (309 / 50)) * (5 - y3 + y6) - (34 + (89 / 50) * (18 / 5) + (121 / 25) * (309 / 50))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (89 / 50)) (xhi := (18 / 5)) (ylo := (121 / 25)) (yhi := (309 / 50)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((11 / 50) + (114 / 25)) * (3 - dx6 + dx7) + ((71 / 25) + 5) * (5 - y6 - y7) - (34 + (11 / 50) * (114 / 25) + (71 / 25) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (11 / 50)) (xhi := (114 / 25)) (ylo := (71 / 25)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((89 / 50) + (239 / 50)) * (3 - u4 - dx7) + ((201 / 50) + (129 / 25)) * (5 + y4 - y7) - (34 + (89 / 50) * (239 / 50) + (201 / 50) * (129 / 25))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (89 / 50)) (xhi := (239 / 50)) (ylo := (201 / 50)) (yhi := (129 / 25)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((137 / 50) + (161 / 50)) * (3 - dx3 - u4) + ((117 / 25) + 5) * (5 - y3 - y4) - (34 + (137 / 50) * (161 / 50) + (117 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (137 / 50)) (xhi := (161 / 50)) (ylo := (117 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((279 / 50) + (151 / 25)) * (6 - dx2 + dx3) + (-(7 / 50) + (4 / 25)) * (- y2 + y3) - (34 + (279 / 50) * (151 / 25) + -(7 / 50) * (4 / 25))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (279 / 50)) (xhi := (151 / 25)) (ylo := -(7 / 50)) (yhi := (4 / 25)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : dx5 ≤ (7 / 10) := by
    have h0 : (7 / 10) - dx5 = (29107741553 / 2185644301600) + (50 / 281) * e_56 + (10490750 / 66635497) * e_63 + (2132900 / 66635497) * e_67 + (127440775 / 5464110754) * e_74 + (5317755975 / 240420873176) * e_34 + (171942542269 / 240420873176) * (-dx3) + (21299535289 / 10928221508) * y3 + (68478330907 / 240420873176) * u4 + (417 / 281) * y5 + (5082210133 / 10928221508) * y7 := by dsimp only [e_56, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (7 / 10) - dx5 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y5 ≤ (7 / 25) := by
    have h0 : (7 / 25) - y5 = (507400358867 / 26197340141280) + (35125 / 690459) * e_01 + (7025 / 135828) * e_15 + (2050 / 33957) * e_56 + (430120750 / 8052461109) * e_63 + (1135700 / 104577417) * e_67 + (1655075 / 209154834) * e_74 + (84408825 / 11247882184) * e_34 + (209345 / 690459) * x0 + (5620 / 11319) * y0 + (10678 / 295911) * dx1 + (171942542269 / 708616577592) * (-dx3) + (21299535289 / 32209844436) * y3 + (9782618701 / 101230939656) * u4 + (66002729 / 418309668) * y7 := by dsimp only [e_01, e_15, e_56, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (7 / 25) - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : -(8 / 25) ≤ dx6 := by
    have h0 : dx6 - -(8 / 25) = (1051420877 / 73561662900) + (18013975 / 3923288688) * e_01 + (45175 / 588258) * e_12 + (161575 / 1948976) * e_15 + (575 / 5942) * e_56 + (3475 / 47536) * e_62 + (107363291 / 3923288688) * x0 + (720559 / 16079052) * y0 + (3815925397 / 3923288688) * dx1 + (152761 / 98043) * y2 + (781011 / 487244) * y5 := by dsimp only [e_01, e_12, e_15, e_56, e_62]; ring
    have h1 : 0 ≤ dx6 - -(8 / 25) := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : dx6 ≤ (4 / 5) := by
    have h0 : (4 / 5) - dx6 = (3938677063803611 / 324803808355118400) + (15907548775 / 2795213497032) * e_12 + (19600 / 237137) * e_63 + (27550 / 237137) * e_67 + (3292225 / 38890468) * e_74 + (1511131275 / 18822986512) * e_34 + (15907548775 / 5468077581736) * e_23 + (636301951 / 18822986512) * dx1 + (103717218013 / 1863475664688) * y1 + (30161348779351 / 541339680591864) * y2 + (18459088435503 / 10936155163472) * y3 + (19459288463 / 18822986512) * u4 + (131290627 / 77780936) * y7 := by dsimp only [e_12, e_63, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (4 / 5) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r4_4 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (13 / 50)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (4 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (11 / 50)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (2 / 25)) (h_dx2_lo : -(1 / 25) ≤ dx2) (h_dx2_hi : dx2 ≤ (1 / 5)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (7 / 50)) (h_dx3_lo : -(11 / 50) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (4 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (13 / 50)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (4 / 25)) (h_dx5_lo : -(11 / 50) ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (12 / 25)) (h_dx6_lo : -(3 / 5) ≤ dx6) (h_dx6_hi : dx6 ≤ 1) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (59 / 50)) (h_dx7_lo : -(89 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (24 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (49 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    y6 ≤ (3 / 5) ∧ -(11 / 10) ≤ dx7 ∧ dx7 ≤ (27 / 50) ∧ y7 ≤ (27 / 50) := by
  set e_01 : ℝ := ((137 / 50) + (161 / 50)) * (3 - x0 + dx1) + ((119 / 25) + 5) * (5 - y0 - y1) - (34 + (137 / 50) * (161 / 50) + (119 / 25) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (137 / 50)) (xhi := (161 / 50)) (ylo := (119 / 25)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((137 / 50) + (16 / 5)) * (3 - dx1 + dx2) + ((239 / 50) + 5) * (5 - y1 - y2) - (34 + (137 / 50) * (16 / 5) + (239 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (137 / 50)) (xhi := (16 / 5)) (ylo := (239 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((64 / 25) + 4) * (3 - dx1 + dx5) + ((113 / 25) + (127 / 25)) * (5 + y1 - y5) - (34 + (64 / 25) * 4 + (113 / 25) * (127 / 25))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (64 / 25)) (xhi := 4) (ylo := (113 / 25)) (yhi := (127 / 25)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((7 / 5) + (211 / 50)) * (3 - dx5 + dx6) + ((167 / 50) + 5) * (5 - y5 - y6) - (34 + (7 / 5) * (211 / 50) + (167 / 50) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (7 / 5)) (xhi := (211 / 50)) (ylo := (167 / 50)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((11 / 5) + (101 / 25)) * (3 - dx2 + dx6) + ((243 / 50) + (309 / 50)) * (5 - y2 + y6) - (34 + (11 / 5) * (101 / 25) + (243 / 50) * (309 / 50))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (11 / 5)) (xhi := (101 / 25)) (ylo := (243 / 50)) (yhi := (309 / 50)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_67 : ℝ := ((11 / 50) + (114 / 25)) * (3 - dx6 + dx7) + ((71 / 25) + 5) * (5 - y6 - y7) - (34 + (11 / 50) * (114 / 25) + (71 / 25) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (11 / 50)) (xhi := (114 / 25)) (ylo := (71 / 25)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((89 / 50) + (239 / 50)) * (3 - u4 - dx7) + ((201 / 50) + (129 / 25)) * (5 + y4 - y7) - (34 + (89 / 50) * (239 / 50) + (201 / 50) * (129 / 25))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (89 / 50)) (xhi := (239 / 50)) (ylo := (201 / 50)) (yhi := (129 / 25)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((137 / 50) + (161 / 50)) * (3 - dx3 - u4) + ((117 / 25) + 5) * (5 - y3 - y4) - (34 + (137 / 50) * (161 / 50) + (117 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (137 / 50)) (xhi := (161 / 50)) (ylo := (117 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((279 / 50) + (151 / 25)) * (6 - dx2 + dx3) + (-(7 / 50) + (4 / 25)) * (- y2 + y3) - (34 + (279 / 50) * (151 / 25) + -(7 / 50) * (4 / 25))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (279 / 50)) (xhi := (151 / 25)) (ylo := -(7 / 50)) (yhi := (4 / 25)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have b_0 : y6 ≤ (3 / 5) := by
    have h0 : (3 / 5) - y6 = (501535986769277 / 63343277410336000) + (13137307785 / 8940015056192) * e_01 + (850568735 / 18319702984) * e_12 + (335795 / 6881932) * e_15 + (2390 / 41963) * e_56 + (2810 / 41963) * e_67 + (335795 / 6881932) * e_74 + (154129905 / 3330855088) * e_34 + (22965355845 / 967613403064) * e_23 + (391491771993 / 44700075280960) * x0 + (2627461557 / 183197029840) * y0 + (26244212757859 / 44700075280960) * dx1 + (24190685164641 / 53218737168520) * y2 + (4329601509393 / 9676134030640) * y3 + (9923883953 / 16654275440) * u4 + (8115723 / 8602415) * y5 + (66955837 / 68819320) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (3 / 5) - y6 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : -(11 / 10) ≤ dx7 := by
    have h0 : dx7 - -(11 / 10) = (7842645251 / 553376653632) + (68189875 / 421780986) * e_12 + (2817025 / 465805264) * e_15 + (10025 / 1420138) * e_56 + (5245375 / 34083312) * e_62 + (50 / 239) * e_67 + 1 * dx1 + (17559192245 / 11528680284) * y1 + (230586685 / 70296831) * y2 + (13616757 / 116451316) * y5 + (392 / 239) * y7 := by dsimp only [e_12, e_15, e_56, e_62, e_67]; ring
    have h1 : 0 ≤ dx7 - -(11 / 10) := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx7 ≤ (27 / 50) := by
    have h0 : (27 / 50) - dx7 = (915413497 / 50729201600) + (63325 / 436568) * e_12 + (25 / 164) * e_74 + (11475 / 79376) * e_34 + (1709775 / 23058728) * e_23 + (68391 / 79376) * dx1 + (1238637 / 873136) * y1 + (360200199 / 253646008) * y2 + (64467927 / 46117456) * y3 + (147767 / 79376) * u4 + (459 / 328) * y7 := by dsimp only [e_12, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (27 / 50) - dx7 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y7 ≤ (27 / 50) := by
    have h0 : (27 / 50) - y7 = (1256061723842741 / 113699714727822300) + (2567218103975 / 25440555791079) * e_12 + (2817025 / 1415841934) * e_15 + (1644100 / 707920967) * e_56 + (215060375 / 4247525802) * e_62 + (16400 / 238277) * e_67 + (11950 / 238277) * e_74 + (2742525 / 57663034) * e_34 + (408636225 / 16751111377) * e_23 + (35316313 / 57663034) * dx1 + (16414308670157 / 16960370527386) * y1 + (7618938605770259 / 4926987638205633) * y2 + (15407834553 / 33502222754) * y3 + (35316313 / 57663034) * u4 + (27233514 / 707920967) * y5 := by dsimp only [e_12, e_15, e_56, e_62, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (27 / 50) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r4 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (13 / 50)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (4 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (11 / 50)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (2 / 25)) (h_dx2_lo : -(1 / 25) ≤ dx2) (h_dx2_hi : dx2 ≤ (1 / 5)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (7 / 50)) (h_dx3_lo : -(11 / 50) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (4 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (13 / 50)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (4 / 25)) (h_dx5_lo : -(11 / 50) ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (12 / 25)) (h_dx6_lo : -(3 / 5) ≤ dx6) (h_dx6_hi : dx6 ≤ 1) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (59 / 50)) (h_dx7_lo : -(89 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (24 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (49 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    x0 ≤ (1 / 5) ∧ y0 ≤ (3 / 25) ∧ dx1 ≤ (1 / 5) ∧ y1 ≤ (3 / 50) ∧ -(1 / 50) ≤ dx2 ∧ dx2 ≤ (9 / 50) ∧ y2 ≤ (3 / 25) ∧ -(1 / 5) ≤ dx3 ∧ y3 ≤ (3 / 25) ∧ u4 ≤ (1 / 5) ∧ y4 ≤ (3 / 25) ∧ -(1 / 10) ≤ dx5 ∧ dx5 ≤ (7 / 10) ∧ y5 ≤ (7 / 25) ∧ -(8 / 25) ≤ dx6 ∧ dx6 ≤ (4 / 5) ∧ y6 ≤ (3 / 5) ∧ -(11 / 10) ≤ dx7 ∧ dx7 ≤ (27 / 50) ∧ y7 ≤ (27 / 50) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p3_farkas_r4_0 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi q01 q12 q34 q23
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p3_farkas_r4_1 h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi q12 q34 q23
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p3_farkas_r4_2 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi q01 q12 q15 q34 q23
  obtain ⟨h_3_0, h_3_1, h_3_2, h_3_3⟩ := p3_farkas_r4_3 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  obtain ⟨h_4_0, h_4_1, h_4_2, h_4_3⟩ := p3_farkas_r4_4 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q67 q74 q34 q23
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0, h_3_1, h_3_2, h_3_3, h_4_0, h_4_1, h_4_2, h_4_3⟩

private lemma p3_farkas_r5_0 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 5)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 25)) (h_dx3_lo : -(1 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (3 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 5)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 25)) (h_dx5_lo : -(1 / 10) ≤ dx5) (h_dx5_hi : dx5 ≤ (7 / 10)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (7 / 25)) (h_dx6_lo : -(8 / 25) ≤ dx6) (h_dx6_hi : dx6 ≤ (4 / 5)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (3 / 5)) (h_dx7_lo : -(11 / 10) ≤ dx7) (h_dx7_hi : dx7 ≤ (27 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (27 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    -(3 / 50) ≤ dx5 ∧ dx5 ≤ (7 / 25) ∧ y5 ≤ (3 / 25) ∧ -(7 / 50) ≤ dx6 := by
  set e_01 : ℝ := ((14 / 5) + (16 / 5)) * (3 - x0 + dx1) + ((241 / 50) + 5) * (5 - y0 - y1) - (34 + (14 / 5) * (16 / 5) + (241 / 50) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((139 / 50) + (159 / 50)) * (3 - dx1 + dx2) + ((241 / 50) + 5) * (5 - y1 - y2) - (34 + (139 / 50) * (159 / 50) + (241 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (139 / 50)) (xhi := (159 / 50)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((27 / 10) + (37 / 10)) * (3 - dx1 + dx5) + ((118 / 25) + (253 / 50)) * (5 + y1 - y5) - (34 + (27 / 10) * (37 / 10) + (118 / 25) * (253 / 50))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (27 / 10)) (xhi := (37 / 10)) (ylo := (118 / 25)) (yhi := (253 / 50)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((99 / 50) + (39 / 10)) * (3 - dx5 + dx6) + ((103 / 25) + 5) * (5 - y5 - y6) - (34 + (99 / 50) * (39 / 10) + (103 / 25) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (99 / 50)) (xhi := (39 / 10)) (ylo := (103 / 25)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((5 / 2) + (191 / 50)) * (3 - dx2 + dx6) + ((122 / 25) + (28 / 5)) * (5 - y2 + y6) - (34 + (5 / 2) * (191 / 50) + (122 / 25) * (28 / 5))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (5 / 2)) (xhi := (191 / 50)) (ylo := (122 / 25)) (yhi := (28 / 5)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := (2 + (83 / 25)) * (3 + dx3 - dx6) + ((122 / 25) + (28 / 5)) * (5 - y3 + y6) - (34 + 2 * (83 / 25) + (122 / 25) * (28 / 5))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := 2) (xhi := (83 / 25)) (ylo := (122 / 25)) (yhi := (28 / 5)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((11 / 10) + (193 / 50)) * (3 - dx6 + dx7) + ((193 / 50) + 5) * (5 - y6 - y7) - (34 + (11 / 10) * (193 / 50) + (193 / 50) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (11 / 10)) (xhi := (193 / 50)) (ylo := (193 / 50)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((113 / 50) + (41 / 10)) * (3 - u4 - dx7) + ((223 / 50) + (128 / 25)) * (5 + y4 - y7) - (34 + (113 / 50) * (41 / 10) + (223 / 50) * (128 / 25))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (113 / 50)) (xhi := (41 / 10)) (ylo := (223 / 50)) (yhi := (128 / 25)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((14 / 5) + (16 / 5)) * (3 - dx3 - u4) + ((119 / 25) + 5) * (5 - y3 - y4) - (34 + (14 / 5) * (16 / 5) + (119 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (119 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : -(3 / 50) ≤ dx5 := by
    have h0 : dx5 - -(3 / 50) = (144063 / 7856000) + (2445 / 15712) * e_01 + (5 / 32) * e_15 + (7335 / 7856) * x0 + (489 / 320) * y0 + (521 / 7856) * dx1 + (489 / 320) * y5 := by dsimp only [e_01, e_15]; ring
    have h1 : 0 ≤ dx5 - -(3 / 50) := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : dx5 ≤ (7 / 25) := by
    have h0 : (7 / 25) - dx5 = (2187597837 / 392541484300) + (25 / 147) * e_56 + (202775 / 1214171) * e_63 + (3900 / 173453) * e_67 + (161200 / 9193009) * e_74 + (9651850 / 560773549) * e_34 + (440323297 / 560773549) * (-dx3) + (123439418 / 64351063) * y3 + (120450252 / 560773549) * u4 + (76 / 49) * y5 + (3375658 / 9193009) * y7 := by dsimp only [e_56, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (7 / 25) - dx5 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y5 ≤ (3 / 25) := by
    have h0 : (3 / 25) - y5 = (1647008796778891 / 94954867786864850) + (1198050 / 23705971) * e_01 + (2450 / 48281) * e_15 + (8000 / 144843) * e_56 + (64888000 / 1196354899) * e_63 + (8736000 / 1196354899) * e_67 + (361088000 / 63406809647) * e_74 + (21620144000 / 3867815388467) * e_34 + (7188300 / 23705971) * x0 + (23961 / 48281) * y0 + (510580 / 23705971) * dx1 + (986324185280 / 3867815388467) * (-dx3) + (39500613760 / 63406809647) * y3 + (269808564480 / 3867815388467) * u4 + (7561473920 / 63406809647) * y7 := by dsimp only [e_01, e_15, e_56, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (3 / 25) - y5 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : -(7 / 50) ≤ dx6 := by
    have h0 : dx6 - -(7 / 50) = (28141543 / 29616432000) + (150100 / 1851027) * e_12 + (32095 / 397536) * e_15 + (3275 / 37269) * e_56 + (950 / 12423) * e_62 + 1 * dx1 + (3979481 / 592328640) * y1 + (2957426 / 1851027) * y2 + (6324811 / 3975360) * y5 := by dsimp only [e_12, e_15, e_56, e_62]; ring
    have h1 : 0 ≤ dx6 - -(7 / 50) := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r5_1 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 5)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 25)) (h_dx3_lo : -(1 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (3 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 5)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 25)) (h_dx5_lo : -(1 / 10) ≤ dx5) (h_dx5_hi : dx5 ≤ (7 / 10)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (7 / 25)) (h_dx6_lo : -(8 / 25) ≤ dx6) (h_dx6_hi : dx6 ≤ (4 / 5)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (3 / 5)) (h_dx7_lo : -(11 / 10) ≤ dx7) (h_dx7_hi : dx7 ≤ (27 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (27 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    dx6 ≤ (3 / 10) ∧ y6 ≤ (13 / 50) ∧ -(21 / 50) ≤ dx7 ∧ dx7 ≤ (8 / 25) := by
  set e_01 : ℝ := ((14 / 5) + (16 / 5)) * (3 - x0 + dx1) + ((241 / 50) + 5) * (5 - y0 - y1) - (34 + (14 / 5) * (16 / 5) + (241 / 50) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((139 / 50) + (159 / 50)) * (3 - dx1 + dx2) + ((241 / 50) + 5) * (5 - y1 - y2) - (34 + (139 / 50) * (159 / 50) + (241 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (139 / 50)) (xhi := (159 / 50)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((27 / 10) + (37 / 10)) * (3 - dx1 + dx5) + ((118 / 25) + (253 / 50)) * (5 + y1 - y5) - (34 + (27 / 10) * (37 / 10) + (118 / 25) * (253 / 50))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (27 / 10)) (xhi := (37 / 10)) (ylo := (118 / 25)) (yhi := (253 / 50)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((99 / 50) + (39 / 10)) * (3 - dx5 + dx6) + ((103 / 25) + 5) * (5 - y5 - y6) - (34 + (99 / 50) * (39 / 10) + (103 / 25) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (99 / 50)) (xhi := (39 / 10)) (ylo := (103 / 25)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((5 / 2) + (191 / 50)) * (3 - dx2 + dx6) + ((122 / 25) + (28 / 5)) * (5 - y2 + y6) - (34 + (5 / 2) * (191 / 50) + (122 / 25) * (28 / 5))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (5 / 2)) (xhi := (191 / 50)) (ylo := (122 / 25)) (yhi := (28 / 5)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := (2 + (83 / 25)) * (3 + dx3 - dx6) + ((122 / 25) + (28 / 5)) * (5 - y3 + y6) - (34 + 2 * (83 / 25) + (122 / 25) * (28 / 5))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := 2) (xhi := (83 / 25)) (ylo := (122 / 25)) (yhi := (28 / 5)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((11 / 10) + (193 / 50)) * (3 - dx6 + dx7) + ((193 / 50) + 5) * (5 - y6 - y7) - (34 + (11 / 10) * (193 / 50) + (193 / 50) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (11 / 10)) (xhi := (193 / 50)) (ylo := (193 / 50)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((113 / 50) + (41 / 10)) * (3 - u4 - dx7) + ((223 / 50) + (128 / 25)) * (5 + y4 - y7) - (34 + (113 / 50) * (41 / 10) + (223 / 50) * (128 / 25))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (113 / 50)) (xhi := (41 / 10)) (ylo := (223 / 50)) (yhi := (128 / 25)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((14 / 5) + (16 / 5)) * (3 - dx3 - u4) + ((119 / 25) + 5) * (5 - y3 - y4) - (34 + (14 / 5) * (16 / 5) + (119 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (119 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((281 / 50) + (301 / 50)) * (6 - dx2 + dx3) + (-(3 / 25) + (3 / 25)) * (- y2 + y3) - (34 + (281 / 50) * (301 / 50) + -(3 / 25) * (3 / 25))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (281 / 50)) (xhi := (301 / 50)) (ylo := -(3 / 25)) (yhi := (3 / 25)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have b_0 : dx6 ≤ (3 / 10) := by
    have h0 : (3 / 10) - dx6 = (36496061489 / 2488188734250) + (20183865 / 11936465543) * e_12 + (2215 / 24779) * e_63 + (2620 / 24779) * e_67 + (324880 / 3939861) * e_74 + (19452190 / 240331521) * e_34 + (6727955 / 7770719179) * e_23 + (4036773 / 400552535) * dx1 + (1982055543 / 119364655430) * y1 + (1982055543 / 119364655430) * y2 + (34016246 / 19699305) * y3 + (404589308 / 400552535) * u4 + (34016246 / 19699305) * y7 := by dsimp only [e_12, e_63, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (3 / 10) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y6 ≤ (13 / 50) := by
    have h0 : (13 / 50) - y6 = (59112218299537039 / 5582655843571470000) + (562961147 / 7673753736868) * e_01 + (181900250 / 3907206587) * e_12 + (1519 / 32444) * e_15 + (1240 / 24333) * e_56 + (490 / 8111) * e_67 + (60760 / 1289649) * e_74 + (3638005 / 78668589) * e_34 + (181900250 / 7630853133) * e_23 + (1688883441 / 3836876868434) * x0 + (562961147 / 781441317400) * y0 + (11063067872983 / 19184384342170) * dx1 + (1786260455 / 3907206587) * y2 + (2910404 / 6448245) * y3 + (75667466 / 131114315) * u4 + (1496711 / 1622200) * y5 + (6361817 / 6448245) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (13 / 50) - y6 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : -(21 / 50) ≤ dx7 := by
    have h0 : dx7 - -(21 / 50) = (1117239 / 145960400) + (25 / 149) * e_12 + (25 / 158) * e_62 + (25 / 124) * e_67 + 1 * dx1 + (491 / 298) * y1 + (77827 / 23542) * y2 + (2509 / 19592) * y6 + (443 / 248) * y7 := by dsimp only [e_12, e_62, e_67]; ring
    have h1 : 0 ≤ dx7 - -(21 / 50) := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : dx7 ≤ (8 / 25) := by
    have h0 : (8 / 25) - dx7 = (242278381 / 28035929400) + (299375 / 1926868) * e_12 + (25 / 159) * e_74 + (11975 / 77592) * e_34 + (299375 / 3763212) * e_23 + (11975 / 12932) * dx1 + (5879725 / 3853736) * y1 + (5879725 / 3853736) * y2 + (479 / 318) * y3 + (24907 / 12932) * u4 + (479 / 318) * y7 := by dsimp only [e_12, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (8 / 25) - dx7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r5_2 {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 25)) (h_dx3_lo : -(1 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (3 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 5)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 25)) (h_dx6_lo : -(8 / 25) ≤ dx6) (h_dx6_hi : dx6 ≤ (4 / 5)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (3 / 5)) (h_dx7_lo : -(11 / 10) ≤ dx7) (h_dx7_hi : dx7 ≤ (27 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (27 / 50)) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    y7 ≤ (11 / 50) := by
  set e_12 : ℝ := ((139 / 50) + (159 / 50)) * (3 - dx1 + dx2) + ((241 / 50) + 5) * (5 - y1 - y2) - (34 + (139 / 50) * (159 / 50) + (241 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (139 / 50)) (xhi := (159 / 50)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_62 : ℝ := ((5 / 2) + (191 / 50)) * (3 - dx2 + dx6) + ((122 / 25) + (28 / 5)) * (5 - y2 + y6) - (34 + (5 / 2) * (191 / 50) + (122 / 25) * (28 / 5))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (5 / 2)) (xhi := (191 / 50)) (ylo := (122 / 25)) (yhi := (28 / 5)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := (2 + (83 / 25)) * (3 + dx3 - dx6) + ((122 / 25) + (28 / 5)) * (5 - y3 + y6) - (34 + 2 * (83 / 25) + (122 / 25) * (28 / 5))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := 2) (xhi := (83 / 25)) (ylo := (122 / 25)) (yhi := (28 / 5)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((11 / 10) + (193 / 50)) * (3 - dx6 + dx7) + ((193 / 50) + 5) * (5 - y6 - y7) - (34 + (11 / 10) * (193 / 50) + (193 / 50) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (11 / 10)) (xhi := (193 / 50)) (ylo := (193 / 50)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((113 / 50) + (41 / 10)) * (3 - u4 - dx7) + ((223 / 50) + (128 / 25)) * (5 + y4 - y7) - (34 + (113 / 50) * (41 / 10) + (223 / 50) * (128 / 25))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (113 / 50)) (xhi := (41 / 10)) (ylo := (223 / 50)) (yhi := (128 / 25)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((14 / 5) + (16 / 5)) * (3 - dx3 - u4) + ((119 / 25) + 5) * (5 - y3 - y4) - (34 + (14 / 5) * (16 / 5) + (119 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (119 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((281 / 50) + (301 / 50)) * (6 - dx2 + dx3) + (-(3 / 25) + (3 / 25)) * (- y2 + y3) - (34 + (281 / 50) * (301 / 50) + -(3 / 25) * (3 / 25))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (281 / 50)) (xhi := (301 / 50)) (ylo := -(3 / 25)) (yhi := (3 / 25)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have b_0 : y7 ≤ (11 / 50) := by
    have h0 : (11 / 50) - y7 = (132731558484291 / 290901496594264600) + (115817550 / 1180052137) * e_12 + (164160875 / 3299575862) * e_62 + (3324425 / 1649787931) * e_63 + (7950 / 129833) * e_67 + (6200 / 129833) * e_74 + (371225 / 7919813) * e_34 + (680602351225 / 29285385563181) * e_23 + (4632702 / 7919813) * dx1 + (1137328341 / 1180052137) * y1 + (170003176792 / 114465057289) * y2 + (6027366 / 12593801) * y3 + (4632702 / 7919813) * u4 := by dsimp only [e_12, e_62, e_63, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (11 / 50) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact b_0

private lemma p3_farkas_r5 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 5)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 25)) (h_dx3_lo : -(1 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (3 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 5)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 25)) (h_dx5_lo : -(1 / 10) ≤ dx5) (h_dx5_hi : dx5 ≤ (7 / 10)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (7 / 25)) (h_dx6_lo : -(8 / 25) ≤ dx6) (h_dx6_hi : dx6 ≤ (4 / 5)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (3 / 5)) (h_dx7_lo : -(11 / 10) ≤ dx7) (h_dx7_hi : dx7 ≤ (27 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (27 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    -(3 / 50) ≤ dx5 ∧ dx5 ≤ (7 / 25) ∧ y5 ≤ (3 / 25) ∧ -(7 / 50) ≤ dx6 ∧ dx6 ≤ (3 / 10) ∧ y6 ≤ (13 / 50) ∧ -(21 / 50) ≤ dx7 ∧ dx7 ≤ (8 / 25) ∧ y7 ≤ (11 / 50) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p3_farkas_r5_0 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p3_farkas_r5_1 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  have h_2_0 := p3_farkas_r5_2 h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q12 q62 q63 q67 q74 q34 q23
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0⟩

private lemma p3_farkas_r6_0 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 5)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 25)) (h_dx3_lo : -(1 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (3 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 5)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 25)) (h_dx5_lo : -(3 / 50) ≤ dx5) (h_dx5_hi : dx5 ≤ (7 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (3 / 25)) (h_dx6_lo : -(7 / 50) ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 10)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (13 / 50)) (h_dx7_lo : -(21 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (8 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (11 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    x0 ≤ (2 / 25) ∧ y0 ≤ (3 / 50) ∧ dx1 ≤ (3 / 25) ∧ dx2 ≤ (4 / 25) := by
  set e_01 : ℝ := ((14 / 5) + (16 / 5)) * (3 - x0 + dx1) + ((241 / 50) + 5) * (5 - y0 - y1) - (34 + (14 / 5) * (16 / 5) + (241 / 50) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((139 / 50) + (159 / 50)) * (3 - dx1 + dx2) + ((241 / 50) + 5) * (5 - y1 - y2) - (34 + (139 / 50) * (159 / 50) + (241 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (139 / 50)) (xhi := (159 / 50)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((137 / 50) + (82 / 25)) * (3 - dx1 + dx5) + ((122 / 25) + (253 / 50)) * (5 + y1 - y5) - (34 + (137 / 50) * (82 / 25) + (122 / 25) * (253 / 50))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (137 / 50)) (xhi := (82 / 25)) (ylo := (122 / 25)) (yhi := (253 / 50)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((129 / 50) + (84 / 25)) * (3 - dx5 + dx6) + ((231 / 50) + 5) * (5 - y5 - y6) - (34 + (129 / 50) * (84 / 25) + (231 / 50) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (129 / 50)) (xhi := (84 / 25)) (ylo := (231 / 50)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((67 / 25) + (83 / 25)) * (3 - dx2 + dx6) + ((122 / 25) + (263 / 50)) * (5 - y2 + y6) - (34 + (67 / 25) * (83 / 25) + (122 / 25) * (263 / 50))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (67 / 25)) (xhi := (83 / 25)) (ylo := (122 / 25)) (yhi := (263 / 50)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := ((5 / 2) + (157 / 50)) * (3 + dx3 - dx6) + ((122 / 25) + (263 / 50)) * (5 - y3 + y6) - (34 + (5 / 2) * (157 / 50) + (122 / 25) * (263 / 50))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (5 / 2)) (xhi := (157 / 50)) (ylo := (122 / 25)) (yhi := (263 / 50)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((57 / 25) + (173 / 50)) * (3 - dx6 + dx7) + ((113 / 25) + 5) * (5 - y6 - y7) - (34 + (57 / 25) * (173 / 50) + (113 / 25) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (57 / 25)) (xhi := (173 / 50)) (ylo := (113 / 25)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((62 / 25) + (171 / 50)) * (3 - u4 - dx7) + ((239 / 50) + (128 / 25)) * (5 + y4 - y7) - (34 + (62 / 25) * (171 / 50) + (239 / 50) * (128 / 25))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (62 / 25)) (xhi := (171 / 50)) (ylo := (239 / 50)) (yhi := (128 / 25)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((14 / 5) + (16 / 5)) * (3 - dx3 - u4) + ((119 / 25) + 5) * (5 - y3 - y4) - (34 + (14 / 5) * (16 / 5) + (119 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (119 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((281 / 50) + (301 / 50)) * (6 - dx2 + dx3) + (-(3 / 25) + (3 / 25)) * (- y2 + y3) - (34 + (281 / 50) * (301 / 50) + -(3 / 25) * (3 / 25))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (281 / 50)) (xhi := (301 / 50)) (ylo := -(3 / 25)) (yhi := (3 / 25)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : x0 ≤ (2 / 25) := by
    have h0 : (2 / 25) - x0 = (34873144898785320328 / 2962430879899999921875) + (1 / 6) * e_01 + (187 / 253626) * e_12 + (146809 / 887691) * e_15 + (6312787 / 37663461) * e_56 + (27863 / 38043900) * e_62 + (614577667141 / 3671085102300) * e_63 + (1707225496873 / 175600237393350) * e_67 + (1707225496873 / 180495017529750) * e_74 + (1707225496873 / 177942562736400) * e_34 + (491 / 300) * y0 + (3099899 / 211355000) * y2 + (27891308992217303 / 31457703055185000) * (-dx3) + (184742416212679 / 103140010017000) * y3 + (3566394062967697 / 31457703055185000) * u4 + (613221193 / 188317305) * y5 + (1968430997894569 / 10571851026742500) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (2 / 25) - x0 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y0 ≤ (3 / 50) := by
    have h0 : (3 / 50) - y0 = (710315095303722551249 / 38788094987490665643750) + (50 / 491) * e_01 + (9350 / 20755061) * e_12 + (29900 / 295897) * e_15 + (1285700 / 12554487) * e_56 + (27863 / 62265183) * e_62 + (614577667141 / 6008342617431) * e_63 + (3414450993746 / 574798110400899) * e_67 + (3414450993746 / 590820357380715) * e_74 + (1707225496873 / 291232661011908) * e_34 + (300 / 491) * x0 + (9299697 / 1037753050) * y2 + (27891308992217303 / 51485774000319450) * (-dx3) + (184742416212679 / 168805816394490) * y3 + (3566394062967697 / 51485774000319450) * u4 + (24978460 / 12554487) * y5 + (1968430997894569 / 17302596180435225) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (3 / 50) - y0 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx1 ≤ (3 / 25) := by
    have h0 : (3 / 25) - dx1 = (60526079536082519479 / 3065172521286345970500) + (3550 / 42271) * e_12 + (24550 / 295897) * e_15 + (1055650 / 12554487) * e_56 + (99369033213875 / 1289784355685397) * e_62 + (751555062842825 / 9028490489797779) * e_63 + (359900 / 4196801) * e_67 + (1220 / 14623) * e_74 + (2475 / 29246) * e_34 + (411370872798800 / 125109082501483509) * e_23 + (8170770802277 / 5087906728542) * y2 + (8497003249571 / 5087906728542) * y3 + 1 * u4 + (20509070 / 12554487) * y5 + (140666 / 85649) * y7 := by dsimp only [e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (3 / 25) - dx1 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : dx2 ≤ (4 / 25) := by
    have h0 : (4 / 25) - dx2 = (68411595717994895983 / 8770220326858220233500) + (165305848950 / 210022398478351) * e_01 + (29982729150 / 8610918337612391) * e_12 + (47077374158100 / 60276428363286737) * e_15 + (6815916123900 / 8610918337612391) * e_56 + (2109076929594700 / 25832755012837173) * e_62 + (5193463903616300 / 60276428363286737) * e_67 + (17604962385140 / 210022398478351) * e_74 + (35714985166575 / 420044796956702) * e_34 + (892874629164375 / 20372172652400047) * e_23 + (991835093700 / 210022398478351) * x0 + (1623303436689 / 210022398478351) * y0 + (7128974452430339 / 8610918337612391) * y2 + (174289127612886 / 210022398478351) * y3 + (211014233572051 / 210022398478351) * u4 + (132418984416420 / 8610918337612391) * y5 + (14208965141046494 / 8610918337612391) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (4 / 25) - dx2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r6_1 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 5)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 25)) (h_dx3_lo : -(1 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (3 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 5)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 25)) (h_dx5_lo : -(3 / 50) ≤ dx5) (h_dx5_hi : dx5 ≤ (7 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (3 / 25)) (h_dx6_lo : -(7 / 50) ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 10)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (13 / 50)) (h_dx7_lo : -(21 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (8 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (11 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    y2 ≤ (2 / 25) ∧ -(2 / 25) ≤ dx3 ∧ y3 ≤ (1 / 25) ∧ u4 ≤ (2 / 25) := by
  set e_01 : ℝ := ((14 / 5) + (16 / 5)) * (3 - x0 + dx1) + ((241 / 50) + 5) * (5 - y0 - y1) - (34 + (14 / 5) * (16 / 5) + (241 / 50) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((139 / 50) + (159 / 50)) * (3 - dx1 + dx2) + ((241 / 50) + 5) * (5 - y1 - y2) - (34 + (139 / 50) * (159 / 50) + (241 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (139 / 50)) (xhi := (159 / 50)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((137 / 50) + (82 / 25)) * (3 - dx1 + dx5) + ((122 / 25) + (253 / 50)) * (5 + y1 - y5) - (34 + (137 / 50) * (82 / 25) + (122 / 25) * (253 / 50))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (137 / 50)) (xhi := (82 / 25)) (ylo := (122 / 25)) (yhi := (253 / 50)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((129 / 50) + (84 / 25)) * (3 - dx5 + dx6) + ((231 / 50) + 5) * (5 - y5 - y6) - (34 + (129 / 50) * (84 / 25) + (231 / 50) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (129 / 50)) (xhi := (84 / 25)) (ylo := (231 / 50)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((67 / 25) + (83 / 25)) * (3 - dx2 + dx6) + ((122 / 25) + (263 / 50)) * (5 - y2 + y6) - (34 + (67 / 25) * (83 / 25) + (122 / 25) * (263 / 50))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (67 / 25)) (xhi := (83 / 25)) (ylo := (122 / 25)) (yhi := (263 / 50)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := ((5 / 2) + (157 / 50)) * (3 + dx3 - dx6) + ((122 / 25) + (263 / 50)) * (5 - y3 + y6) - (34 + (5 / 2) * (157 / 50) + (122 / 25) * (263 / 50))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (5 / 2)) (xhi := (157 / 50)) (ylo := (122 / 25)) (yhi := (263 / 50)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((57 / 25) + (173 / 50)) * (3 - dx6 + dx7) + ((113 / 25) + 5) * (5 - y6 - y7) - (34 + (57 / 25) * (173 / 50) + (113 / 25) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (57 / 25)) (xhi := (173 / 50)) (ylo := (113 / 25)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((62 / 25) + (171 / 50)) * (3 - u4 - dx7) + ((239 / 50) + (128 / 25)) * (5 + y4 - y7) - (34 + (62 / 25) * (171 / 50) + (239 / 50) * (128 / 25))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (62 / 25)) (xhi := (171 / 50)) (ylo := (239 / 50)) (yhi := (128 / 25)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((14 / 5) + (16 / 5)) * (3 - dx3 - u4) + ((119 / 25) + 5) * (5 - y3 - y4) - (34 + (14 / 5) * (16 / 5) + (119 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (119 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((281 / 50) + (301 / 50)) * (6 - dx2 + dx3) + (-(3 / 25) + (3 / 25)) * (- y2 + y3) - (34 + (281 / 50) * (301 / 50) + -(3 / 25) * (3 / 25))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (281 / 50)) (xhi := (301 / 50)) (ylo := -(3 / 25)) (yhi := (3 / 25)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have b_0 : y2 ≤ (2 / 25) := by
    have h0 : (2 / 25) - y2 = (86499107521197974359 / 4922421631743462141750) + (427292207100 / 8170770802277) * e_12 + (2954936249100 / 57195395615939) * e_15 + (427819052900 / 8170770802277) * e_56 + (198738066427750 / 4142580796754439) * e_62 + (1503110125685650 / 28998065577281073) * e_63 + (21379556464200 / 400367769311573) * e_67 + (2971395983160 / 57195395615939) * e_74 + (3014018466525 / 57195395615939) * e_34 + (822741745597600 / 401830337285180583) * e_23 + (5087906728542 / 8170770802277) * dx1 + (8497003249571 / 8170770802277) * y3 + (5087906728542 / 8170770802277) * u4 + (8311628762620 / 8170770802277) * y5 + (8356145289228 / 8170770802277) * y7 := by dsimp only [e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (2 / 25) - y2 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : -(2 / 25) ≤ dx3 := by
    have h0 : dx3 - -(2 / 25) = (296728091651585640191 / 82357315421753851064250) + (104859010183950 / 563493936541603) * e_01 + (19019044524150 / 23103251398205723) * e_12 + (29862747674288100 / 161722759787440061) * e_15 + (4323562794593900 / 23103251398205723) * e_56 + (90690307972572100 / 485168279362320183) * e_63 + (11312148793632700 / 1132059318512080427) * e_67 + (38346267097060 / 3944457555791221) * e_74 + (77792632020675 / 7888915111582442) * e_34 + (944612544699450 / 2241015385625955131) * e_23 + (629154061103700 / 563493936541603) * x0 + (1029715480006389 / 563493936541603) * y0 + (186767017227153 / 23103251398205723) * y2 + (46013998680284336 / 23103251398205723) * y3 + (65660124562097 / 563493936541603) * u4 + (83997775781482420 / 23103251398205723) * y5 + (4421324596291018 / 23103251398205723) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_63, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ dx3 - -(2 / 25) := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y3 ≤ (1 / 25) := by
    have h0 : (1 / 25) - y3 = (214453440040874823323 / 12562379867247808253950) + (109258485187500 / 2119678373969309) * e_01 + (19817009437500 / 86906813332741669) * e_12 + (31115672069625000 / 608347693329191683) * e_15 + (104766572625000 / 2021088682156783) * e_56 + (19684896041250 / 86906813332741669) * e_62 + (1250 / 24143) * e_63 + (12804191226547500 / 4258433853304341781) * e_67 + (2560838245309500 / 875427168449324617) * e_74 + (1175 / 24143) * e_34 + (655550911125000 / 2119678373969309) * x0 + (1072918324541250 / 2119678373969309) * y0 + (394207878534525 / 86906813332741669) * y2 + (655550911125000 / 2119678373969309) * u4 + (55782617984434606 / 125061024064189231) * y4 + (87521994770925000 / 86906813332741669) * y5 + (295264649684185350 / 5127501986631758471) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 25) - y3 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : u4 ≤ (2 / 25) := by
    have h0 : (2 / 25) - u4 = (4554133107438398633 / 777031050465573750000) + (1 / 6) * e_01 + (187 / 253626) * e_12 + (146809 / 887691) * e_15 + (6312787 / 37663461) * e_56 + (27863 / 38043900) * e_62 + (614577667141 / 3671085102300) * e_63 + (1707225496873 / 175600237393350) * e_67 + (1707225496873 / 180495017529750) * e_74 + (28885150355627 / 183554255115000) * e_34 + 1 * x0 + (491 / 300) * y0 + (3099899 / 211355000) * y2 + (2119678373969309 / 655550911125000) * y3 + (27891308992217303 / 19338751878187500) * y4 + (613221193 / 188317305) * y5 + (1968430997894569 / 10571851026742500) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (2 / 25) - u4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r6_2 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 5)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 25)) (h_dx3_lo : -(1 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (3 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 5)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 25)) (h_dx5_lo : -(3 / 50) ≤ dx5) (h_dx5_hi : dx5 ≤ (7 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (3 / 25)) (h_dx6_lo : -(7 / 50) ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 10)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (13 / 50)) (h_dx7_lo : -(21 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (8 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (11 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    y4 ≤ (3 / 50) ∧ -(1 / 25) ≤ dx5 ∧ dx5 ≤ (3 / 50) ∧ y5 ≤ (1 / 25) := by
  set e_01 : ℝ := ((14 / 5) + (16 / 5)) * (3 - x0 + dx1) + ((241 / 50) + 5) * (5 - y0 - y1) - (34 + (14 / 5) * (16 / 5) + (241 / 50) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((139 / 50) + (159 / 50)) * (3 - dx1 + dx2) + ((241 / 50) + 5) * (5 - y1 - y2) - (34 + (139 / 50) * (159 / 50) + (241 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (139 / 50)) (xhi := (159 / 50)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((137 / 50) + (82 / 25)) * (3 - dx1 + dx5) + ((122 / 25) + (253 / 50)) * (5 + y1 - y5) - (34 + (137 / 50) * (82 / 25) + (122 / 25) * (253 / 50))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (137 / 50)) (xhi := (82 / 25)) (ylo := (122 / 25)) (yhi := (253 / 50)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((129 / 50) + (84 / 25)) * (3 - dx5 + dx6) + ((231 / 50) + 5) * (5 - y5 - y6) - (34 + (129 / 50) * (84 / 25) + (231 / 50) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (129 / 50)) (xhi := (84 / 25)) (ylo := (231 / 50)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((67 / 25) + (83 / 25)) * (3 - dx2 + dx6) + ((122 / 25) + (263 / 50)) * (5 - y2 + y6) - (34 + (67 / 25) * (83 / 25) + (122 / 25) * (263 / 50))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (67 / 25)) (xhi := (83 / 25)) (ylo := (122 / 25)) (yhi := (263 / 50)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := ((5 / 2) + (157 / 50)) * (3 + dx3 - dx6) + ((122 / 25) + (263 / 50)) * (5 - y3 + y6) - (34 + (5 / 2) * (157 / 50) + (122 / 25) * (263 / 50))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (5 / 2)) (xhi := (157 / 50)) (ylo := (122 / 25)) (yhi := (263 / 50)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((57 / 25) + (173 / 50)) * (3 - dx6 + dx7) + ((113 / 25) + 5) * (5 - y6 - y7) - (34 + (57 / 25) * (173 / 50) + (113 / 25) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (57 / 25)) (xhi := (173 / 50)) (ylo := (113 / 25)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((62 / 25) + (171 / 50)) * (3 - u4 - dx7) + ((239 / 50) + (128 / 25)) * (5 + y4 - y7) - (34 + (62 / 25) * (171 / 50) + (239 / 50) * (128 / 25))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (62 / 25)) (xhi := (171 / 50)) (ylo := (239 / 50)) (yhi := (128 / 25)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((14 / 5) + (16 / 5)) * (3 - dx3 - u4) + ((119 / 25) + 5) * (5 - y3 - y4) - (34 + (14 / 5) * (16 / 5) + (119 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (119 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((281 / 50) + (301 / 50)) * (6 - dx2 + dx3) + (-(3 / 25) + (3 / 25)) * (- y2 + y3) - (34 + (281 / 50) * (301 / 50) + -(3 / 25) * (3 / 25))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (281 / 50)) (xhi := (301 / 50)) (ylo := -(3 / 25)) (yhi := (3 / 25)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : y4 ≤ (3 / 50) := by
    have h0 : (3 / 50) - y4 = (49064265311315344747 / 5490487694783590070950) + (64462506260625 / 563493936541603) * e_01 + (11692035568125 / 23103251398205723) * e_12 + (18358246521078750 / 161722759787440061) * e_15 + (2657927947496250 / 23103251398205723) * e_56 + (18584079502576250 / 161722759787440061) * e_63 + (6954189832151250 / 1132059318512080427) * e_67 + (23573524854750 / 3944457555791221) * e_74 + (856113822101075 / 7888915111582442) * e_34 + (580704433216875 / 2241015385625955131) * e_23 + (386775037563750 / 563493936541603) * x0 + (1266043622958675 / 1126987873083206) * y0 + (229631578557975 / 46206502796411446) * y2 + (51390545668872323 / 23103251398205723) * y3 + (386775037563750 / 563493936541603) * u4 + (51637976914845750 / 23103251398205723) * y5 + (2718027415752675 / 23103251398205723) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_63, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (3 / 50) - y4 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : -(1 / 25) ≤ dx5 := by
    have h0 : dx5 - -(1 / 25) = (3641800598874058871893 / 188559737027451735020250) + (1511835283046875 / 9030963134569093) * e_01 + (274212607109375 / 370269488517332813) * e_12 + (430554851733906250 / 2591886419621329691) * e_15 + (30083681100 / 8610918337612391) * e_56 + (400283432822900 / 1110808465551998439) * e_62 + (985671755454100 / 2591886419621329691) * e_67 + (3341260187980 / 9030963134569093) * e_74 + (6778376201025 / 18061926269138186) * e_34 + (169459405025625 / 876003424053202021) * e_23 + (9071011698281250 / 9030963134569093) * x0 + (29692444959040625 / 18061926269138186) * y0 + (8091451609510929 / 740538977034665626) * y2 + (33078475861002 / 9030963134569093) * y3 + (40048563712157 / 9030963134569093) * u4 + (611400333877670701 / 370269488517332813) * y5 + (2696731097718658 / 370269488517332813) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ dx5 - -(1 / 25) := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx5 ≤ (3 / 50) := by
    have h0 : (3 / 50) - dx5 = (1802332834259 / 149507997061500) + (50 / 297) * e_56 + (1995850 / 11869011) * e_63 + (248950 / 27694359) * e_67 + (2041390 / 233423883) * e_74 + (5103475 / 575307348) * e_34 + (3641798447 / 4068244818) * (-dx3) + (59746024 / 33346269) * y3 + (426446371 / 4068244818) * u4 + (481 / 297) * y5 + (5740787 / 33346269) * y7 := by dsimp only [e_56, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (3 / 50) - dx5 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y5 ≤ (1 / 25) := by
    have h0 : (1 / 25) - y5 = (183743457002970193453 / 9646619562404621671875) + (62772435 / 1226442386) * e_01 + (277695 / 1226442386) * e_12 + (1485 / 29239) * e_15 + (215 / 4177) * e_56 + (2758437 / 12264423860) * e_62 + (25197684352781 / 490123170717180) * e_63 + (131325038221 / 43985412756670) * e_67 + (5384326567061 / 1853670966173950) * e_74 + (48458939103549 / 16447116936234320) * e_34 + (188317305 / 613221193) * x0 + (12554487 / 24978460) * y0 + (2762010009 / 613221193000) * y2 + (1143543668680909423 / 4199888789074121000) * (-dx3) + (582649158824603 / 1059240552099400) * y3 + (11247858198590429 / 323068368390317000) * u4 + (151417769068813 / 2648101380248500) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 25) - y5 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r6_3 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 5)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 25)) (h_dx3_lo : -(1 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (3 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 5)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 25)) (h_dx5_lo : -(3 / 50) ≤ dx5) (h_dx5_hi : dx5 ≤ (7 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (3 / 25)) (h_dx6_lo : -(7 / 50) ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 10)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (13 / 50)) (h_dx7_lo : -(21 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (8 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (11 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    -(1 / 25) ≤ dx6 ∧ dx6 ≤ (2 / 25) ∧ y6 ≤ (2 / 25) ∧ -(1 / 10) ≤ dx7 := by
  set e_01 : ℝ := ((14 / 5) + (16 / 5)) * (3 - x0 + dx1) + ((241 / 50) + 5) * (5 - y0 - y1) - (34 + (14 / 5) * (16 / 5) + (241 / 50) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((139 / 50) + (159 / 50)) * (3 - dx1 + dx2) + ((241 / 50) + 5) * (5 - y1 - y2) - (34 + (139 / 50) * (159 / 50) + (241 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (139 / 50)) (xhi := (159 / 50)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((137 / 50) + (82 / 25)) * (3 - dx1 + dx5) + ((122 / 25) + (253 / 50)) * (5 + y1 - y5) - (34 + (137 / 50) * (82 / 25) + (122 / 25) * (253 / 50))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (137 / 50)) (xhi := (82 / 25)) (ylo := (122 / 25)) (yhi := (253 / 50)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((129 / 50) + (84 / 25)) * (3 - dx5 + dx6) + ((231 / 50) + 5) * (5 - y5 - y6) - (34 + (129 / 50) * (84 / 25) + (231 / 50) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (129 / 50)) (xhi := (84 / 25)) (ylo := (231 / 50)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((67 / 25) + (83 / 25)) * (3 - dx2 + dx6) + ((122 / 25) + (263 / 50)) * (5 - y2 + y6) - (34 + (67 / 25) * (83 / 25) + (122 / 25) * (263 / 50))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (67 / 25)) (xhi := (83 / 25)) (ylo := (122 / 25)) (yhi := (263 / 50)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := ((5 / 2) + (157 / 50)) * (3 + dx3 - dx6) + ((122 / 25) + (263 / 50)) * (5 - y3 + y6) - (34 + (5 / 2) * (157 / 50) + (122 / 25) * (263 / 50))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (5 / 2)) (xhi := (157 / 50)) (ylo := (122 / 25)) (yhi := (263 / 50)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((57 / 25) + (173 / 50)) * (3 - dx6 + dx7) + ((113 / 25) + 5) * (5 - y6 - y7) - (34 + (57 / 25) * (173 / 50) + (113 / 25) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (57 / 25)) (xhi := (173 / 50)) (ylo := (113 / 25)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((62 / 25) + (171 / 50)) * (3 - u4 - dx7) + ((239 / 50) + (128 / 25)) * (5 + y4 - y7) - (34 + (62 / 25) * (171 / 50) + (239 / 50) * (128 / 25))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (62 / 25)) (xhi := (171 / 50)) (ylo := (239 / 50)) (yhi := (128 / 25)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((14 / 5) + (16 / 5)) * (3 - dx3 - u4) + ((119 / 25) + 5) * (5 - y3 - y4) - (34 + (14 / 5) * (16 / 5) + (119 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (119 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((281 / 50) + (301 / 50)) * (6 - dx2 + dx3) + (-(3 / 25) + (3 / 25)) * (- y2 + y3) - (34 + (281 / 50) * (301 / 50) + -(3 / 25) * (3 / 25))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (281 / 50)) (xhi := (301 / 50)) (ylo := -(3 / 25)) (yhi := (3 / 25)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have b_0 : -(1 / 25) ≤ dx6 := by
    have h0 : dx6 - -(1 / 25) = (73898760622 / 12487478617425) + (89323450 / 23785673557) * e_01 + (92500 / 1126589) * e_12 + (193050 / 2275861) * e_15 + (650 / 7561) * e_56 + (1850 / 22683) * e_62 + (535940700 / 23785673557) * x0 + (1786469 / 48443327) * y0 + (23249732857 / 23785673557) * dx1 + (1840047 / 1126589) * y2 + (543010 / 325123) * y5 := by dsimp only [e_01, e_12, e_15, e_56, e_62]; ring
    have h1 : 0 ≤ dx6 - -(1 / 25) := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : dx6 ≤ (2 / 25) := by
    have h0 : (2 / 25) - dx6 = (23304676650147816047 / 1960888462422710739625) + (5947205940225 / 563493936541603) * e_01 + (1078688177325 / 23103251398205723) * e_12 + (1693701953207550 / 161722759787440061) * e_15 + (245216107703450 / 23103251398205723) * e_56 + (2210528391889950 / 23103251398205723) * e_63 + (14746896277688900 / 161722759787440061) * e_67 + (49989478907420 / 563493936541603) * e_74 + (101413082209725 / 1126987873083206) * e_34 + (53574846140475 / 2241015385625955131) * e_23 + (35683235641350 / 563493936541603) * x0 + (116803124666019 / 1126987873083206) * y0 + (21185435802663 / 46206502796411446) * y2 + (42705487382285871 / 23103251398205723) * y3 + (599177172182953 / 563493936541603) * u4 + (4764035729661910 / 23103251398205723) * y5 + (40346508426178682 / 23103251398205723) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_63, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (2 / 25) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y6 ≤ (2 / 25) := by
    have h0 : (2 / 25) - y6 = (1285664340857185771 / 133914334019111952950) + (61631859856050 / 563493936541603) * e_01 + (272649281850 / 563493936541603) * e_12 + (428100196995900 / 3944457555791221) * e_15 + (61980836602100 / 563493936541603) * e_56 + (231025833724950 / 3944457555791221) * e_63 + (1553874980130000 / 27611202890538547) * e_67 + (215962285374000 / 3944457555791221) * e_74 + (219060105041250 / 3944457555791221) * e_34 + (13541580998550 / 54658911844535491) * e_23 + (369791159136300 / 563493936541603) * x0 + (605224863786411 / 563493936541603) * y0 + (2677415947767 / 563493936541603) * y2 + (640089797024799 / 563493936541603) * y3 + (369791159136300 / 563493936541603) * u4 + (1204157927846380 / 563493936541603) * y5 + (607328085454200 / 563493936541603) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_63, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (2 / 25) - y6 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : -(1 / 10) ≤ dx7 := by
    have h0 : dx7 - -(1 / 10) = (1676514319 / 126099106770) + (99792500 / 600471937) * e_12 + (44550 / 28210091) * e_15 + (6450 / 4030013) * e_56 + (1995850 / 12090039) * e_62 + (50 / 287) * e_67 + 1 * dx1 + (23671621 / 14645657) * y1 + (1985112327 / 600471937) * y2 + (125310 / 4030013) * y5 + (68 / 41) * y7 := by dsimp only [e_12, e_15, e_56, e_62, e_67]; ring
    have h1 : 0 ≤ dx7 - -(1 / 10) := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r6_4 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 5)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 25)) (h_dx3_lo : -(1 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (3 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 5)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 25)) (h_dx5_lo : -(3 / 50) ≤ dx5) (h_dx5_hi : dx5 ≤ (7 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (3 / 25)) (h_dx6_lo : -(7 / 50) ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 10)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (13 / 50)) (h_dx7_lo : -(21 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (8 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (11 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    dx7 ≤ (7 / 50) ∧ y7 ≤ (3 / 50) := by
  set e_01 : ℝ := ((14 / 5) + (16 / 5)) * (3 - x0 + dx1) + ((241 / 50) + 5) * (5 - y0 - y1) - (34 + (14 / 5) * (16 / 5) + (241 / 50) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((139 / 50) + (159 / 50)) * (3 - dx1 + dx2) + ((241 / 50) + 5) * (5 - y1 - y2) - (34 + (139 / 50) * (159 / 50) + (241 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (139 / 50)) (xhi := (159 / 50)) (ylo := (241 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((137 / 50) + (82 / 25)) * (3 - dx1 + dx5) + ((122 / 25) + (253 / 50)) * (5 + y1 - y5) - (34 + (137 / 50) * (82 / 25) + (122 / 25) * (253 / 50))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (137 / 50)) (xhi := (82 / 25)) (ylo := (122 / 25)) (yhi := (253 / 50)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((129 / 50) + (84 / 25)) * (3 - dx5 + dx6) + ((231 / 50) + 5) * (5 - y5 - y6) - (34 + (129 / 50) * (84 / 25) + (231 / 50) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (129 / 50)) (xhi := (84 / 25)) (ylo := (231 / 50)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((67 / 25) + (83 / 25)) * (3 - dx2 + dx6) + ((122 / 25) + (263 / 50)) * (5 - y2 + y6) - (34 + (67 / 25) * (83 / 25) + (122 / 25) * (263 / 50))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (67 / 25)) (xhi := (83 / 25)) (ylo := (122 / 25)) (yhi := (263 / 50)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := ((5 / 2) + (157 / 50)) * (3 + dx3 - dx6) + ((122 / 25) + (263 / 50)) * (5 - y3 + y6) - (34 + (5 / 2) * (157 / 50) + (122 / 25) * (263 / 50))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (5 / 2)) (xhi := (157 / 50)) (ylo := (122 / 25)) (yhi := (263 / 50)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((57 / 25) + (173 / 50)) * (3 - dx6 + dx7) + ((113 / 25) + 5) * (5 - y6 - y7) - (34 + (57 / 25) * (173 / 50) + (113 / 25) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (57 / 25)) (xhi := (173 / 50)) (ylo := (113 / 25)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((62 / 25) + (171 / 50)) * (3 - u4 - dx7) + ((239 / 50) + (128 / 25)) * (5 + y4 - y7) - (34 + (62 / 25) * (171 / 50) + (239 / 50) * (128 / 25))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (62 / 25)) (xhi := (171 / 50)) (ylo := (239 / 50)) (yhi := (128 / 25)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((14 / 5) + (16 / 5)) * (3 - dx3 - u4) + ((119 / 25) + 5) * (5 - y3 - y4) - (34 + (14 / 5) * (16 / 5) + (119 / 25) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (14 / 5)) (xhi := (16 / 5)) (ylo := (119 / 25)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  set e_23 : ℝ := ((281 / 50) + (301 / 50)) * (6 - dx2 + dx3) + (-(3 / 25) + (3 / 25)) * (- y2 + y3) - (34 + (281 / 50) * (301 / 50) + -(3 / 25) * (3 / 25))
  have s_23 : 0 ≤ e_23 := circle_secant_nonneg (x := 6 - dx2 + dx3) (y := - y2 + y3) (xlo := (281 / 50)) (xhi := (301 / 50)) (ylo := -(3 / 25)) (yhi := (3 / 25)) (by linarith only [h_dx2_hi, h_dx3_lo]) (by linarith only [h_dx2_lo, h_dx3_hi]) (by linarith only [h_y2_hi, h_y3_lo]) (by linarith only [h_y2_lo, h_y3_hi]) q23
  have b_0 : dx7 ≤ (7 / 50) := by
    have h0 : (7 / 50) - dx7 = (352083037363383017023 / 27452438473917950354750) + (108165900335625 / 563493936541603) * e_01 + (19618839343125 / 23103251398205723) * e_12 + (30804515348928750 / 161722759787440061) * e_15 + (4459912996646250 / 23103251398205723) * e_56 + (31183455436526250 / 161722759787440061) * e_63 + (11668894803101250 / 1132059318512080427) * e_67 + (708107703703940 / 3944457555791221) * e_74 + (1436529972678075 / 7888915111582442) * e_34 + (974402354041875 / 2241015385625955131) * e_23 + (648995402013750 / 563493936541603) * x0 + (2124378282591675 / 1126987873083206) * y0 + (385314004698975 / 46206502796411446) * y2 + (86231593579972203 / 23103251398205723) * y3 + (1212489338555353 / 563493936541603) * u4 + (86646774823215750 / 23103251398205723) * y5 + (43327230552235278 / 23103251398205723) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_63, e_67, e_74, e_34, e_23]; ring
    have h1 : 0 ≤ (7 / 50) - dx7 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y7 ≤ (3 / 50) := by
    have h0 : (3 / 50) - y7 = (224933066644077338879 / 150256456092177229977000) + (8433102892375400 / 1022152762531817891) * e_01 + (2276124029375 / 48413430707707) * e_12 + (5339721100725 / 97801628476643) * e_15 + (17978858925 / 324922353743) * e_56 + (91044961175 / 1949534122458) * e_62 + (2536875 / 46279114) * e_63 + (2950 / 56497) * e_67 + (410 / 8071) * e_74 + (101475 / 1969324) * e_34 + (50598617354252400 / 1022152762531817891) * x0 + (168662057847508 / 2081777520431401) * y0 + (1143543668680909423 / 2044305525063635782) * dx1 + (181110278567757 / 193653722830828) * y2 + (13999491 / 13222604) * y3 + (85649 / 140666) * u4 + (15019538745945 / 13971661210949) * y5 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (3 / 50) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1⟩

private lemma p3_farkas_r6 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (1 / 5)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 25)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (1 / 5)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (9 / 50)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 25)) (h_dx3_lo : -(1 / 5) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (3 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (1 / 5)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 25)) (h_dx5_lo : -(3 / 50) ≤ dx5) (h_dx5_hi : dx5 ≤ (7 / 25)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (3 / 25)) (h_dx6_lo : -(7 / 50) ≤ dx6) (h_dx6_hi : dx6 ≤ (3 / 10)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (13 / 50)) (h_dx7_lo : -(21 / 50) ≤ dx7) (h_dx7_hi : dx7 ≤ (8 / 25)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (11 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    x0 ≤ (2 / 25) ∧ y0 ≤ (3 / 50) ∧ dx1 ≤ (3 / 25) ∧ dx2 ≤ (4 / 25) ∧ y2 ≤ (2 / 25) ∧ -(2 / 25) ≤ dx3 ∧ y3 ≤ (1 / 25) ∧ u4 ≤ (2 / 25) ∧ y4 ≤ (3 / 50) ∧ -(1 / 25) ≤ dx5 ∧ dx5 ≤ (3 / 50) ∧ y5 ≤ (1 / 25) ∧ -(1 / 25) ≤ dx6 ∧ dx6 ≤ (2 / 25) ∧ y6 ≤ (2 / 25) ∧ -(1 / 10) ≤ dx7 ∧ dx7 ≤ (7 / 50) ∧ y7 ≤ (3 / 50) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p3_farkas_r6_0 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p3_farkas_r6_1 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p3_farkas_r6_2 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  obtain ⟨h_3_0, h_3_1, h_3_2, h_3_3⟩ := p3_farkas_r6_3 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  obtain ⟨h_4_0, h_4_1⟩ := p3_farkas_r6_4 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0, h_3_1, h_3_2, h_3_3, h_4_0, h_4_1⟩

private lemma p3_farkas_r7_0 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (2 / 25)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 50)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 25)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (4 / 25)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (2 / 25)) (h_dx3_lo : -(2 / 25) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (2 / 25)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 50)) (h_dx5_lo : -(1 / 25) ≤ dx5) (h_dx5_hi : dx5 ≤ (3 / 50)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 25)) (h_dx6_lo : -(1 / 25) ≤ dx6) (h_dx6_hi : dx6 ≤ (2 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (2 / 25)) (h_dx7_lo : -(1 / 10) ≤ dx7) (h_dx7_hi : dx7 ≤ (7 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (3 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    x0 ≤ (1 / 20) ∧ y0 ≤ (1 / 20) ∧ dx1 ≤ (1 / 20) ∧ y1 ≤ (1 / 20) := by
  set e_01 : ℝ := ((73 / 25) + (78 / 25)) * (3 - x0 + dx1) + ((122 / 25) + 5) * (5 - y0 - y1) - (34 + (73 / 25) * (78 / 25) + (122 / 25) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (73 / 25)) (xhi := (78 / 25)) (ylo := (122 / 25)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((143 / 50) + (79 / 25)) * (3 - dx1 + dx2) + ((243 / 50) + 5) * (5 - y1 - y2) - (34 + (143 / 50) * (79 / 25) + (243 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (143 / 50)) (xhi := (79 / 25)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((71 / 25) + (153 / 50)) * (3 - dx1 + dx5) + ((124 / 25) + (253 / 50)) * (5 + y1 - y5) - (34 + (71 / 25) * (153 / 50) + (124 / 25) * (253 / 50))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (71 / 25)) (xhi := (153 / 50)) (ylo := (124 / 25)) (yhi := (253 / 50)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((29 / 10) + (78 / 25)) * (3 - dx5 + dx6) + ((122 / 25) + 5) * (5 - y5 - y6) - (34 + (29 / 10) * (78 / 25) + (122 / 25) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (29 / 10)) (xhi := (78 / 25)) (ylo := (122 / 25)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((14 / 5) + (31 / 10)) * (3 - dx2 + dx6) + ((123 / 25) + (127 / 25)) * (5 - y2 + y6) - (34 + (14 / 5) * (31 / 10) + (123 / 25) * (127 / 25))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (14 / 5)) (xhi := (31 / 10)) (ylo := (123 / 25)) (yhi := (127 / 25)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := ((71 / 25) + (76 / 25)) * (3 + dx3 - dx6) + ((124 / 25) + (127 / 25)) * (5 - y3 + y6) - (34 + (71 / 25) * (76 / 25) + (124 / 25) * (127 / 25))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (71 / 25)) (xhi := (76 / 25)) (ylo := (124 / 25)) (yhi := (127 / 25)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((141 / 50) + (159 / 50)) * (3 - dx6 + dx7) + ((243 / 50) + 5) * (5 - y6 - y7) - (34 + (141 / 50) * (159 / 50) + (243 / 50) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (141 / 50)) (xhi := (159 / 50)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((139 / 50) + (31 / 10)) * (3 - u4 - dx7) + ((247 / 50) + (253 / 50)) * (5 + y4 - y7) - (34 + (139 / 50) * (31 / 10) + (247 / 50) * (253 / 50))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (139 / 50)) (xhi := (31 / 10)) (ylo := (247 / 50)) (yhi := (253 / 50)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((73 / 25) + (77 / 25)) * (3 - dx3 - u4) + ((49 / 10) + 5) * (5 - y3 - y4) - (34 + (73 / 25) * (77 / 25) + (49 / 10) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (73 / 25)) (xhi := (77 / 25)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : x0 ≤ (1 / 20) := by
    have h0 : (1 / 20) - x0 = (430319810447580622711 / 10168707364357588546500) + (25 / 151) * e_01 + (34825 / 11182909) * e_12 + (1859875 / 11182909) * e_15 + (548663125 / 3366055609) * e_56 + (2096465 / 659791631) * e_62 + (4799084106287075 / 29346918800454801) * e_63 + (26864387035400 / 4192416971493543) * e_67 + (1343219351770000 / 205428431603183607) * e_74 + (134321935177000000 / 20337414728715177093) * e_34 + (247 / 151) * y0 + (82447491 / 1319583262) * y2 + (6249856089533608231 / 6779138242905059031) * (-dx3) + (350711824507555631 / 205428431603183607) * y3 + (529282153371450800 / 6779138242905059031) * u4 + (22060423745 / 6732111218) * y5 + (26411453469983156 / 205428431603183607) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - x0 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y0 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y0 = (753563488254974165911 / 16633580920505459410500) + (25 / 247) * e_01 + (34825 / 18292573) * e_12 + (1859875 / 18292573) * e_15 + (548663125 / 5506064473) * e_56 + (2096465 / 1079261807) * e_62 + (4799084106287075 / 48004562541141297) * e_63 + (26864387035400 / 6857794648734471) * e_67 + (1343219351770000 / 336031937787989079) * e_74 + (134321935177000000 / 33267161841010918821) * e_34 + (151 / 247) * x0 + (82447491 / 2158523614) * y2 + (6249856089533608231 / 11089053947003639607) * (-dx3) + (350711824507555631 / 336031937787989079) * y3 + (529282153371450800 / 11089053947003639607) * u4 + (22060423745 / 11012128946) * y5 + (26411453469983156 / 336031937787989079) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - y0 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx1 ≤ (1 / 20) := by
    have h0 : (1 / 20) - dx1 = (4597954829518420483 / 124997121790672164620) + (77876435523591725 / 6249856089533608231) * e_01 + (1059917245314913375 / 12499712179067216462) * e_12 + (1196569102270580675 / 12499712179067216462) * e_15 + (1172717226477811625 / 12499712179067216462) * e_56 + (1081474884202674325 / 12499712179067216462) * e_62 + (580091471781250000 / 6249856089533608231) * e_63 + (551548651003725375 / 6249856089533608231) * e_67 + (562804745922168750 / 6249856089533608231) * e_74 + (568489642345625000 / 6249856089533608231) * e_34 + (470373670562494019 / 6249856089533608231) * x0 + (769419182973086243 / 6249856089533608231) * y0 + (42531065761663578255 / 24999424358134432924) * y2 + (11452165835905437500 / 6249856089533608231) * y3 + (6720229760096102250 / 6249856089533608231) * u4 + (47152137204703994437 / 24999424358134432924) * y5 + (22132634316236839395 / 12499712179067216462) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - dx1 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y1 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y1 = (25592673170500942583 / 624985608953360823100) + (680185198390293750 / 6249856089533608231) * e_01 + (647965603411141375 / 12499712179067216462) * e_12 + (731505807460962275 / 12499712179067216462) * e_15 + (716924296348783625 / 12499712179067216462) * e_56 + (661144564836452725 / 12499712179067216462) * e_62 + (354630818781250000 / 6249856089533608231) * e_63 + (337181563973937375 / 6249856089533608231) * e_67 + (344062820381568750 / 6249856089533608231) * e_74 + (347538202405625000 / 6249856089533608231) * e_34 + (4108318598277374250 / 6249856089533608231) * x0 + (6720229760096102250 / 6249856089533608231) * y0 + (26000772995996762415 / 24999424358134432924) * y2 + (7001121624379437500 / 6249856089533608231) * y3 + (4108318598277374250 / 6249856089533608231) * u4 + (28825800477369648421 / 24999424358134432924) * y5 + (13530476849197420035 / 12499712179067216462) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - y1 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r7_1 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (2 / 25)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 50)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 25)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (4 / 25)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (2 / 25)) (h_dx3_lo : -(2 / 25) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (2 / 25)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 50)) (h_dx5_lo : -(1 / 25) ≤ dx5) (h_dx5_hi : dx5 ≤ (3 / 50)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 25)) (h_dx6_lo : -(1 / 25) ≤ dx6) (h_dx6_hi : dx6 ≤ (2 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (2 / 25)) (h_dx7_lo : -(1 / 10) ≤ dx7) (h_dx7_hi : dx7 ≤ (7 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (3 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    dx2 ≤ (1 / 20) ∧ y2 ≤ (1 / 20) ∧ -(1 / 20) ≤ dx3 ∧ u4 ≤ (1 / 20) := by
  set e_01 : ℝ := ((73 / 25) + (78 / 25)) * (3 - x0 + dx1) + ((122 / 25) + 5) * (5 - y0 - y1) - (34 + (73 / 25) * (78 / 25) + (122 / 25) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (73 / 25)) (xhi := (78 / 25)) (ylo := (122 / 25)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((143 / 50) + (79 / 25)) * (3 - dx1 + dx2) + ((243 / 50) + 5) * (5 - y1 - y2) - (34 + (143 / 50) * (79 / 25) + (243 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (143 / 50)) (xhi := (79 / 25)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((71 / 25) + (153 / 50)) * (3 - dx1 + dx5) + ((124 / 25) + (253 / 50)) * (5 + y1 - y5) - (34 + (71 / 25) * (153 / 50) + (124 / 25) * (253 / 50))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (71 / 25)) (xhi := (153 / 50)) (ylo := (124 / 25)) (yhi := (253 / 50)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((29 / 10) + (78 / 25)) * (3 - dx5 + dx6) + ((122 / 25) + 5) * (5 - y5 - y6) - (34 + (29 / 10) * (78 / 25) + (122 / 25) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (29 / 10)) (xhi := (78 / 25)) (ylo := (122 / 25)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((14 / 5) + (31 / 10)) * (3 - dx2 + dx6) + ((123 / 25) + (127 / 25)) * (5 - y2 + y6) - (34 + (14 / 5) * (31 / 10) + (123 / 25) * (127 / 25))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (14 / 5)) (xhi := (31 / 10)) (ylo := (123 / 25)) (yhi := (127 / 25)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := ((71 / 25) + (76 / 25)) * (3 + dx3 - dx6) + ((124 / 25) + (127 / 25)) * (5 - y3 + y6) - (34 + (71 / 25) * (76 / 25) + (124 / 25) * (127 / 25))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (71 / 25)) (xhi := (76 / 25)) (ylo := (124 / 25)) (yhi := (127 / 25)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((141 / 50) + (159 / 50)) * (3 - dx6 + dx7) + ((243 / 50) + 5) * (5 - y6 - y7) - (34 + (141 / 50) * (159 / 50) + (243 / 50) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (141 / 50)) (xhi := (159 / 50)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((139 / 50) + (31 / 10)) * (3 - u4 - dx7) + ((247 / 50) + (253 / 50)) * (5 + y4 - y7) - (34 + (139 / 50) * (31 / 10) + (247 / 50) * (253 / 50))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (139 / 50)) (xhi := (31 / 10)) (ylo := (247 / 50)) (yhi := (253 / 50)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((73 / 25) + (77 / 25)) * (3 - dx3 - u4) + ((49 / 10) + 5) * (5 - y3 - y4) - (34 + (73 / 25) * (77 / 25) + (49 / 10) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (73 / 25)) (xhi := (77 / 25)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  have b_0 : dx2 ≤ (1 / 20) := by
    have h0 : (1 / 20) - dx2 = (112353453786269938437 / 4374899262673525761700) + (1191933919930285475 / 6249856089533608231) * e_01 + (22419475694552825 / 6249856089533608231) * e_12 + (1197341632660629875 / 6249856089533608231) * e_15 + (8214320503136879375 / 43748992626735257617) * e_56 + (1082173107324545125 / 6249856089533608231) * e_62 + (8126523875937500000 / 43748992626735257617) * e_63 + (1103809485020838750 / 6249856089533608231) * e_67 + (1126336209204937500 / 6249856089533608231) * e_74 + (1137713342631250000 / 6249856089533608231) * e_34 + (7199280876378924269 / 6249856089533608231) * x0 + (11776307128911220493 / 6249856089533608231) * y0 + (22085574207187484209 / 12499712179067216462) * y2 + (160433834358758125000 / 43748992626735257617) * y3 + (13449136965912532500 / 6249856089533608231) * u4 + (330278057371617895315 / 87497985253470515234) * y5 + (22146923614354845075 / 6249856089533608231) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - dx2 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : y2 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y2 = (11974486907200942421 / 283540438411090521700) + (62301148418873380 / 8506213152332715651) * e_01 + (2950 / 59187) * e_12 + (1937763728373410 / 34438109928472533) * e_15 + (32188766252050 / 583696778448687) * e_56 + (3010 / 59187) * e_62 + (31844725000000 / 583696778448687) * e_63 + (10092612383700 / 194565592816229) * e_67 + (10298584065000 / 194565592816229) * e_74 + (31207830500000 / 583696778448687) * e_34 + (1881494682249976076 / 42531065761663578255) * x0 + (12460229683774676 / 172190549642362665) * y0 + (24999424358134432924 / 42531065761663578255) * dx1 + (628678560950000 / 583696778448687) * y3 + (122971335302200 / 194565592816229) * u4 + (190899340909732771 / 172190549642362665) * y5 + (202498998753282 / 194565592816229) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - y2 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : -(1 / 20) ≤ dx3 := by
    have h0 : dx3 - -(1 / 20) = (390623648944721812711 / 9374784134300412346500) + (1122373881275672025 / 6249856089533608231) * e_01 + (21111098132799675 / 6249856089533608231) * e_12 + (1127466005448407625 / 6249856089533608231) * e_15 + (1104991600024186875 / 6249856089533608231) * e_56 + (21540476399907465 / 6249856089533608231) * e_62 + (1108588428552314325 / 6249856089533608231) * e_63 + (43439713836241800 / 6249856089533608231) * e_67 + (44326238608410000 / 6249856089533608231) * e_74 + (134321935177000000 / 18749568268600824693) * e_34 + (6779138242905059031 / 6249856089533608231) * x0 + (11089053947003639607 / 6249856089533608231) * y0 + (847120383176958891 / 12499712179067216462) * y2 + (11573490208749335823 / 6249856089533608231) * y3 + (529282153371450800 / 6249856089533608231) * u4 + (44429052765664021455 / 12499712179067216462) * y5 + (871577964509444148 / 6249856089533608231) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ dx3 - -(1 / 20) := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : u4 ≤ (1 / 20) := by
    have h0 : (1 / 20) - u4 = (21228284884056911593 / 513571079007959017500) + (25 / 151) * e_01 + (34825 / 11182909) * e_12 + (1859875 / 11182909) * e_15 + (548663125 / 3366055609) * e_56 + (2096465 / 659791631) * e_62 + (4799084106287075 / 29346918800454801) * e_63 + (26864387035400 / 4192416971493543) * e_67 + (1343219351770000 / 205428431603183607) * e_74 + (1343743549760381 / 8384833942987086) * e_34 + 1 * x0 + (247 / 151) * y0 + (82447491 / 1319583262) * y2 + (1894870368526388693 / 586938376009096020) * y3 + (6249856089533608231 / 4108568632063672140) * y4 + (22060423745 / 6732111218) * y5 + (26411453469983156 / 205428431603183607) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - u4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r7_2 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (2 / 25)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 50)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 25)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (4 / 25)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (2 / 25)) (h_dx3_lo : -(2 / 25) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (2 / 25)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 50)) (h_dx5_lo : -(1 / 25) ≤ dx5) (h_dx5_hi : dx5 ≤ (3 / 50)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 25)) (h_dx6_lo : -(1 / 25) ≤ dx6) (h_dx6_hi : dx6 ≤ (2 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (2 / 25)) (h_dx7_lo : -(1 / 10) ≤ dx7) (h_dx7_hi : dx7 ≤ (7 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (3 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    y4 ≤ (1 / 20) ∧ dx5 ≤ (1 / 20) ∧ dx6 ≤ (1 / 20) ∧ y6 ≤ (1 / 20) := by
  set e_01 : ℝ := ((73 / 25) + (78 / 25)) * (3 - x0 + dx1) + ((122 / 25) + 5) * (5 - y0 - y1) - (34 + (73 / 25) * (78 / 25) + (122 / 25) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (73 / 25)) (xhi := (78 / 25)) (ylo := (122 / 25)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((143 / 50) + (79 / 25)) * (3 - dx1 + dx2) + ((243 / 50) + 5) * (5 - y1 - y2) - (34 + (143 / 50) * (79 / 25) + (243 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (143 / 50)) (xhi := (79 / 25)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((71 / 25) + (153 / 50)) * (3 - dx1 + dx5) + ((124 / 25) + (253 / 50)) * (5 + y1 - y5) - (34 + (71 / 25) * (153 / 50) + (124 / 25) * (253 / 50))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (71 / 25)) (xhi := (153 / 50)) (ylo := (124 / 25)) (yhi := (253 / 50)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((29 / 10) + (78 / 25)) * (3 - dx5 + dx6) + ((122 / 25) + 5) * (5 - y5 - y6) - (34 + (29 / 10) * (78 / 25) + (122 / 25) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (29 / 10)) (xhi := (78 / 25)) (ylo := (122 / 25)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((14 / 5) + (31 / 10)) * (3 - dx2 + dx6) + ((123 / 25) + (127 / 25)) * (5 - y2 + y6) - (34 + (14 / 5) * (31 / 10) + (123 / 25) * (127 / 25))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (14 / 5)) (xhi := (31 / 10)) (ylo := (123 / 25)) (yhi := (127 / 25)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := ((71 / 25) + (76 / 25)) * (3 + dx3 - dx6) + ((124 / 25) + (127 / 25)) * (5 - y3 + y6) - (34 + (71 / 25) * (76 / 25) + (124 / 25) * (127 / 25))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (71 / 25)) (xhi := (76 / 25)) (ylo := (124 / 25)) (yhi := (127 / 25)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((141 / 50) + (159 / 50)) * (3 - dx6 + dx7) + ((243 / 50) + 5) * (5 - y6 - y7) - (34 + (141 / 50) * (159 / 50) + (243 / 50) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (141 / 50)) (xhi := (159 / 50)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((139 / 50) + (31 / 10)) * (3 - u4 - dx7) + ((247 / 50) + (253 / 50)) * (5 + y4 - y7) - (34 + (139 / 50) * (31 / 10) + (247 / 50) * (253 / 50))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (139 / 50)) (xhi := (31 / 10)) (ylo := (247 / 50)) (yhi := (253 / 50)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((73 / 25) + (77 / 25)) * (3 - dx3 - u4) + ((49 / 10) + 5) * (5 - y3 - y4) - (34 + (73 / 25) * (77 / 25) + (49 / 10) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (73 / 25)) (xhi := (77 / 25)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  have d_dx3_hi : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_hi
  have b_0 : y4 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y4 = (138445325972976048647 / 3124928044766804115500) + (680226594712528500 / 6249856089533608231) * e_01 + (12794604928969500 / 6249856089533608231) * e_12 + (683312730574792500 / 6249856089533608231) * e_15 + (669691878802537500 / 6249856089533608231) * e_56 + (13054834181762100 / 6249856089533608231) * e_62 + (671871774880190500 / 6249856089533608231) * e_63 + (26327099294692000 / 6249856089533608231) * e_67 + (26864387035400000 / 6249856089533608231) * e_74 + (658434339382586690 / 6249856089533608231) * e_34 + (4108568632063672140 / 6249856089533608231) * x0 + (6720638755759781580 / 6249856089533608231) * y0 + (256703146417260270 / 6249856089533608231) * y2 + (13264092579684720851 / 6249856089533608231) * y3 + (4108568632063672140 / 6249856089533608231) * u4 + (13463349322928491350 / 6249856089533608231) * y5 + (528229069399663120 / 6249856089533608231) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - y4 := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : dx5 ≤ (1 / 20) := by
    have h0 : (1 / 20) - dx5 = (142380933481 / 3082399620300) + (50 / 301) * e_56 + (7414825 / 44479071) * e_63 + (20950 / 6354153) * e_67 + (1047500 / 311353497) * e_74 + (104750000 / 30823996203) * e_34 + (9861908501 / 10274665401) * (-dx3) + (531588901 / 311353497) * y3 + (412756900 / 10274665401) * u4 + (494 / 301) * y5 + (20596783 / 311353497) * y7 := by dsimp only [e_56, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - dx5 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : dx6 ≤ (1 / 20) := by
    have h0 : (1 / 20) - dx6 = (948891308402147928701 / 21874496313367628808500) + (39054300908035475 / 6249856089533608231) * e_01 + (734585143802825 / 6249856089533608231) * e_12 + (39231487274379875 / 6249856089533608231) * e_15 + (269146249905629375 / 43748992626735257617) * e_56 + (749525858592035 / 6249856089533608231) * e_62 + (3918954364687500000 / 43748992626735257617) * e_63 + (532303733446773750 / 6249856089533608231) * e_67 + (543167074945687500 / 6249856089533608231) * e_74 + (548653611056250000 / 6249856089533608231) * e_34 + (235887977484534269 / 6249856089533608231) * x0 + (385856492971390493 / 6249856089533608231) * y0 + (29476536207632409 / 12499712179067216462) * y2 + (77367997067660625000 / 43748992626735257617) * y3 + (6485744067018142500 / 6249856089533608231) * u4 + (10821722932985245315 / 87497985253470515234) * y5 + (10680185561242064175 / 6249856089533608231) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - dx6 := by rw [h0]; positivity
    linarith only [h1]
  have b_3 : y6 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y6 = (26373437218511457741 / 624985608953360823100) + (680198975223127500 / 6249856089533608231) * e_01 + (12794085424942500 / 6249856089533608231) * e_12 + (683284985777887500 / 6249856089533608231) * e_15 + (669664687058062500 / 6249856089533608231) * e_56 + (13054304111551500 / 6249856089533608231) * e_62 + (354638001662500000 / 6249856089533608231) * e_63 + (337188393428698350 / 6249856089533608231) * e_67 + (344069789212957500 / 6249856089533608231) * e_74 + (347545241629250000 / 6249856089533608231) * e_34 + (4108401810347690100 / 6249856089533608231) * x0 + (6720365875204499700 / 6249856089533608231) * y0 + (256692723405448050 / 6249856089533608231) * y2 + (7001263428821075000 / 6249856089533608231) * y3 + (4108401810347690100 / 6249856089533608231) * u4 + (13462802665628090250 / 6249856089533608231) * y5 + (6765375451336540731 / 6249856089533608231) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - y6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2, b_3⟩

private lemma p3_farkas_r7_3 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (2 / 25)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 50)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 25)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (4 / 25)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (2 / 25)) (h_dx3_lo : -(2 / 25) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (2 / 25)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 50)) (h_dx5_lo : -(1 / 25) ≤ dx5) (h_dx5_hi : dx5 ≤ (3 / 50)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 25)) (h_dx6_lo : -(1 / 25) ≤ dx6) (h_dx6_hi : dx6 ≤ (2 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (2 / 25)) (h_dx7_lo : -(1 / 10) ≤ dx7) (h_dx7_hi : dx7 ≤ (7 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (3 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    -(1 / 20) ≤ dx7 ∧ dx7 ≤ (1 / 20) ∧ y7 ≤ (1 / 20) := by
  set e_01 : ℝ := ((73 / 25) + (78 / 25)) * (3 - x0 + dx1) + ((122 / 25) + 5) * (5 - y0 - y1) - (34 + (73 / 25) * (78 / 25) + (122 / 25) * 5)
  have s_01 : 0 ≤ e_01 := circle_secant_nonneg (x := 3 - x0 + dx1) (y := 5 - y0 - y1) (xlo := (73 / 25)) (xhi := (78 / 25)) (ylo := (122 / 25)) (yhi := 5) (by linarith only [h_x0_hi, h_dx1_lo]) (by linarith only [h_x0_lo, h_dx1_hi]) (by linarith only [h_y0_hi, h_y1_hi]) (by linarith only [h_y0_lo, h_y1_lo]) q01
  set e_12 : ℝ := ((143 / 50) + (79 / 25)) * (3 - dx1 + dx2) + ((243 / 50) + 5) * (5 - y1 - y2) - (34 + (143 / 50) * (79 / 25) + (243 / 50) * 5)
  have s_12 : 0 ≤ e_12 := circle_secant_nonneg (x := 3 - dx1 + dx2) (y := 5 - y1 - y2) (xlo := (143 / 50)) (xhi := (79 / 25)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_dx1_hi, h_dx2_lo]) (by linarith only [h_dx1_lo, h_dx2_hi]) (by linarith only [h_y1_hi, h_y2_hi]) (by linarith only [h_y1_lo, h_y2_lo]) q12
  set e_15 : ℝ := ((71 / 25) + (153 / 50)) * (3 - dx1 + dx5) + ((124 / 25) + (253 / 50)) * (5 + y1 - y5) - (34 + (71 / 25) * (153 / 50) + (124 / 25) * (253 / 50))
  have s_15 : 0 ≤ e_15 := circle_secant_nonneg (x := 3 - dx1 + dx5) (y := 5 + y1 - y5) (xlo := (71 / 25)) (xhi := (153 / 50)) (ylo := (124 / 25)) (yhi := (253 / 50)) (by linarith only [h_dx1_hi, h_dx5_lo]) (by linarith only [h_dx1_lo, h_dx5_hi]) (by linarith only [h_y1_lo, h_y5_hi]) (by linarith only [h_y1_hi, h_y5_lo]) q15
  set e_56 : ℝ := ((29 / 10) + (78 / 25)) * (3 - dx5 + dx6) + ((122 / 25) + 5) * (5 - y5 - y6) - (34 + (29 / 10) * (78 / 25) + (122 / 25) * 5)
  have s_56 : 0 ≤ e_56 := circle_secant_nonneg (x := 3 - dx5 + dx6) (y := 5 - y5 - y6) (xlo := (29 / 10)) (xhi := (78 / 25)) (ylo := (122 / 25)) (yhi := 5) (by linarith only [h_dx5_hi, h_dx6_lo]) (by linarith only [h_dx5_lo, h_dx6_hi]) (by linarith only [h_y5_hi, h_y6_hi]) (by linarith only [h_y5_lo, h_y6_lo]) q56
  set e_62 : ℝ := ((14 / 5) + (31 / 10)) * (3 - dx2 + dx6) + ((123 / 25) + (127 / 25)) * (5 - y2 + y6) - (34 + (14 / 5) * (31 / 10) + (123 / 25) * (127 / 25))
  have s_62 : 0 ≤ e_62 := circle_secant_nonneg (x := 3 - dx2 + dx6) (y := 5 - y2 + y6) (xlo := (14 / 5)) (xhi := (31 / 10)) (ylo := (123 / 25)) (yhi := (127 / 25)) (by linarith only [h_dx2_hi, h_dx6_lo]) (by linarith only [h_dx2_lo, h_dx6_hi]) (by linarith only [h_y2_hi, h_y6_lo]) (by linarith only [h_y2_lo, h_y6_hi]) q62
  set e_63 : ℝ := ((71 / 25) + (76 / 25)) * (3 + dx3 - dx6) + ((124 / 25) + (127 / 25)) * (5 - y3 + y6) - (34 + (71 / 25) * (76 / 25) + (124 / 25) * (127 / 25))
  have s_63 : 0 ≤ e_63 := circle_secant_nonneg (x := 3 + dx3 - dx6) (y := 5 - y3 + y6) (xlo := (71 / 25)) (xhi := (76 / 25)) (ylo := (124 / 25)) (yhi := (127 / 25)) (by linarith only [h_dx3_lo, h_dx6_hi]) (by linarith only [h_dx3_hi, h_dx6_lo]) (by linarith only [h_y3_hi, h_y6_lo]) (by linarith only [h_y3_lo, h_y6_hi]) q63
  set e_67 : ℝ := ((141 / 50) + (159 / 50)) * (3 - dx6 + dx7) + ((243 / 50) + 5) * (5 - y6 - y7) - (34 + (141 / 50) * (159 / 50) + (243 / 50) * 5)
  have s_67 : 0 ≤ e_67 := circle_secant_nonneg (x := 3 - dx6 + dx7) (y := 5 - y6 - y7) (xlo := (141 / 50)) (xhi := (159 / 50)) (ylo := (243 / 50)) (yhi := 5) (by linarith only [h_dx6_hi, h_dx7_lo]) (by linarith only [h_dx6_lo, h_dx7_hi]) (by linarith only [h_y6_hi, h_y7_hi]) (by linarith only [h_y6_lo, h_y7_lo]) q67
  set e_74 : ℝ := ((139 / 50) + (31 / 10)) * (3 - u4 - dx7) + ((247 / 50) + (253 / 50)) * (5 + y4 - y7) - (34 + (139 / 50) * (31 / 10) + (247 / 50) * (253 / 50))
  have s_74 : 0 ≤ e_74 := circle_secant_nonneg (x := 3 - u4 - dx7) (y := 5 + y4 - y7) (xlo := (139 / 50)) (xhi := (31 / 10)) (ylo := (247 / 50)) (yhi := (253 / 50)) (by linarith only [h_u4_hi, h_dx7_hi]) (by linarith only [h_u4_lo, h_dx7_lo]) (by linarith only [h_y4_lo, h_y7_hi]) (by linarith only [h_y4_hi, h_y7_lo]) q74
  set e_34 : ℝ := ((73 / 25) + (77 / 25)) * (3 - dx3 - u4) + ((49 / 10) + 5) * (5 - y3 - y4) - (34 + (73 / 25) * (77 / 25) + (49 / 10) * 5)
  have s_34 : 0 ≤ e_34 := circle_secant_nonneg (x := 3 - dx3 - u4) (y := 5 - y3 - y4) (xlo := (73 / 25)) (xhi := (77 / 25)) (ylo := (49 / 10)) (yhi := 5) (by linarith only [h_dx3_hi, h_u4_hi]) (by linarith only [h_dx3_lo, h_u4_lo]) (by linarith only [h_y3_hi, h_y4_hi]) (by linarith only [h_y3_lo, h_y4_lo]) q34
  have b_0 : -(1 / 20) ≤ dx7 := by
    have h0 : dx7 - -(1 / 20) = (38632334489433 / 992986404655000) + (25 / 151) * e_01 + (34825 / 11182909) * e_12 + (1859875 / 11182909) * e_15 + (548663125 / 3366055609) * e_56 + (2096465 / 659791631) * e_62 + (1 / 6) * e_67 + 1 * x0 + (247 / 151) * y0 + (82447491 / 1319583262) * y2 + (22060423745 / 6732111218) * y5 + (191963364251483 / 59579184279300) * y6 + (493 / 300) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_67]; ring
    have h1 : 0 ≤ dx7 - -(1 / 20) := by rw [h0]; positivity
    linarith only [h1]
  have b_1 : dx7 ≤ (1 / 20) := by
    have h0 : (1 / 20) - dx7 = (471942803258406180943 / 13124697788020577285100) + (1156847950191375000 / 6249856089533608231) * e_01 + (21759532192125000 / 6249856089533608231) * e_12 + (1162096480569375000 / 6249856089533608231) * e_15 + (7972522366696875000 / 43748992626735257617) * e_56 + (22202098948575000 / 6249856089533608231) * e_62 + (23995420531435375000 / 131246977880205772851) * e_63 + (134321935177000000 / 18749568268600824693) * e_67 + (1108588428552314325 / 6249856089533608231) * e_74 + (3359358874400952500 / 18749568268600824693) * e_34 + (6987361619155905000 / 6249856089533608231) * x0 + (11429657747890785000 / 6249856089533608231) * y0 + (436569976900102500 / 6249856089533608231) * y2 + (473717592131597173250 / 131246977880205772851) * y3 + (13237217708689513231 / 6249856089533608231) * u4 + (160277968130101087500 / 43748992626735257617) * y5 + (34582067137414649750 / 18749568268600824693) * y7 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - dx7 := by rw [h0]; positivity
    linarith only [h1]
  have b_2 : y7 ≤ (1 / 20) := by
    have h0 : (1 / 20) - y7 = (28951034027526120241 / 676537545133654073100) + (24627500 / 244949331) * e_01 + (34306107500 / 18140702504529) * e_12 + (1832162862500 / 18140702504529) * e_15 + (540488044437500 / 5460351453863229) * e_56 + (2065227671500 / 1070301447767211) * e_62 + (12500000 / 238460607) * e_63 + (2450 / 49157) * e_67 + (2500 / 49157) * e_74 + (250000 / 4866543) * e_34 + (985100 / 1622181) * x0 + (243319700 / 244949331) * y0 + (13536503897350 / 356767149255737) * y2 + (246775000 / 238460607) * y3 + (985100 / 1622181) * u4 + (10865861715599750 / 5460351453863229) * y5 + (6249856089533608231 / 6765375451336540731) * y6 := by dsimp only [e_01, e_12, e_15, e_56, e_62, e_63, e_67, e_74, e_34]; ring
    have h1 : 0 ≤ (1 / 20) - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨b_0, b_1, b_2⟩

private lemma p3_farkas_r7 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (2 / 25)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 50)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 25)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 50)) (h_dx2_lo : -(1 / 50) ≤ dx2) (h_dx2_hi : dx2 ≤ (4 / 25)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (2 / 25)) (h_dx3_lo : -(2 / 25) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ (1 / 25)) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (2 / 25)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 50)) (h_dx5_lo : -(1 / 25) ≤ dx5) (h_dx5_hi : dx5 ≤ (3 / 50)) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ (1 / 25)) (h_dx6_lo : -(1 / 25) ≤ dx6) (h_dx6_hi : dx6 ≤ (2 / 25)) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ (2 / 25)) (h_dx7_lo : -(1 / 10) ≤ dx7) (h_dx7_hi : dx7 ≤ (7 / 50)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ (3 / 50)) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    x0 ≤ (1 / 20) ∧ y0 ≤ (1 / 20) ∧ dx1 ≤ (1 / 20) ∧ y1 ≤ (1 / 20) ∧ dx2 ≤ (1 / 20) ∧ y2 ≤ (1 / 20) ∧ -(1 / 20) ≤ dx3 ∧ u4 ≤ (1 / 20) ∧ y4 ≤ (1 / 20) ∧ dx5 ≤ (1 / 20) ∧ dx6 ≤ (1 / 20) ∧ y6 ≤ (1 / 20) ∧ -(1 / 20) ≤ dx7 ∧ dx7 ≤ (1 / 20) ∧ y7 ≤ (1 / 20) := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p3_farkas_r7_0 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p3_farkas_r7_1 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p3_farkas_r7_2 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34
  obtain ⟨h_3_0, h_3_1, h_3_2⟩ := p3_farkas_r7_3 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0, h_3_1, h_3_2⟩

private lemma p3_farkas_narrow {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ}
    (h_x0_lo : 0 ≤ x0) (h_x0_hi : x0 ≤ (3 / 4)) (h_y0_lo : 0 ≤ y0) (h_y0_hi : y0 ≤ (3 / 5)) (h_dx1_lo : 0 ≤ dx1) (h_dx1_hi : dx1 ≤ (3 / 2)) (h_y1_lo : 0 ≤ y1) (h_y1_hi : y1 ≤ (3 / 5)) (h_dx2_lo : -1 ≤ dx2) (h_dx2_hi : dx2 ≤ (3 / 4)) (h_y2_lo : 0 ≤ y2) (h_y2_hi : y2 ≤ (3 / 5)) (h_dx3_lo : -(3 / 4) ≤ dx3) (h_dx3_hi : dx3 ≤ 0) (h_y3_lo : 0 ≤ y3) (h_y3_hi : y3 ≤ 2) (h_u4_lo : 0 ≤ u4) (h_u4_hi : u4 ≤ (3 / 4)) (h_y4_lo : 0 ≤ y4) (h_y4_hi : y4 ≤ (3 / 5)) (h_dx5_lo : -1 ≤ dx5) (h_dx5_hi : dx5 ≤ 1) (h_y5_lo : 0 ≤ y5) (h_y5_hi : y5 ≤ 2) (h_dx6_lo : -1 ≤ dx6) (h_dx6_hi : dx6 ≤ 1) (h_y6_lo : 0 ≤ y6) (h_y6_hi : y6 ≤ 2) (h_dx7_lo : -2 ≤ dx7) (h_dx7_hi : dx7 ≤ (3 / 2)) (h_y7_lo : 0 ≤ y7) (h_y7_hi : y7 ≤ 2) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) (q23 : 34 ≤ (6 - dx2 + dx3) ^ 2 + (- y2 + y3) ^ 2) :
    0 ≤ x0 ∧ x0 ≤ (1 / 20) ∧ 0 ≤ y0 ∧ y0 ≤ (1 / 20) ∧ 0 ≤ dx1 ∧ dx1 ≤ (1 / 20) ∧ 0 ≤ y1 ∧ y1 ≤ (1 / 20) ∧ -(1 / 50) ≤ dx2 ∧ dx2 ≤ (1 / 20) ∧ 0 ≤ y2 ∧ y2 ≤ (1 / 20) ∧ -(1 / 20) ≤ dx3 ∧ dx3 ≤ 0 ∧ 0 ≤ y3 ∧ y3 ≤ (1 / 25) ∧ 0 ≤ u4 ∧ u4 ≤ (1 / 20) ∧ 0 ≤ y4 ∧ y4 ≤ (1 / 20) ∧ -(1 / 25) ≤ dx5 ∧ dx5 ≤ (1 / 20) ∧ 0 ≤ y5 ∧ y5 ≤ (1 / 25) ∧ -(1 / 25) ≤ dx6 ∧ dx6 ≤ (1 / 20) ∧ 0 ≤ y6 ∧ y6 ≤ (1 / 20) ∧ -(1 / 20) ≤ dx7 ∧ dx7 ≤ (1 / 20) ∧ 0 ≤ y7 ∧ y7 ≤ (1 / 20) := by
  obtain ⟨h_dx1_hi, h_y1_hi, h_dx2_lo, h_dx2_hi, h_y2_hi, h_y3_hi, h_y5_hi, h_y7_hi⟩ := p3_farkas_r1 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q63 q67 q74 q34 q23
  obtain ⟨h_x0_hi, h_y0_hi, h_dx1_hi, h_y1_hi, h_dx2_lo, h_dx2_hi, h_y2_hi, h_dx3_lo, h_y3_hi, h_u4_hi, h_y4_hi, h_dx5_lo, h_y5_hi, h_dx6_lo, h_y6_hi, h_dx7_hi, h_y7_hi⟩ := p3_farkas_r2 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  obtain ⟨h_x0_hi, h_y0_hi, h_dx1_hi, h_y1_hi, h_dx2_lo, h_dx2_hi, h_y2_hi, h_dx3_lo, h_y3_hi, h_u4_hi, h_y4_hi, h_dx5_lo, h_y5_hi, h_dx6_lo, h_y6_hi, h_dx7_lo, h_dx7_hi, h_y7_hi⟩ := p3_farkas_r3 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  obtain ⟨h_x0_hi, h_y0_hi, h_dx1_hi, h_y1_hi, h_dx2_lo, h_dx2_hi, h_y2_hi, h_dx3_lo, h_y3_hi, h_u4_hi, h_y4_hi, h_dx5_lo, h_dx5_hi, h_y5_hi, h_dx6_lo, h_dx6_hi, h_y6_hi, h_dx7_lo, h_dx7_hi, h_y7_hi⟩ := p3_farkas_r4 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  obtain ⟨h_dx5_lo, h_dx5_hi, h_y5_hi, h_dx6_lo, h_dx6_hi, h_y6_hi, h_dx7_lo, h_dx7_hi, h_y7_hi⟩ := p3_farkas_r5 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  obtain ⟨h_x0_hi, h_y0_hi, h_dx1_hi, h_dx2_hi, h_y2_hi, h_dx3_lo, h_y3_hi, h_u4_hi, h_y4_hi, h_dx5_lo, h_dx5_hi, h_y5_hi, h_dx6_lo, h_dx6_hi, h_y6_hi, h_dx7_lo, h_dx7_hi, h_y7_hi⟩ := p3_farkas_r6 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34 q23
  obtain ⟨h_x0_hi, h_y0_hi, h_dx1_hi, h_y1_hi, h_dx2_hi, h_y2_hi, h_dx3_lo, h_u4_hi, h_y4_hi, h_dx5_hi, h_dx6_hi, h_y6_hi, h_dx7_lo, h_dx7_hi, h_y7_hi⟩ := p3_farkas_r7 h_x0_lo h_x0_hi h_y0_lo h_y0_hi h_dx1_lo h_dx1_hi h_y1_lo h_y1_hi h_dx2_lo h_dx2_hi h_y2_lo h_y2_hi h_dx3_lo h_dx3_hi h_y3_lo h_y3_hi h_u4_lo h_u4_hi h_y4_lo h_y4_hi h_dx5_lo h_dx5_hi h_y5_lo h_y5_hi h_dx6_lo h_dx6_hi h_y6_lo h_y6_hi h_dx7_lo h_dx7_hi h_y7_lo h_y7_hi q01 q12 q15 q56 q62 q63 q67 q74 q34
  exact ⟨h_x0_lo, h_x0_hi, h_y0_lo, h_y0_hi, h_dx1_lo, h_dx1_hi, h_y1_lo, h_y1_hi, h_dx2_lo, h_dx2_hi, h_y2_lo, h_y2_hi, h_dx3_lo, h_dx3_hi, h_y3_lo, h_y3_hi, h_u4_lo, h_u4_hi, h_y4_lo, h_y4_hi, h_dx5_lo, h_dx5_hi, h_y5_lo, h_y5_hi, h_dx6_lo, h_dx6_hi, h_y6_lo, h_y6_hi, h_dx7_lo, h_dx7_hi, h_y7_lo, h_y7_hi⟩

private lemma p3_farkas_contract_0 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ} {M : ℝ}
    (h_x0_0 : 0 ≤ x0) (h_y0_0 : 0 ≤ y0) (h_y1_0 : 0 ≤ y1) (h_y2_0 : 0 ≤ y2) (h_dx3_0 : dx3 ≤ 0) (h_y3_0 : 0 ≤ y3) (h_u4_0 : 0 ≤ u4) (h_y4_0 : 0 ≤ y4) (h_y5_0 : 0 ≤ y5) (h_y6_0 : 0 ≤ y6) (h_y7_0 : 0 ≤ y7) (b_x0 : x0 ≤ M) (b_y0 : y0 ≤ M) (b_dx1_lo : -M ≤ dx1) (b_dx1_hi : dx1 ≤ M) (b_y1 : y1 ≤ M) (b_dx2_lo : -M ≤ dx2) (b_dx2_hi : dx2 ≤ M) (b_y2 : y2 ≤ M) (b_dx3 : -M ≤ dx3) (b_y3 : y3 ≤ M) (b_u4 : u4 ≤ M) (b_y4 : y4 ≤ M) (b_dx5_lo : -M ≤ dx5) (b_dx5_hi : dx5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6_lo : -M ≤ dx6) (b_dx6_hi : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx7_lo : -M ≤ dx7) (b_dx7_hi : dx7 ≤ M) (b_y7 : y7 ≤ M) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    x0 ≤ 11 * M ^ 2 ∧ y0 ≤ 11 * M ^ 2 ∧ dx1 ≤ 11 * M ^ 2 ∧ -(11 * M ^ 2) ≤ dx1 := by
  have d_dx3_0 : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_0
  set e_l0 : ℝ := - 6 * x0 - 10 * y0 + 6 * dx1 - 10 * y1 + 8 * M ^ 2
  have l0 : 0 ≤ e_l0 := by nlinarith only [q01, h_x0_0, b_x0, h_y0_0, b_y0, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1]
  set e_l1 : ℝ := - 6 * dx1 - 10 * y1 + 6 * dx2 - 10 * y2 + 8 * M ^ 2
  have l1 : 0 ≤ e_l1 := by nlinarith only [q12, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1, b_dx2_lo, b_dx2_hi, h_y2_0, b_y2]
  set e_l2 : ℝ := - 6 * dx1 + 10 * y1 + 6 * dx5 - 10 * y5 + 8 * M ^ 2
  have l2 : 0 ≤ e_l2 := by nlinarith only [q15, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1, b_dx5_lo, b_dx5_hi, h_y5_0, b_y5]
  set e_l3 : ℝ := - 6 * dx5 - 10 * y5 + 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l3 : 0 ≤ e_l3 := by nlinarith only [q56, b_dx5_lo, b_dx5_hi, h_y5_0, b_y5, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l4 : ℝ := - 6 * dx2 - 10 * y2 + 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l4 : 0 ≤ e_l4 := by nlinarith only [q62, b_dx2_lo, b_dx2_hi, h_y2_0, b_y2, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l5 : ℝ := 6 * dx3 - 10 * y3 - 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q63, h_dx3_0, b_dx3, h_y3_0, b_y3, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l6 : ℝ := - 6 * dx6 - 10 * y6 + 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l6 : 0 ≤ e_l6 := by nlinarith only [q67, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l7 : ℝ := - 6 * u4 + 10 * y4 - 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l7 : 0 ≤ e_l7 := by nlinarith only [q74, h_u4_0, b_u4, h_y4_0, b_y4, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l8 : ℝ := - 6 * dx3 - 10 * y3 - 6 * u4 - 10 * y4 + 8 * M ^ 2
  have l8 : 0 ≤ e_l8 := by nlinarith only [q34, h_dx3_0, b_dx3, h_y3_0, b_y3, h_u4_0, b_u4, h_y4_0, b_y4]
  have c_0 : x0 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - x0 = (17 / 3) * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l2 + (1 / 6) * e_l3 + (1 / 6) * e_l5 + (5 / 3) * y0 + 1 * (-dx3) + (5 / 3) * y3 + (10 / 3) * y5 := by dsimp only [e_l0, e_l2, e_l3, e_l5]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - x0 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : y0 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - y0 = (39 / 5) * M ^ 2 + (1 / 10) * e_l0 + (1 / 10) * e_l2 + (1 / 10) * e_l3 + (1 / 10) * e_l5 + (3 / 5) * x0 + (3 / 5) * (-dx3) + 1 * y3 + 2 * y5 := by dsimp only [e_l0, e_l2, e_l3, e_l5]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - y0 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : dx1 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - dx1 = (17 / 3) * M ^ 2 + (1 / 12) * e_l1 + (1 / 12) * e_l2 + (1 / 12) * e_l3 + (1 / 12) * e_l4 + (1 / 12) * e_l5 + (1 / 12) * e_l6 + (1 / 12) * e_l7 + (1 / 12) * e_l8 + (5 / 3) * y2 + (5 / 3) * y3 + 1 * u4 + (5 / 3) * y5 + (5 / 3) * y7 := by dsimp only [e_l1, e_l2, e_l3, e_l4, e_l5, e_l6, e_l7, e_l8]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - dx1 := by rw [h0]; positivity
    linarith only [h1]
  have c_3 : -(11 * M ^ 2) ≤ dx1 := by
    have h0 : dx1 + 11 * M ^ 2 = (29 / 3) * M ^ 2 + (1 / 6) * e_l0 + 1 * x0 + (5 / 3) * y0 + (5 / 3) * y1 := by dsimp only [e_l0]; ring
    have h1 : 0 ≤ dx1 + 11 * M ^ 2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2, c_3⟩

private lemma p3_farkas_contract_1 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ} {M : ℝ}
    (h_x0_0 : 0 ≤ x0) (h_y0_0 : 0 ≤ y0) (h_y1_0 : 0 ≤ y1) (h_y2_0 : 0 ≤ y2) (h_dx3_0 : dx3 ≤ 0) (h_y3_0 : 0 ≤ y3) (h_u4_0 : 0 ≤ u4) (h_y4_0 : 0 ≤ y4) (h_y5_0 : 0 ≤ y5) (h_y6_0 : 0 ≤ y6) (h_y7_0 : 0 ≤ y7) (b_x0 : x0 ≤ M) (b_y0 : y0 ≤ M) (b_dx1_lo : -M ≤ dx1) (b_dx1_hi : dx1 ≤ M) (b_y1 : y1 ≤ M) (b_dx2_lo : -M ≤ dx2) (b_dx2_hi : dx2 ≤ M) (b_y2 : y2 ≤ M) (b_dx3 : -M ≤ dx3) (b_y3 : y3 ≤ M) (b_u4 : u4 ≤ M) (b_y4 : y4 ≤ M) (b_dx5_lo : -M ≤ dx5) (b_dx5_hi : dx5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6_lo : -M ≤ dx6) (b_dx6_hi : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx7_lo : -M ≤ dx7) (b_dx7_hi : dx7 ≤ M) (b_y7 : y7 ≤ M) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    y1 ≤ 11 * M ^ 2 ∧ dx2 ≤ 11 * M ^ 2 ∧ -(11 * M ^ 2) ≤ dx2 ∧ y2 ≤ 11 * M ^ 2 := by
  set e_l0 : ℝ := - 6 * x0 - 10 * y0 + 6 * dx1 - 10 * y1 + 8 * M ^ 2
  have l0 : 0 ≤ e_l0 := by nlinarith only [q01, h_x0_0, b_x0, h_y0_0, b_y0, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1]
  set e_l1 : ℝ := - 6 * dx1 - 10 * y1 + 6 * dx2 - 10 * y2 + 8 * M ^ 2
  have l1 : 0 ≤ e_l1 := by nlinarith only [q12, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1, b_dx2_lo, b_dx2_hi, h_y2_0, b_y2]
  set e_l2 : ℝ := - 6 * dx1 + 10 * y1 + 6 * dx5 - 10 * y5 + 8 * M ^ 2
  have l2 : 0 ≤ e_l2 := by nlinarith only [q15, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1, b_dx5_lo, b_dx5_hi, h_y5_0, b_y5]
  set e_l3 : ℝ := - 6 * dx5 - 10 * y5 + 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l3 : 0 ≤ e_l3 := by nlinarith only [q56, b_dx5_lo, b_dx5_hi, h_y5_0, b_y5, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l4 : ℝ := - 6 * dx2 - 10 * y2 + 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l4 : 0 ≤ e_l4 := by nlinarith only [q62, b_dx2_lo, b_dx2_hi, h_y2_0, b_y2, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l5 : ℝ := 6 * dx3 - 10 * y3 - 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q63, h_dx3_0, b_dx3, h_y3_0, b_y3, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l6 : ℝ := - 6 * dx6 - 10 * y6 + 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l6 : 0 ≤ e_l6 := by nlinarith only [q67, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l7 : ℝ := - 6 * u4 + 10 * y4 - 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l7 : 0 ≤ e_l7 := by nlinarith only [q74, h_u4_0, b_u4, h_y4_0, b_y4, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l8 : ℝ := - 6 * dx3 - 10 * y3 - 6 * u4 - 10 * y4 + 8 * M ^ 2
  have l8 : 0 ≤ e_l8 := by nlinarith only [q34, h_dx3_0, b_dx3, h_y3_0, b_y3, h_u4_0, b_u4, h_y4_0, b_y4]
  have c_0 : y1 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - y1 = 7 * M ^ 2 + (1 / 10) * e_l0 + (1 / 20) * e_l1 + (1 / 20) * e_l2 + (1 / 20) * e_l3 + (1 / 20) * e_l4 + (1 / 20) * e_l5 + (1 / 20) * e_l6 + (1 / 20) * e_l7 + (1 / 20) * e_l8 + (3 / 5) * x0 + 1 * y0 + 1 * y2 + 1 * y3 + (3 / 5) * u4 + 1 * y5 + 1 * y7 := by dsimp only [e_l0, e_l1, e_l2, e_l3, e_l4, e_l5, e_l6, e_l7, e_l8]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - y1 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : dx2 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - dx2 = (1 / 3) * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l2 + (1 / 6) * e_l3 + (1 / 6) * e_l4 + (1 / 6) * e_l5 + (1 / 6) * e_l6 + (1 / 6) * e_l7 + (1 / 6) * e_l8 + 1 * x0 + (5 / 3) * y0 + (5 / 3) * y2 + (10 / 3) * y3 + 2 * u4 + (10 / 3) * y5 + (10 / 3) * y7 := by dsimp only [e_l0, e_l2, e_l3, e_l4, e_l5, e_l6, e_l7, e_l8]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - dx2 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : -(11 * M ^ 2) ≤ dx2 := by
    have h0 : dx2 + 11 * M ^ 2 = (25 / 3) * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l1 + 1 * x0 + (5 / 3) * y0 + (10 / 3) * y1 + (5 / 3) * y2 := by dsimp only [e_l0, e_l1]; ring
    have h1 : 0 ≤ dx2 + 11 * M ^ 2 := by rw [h0]; positivity
    linarith only [h1]
  have c_3 : y2 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - y2 = 7 * M ^ 2 + (1 / 10) * e_l0 + (1 / 20) * e_l1 + (1 / 20) * e_l2 + (1 / 20) * e_l3 + (1 / 20) * e_l4 + (1 / 20) * e_l5 + (1 / 20) * e_l6 + (1 / 20) * e_l7 + (1 / 20) * e_l8 + (3 / 5) * x0 + 1 * y0 + 1 * y1 + 1 * y3 + (3 / 5) * u4 + 1 * y5 + 1 * y7 := by dsimp only [e_l0, e_l1, e_l2, e_l3, e_l4, e_l5, e_l6, e_l7, e_l8]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - y2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2, c_3⟩

private lemma p3_farkas_contract_2 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {M : ℝ}
    (h_x0_0 : 0 ≤ x0) (h_y0_0 : 0 ≤ y0) (h_y1_0 : 0 ≤ y1) (h_dx3_0 : dx3 ≤ 0) (h_y3_0 : 0 ≤ y3) (h_u4_0 : 0 ≤ u4) (h_y4_0 : 0 ≤ y4) (h_y5_0 : 0 ≤ y5) (h_y6_0 : 0 ≤ y6) (b_x0 : x0 ≤ M) (b_y0 : y0 ≤ M) (b_dx1_lo : -M ≤ dx1) (b_dx1_hi : dx1 ≤ M) (b_y1 : y1 ≤ M) (b_dx3 : -M ≤ dx3) (b_y3 : y3 ≤ M) (b_u4 : u4 ≤ M) (b_y4 : y4 ≤ M) (b_dx5_lo : -M ≤ dx5) (b_dx5_hi : dx5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6_lo : -M ≤ dx6) (b_dx6_hi : dx6 ≤ M) (b_y6 : y6 ≤ M) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    -(11 * M ^ 2) ≤ dx3 ∧ y3 ≤ 11 * M ^ 2 ∧ u4 ≤ 11 * M ^ 2 ∧ y4 ≤ 11 * M ^ 2 := by
  set e_l0 : ℝ := - 6 * x0 - 10 * y0 + 6 * dx1 - 10 * y1 + 8 * M ^ 2
  have l0 : 0 ≤ e_l0 := by nlinarith only [q01, h_x0_0, b_x0, h_y0_0, b_y0, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1]
  set e_l2 : ℝ := - 6 * dx1 + 10 * y1 + 6 * dx5 - 10 * y5 + 8 * M ^ 2
  have l2 : 0 ≤ e_l2 := by nlinarith only [q15, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1, b_dx5_lo, b_dx5_hi, h_y5_0, b_y5]
  set e_l3 : ℝ := - 6 * dx5 - 10 * y5 + 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l3 : 0 ≤ e_l3 := by nlinarith only [q56, b_dx5_lo, b_dx5_hi, h_y5_0, b_y5, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l5 : ℝ := 6 * dx3 - 10 * y3 - 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q63, h_dx3_0, b_dx3, h_y3_0, b_y3, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l8 : ℝ := - 6 * dx3 - 10 * y3 - 6 * u4 - 10 * y4 + 8 * M ^ 2
  have l8 : 0 ≤ e_l8 := by nlinarith only [q34, h_dx3_0, b_dx3, h_y3_0, b_y3, h_u4_0, b_u4, h_y4_0, b_y4]
  have c_0 : -(11 * M ^ 2) ≤ dx3 := by
    have h0 : dx3 + 11 * M ^ 2 = (17 / 3) * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l2 + (1 / 6) * e_l3 + (1 / 6) * e_l5 + 1 * x0 + (5 / 3) * y0 + (5 / 3) * y3 + (10 / 3) * y5 := by dsimp only [e_l0, e_l2, e_l3, e_l5]; ring
    have h1 : 0 ≤ dx3 + 11 * M ^ 2 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : y3 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - y3 = 9 * M ^ 2 + (1 / 20) * e_l0 + (1 / 20) * e_l2 + (1 / 20) * e_l3 + (1 / 20) * e_l5 + (1 / 20) * e_l8 + (3 / 10) * x0 + (1 / 2) * y0 + (3 / 10) * u4 + (1 / 2) * y4 + 1 * y5 := by dsimp only [e_l0, e_l2, e_l3, e_l5, e_l8]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - y3 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : u4 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - u4 = (13 / 3) * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l2 + (1 / 6) * e_l3 + (1 / 6) * e_l5 + (1 / 6) * e_l8 + 1 * x0 + (5 / 3) * y0 + (10 / 3) * y3 + (5 / 3) * y4 + (10 / 3) * y5 := by dsimp only [e_l0, e_l2, e_l3, e_l5, e_l8]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - u4 := by rw [h0]; positivity
    linarith only [h1]
  have c_3 : y4 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - y4 = 7 * M ^ 2 + (1 / 10) * e_l0 + (1 / 10) * e_l2 + (1 / 10) * e_l3 + (1 / 10) * e_l5 + (1 / 10) * e_l8 + (3 / 5) * x0 + 1 * y0 + 2 * y3 + (3 / 5) * u4 + 2 * y5 := by dsimp only [e_l0, e_l2, e_l3, e_l5, e_l8]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - y4 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2, c_3⟩

private lemma p3_farkas_contract_3 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ} {M : ℝ}
    (h_x0_0 : 0 ≤ x0) (h_y0_0 : 0 ≤ y0) (h_y1_0 : 0 ≤ y1) (h_dx3_0 : dx3 ≤ 0) (h_y3_0 : 0 ≤ y3) (h_u4_0 : 0 ≤ u4) (h_y4_0 : 0 ≤ y4) (h_y5_0 : 0 ≤ y5) (h_y6_0 : 0 ≤ y6) (h_y7_0 : 0 ≤ y7) (b_x0 : x0 ≤ M) (b_y0 : y0 ≤ M) (b_dx1_lo : -M ≤ dx1) (b_dx1_hi : dx1 ≤ M) (b_y1 : y1 ≤ M) (b_dx3 : -M ≤ dx3) (b_y3 : y3 ≤ M) (b_u4 : u4 ≤ M) (b_y4 : y4 ≤ M) (b_dx5_lo : -M ≤ dx5) (b_dx5_hi : dx5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6_lo : -M ≤ dx6) (b_dx6_hi : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx7_lo : -M ≤ dx7) (b_dx7_hi : dx7 ≤ M) (b_y7 : y7 ≤ M) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    dx5 ≤ 11 * M ^ 2 ∧ -(11 * M ^ 2) ≤ dx5 ∧ y5 ≤ 11 * M ^ 2 ∧ dx6 ≤ 11 * M ^ 2 := by
  have d_dx3_0 : 0 ≤ -dx3 := neg_nonneg.mpr h_dx3_0
  set e_l0 : ℝ := - 6 * x0 - 10 * y0 + 6 * dx1 - 10 * y1 + 8 * M ^ 2
  have l0 : 0 ≤ e_l0 := by nlinarith only [q01, h_x0_0, b_x0, h_y0_0, b_y0, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1]
  set e_l2 : ℝ := - 6 * dx1 + 10 * y1 + 6 * dx5 - 10 * y5 + 8 * M ^ 2
  have l2 : 0 ≤ e_l2 := by nlinarith only [q15, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1, b_dx5_lo, b_dx5_hi, h_y5_0, b_y5]
  set e_l3 : ℝ := - 6 * dx5 - 10 * y5 + 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l3 : 0 ≤ e_l3 := by nlinarith only [q56, b_dx5_lo, b_dx5_hi, h_y5_0, b_y5, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l5 : ℝ := 6 * dx3 - 10 * y3 - 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q63, h_dx3_0, b_dx3, h_y3_0, b_y3, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l6 : ℝ := - 6 * dx6 - 10 * y6 + 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l6 : 0 ≤ e_l6 := by nlinarith only [q67, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l7 : ℝ := - 6 * u4 + 10 * y4 - 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l7 : 0 ≤ e_l7 := by nlinarith only [q74, h_u4_0, b_u4, h_y4_0, b_y4, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l8 : ℝ := - 6 * dx3 - 10 * y3 - 6 * u4 - 10 * y4 + 8 * M ^ 2
  have l8 : 0 ≤ e_l8 := by nlinarith only [q34, h_dx3_0, b_dx3, h_y3_0, b_y3, h_u4_0, b_u4, h_y4_0, b_y4]
  have c_0 : dx5 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - dx5 = (25 / 3) * M ^ 2 + (1 / 6) * e_l3 + (1 / 6) * e_l5 + 1 * (-dx3) + (5 / 3) * y3 + (5 / 3) * y5 := by dsimp only [e_l3, e_l5]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - dx5 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : -(11 * M ^ 2) ≤ dx5 := by
    have h0 : dx5 + 11 * M ^ 2 = (25 / 3) * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l2 + 1 * x0 + (5 / 3) * y0 + (5 / 3) * y5 := by dsimp only [e_l0, e_l2]; ring
    have h1 : 0 ≤ dx5 + 11 * M ^ 2 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : y5 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - y5 = (47 / 5) * M ^ 2 + (1 / 20) * e_l0 + (1 / 20) * e_l2 + (1 / 20) * e_l3 + (1 / 20) * e_l5 + (3 / 10) * x0 + (1 / 2) * y0 + (3 / 10) * (-dx3) + (1 / 2) * y3 := by dsimp only [e_l0, e_l2, e_l3, e_l5]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - y5 := by rw [h0]; positivity
    linarith only [h1]
  have c_3 : dx6 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - dx6 = (25 / 3) * M ^ 2 + (1 / 12) * e_l5 + (1 / 12) * e_l6 + (1 / 12) * e_l7 + (1 / 12) * e_l8 + (5 / 3) * y3 + 1 * u4 + (5 / 3) * y7 := by dsimp only [e_l5, e_l6, e_l7, e_l8]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - dx6 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2, c_3⟩

private lemma p3_farkas_contract_4 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ} {M : ℝ}
    (h_x0_0 : 0 ≤ x0) (h_y0_0 : 0 ≤ y0) (h_y1_0 : 0 ≤ y1) (h_y2_0 : 0 ≤ y2) (h_dx3_0 : dx3 ≤ 0) (h_y3_0 : 0 ≤ y3) (h_u4_0 : 0 ≤ u4) (h_y4_0 : 0 ≤ y4) (h_y5_0 : 0 ≤ y5) (h_y6_0 : 0 ≤ y6) (h_y7_0 : 0 ≤ y7) (b_x0 : x0 ≤ M) (b_y0 : y0 ≤ M) (b_dx1_lo : -M ≤ dx1) (b_dx1_hi : dx1 ≤ M) (b_y1 : y1 ≤ M) (b_dx2_lo : -M ≤ dx2) (b_dx2_hi : dx2 ≤ M) (b_y2 : y2 ≤ M) (b_dx3 : -M ≤ dx3) (b_y3 : y3 ≤ M) (b_u4 : u4 ≤ M) (b_y4 : y4 ≤ M) (b_dx5_lo : -M ≤ dx5) (b_dx5_hi : dx5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6_lo : -M ≤ dx6) (b_dx6_hi : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx7_lo : -M ≤ dx7) (b_dx7_hi : dx7 ≤ M) (b_y7 : y7 ≤ M) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    -(11 * M ^ 2) ≤ dx6 ∧ y6 ≤ 11 * M ^ 2 ∧ dx7 ≤ 11 * M ^ 2 ∧ -(11 * M ^ 2) ≤ dx7 := by
  set e_l0 : ℝ := - 6 * x0 - 10 * y0 + 6 * dx1 - 10 * y1 + 8 * M ^ 2
  have l0 : 0 ≤ e_l0 := by nlinarith only [q01, h_x0_0, b_x0, h_y0_0, b_y0, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1]
  set e_l1 : ℝ := - 6 * dx1 - 10 * y1 + 6 * dx2 - 10 * y2 + 8 * M ^ 2
  have l1 : 0 ≤ e_l1 := by nlinarith only [q12, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1, b_dx2_lo, b_dx2_hi, h_y2_0, b_y2]
  set e_l2 : ℝ := - 6 * dx1 + 10 * y1 + 6 * dx5 - 10 * y5 + 8 * M ^ 2
  have l2 : 0 ≤ e_l2 := by nlinarith only [q15, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1, b_dx5_lo, b_dx5_hi, h_y5_0, b_y5]
  set e_l3 : ℝ := - 6 * dx5 - 10 * y5 + 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l3 : 0 ≤ e_l3 := by nlinarith only [q56, b_dx5_lo, b_dx5_hi, h_y5_0, b_y5, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l4 : ℝ := - 6 * dx2 - 10 * y2 + 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l4 : 0 ≤ e_l4 := by nlinarith only [q62, b_dx2_lo, b_dx2_hi, h_y2_0, b_y2, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l5 : ℝ := 6 * dx3 - 10 * y3 - 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q63, h_dx3_0, b_dx3, h_y3_0, b_y3, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l6 : ℝ := - 6 * dx6 - 10 * y6 + 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l6 : 0 ≤ e_l6 := by nlinarith only [q67, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l7 : ℝ := - 6 * u4 + 10 * y4 - 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l7 : 0 ≤ e_l7 := by nlinarith only [q74, h_u4_0, b_u4, h_y4_0, b_y4, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l8 : ℝ := - 6 * dx3 - 10 * y3 - 6 * u4 - 10 * y4 + 8 * M ^ 2
  have l8 : 0 ≤ e_l8 := by nlinarith only [q34, h_dx3_0, b_dx3, h_y3_0, b_y3, h_u4_0, b_u4, h_y4_0, b_y4]
  have c_0 : -(11 * M ^ 2) ≤ dx6 := by
    have h0 : dx6 + 11 * M ^ 2 = 7 * M ^ 2 + (1 / 6) * e_l0 + (1 / 12) * e_l1 + (1 / 12) * e_l2 + (1 / 12) * e_l3 + (1 / 12) * e_l4 + 1 * x0 + (5 / 3) * y0 + (5 / 3) * y1 + (5 / 3) * y2 + (5 / 3) * y5 := by dsimp only [e_l0, e_l1, e_l2, e_l3, e_l4]; ring
    have h1 : 0 ≤ dx6 + 11 * M ^ 2 := by rw [h0]; positivity
    linarith only [h1]
  have c_1 : y6 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - y6 = 7 * M ^ 2 + (1 / 10) * e_l0 + (1 / 10) * e_l2 + (1 / 10) * e_l3 + (1 / 20) * e_l5 + (1 / 20) * e_l6 + (1 / 20) * e_l7 + (1 / 20) * e_l8 + (3 / 5) * x0 + 1 * y0 + 1 * y3 + (3 / 5) * u4 + 2 * y5 + 1 * y7 := by dsimp only [e_l0, e_l2, e_l3, e_l5, e_l6, e_l7, e_l8]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - y6 := by rw [h0]; positivity
    linarith only [h1]
  have c_2 : dx7 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - dx7 = 3 * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l2 + (1 / 6) * e_l3 + (1 / 6) * e_l5 + (1 / 6) * e_l7 + (1 / 6) * e_l8 + 1 * x0 + (5 / 3) * y0 + (10 / 3) * y3 + 2 * u4 + (10 / 3) * y5 + (5 / 3) * y7 := by dsimp only [e_l0, e_l2, e_l3, e_l5, e_l7, e_l8]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - dx7 := by rw [h0]; positivity
    linarith only [h1]
  have c_3 : -(11 * M ^ 2) ≤ dx7 := by
    have h0 : dx7 + 11 * M ^ 2 = (17 / 3) * M ^ 2 + (1 / 6) * e_l0 + (1 / 6) * e_l1 + (1 / 6) * e_l4 + (1 / 6) * e_l6 + 1 * x0 + (5 / 3) * y0 + (10 / 3) * y1 + (10 / 3) * y2 + (5 / 3) * y7 := by dsimp only [e_l0, e_l1, e_l4, e_l6]; ring
    have h1 : 0 ≤ dx7 + 11 * M ^ 2 := by rw [h0]; positivity
    linarith only [h1]
  exact ⟨c_0, c_1, c_2, c_3⟩

private lemma p3_farkas_contract_5 {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ} {M : ℝ}
    (h_x0_0 : 0 ≤ x0) (h_y0_0 : 0 ≤ y0) (h_y1_0 : 0 ≤ y1) (h_y2_0 : 0 ≤ y2) (h_dx3_0 : dx3 ≤ 0) (h_y3_0 : 0 ≤ y3) (h_u4_0 : 0 ≤ u4) (h_y4_0 : 0 ≤ y4) (h_y5_0 : 0 ≤ y5) (h_y6_0 : 0 ≤ y6) (h_y7_0 : 0 ≤ y7) (b_x0 : x0 ≤ M) (b_y0 : y0 ≤ M) (b_dx1_lo : -M ≤ dx1) (b_dx1_hi : dx1 ≤ M) (b_y1 : y1 ≤ M) (b_dx2_lo : -M ≤ dx2) (b_dx2_hi : dx2 ≤ M) (b_y2 : y2 ≤ M) (b_dx3 : -M ≤ dx3) (b_y3 : y3 ≤ M) (b_u4 : u4 ≤ M) (b_y4 : y4 ≤ M) (b_dx5_lo : -M ≤ dx5) (b_dx5_hi : dx5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6_lo : -M ≤ dx6) (b_dx6_hi : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx7_lo : -M ≤ dx7) (b_dx7_hi : dx7 ≤ M) (b_y7 : y7 ≤ M) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    y7 ≤ 11 * M ^ 2 := by
  set e_l0 : ℝ := - 6 * x0 - 10 * y0 + 6 * dx1 - 10 * y1 + 8 * M ^ 2
  have l0 : 0 ≤ e_l0 := by nlinarith only [q01, h_x0_0, b_x0, h_y0_0, b_y0, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1]
  set e_l1 : ℝ := - 6 * dx1 - 10 * y1 + 6 * dx2 - 10 * y2 + 8 * M ^ 2
  have l1 : 0 ≤ e_l1 := by nlinarith only [q12, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1, b_dx2_lo, b_dx2_hi, h_y2_0, b_y2]
  set e_l2 : ℝ := - 6 * dx1 + 10 * y1 + 6 * dx5 - 10 * y5 + 8 * M ^ 2
  have l2 : 0 ≤ e_l2 := by nlinarith only [q15, b_dx1_lo, b_dx1_hi, h_y1_0, b_y1, b_dx5_lo, b_dx5_hi, h_y5_0, b_y5]
  set e_l3 : ℝ := - 6 * dx5 - 10 * y5 + 6 * dx6 - 10 * y6 + 8 * M ^ 2
  have l3 : 0 ≤ e_l3 := by nlinarith only [q56, b_dx5_lo, b_dx5_hi, h_y5_0, b_y5, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l4 : ℝ := - 6 * dx2 - 10 * y2 + 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l4 : 0 ≤ e_l4 := by nlinarith only [q62, b_dx2_lo, b_dx2_hi, h_y2_0, b_y2, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l5 : ℝ := 6 * dx3 - 10 * y3 - 6 * dx6 + 10 * y6 + 8 * M ^ 2
  have l5 : 0 ≤ e_l5 := by nlinarith only [q63, h_dx3_0, b_dx3, h_y3_0, b_y3, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6]
  set e_l6 : ℝ := - 6 * dx6 - 10 * y6 + 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l6 : 0 ≤ e_l6 := by nlinarith only [q67, b_dx6_lo, b_dx6_hi, h_y6_0, b_y6, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l7 : ℝ := - 6 * u4 + 10 * y4 - 6 * dx7 - 10 * y7 + 8 * M ^ 2
  have l7 : 0 ≤ e_l7 := by nlinarith only [q74, h_u4_0, b_u4, h_y4_0, b_y4, b_dx7_lo, b_dx7_hi, h_y7_0, b_y7]
  set e_l8 : ℝ := - 6 * dx3 - 10 * y3 - 6 * u4 - 10 * y4 + 8 * M ^ 2
  have l8 : 0 ≤ e_l8 := by nlinarith only [q34, h_dx3_0, b_dx3, h_y3_0, b_y3, h_u4_0, b_u4, h_y4_0, b_y4]
  have c_0 : y7 ≤ 11 * M ^ 2 := by
    have h0 : 11 * M ^ 2 - y7 = 7 * M ^ 2 + (1 / 10) * e_l0 + (1 / 20) * e_l1 + (1 / 20) * e_l2 + (1 / 20) * e_l3 + (1 / 20) * e_l4 + (1 / 20) * e_l5 + (1 / 20) * e_l6 + (1 / 20) * e_l7 + (1 / 20) * e_l8 + (3 / 5) * x0 + 1 * y0 + 1 * y1 + 1 * y2 + 1 * y3 + (3 / 5) * u4 + 1 * y5 := by dsimp only [e_l0, e_l1, e_l2, e_l3, e_l4, e_l5, e_l6, e_l7, e_l8]; ring
    have h1 : 0 ≤ 11 * M ^ 2 - y7 := by rw [h0]; positivity
    linarith only [h1]
  exact c_0

private lemma p3_farkas_contract {x0 : ℝ} {y0 : ℝ} {dx1 : ℝ} {y1 : ℝ} {dx2 : ℝ} {y2 : ℝ} {dx3 : ℝ} {y3 : ℝ} {u4 : ℝ} {y4 : ℝ} {dx5 : ℝ} {y5 : ℝ} {dx6 : ℝ} {y6 : ℝ} {dx7 : ℝ} {y7 : ℝ} {M : ℝ}
    (h_x0_0 : 0 ≤ x0) (h_y0_0 : 0 ≤ y0) (h_y1_0 : 0 ≤ y1) (h_y2_0 : 0 ≤ y2) (h_dx3_0 : dx3 ≤ 0) (h_y3_0 : 0 ≤ y3) (h_u4_0 : 0 ≤ u4) (h_y4_0 : 0 ≤ y4) (h_y5_0 : 0 ≤ y5) (h_y6_0 : 0 ≤ y6) (h_y7_0 : 0 ≤ y7) (b_x0 : x0 ≤ M) (b_y0 : y0 ≤ M) (b_dx1_lo : -M ≤ dx1) (b_dx1_hi : dx1 ≤ M) (b_y1 : y1 ≤ M) (b_dx2_lo : -M ≤ dx2) (b_dx2_hi : dx2 ≤ M) (b_y2 : y2 ≤ M) (b_dx3 : -M ≤ dx3) (b_y3 : y3 ≤ M) (b_u4 : u4 ≤ M) (b_y4 : y4 ≤ M) (b_dx5_lo : -M ≤ dx5) (b_dx5_hi : dx5 ≤ M) (b_y5 : y5 ≤ M) (b_dx6_lo : -M ≤ dx6) (b_dx6_hi : dx6 ≤ M) (b_y6 : y6 ≤ M) (b_dx7_lo : -M ≤ dx7) (b_dx7_hi : dx7 ≤ M) (b_y7 : y7 ≤ M) (q01 : 34 ≤ (3 - x0 + dx1) ^ 2 + (5 - y0 - y1) ^ 2) (q12 : 34 ≤ (3 - dx1 + dx2) ^ 2 + (5 - y1 - y2) ^ 2) (q15 : 34 ≤ (3 - dx1 + dx5) ^ 2 + (5 + y1 - y5) ^ 2) (q56 : 34 ≤ (3 - dx5 + dx6) ^ 2 + (5 - y5 - y6) ^ 2) (q62 : 34 ≤ (3 - dx2 + dx6) ^ 2 + (5 - y2 + y6) ^ 2) (q63 : 34 ≤ (3 + dx3 - dx6) ^ 2 + (5 - y3 + y6) ^ 2) (q67 : 34 ≤ (3 - dx6 + dx7) ^ 2 + (5 - y6 - y7) ^ 2) (q74 : 34 ≤ (3 - u4 - dx7) ^ 2 + (5 + y4 - y7) ^ 2) (q34 : 34 ≤ (3 - dx3 - u4) ^ 2 + (5 - y3 - y4) ^ 2) :
    x0 ≤ 11 * M ^ 2 ∧ y0 ≤ 11 * M ^ 2 ∧ dx1 ≤ 11 * M ^ 2 ∧ -(11 * M ^ 2) ≤ dx1 ∧ y1 ≤ 11 * M ^ 2 ∧ dx2 ≤ 11 * M ^ 2 ∧ -(11 * M ^ 2) ≤ dx2 ∧ y2 ≤ 11 * M ^ 2 ∧ -(11 * M ^ 2) ≤ dx3 ∧ y3 ≤ 11 * M ^ 2 ∧ u4 ≤ 11 * M ^ 2 ∧ y4 ≤ 11 * M ^ 2 ∧ dx5 ≤ 11 * M ^ 2 ∧ -(11 * M ^ 2) ≤ dx5 ∧ y5 ≤ 11 * M ^ 2 ∧ dx6 ≤ 11 * M ^ 2 ∧ -(11 * M ^ 2) ≤ dx6 ∧ y6 ≤ 11 * M ^ 2 ∧ dx7 ≤ 11 * M ^ 2 ∧ -(11 * M ^ 2) ≤ dx7 ∧ y7 ≤ 11 * M ^ 2 := by
  obtain ⟨h_0_0, h_0_1, h_0_2, h_0_3⟩ := p3_farkas_contract_0 h_x0_0 h_y0_0 h_y1_0 h_y2_0 h_dx3_0 h_y3_0 h_u4_0 h_y4_0 h_y5_0 h_y6_0 h_y7_0 b_x0 b_y0 b_dx1_lo b_dx1_hi b_y1 b_dx2_lo b_dx2_hi b_y2 b_dx3 b_y3 b_u4 b_y4 b_dx5_lo b_dx5_hi b_y5 b_dx6_lo b_dx6_hi b_y6 b_dx7_lo b_dx7_hi b_y7 q01 q12 q15 q56 q62 q63 q67 q74 q34
  obtain ⟨h_1_0, h_1_1, h_1_2, h_1_3⟩ := p3_farkas_contract_1 h_x0_0 h_y0_0 h_y1_0 h_y2_0 h_dx3_0 h_y3_0 h_u4_0 h_y4_0 h_y5_0 h_y6_0 h_y7_0 b_x0 b_y0 b_dx1_lo b_dx1_hi b_y1 b_dx2_lo b_dx2_hi b_y2 b_dx3 b_y3 b_u4 b_y4 b_dx5_lo b_dx5_hi b_y5 b_dx6_lo b_dx6_hi b_y6 b_dx7_lo b_dx7_hi b_y7 q01 q12 q15 q56 q62 q63 q67 q74 q34
  obtain ⟨h_2_0, h_2_1, h_2_2, h_2_3⟩ := p3_farkas_contract_2 h_x0_0 h_y0_0 h_y1_0 h_dx3_0 h_y3_0 h_u4_0 h_y4_0 h_y5_0 h_y6_0 b_x0 b_y0 b_dx1_lo b_dx1_hi b_y1 b_dx3 b_y3 b_u4 b_y4 b_dx5_lo b_dx5_hi b_y5 b_dx6_lo b_dx6_hi b_y6 q01 q15 q56 q63 q34
  obtain ⟨h_3_0, h_3_1, h_3_2, h_3_3⟩ := p3_farkas_contract_3 h_x0_0 h_y0_0 h_y1_0 h_dx3_0 h_y3_0 h_u4_0 h_y4_0 h_y5_0 h_y6_0 h_y7_0 b_x0 b_y0 b_dx1_lo b_dx1_hi b_y1 b_dx3 b_y3 b_u4 b_y4 b_dx5_lo b_dx5_hi b_y5 b_dx6_lo b_dx6_hi b_y6 b_dx7_lo b_dx7_hi b_y7 q01 q15 q56 q63 q67 q74 q34
  obtain ⟨h_4_0, h_4_1, h_4_2, h_4_3⟩ := p3_farkas_contract_4 h_x0_0 h_y0_0 h_y1_0 h_y2_0 h_dx3_0 h_y3_0 h_u4_0 h_y4_0 h_y5_0 h_y6_0 h_y7_0 b_x0 b_y0 b_dx1_lo b_dx1_hi b_y1 b_dx2_lo b_dx2_hi b_y2 b_dx3 b_y3 b_u4 b_y4 b_dx5_lo b_dx5_hi b_y5 b_dx6_lo b_dx6_hi b_y6 b_dx7_lo b_dx7_hi b_y7 q01 q12 q15 q56 q62 q63 q67 q74 q34
  have h_5_0 := p3_farkas_contract_5 h_x0_0 h_y0_0 h_y1_0 h_y2_0 h_dx3_0 h_y3_0 h_u4_0 h_y4_0 h_y5_0 h_y6_0 h_y7_0 b_x0 b_y0 b_dx1_lo b_dx1_hi b_y1 b_dx2_lo b_dx2_hi b_y2 b_dx3 b_y3 b_u4 b_y4 b_dx5_lo b_dx5_hi b_y5 b_dx6_lo b_dx6_hi b_y6 b_dx7_lo b_dx7_hi b_y7 q01 q12 q15 q56 q62 q63 q67 q74 q34
  exact ⟨h_0_0, h_0_1, h_0_2, h_0_3, h_1_0, h_1_1, h_1_2, h_1_3, h_2_0, h_2_1, h_2_2, h_2_3, h_3_0, h_3_1, h_3_2, h_3_3, h_4_0, h_4_1, h_4_2, h_4_3, h_5_0⟩


private noncomputable def max4 (a b c d : ℝ) : ℝ := max (max a b) (max c d)

private lemma max4_bounds {a b c d M : ℝ} (h : max4 a b c d ≤ M) :
    a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ d ≤ M := by
  unfold max4 at h
  exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h),
    (le_max_right _ _).trans ((le_max_left _ _).trans h),
    (le_max_left _ _).trans ((le_max_right _ _).trans h),
    (le_max_right _ _).trans ((le_max_right _ _).trans h)⟩

private lemma le_max4_iff {a b c d c0 : ℝ} :
    max4 a b c d ≤ c0 ↔ a ≤ c0 ∧ b ≤ c0 ∧ c ≤ c0 ∧ d ≤ c0 := by
  simp only [max4, max_le_iff, and_assoc]

/-- Rigorous contraction closure for P1 (`bot=(1,2,2), top=(3,1,1)` with `5 < t01.2`). -/
theorem p1_strict_impossible {b10 b11 b20 b21 t00 t01 t10 : ℝ × ℝ}
    (hb1 : CellType2 5 0 b10 b11) (hb2 : CellType2 10 0 b20 b21)
    (ht0 : CellType3 0 5 t00 t01)
    (ht1 : 5 ≤ t10.1 ∧ t10.1 ≤ 10 ∧ 5 < t10.2 ∧ t10.2 ≤ 10)
    (ht01_strict : 5 < t01.2)
    (q12 : 34 ≤ (b11.1 - b10.1) ^ 2 + (b11.2 - b10.2) ^ 2)
    (q23 : 34 ≤ (b20.1 - b11.1) ^ 2 + (b20.2 - b11.2) ^ 2)
    (q34 : 34 ≤ (b21.1 - b20.1) ^ 2 + (b21.2 - b20.2) ^ 2)
    (q56 : 34 ≤ (t01.1 - t00.1) ^ 2 + (t01.2 - t00.2) ^ 2)
    (q67 : 34 ≤ (t10.1 - t01.1) ^ 2 + (t10.2 - t01.2) ^ 2)
    (q72 : 34 ≤ (b11.1 - t10.1) ^ 2 + (b11.2 - t10.2) ^ 2)
    (q61 : 34 ≤ (b10.1 - t01.1) ^ 2 + (b10.2 - t01.2) ^ 2) : False := by
  obtain ⟨ha0, ha0', ha1, ha1', hb0, hb0', hb1_y, hb1_y'⟩ := hb1
  obtain ⟨hc0, hc0', hc1, hc1', hd0, hd0', hd1, hd1'⟩ := hb2
  obtain ⟨he0, he0', he1, he1', hf0, hf0', hf1, hf1'⟩ := ht0
  have dm := domino_slack
    (x1 := b10.2) (y1 := b10.1 - 5) (x2 := b11.2) (y2 := b11.1 - 5)
    (x3 := b20.2) (y3 := b20.1 - 5) (x4 := b21.2) (y4 := b21.1 - 5)
    ⟨ha1, by linarith only [ha1']⟩ ⟨by linarith only [ha0], by linarith only [ha0']⟩
    ⟨by linarith only [hb1_y], by linarith only [hb1_y']⟩ ⟨by linarith only [hb0], by linarith only [hb0']⟩
    ⟨hc1, by linarith only [hc1']⟩ ⟨by linarith only [hc0], by linarith only [hc0']⟩
    ⟨by linarith only [hd1], by linarith only [hd1']⟩ ⟨by linarith only [hd0], by linarith only [hd0']⟩
    (by convert q12 using 1; ring) (by convert q23 using 1; ring) (by convert q34 using 1; ring)
  have d12 := double_cell_sum (U := 5 - (b11.1 - b10.1)) (V := 5 - (b11.2 - b10.2))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by convert q12 using 1; ring)
  have hb_sum : 13 ≤ b11.1 + b11.2 := by linarith [d12.2.2, ha0, ha1]
  have ht1_x : t10.1 ≤ 8 := by
    by_contra! hx
    have hdx2 : (b11.1 - t10.1) ^ 2 ≤ (10 - b11.1) ^ 2 := by
      have h1 : -(10 - b11.1) ≤ b11.1 - t10.1 := by linarith [ht1.2.1]
      have h2 : b11.1 - t10.1 ≤ 10 - b11.1 := by linarith [dm.2.2.1.2.2.1, hx]
      nlinarith only [h1, h2]
    have hdy2 : (b11.2 - t10.2) ^ 2 ≤ (10 - b11.2) ^ 2 := by
      have h1 : -(10 - b11.2) ≤ b11.2 - t10.2 := by linarith [hb1_y', ht1.2.2.1]
      have h2 : b11.2 - t10.2 ≤ 10 - b11.2 := by linarith [hb1_y', ht1.2.2.2]
      nlinarith only [h1, h2]
    rcases le_or_gt b11.1 (17 / 2) with hbx | hbx
    · have hbd : (10 - b11.1) ^ 2 + (10 - b11.2) ^ 2 ≤ (10 - b11.1) ^ 2 + (b11.1 - 3) ^ 2 := by
        have hy0 : 0 ≤ 10 - b11.2 := by linarith [hb1_y']
        have hy1 : 10 - b11.2 ≤ b11.1 - 3 := by linarith [hb_sum]
        nlinarith only [hy0, hy1]
      have hq : (10 - b11.1) ^ 2 + (b11.1 - 3) ^ 2 ≤ 65 / 2 := by
        nlinarith only [dm.2.2.1.2.1, hbx]
      linarith only [q72, hdx2, hdy2, hbd, hq]
    · have hq1 : (10 - b11.1) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith only [hbx, dm.2.2.1.2.2.1]
      have hq2 : (10 - b11.2) ^ 2 ≤ (11 / 2 : ℝ) ^ 2 := by nlinarith only [hb1_y', dm.2.1.2.1]
      linarith only [q72, hdx2, hdy2, hq1, hq2]
  have ht1_y : 8 ≤ t10.2 := by
    by_contra! hy
    nlinarith only [q72, ht1.1, ht1_x, ht1.2.2.1, hy, dm.2.2.1.2.1, dm.2.2.1.2.2.1, dm.2.1.2.1, hb1_y']
  set u1 : ℝ := 6 - b10.1
  set y1 : ℝ := b10.2
  set u2 : ℝ := 9 - b11.1
  set y2 : ℝ := 5 - b11.2
  set u3 : ℝ := 12 - b20.1
  set y3 : ℝ := b20.2
  set u4 : ℝ := 15 - b21.1
  set y4 : ℝ := 5 - b21.2
  set x5 : ℝ := t00.1
  set y5 : ℝ := 10 - t00.2
  set dx6 : ℝ := t01.1 - 3
  set y6 : ℝ := t01.2 - 5
  set dx7 : ℝ := t10.1 - 6
  set y7 : ℝ := 10 - t10.2
  obtain ⟨bu1_0, bu1, by1_0, by1, bu2_0, bu2, by2_0, by2, bu3_0, bu3, by3_0, by3,
    bu4_0, bu4, by4_0, by4, bx5_0, bx5, by5_0, by5, bdx6_0, bdx6, by6_0, by6,
    bdx7_lo, bdx7_hi, by7_0, by7⟩ := p1_farkas_narrow
    (u1 := u1) (y1 := y1) (u2 := u2) (y2 := y2) (u3 := u3) (y3 := y3) (u4 := u4) (y4 := y4)
    (x5 := x5) (y5 := y5) (dx6 := dx6) (y6 := y6) (dx7 := dx7) (y7 := y7)
    (by linarith [dm.2.2.1.1]) (by linarith) ha1 dm.2.1.1
    (by linarith [dm.2.2.1.2.2.1]) (by linarith [dm.2.2.1.2.1]) (by linarith) (by linarith [dm.2.1.2.1])
    (by linarith [dm.2.2.1.2.2.2.2.1]) (by linarith [dm.2.2.1.2.2.2.1]) hc1 dm.2.1.2.2.1
    (by linarith [dm.2.2.1.2.2.2.2.2]) (by linarith [dm.2.2.1.2.2.2.2.2]) (by linarith) (by linarith [dm.2.1.2.2.2])
    he0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith [ht1.1]) (by linarith [ht1_x]) (by linarith [ht1.2.2.2]) (by linarith [ht1_y])
    (by convert q12 using 1; ring) (by convert q23 using 1; ring) (by convert q34 using 1; ring)
    (by convert q56 using 1; ring) (by convert q67 using 1; ring)
    (by convert q72 using 1; ring) (by convert q61 using 1; ring)
  let M : ℝ := max4 (max4 u1 y1 u2 y2) (max4 u3 y3 u4 y4) (max4 x5 y5 dx6 y6) (max4 dx7 (-dx7) y7 0)
  have hbA := max4_bounds ((max4_bounds (le_refl M)).1)
  have hbB := max4_bounds ((max4_bounds (le_refl M)).2.1)
  have hbC := max4_bounds ((max4_bounds (le_refl M)).2.2.1)
  have hbD := max4_bounds ((max4_bounds (le_refl M)).2.2.2)
  have hM20 : M ≤ 1 / 20 := by
    change max4 _ _ _ _ ≤ 1 / 20
    rw [le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff]
    exact ⟨⟨bu1, le_trans by1 (by norm_num), bu2, by2⟩,
      ⟨bu3, by3, bu4, by4⟩,
      ⟨bx5, le_trans by5 (by norm_num), bdx6, by6⟩,
      ⟨bdx7_hi, by linarith only [bdx7_lo], by7, by norm_num⟩⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := p1_farkas_contract (M := M)
    bu1_0 by1_0 bu2_0 by2_0 bu3_0 by3_0 bu4_0 by4_0 bx5_0 by5_0 bdx6_0 by6_0 by7_0
    hbA.1 hbA.2.1 hbA.2.2.1 hbA.2.2.2
    hbB.1 hbB.2.1 hbB.2.2.1 hbB.2.2.2
    hbC.1 hbC.2.1 hbC.2.2.1 hbC.2.2.2
    (by linarith only [hbD.2.1]) hbD.1 hbD.2.2.1
    (by convert q12 using 1; ring) (by convert q23 using 1; ring) (by convert q34 using 1; ring)
    (by convert q56 using 1; ring) (by convert q67 using 1; ring)
    (by convert q72 using 1; ring) (by convert q61 using 1; ring)
  have hMcontr : M ≤ 7 * M ^ 2 := by
    change max4 _ _ _ _ ≤ 7 * M ^ 2
    rw [le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff]
    exact ⟨⟨c0, c1, c2, c3⟩, ⟨c4, c5, c6, c7⟩, ⟨c8, c9, c10, c11⟩,
      ⟨c12, by linarith only [c13], c14, by positivity⟩⟩
  have hMpos : 0 ≤ M := le_trans bu1_0 hbA.1
  have hM0 : M ≤ 0 := by nlinarith only [hMpos, hM20, hMcontr]
  linarith only [ht01_strict, hbC.2.2.2, hM0]

/-- Rigorous two-stage contraction closure for P2 (`bot=(1,3,3), top=(2,1,1)` with `5 < t00.2`). -/
theorem p2_strict_impossible {b00 b10 b11 b20 b21 t00 t01 : ℝ × ℝ}
    (hb0 : 0 ≤ b00.1 ∧ b00.1 ≤ 5 ∧ 0 ≤ b00.2 ∧ b00.2 ≤ 5)
    (hb1 : CellType3 5 0 b10 b11) (hb2 : CellType3 10 0 b20 b21)
    (ht0 : CellType2 0 5 t00 t01) (ht00_strict : 5 < t00.2)
    (q12 : 34 ≤ (b11.1 - b10.1) ^ 2 + (b11.2 - b10.2) ^ 2)
    (q23 : 34 ≤ (b20.1 - b11.1) ^ 2 + (b20.2 - b11.2) ^ 2)
    (q34 : 34 ≤ (b21.1 - b20.1) ^ 2 + (b21.2 - b20.2) ^ 2)
    (q56 : 34 ≤ (t01.1 - t00.1) ^ 2 + (t01.2 - t00.2) ^ 2)
    (q61 : 34 ≤ (b10.1 - t01.1) ^ 2 + (b10.2 - t01.2) ^ 2)
    (q51 : 34 ≤ (b10.1 - t00.1) ^ 2 + (b10.2 - t00.2) ^ 2)
    (q01 : 34 ≤ (b10.1 - b00.1) ^ 2 + (b10.2 - b00.2) ^ 2)
    (q50 : 34 ≤ (b00.1 - t00.1) ^ 2 + (b00.2 - t00.2) ^ 2) : False := by
  obtain ⟨ha0, ha0', ha1, ha1', hb0_x, hb0_x', hb0_y, hb0_y'⟩ := hb1
  obtain ⟨hc0, hc0', hc1, hc1', hd0, hd0', hd1, hd1'⟩ := hb2
  obtain ⟨he0, he0', he1, he1', hf0, hf0', hf1, hf1'⟩ := ht0
  have dm := domino_slack
    (x1 := 5 - b10.2) (y1 := b10.1 - 5) (x2 := 5 - b11.2) (y2 := b11.1 - 5)
    (x3 := 5 - b20.2) (y3 := b20.1 - 5) (x4 := 5 - b21.2) (y4 := b21.1 - 5)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by convert q12 using 1; ring) (by convert q23 using 1; ring) (by convert q34 using 1; ring)
  set u1 : ℝ := 6 - b10.1
  set y1 : ℝ := 5 - b10.2
  set u2 : ℝ := 9 - b11.1
  set y2 : ℝ := b11.2
  set u3 : ℝ := 12 - b20.1
  set y3 : ℝ := 5 - b20.2
  set u4 : ℝ := 15 - b21.1
  set y4 : ℝ := b21.2
  set x5 : ℝ := t00.1
  set y5 : ℝ := t00.2 - 5
  set dx6 : ℝ := t01.1 - 3
  set y6 : ℝ := 10 - t01.2
  obtain ⟨au1_0, au1, ay1_0, ay1, au2_0, au2, ay2_0, ay2, au3_0, au3, ay3_0, ay3,
    au4_0, au4, ay4_0, ay4, ax5_0, ax5, ay5_0, ay5, adx6_0, adx6, ay6_0, ay6⟩ :=
    p2a_farkas_narrow (u1 := u1) (y1 := y1) (u2 := u2) (y2 := y2) (u3 := u3) (y3 := y3)
      (u4 := u4) (y4 := y4) (x5 := x5) (y5 := y5) (dx6 := dx6) (y6 := y6)
      (by linarith [dm.2.2.1.1]) (by linarith) (by linarith) dm.2.1.1
      (by linarith [dm.2.2.1.2.2.1]) (by linarith [dm.2.2.1.2.1]) hb0_y (by linarith [dm.2.1.2.1])
      (by linarith [dm.2.2.1.2.2.2.2.1]) (by linarith [dm.2.2.1.2.2.2.1]) (by linarith) (by linarith [dm.2.1.2.2.1])
      (by linarith [dm.2.2.1.2.2.2.2.2]) (by linarith [dm.2.2.1.2.2.2.2.2]) hd1 (by linarith [dm.2.1.2.2.2])
      he0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by convert q12 using 1; ring) (by convert q23 using 1; ring) (by convert q34 using 1; ring)
      (by convert q56 using 1; ring) (by convert q61 using 1; ring) (by convert q51 using 1; ring)
  have hb0_x_lo : 3 / 2 ≤ b00.1 := by
    by_contra! hlt
    have hdx : (b00.1 - t00.1) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      have h1 : -(3 / 2 : ℝ) ≤ b00.1 - t00.1 := by linarith [hb0.1, ax5]
      have h2 : b00.1 - t00.1 ≤ 3 / 2 := by linarith [ax5_0, hlt]
      nlinarith only [h1, h2]
    have hdy : (b00.2 - t00.2) ^ 2 ≤ (5 + 3 / 20 : ℝ) ^ 2 := by
      have h1 : -(5 + 3 / 20 : ℝ) ≤ b00.2 - t00.2 := by linarith [hb0.2.2.1, ay5]
      have h2 : b00.2 - t00.2 ≤ 5 + 3 / 20 := by linarith [ay5_0, hb0.2.2.2]
      nlinarith only [h1, h2]
    linarith only [q50, hdx, hdy]
  have hb0_y_hi : b00.2 ≤ 2 := by
    by_contra! hgt
    have hdx : (b10.1 - b00.1) ^ 2 ≤ (9 / 2 : ℝ) ^ 2 := by
      have h1 : 0 ≤ b10.1 - b00.1 := by linarith [hb0.2.1, ha0]
      have h2 : b10.1 - b00.1 ≤ 9 / 2 := by linarith [au1_0, hb0_x_lo]
      nlinarith only [h1, h2]
    have hdy : (b10.2 - b00.2) ^ 2 ≤ 3 ^ 2 := by
      have h1 : -3 ≤ b10.2 - b00.2 := by linarith [hb0.2.2.2, ha1]
      have h2 : b10.2 - b00.2 ≤ 3 := by linarith [ha1', hgt]
      nlinarith only [h1, h2]
    linarith only [q01, hdx, hdy]
  set dx0 : ℝ := b00.1 - 3
  set y0 : ℝ := b00.2
  obtain ⟨bu1_0, bu1, by1_0, by1, bu2_0, bu2, by2_0, by2, bu3_0, bu3, by3_0, by3,
    bu4_0, bu4, by4_0, by4, bx5_0, bx5, by5_0, by5, bdx6_0, bdx6, by6_0, by6,
    bdx0_lo, bdx0_hi, by0_0, by0⟩ :=
    p2b_farkas_narrow (u1 := u1) (y1 := y1) (u2 := u2) (y2 := y2) (u3 := u3) (y3 := y3)
      (u4 := u4) (y4 := y4) (x5 := x5) (y5 := y5) (dx6 := dx6) (y6 := y6) (dx0 := dx0) (y0 := y0)
      au1_0 au1 ay1_0 ay1 au2_0 au2 ay2_0 ay2 au3_0 au3 ay3_0 ay3 au4_0 au4 ay4_0 ay4
      ax5_0 ax5 ay5_0 ay5 adx6_0 adx6 ay6_0 ay6 (by linarith) (by linarith) hb0.2.2.1 hb0_y_hi
      (by convert q12 using 1; ring) (by convert q23 using 1; ring) (by convert q34 using 1; ring)
      (by convert q56 using 1; ring) (by convert q61 using 1; ring) (by convert q51 using 1; ring)
      (by convert q01 using 1; ring) (by convert q50 using 1; ring)
  let M : ℝ := max4 (max4 u1 y1 u2 y2) (max4 u3 y3 u4 y4) (max4 x5 y5 dx6 y6) (max4 dx0 (-dx0) y0 0)
  have hbA := max4_bounds ((max4_bounds (le_refl M)).1)
  have hbB := max4_bounds ((max4_bounds (le_refl M)).2.1)
  have hbC := max4_bounds ((max4_bounds (le_refl M)).2.2.1)
  have hbD := max4_bounds ((max4_bounds (le_refl M)).2.2.2)
  have hM20 : M ≤ 1 / 20 := by
    change max4 _ _ _ _ ≤ 1 / 20
    rw [le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff]
    exact ⟨⟨bu1, by1, le_trans bu2 (by norm_num), le_trans by2 (by norm_num)⟩,
      ⟨le_trans bu3 (by norm_num), le_trans by3 (by norm_num), le_trans bu4 (by norm_num), le_trans by4 (by norm_num)⟩,
      ⟨le_trans bx5 (by norm_num), le_trans by5 (by norm_num), le_trans bdx6 (by norm_num), le_trans by6 (by norm_num)⟩,
      ⟨bdx0_hi, by linarith only [bdx0_lo], by0, by norm_num⟩⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := p2b_farkas_contract (M := M)
    bu1_0 by1_0 bu2_0 by2_0 bu3_0 by3_0 bu4_0 by4_0 bx5_0 by5_0 bdx6_0 by6_0 by0_0
    hbA.1 hbA.2.1 hbA.2.2.1 hbA.2.2.2
    hbB.1 hbB.2.1 hbB.2.2.1 hbB.2.2.2
    hbC.1 hbC.2.1 hbC.2.2.1 hbC.2.2.2
    (by linarith only [hbD.2.1]) hbD.1 hbD.2.2.1
    (by convert q12 using 1; ring) (by convert q23 using 1; ring) (by convert q34 using 1; ring)
    (by convert q56 using 1; ring) (by convert q61 using 1; ring) (by convert q01 using 1; ring)
    (by convert q50 using 1; ring)
  have hMcontr : M ≤ 8 * M ^ 2 := by
    change max4 _ _ _ _ ≤ 8 * M ^ 2
    rw [le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff]
    exact ⟨⟨c0, c1, c2, c3⟩, ⟨c4, c5, c6, c7⟩, ⟨c8, c9, c10, c11⟩,
      ⟨c12, by linarith only [c13], c14, by positivity⟩⟩
  have hMpos : 0 ≤ M := le_trans bu1_0 hbA.1
  have hM0 : M ≤ 0 := by nlinarith only [hMpos, hM20, hMcontr]
  linarith only [ht00_strict, hbC.2.1, hM0]

/-- Rigorous contraction closure for P3 (`bot=(2,1,2), top=(1,3,1)` with `5 < t11.2`). -/
theorem p3_strict_impossible {b00 b01 b10 b20 b21 t10 t11 t20 : ℝ × ℝ}
    (hb0 : CellType2 0 0 b00 b01)
    (hb1 : 5 ≤ b10.1 ∧ b10.1 ≤ 10 ∧ 0 ≤ b10.2 ∧ b10.2 ≤ 5)
    (hb2 : CellType2 10 0 b20 b21)
    (ht1 : CellType3 5 5 t10 t11)
    (ht2 : 10 ≤ t20.1 ∧ t20.1 ≤ 15 ∧ 5 < t20.2 ∧ t20.2 ≤ 10)
    (ht11_strict : 5 < t11.2)
    (hbot : ∀ i j : Fin 5, i ≠ j →
      let bx := ![b00.1, b01.1, b10.1, b20.1, b21.1]
      let by_ := ![b00.2, b01.2, b10.2, b20.2, b21.2]
      34 ≤ (bx j - bx i) ^ 2 + (by_ j - by_ i) ^ 2)
    (q15 : 34 ≤ (t10.1 - b01.1) ^ 2 + (t10.2 - b01.2) ^ 2)
    (q56 : 34 ≤ (t11.1 - t10.1) ^ 2 + (t11.2 - t10.2) ^ 2)
    (q62 : 34 ≤ (t11.1 - b10.1) ^ 2 + (t11.2 - b10.2) ^ 2)
    (q63 : 34 ≤ (b20.1 - t11.1) ^ 2 + (b20.2 - t11.2) ^ 2)
    (q67 : 34 ≤ (t20.1 - t11.1) ^ 2 + (t20.2 - t11.2) ^ 2)
    (q74 : 34 ≤ (b21.1 - t20.1) ^ 2 + (b21.2 - t20.2) ^ 2) : False := by
  obtain ⟨ha0, ha0', ha1, ha1', hb0x, hb0x', hb0y, hb0y'⟩ := hb0
  obtain ⟨hc0, hc0', hc1, hc1', hd0, hd0', hd1, hd1'⟩ := hb2
  obtain ⟨he0, he0', he1, he1', hf0, hf0', hf1, hf1'⟩ := ht1
  let bx : Fin 5 → ℝ := ![b00.1, b01.1, b10.1, b20.1, b21.1]
  let by_ : Fin 5 → ℝ := ![b00.2, b01.2, b10.2, b20.2, b21.2]
  have fss := five_strip_same_half_slack bx by_ (a := 0)
    (fun i => by
      fin_cases i <;> dsimp [bx]
      · exact ⟨ha0, by linarith only [ha0']⟩
      · exact ⟨by linarith only [hb0x], by linarith only [hb0x']⟩
      · exact ⟨by linarith only [hb1.1], by linarith only [hb1.2.1]⟩
      · exact ⟨by linarith only [hc0], by linarith only [hc0']⟩
      · exact ⟨by linarith only [hd0], by linarith only [hd0']⟩)
    (fun i => by fin_cases i <;> dsimp [bx] <;> first
      | exact (by linarith only [ha0', hb0x])
      | exact (by linarith only [hb0x', hb1.1])
      | exact (by linarith only [hb1.2.1, hc0])
      | exact (by linarith only [hc0', hd0]))
    (fun i => by fin_cases i <;> dsimp [by_] <;> first
      | exact ⟨by linarith only [ha1], by linarith only [ha1']⟩
      | exact ⟨by linarith only [hb0y], by linarith only [hb0y']⟩
      | exact ⟨hb1.2.2.1, by linarith only [hb1.2.2.2]⟩
      | exact ⟨hc1, by linarith only [hc1']⟩
      | exact ⟨by linarith only [hd1], by linarith only [hd1']⟩)
    (fun i j hij => by simpa [bx, by_] using hbot i j hij)
  have q01 := hbot 0 1 (by decide); have q12 := hbot 1 2 (by decide)
  have q23 := hbot 2 3 (by decide); have q34 := hbot 3 4 (by decide)
  dsimp [bx, by_] at q01 q12 q23 q34
  have hb10_lo_y : b10.2 ≤ 5 / 2 := by
    by_contra! hy
    have hstep1 := fss.2.2.1 1 (by simp [by_, abs_le]; constructor <;> linarith only [hy, hb1.2.2.2, hb0y, hb0y'])
    dsimp [bx] at hstep1
    have hx : -(2 : ℝ) ≤ t11.1 - b10.1 ∧ t11.1 - b10.1 ≤ 2 :=
      ⟨by linarith only [hb1.2.1, hf0], by linarith only [hf0', hstep1, hb0x]⟩
    have hysq : (t11.2 - b10.2) ^ 2 ≤ (9 / 2 : ℝ) ^ 2 := by
      have h1 : 0 ≤ t11.2 - b10.2 := by linarith only [hb1.2.2.2, ht11_strict]
      have h2 : t11.2 - b10.2 ≤ 9 / 2 := by linarith only [hf1', hy]
      nlinarith only [h1, h2]
    nlinarith only [q62, hx.1, hx.2, hysq]
  have hstep2 := fss.2.2.1 2 (by simp [by_, abs_le]; constructor <;> linarith only [hb10_lo_y, hb1.2.2.1, hc1, hc1'])
  dsimp [bx] at hstep2
  have hid := fss.2.1
  dsimp [bx] at hid
  have hs0 := fss.1 0; have hs1 := fss.1 1; have hs3 := fss.1 3
  dsimp [bx] at hs0 hs1 hs3
  have hx0_hi : b00.1 ≤ 3 / 4 := by linarith only [ha0, hb1.1, hb1.2.1, hd0', hs0, hs1, hs3, hstep2, hid]
  have hu4_hi : 15 - b21.1 ≤ 3 / 4 := by linarith only [ha0, hd0', hs0, hs1, hs3, hstep2, hid]
  have hdx1_hi : b01.1 - 3 ≤ 3 / 2 := by linarith only [ha0, hd0', hs0, hs1, hs3, hstep2, hid]
  have hdx2_hi : b10.1 - 6 ≤ 3 / 4 := by linarith only [ha0, hd0', hs0, hs1, hs3, hstep2, hid]
  have hdx3_lo : -(3 / 4) ≤ b20.1 - 12 := by linarith only [ha0, hd0', hs0, hs1, hs3, hstep2, hid]
  have hstep_y_gap : ∀ {xa xb ya yb : ℝ}, 0 ≤ xb - xa → xb - xa ≤ 15 / 4 →
      34 ≤ (xb - xa) ^ 2 + (yb - ya) ^ 2 → |yb - ya| ≥ 22 / 5 := by
    intro xa xb ya yb hx0 hx1 hd
    have hxsq : (xb - xa) ^ 2 ≤ (15 / 4 : ℝ) ^ 2 := by nlinarith only [hx0, hx1]
    have hysq : (22 / 5 : ℝ) ^ 2 ≤ (yb - ya) ^ 2 := by linarith only [hd, hxsq]
    rw [← sq_abs (yb - ya)] at hysq
    nlinarith only [abs_nonneg (yb - ya), hysq]
  have hy0_hi : b00.2 ≤ 3 / 5 := by
    have hg := hstep_y_gap (by linarith only [ha0', hb0x])
      (by linarith only [hx0_hi, hdx1_hi, ha0, hs0, hs1, hs3, hstep2, hid, hd0']) q01
    rw [abs_of_nonneg (by linarith only [ha1', hb0y])] at hg; linarith only [hg, hb0y']
  have hy1_hi : 5 - b01.2 ≤ 3 / 5 := by
    have hg := hstep_y_gap (by linarith only [ha0', hb0x]) (by linarith only [ha0, hs0, hs1, hs3, hstep2, hid, hd0']) q01
    rw [abs_of_nonneg (by linarith only [ha1', hb0y])] at hg; linarith only [hg, ha1]
  have hy2_hi : b10.2 ≤ 3 / 5 := by
    have hg := hstep_y_gap (by linarith only [hb0x', hb1.1]) (by linarith only [ha0, hs0, hs1, hs3, hstep2, hid, hd0']) q12
    rw [abs_of_neg (by linarith only [hb0y, hb10_lo_y])] at hg; linarith only [hg, hb0y']
  have hy4_hi : 5 - b21.2 ≤ 3 / 5 := by
    have hg := hstep_y_gap (by linarith only [hc0', hd0]) (by linarith only [ha0, hs0, hs1, hs3, hstep2, hid, hd0']) q34
    rw [abs_of_nonneg (by linarith only [hc1', hd1])] at hg; linarith only [hg, hc1]
  have ht20_x : t20.1 ≤ 27 / 2 := by
    by_contra! hx
    have hdx2 : (b21.1 - t20.1) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      have h1 : -(3 / 2 : ℝ) ≤ b21.1 - t20.1 := by linarith only [hu4_hi, ht2.2.1]
      have h2 : b21.1 - t20.1 ≤ 3 / 2 := by linarith only [hd0', hu4_hi, hx]
      nlinarith only [h1, h2]
    have hdy2 : (b21.2 - t20.2) ^ 2 ≤ (28 / 5 : ℝ) ^ 2 := by
      have h1 : -(28 / 5 : ℝ) ≤ b21.2 - t20.2 := by linarith only [hy4_hi, ht2.2.2.2]
      have h2 : b21.2 - t20.2 ≤ 28 / 5 := by linarith only [hd1', hy4_hi, ht2.2.2.1]
      nlinarith only [h1, h2]
    linarith only [q74, hdx2, hdy2]
  have ht20_y : 8 ≤ t20.2 := by
    by_contra! hy
    have hdy1 : (t20.2 - t11.2) ^ 2 < 9 := by
      have h1 : -3 < t20.2 - t11.2 := by linarith only [hf1', ht2.2.2.1]
      have h2 : t20.2 - t11.2 < 3 := by linarith only [ht11_strict, hy]
      nlinarith only [h1, h2]
    have hxlo : 13 < t20.1 := by
      have hdx1 : 5 < t20.1 - t11.1 := by nlinarith only [q67, hdy1, ht2.1, hf0']
      linarith only [hf0, hdx1]
    have hdx2 : (b21.1 - t20.1) ^ 2 ≤ 4 := by
      have h1 : -2 ≤ b21.1 - t20.1 := by linarith only [hd0, ht20_x]
      have h2 : b21.1 - t20.1 ≤ 2 := by linarith only [hd0', hxlo]
      nlinarith only [h1, h2]
    have hdy2 : (b21.2 - t20.2) ^ 2 ≤ (18 / 5 : ℝ) ^ 2 := by
      have h1 : -(18 / 5 : ℝ) ≤ b21.2 - t20.2 := by linarith only [hy4_hi, hy]
      have h2 : b21.2 - t20.2 ≤ 18 / 5 := by linarith only [hd1', hy4_hi, ht2.2.2.1]
      nlinarith only [h1, h2]
    linarith only [q74, hdx2, hdy2]
  set x0 : ℝ := b00.1; set y0 : ℝ := b00.2
  set dx1 : ℝ := b01.1 - 3; set y1 : ℝ := 5 - b01.2
  set dx2 : ℝ := b10.1 - 6; set y2 : ℝ := b10.2
  set dx3 : ℝ := b20.1 - 12; set y3 : ℝ := b20.2
  set u4 : ℝ := 15 - b21.1; set y4 : ℝ := 5 - b21.2
  set dx5 : ℝ := t10.1 - 6; set y5 : ℝ := 10 - t10.2
  set dx6 : ℝ := t11.1 - 9; set y6 : ℝ := t11.2 - 5
  set dx7 : ℝ := t20.1 - 12; set y7 : ℝ := 10 - t20.2
  obtain ⟨nx0_0, nx0, ny0_0, ny0, ndx1_0, ndx1, ny1_0, ny1, ndx2_lo, ndx2_hi, ny2_0, ny2,
    ndx3_lo, ndx3_0, ny3_0, ny3, nu4_0, nu4, ny4_0, ny4, ndx5_lo, ndx5_hi, ny5_0, ny5,
    ndx6_lo, ndx6_hi, ny6_0, ny6, ndx7_lo, ndx7_hi, ny7_0, ny7⟩ :=
    p3_farkas_narrow (x0 := x0) (y0 := y0) (dx1 := dx1) (y1 := y1) (dx2 := dx2) (y2 := y2)
      (dx3 := dx3) (y3 := y3) (u4 := u4) (y4 := y4) (dx5 := dx5) (y5 := y5)
      (dx6 := dx6) (y6 := y6) (dx7 := dx7) (y7 := y7)
      ha0 hx0_hi ha1 hy0_hi (by linarith only [hb0x]) hdx1_hi (by linarith only [hb0y']) hy1_hi
      (by linarith only [hb1.1]) hdx2_hi hb1.2.2.1 hy2_hi hdx3_lo (by linarith only [hc0']) hc1 (by linarith only [hc1'])
      (by linarith only [hd0']) hu4_hi (by linarith only [hd1']) hy4_hi
      (by linarith only [he0]) (by linarith only [he0']) (by linarith only [he1']) (by linarith only [he1])
      (by linarith only [hf0]) (by linarith only [hf0']) (by linarith only [ht11_strict]) (by linarith only [hf1'])
      (by linarith only [ht2.1]) (by linarith only [ht20_x]) (by linarith only [ht2.2.2.2]) (by linarith only [ht20_y])
      (by convert q01 using 1; ring) (by convert q12 using 1; ring) (by convert q15 using 1; ring)
      (by convert q56 using 1; ring) (by convert q62 using 1; ring) (by convert q63 using 1; ring)
      (by convert q67 using 1; ring) (by convert q74 using 1; ring) (by convert q34 using 1; ring)
      (by convert q23 using 1; ring)
  let M : ℝ := max (max4 (max4 x0 y0 dx1 (-dx1)) (max4 y1 dx2 (-dx2) y2)
    (max4 (-dx3) y3 u4 y4) (max4 dx5 (-dx5) y5 dx6))
    (max4 (-dx6) y6 (max dx7 (-dx7)) y7)
  have hL := (le_max_left _ _ : max4 _ _ _ _ ≤ M)
  have hR := (le_max_right _ _ : max4 (-dx6) y6 (max dx7 (-dx7)) y7 ≤ M)
  have hbA := max4_bounds ((max4_bounds hL).1)
  have hbB := max4_bounds ((max4_bounds hL).2.1)
  have hbC := max4_bounds ((max4_bounds hL).2.2.1)
  have hbD := max4_bounds ((max4_bounds hL).2.2.2)
  have hbE := max4_bounds hR
  have hM20 : M ≤ 1 / 20 := by
    change max _ _ ≤ 1 / 20
    rw [max_le_iff, le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff, max_le_iff]
    exact ⟨⟨⟨nx0, ny0, ndx1, by linarith only [ndx1_0]⟩,
        ⟨ny1, ndx2_hi, by linarith only [ndx2_lo], ny2⟩,
        ⟨by linarith only [ndx3_lo], le_trans ny3 (by norm_num), nu4, ny4⟩,
        ⟨ndx5_hi, by linarith only [ndx5_lo], le_trans ny5 (by norm_num), ndx6_hi⟩⟩,
      ⟨by linarith only [ndx6_lo], ny6, ⟨ndx7_hi, by linarith only [ndx7_lo]⟩, ny7⟩⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20⟩ :=
    p3_farkas_contract (M := M)
      nx0_0 ny0_0 ny1_0 ny2_0 ndx3_0 ny3_0 nu4_0 ny4_0 ny5_0 ny6_0 ny7_0
      hbA.1 hbA.2.1 (by linarith only [hbA.2.2.2]) hbA.2.2.1 hbB.1
      (by linarith only [hbB.2.2.1]) hbB.2.1 hbB.2.2.2 (by linarith only [hbC.1]) hbC.2.1
      hbC.2.2.1 hbC.2.2.2 (by linarith only [hbD.2.1]) hbD.1 hbD.2.2.1
      (by linarith only [hbE.1]) hbD.2.2.2 hbE.2.1
      (by linarith only [(le_max_right dx7 (-dx7)).trans hbE.2.2.1])
      ((le_max_left dx7 (-dx7)).trans hbE.2.2.1) hbE.2.2.2
      (by convert q01 using 1; ring) (by convert q12 using 1; ring) (by convert q15 using 1; ring)
      (by convert q56 using 1; ring) (by convert q62 using 1; ring) (by convert q63 using 1; ring)
      (by convert q67 using 1; ring) (by convert q74 using 1; ring) (by convert q34 using 1; ring)
  have hMcontr : M ≤ 11 * M ^ 2 := by
    change max _ _ ≤ 11 * M ^ 2
    rw [max_le_iff, le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff, le_max4_iff, max_le_iff]
    exact ⟨⟨⟨c0, c1, c2, by linarith only [c3]⟩,
        ⟨c4, c5, by linarith only [c6], c7⟩,
        ⟨by linarith only [c8], c9, c10, c11⟩,
        ⟨c12, by linarith only [c13], c14, c15⟩⟩,
      ⟨by linarith only [c16], c17, ⟨c18, by linarith only [c19]⟩, c20⟩⟩
  have hMpos : 0 ≤ M := le_trans nx0_0 hbA.1
  have hM0 : M ≤ 0 := by nlinarith only [hMpos, hM20, hMcontr]
  linarith only [ht11_strict, hbE.2.1, hM0]


/-! ## Section 4: Middle-Row, Middle-Column & Symmetry Theorems -/

private lemma card_two_extract {α : Type*} [DecidableEq α] {T : Finset α} (h : T.card = 2) :
    ∃ i j : α, i ∈ T ∧ j ∈ T ∧ i ≠ j := by
  rw [Finset.card_eq_two] at h
  obtain ⟨i, j, hij, rfl⟩ := h
  exact ⟨i, j, by simp, by simp, hij⟩

private lemma card_one_extract {α : Type*} [DecidableEq α] {T : Finset α} (h : T.card = 1) :
    ∃ i : α, i ∈ T := by
  rw [Finset.card_eq_one] at h
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, by simp⟩

private lemma pair_oriented_fin {x y : Fin 12 → ℝ} {a b : ℝ} {T : Finset (Fin 12)}
    (hcard : T.card = 2)
    (hbox : ∀ i ∈ T, a ≤ x i ∧ x i ≤ a + 5 ∧ b ≤ y i ∧ y i ≤ b + 5)
    (hsep : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    ∃ i j : Fin 12, i ∈ T ∧ j ∈ T ∧ i ≠ j ∧
      (CellType2 a b (x i, y i) (x j, y j) ∨ CellType3 a b (x i, y i) (x j, y j)) := by
  obtain ⟨u, v, hu, hv, huv⟩ := card_two_extract hcard
  have h1 := hbox u hu; have h2 := hbox v hv
  rcases double_cell_corners (a := a) (b := b) (p := (x u, y u)) (q := (x v, y v)) h1 h2 (hsep u v huv) with (h | h) | (h | h)
  · exact ⟨u, v, hu, hv, huv, Or.inl h⟩
  · exact ⟨v, u, hv, hu, huv.symm, Or.inl h⟩
  · exact ⟨u, v, hu, hv, huv, Or.inr h⟩
  · exact ⟨v, u, hv, hu, huv.symm, Or.inr h⟩

/-- Clean 6-cell `(3 × 2)` grid partition of `[0, 15] × [0, 10]` with bottom `[0, 5]` and strict
upper half `(5, 10]`. -/
private structure Grid32 (x y : Fin 12 → ℝ) where
  B0 : Finset (Fin 12)
  B1 : Finset (Fin 12)
  B2 : Finset (Fin 12)
  T0 : Finset (Fin 12)
  T1 : Finset (Fin 12)
  T2 : Finset (Fin 12)
  hsep : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2
  disj : ∀ a b : Fin 6, a ≠ b → Disjoint (![B0, B1, B2, T0, T1, T2] a) (![B0, B1, B2, T0, T1, T2] b)
  hb0 : ∀ i ∈ B0, 0 ≤ x i ∧ x i ≤ 5 ∧ 0 ≤ y i ∧ y i ≤ 5
  hb1 : ∀ i ∈ B1, 5 ≤ x i ∧ x i ≤ 10 ∧ 0 ≤ y i ∧ y i ≤ 5
  hb2 : ∀ i ∈ B2, 10 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 5
  ht0 : ∀ i ∈ T0, 0 ≤ x i ∧ x i ≤ 5 ∧ 5 < y i ∧ y i ≤ 10
  ht1 : ∀ i ∈ T1, 5 ≤ x i ∧ x i ≤ 10 ∧ 5 < y i ∧ y i ≤ 10
  ht2 : ∀ i ∈ T2, 10 ≤ x i ∧ x i ≤ 15 ∧ 5 < y i ∧ y i ≤ 10

private lemma Grid32.ne_of_cells {x y : Fin 12 → ℝ} (G : Grid32 x y) {a b : Fin 6}
    (hab : a ≠ b) {i j : Fin 12}
    (hi : i ∈ ![G.B0, G.B1, G.B2, G.T0, G.T1, G.T2] a)
    (hj : j ∈ ![G.B0, G.B1, G.B2, G.T0, G.T1, G.T2] b) : i ≠ j :=
  fun h => absurd (h ▸ hj) (Finset.disjoint_left.mp (G.disj a b hab) hi)

private def Grid32.flipX {x y : Fin 12 → ℝ} (G : Grid32 x y) :
    Grid32 (fun i => 15 - x i) y where
  B0 := G.B2
  B1 := G.B1
  B2 := G.B0
  T0 := G.T2
  T1 := G.T1
  T2 := G.T0
  hsep := fun i j hij => by convert G.hsep i j hij using 1; ring
  disj := by
    let mp : Fin 6 → Fin 6 := ![2, 1, 0, 5, 4, 3]
    intro a b hab
    have hmp : mp a ≠ mp b := by fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide
    have hd := G.disj (mp a) (mp b) hmp
    fin_cases a <;> fin_cases b <;> simpa [mp] using hd
  hb0 := fun i hi => let h := G.hb2 i hi; ⟨by linarith, by linarith, h.2.2⟩
  hb1 := fun i hi => let h := G.hb1 i hi; ⟨by linarith, by linarith, h.2.2⟩
  hb2 := fun i hi => let h := G.hb0 i hi; ⟨by linarith, by linarith, h.2.2⟩
  ht0 := fun i hi => let h := G.ht2 i hi; ⟨by linarith, by linarith, h.2.2⟩
  ht1 := fun i hi => let h := G.ht1 i hi; ⟨by linarith, by linarith, h.2.2⟩
  ht2 := fun i hi => let h := G.ht0 i hi; ⟨by linarith, by linarith, h.2.2⟩

private theorem no_nine_case_122 {x y : Fin 12 → ℝ} (G : Grid32 x y)
    (cb0 : G.B0.card = 1) (cb1 : G.B1.card = 2) (cb2 : G.B2.card = 2)
    (ct : G.T0.card + G.T1.card + G.T2.card = 4) : False := by
  have ht0_le : G.T0.card ≤ 2 := cell_card_le_two (a := 0) (b := 5) G.T0
    (fun i hi => ⟨(G.ht0 i hi).1, by linarith [(G.ht0 i hi).2.1], (G.ht0 i hi).2.2.1.le, by linarith [(G.ht0 i hi).2.2.2]⟩)
    (fun i _ j _ h => G.hsep i j h)
  have ht1_le : G.T1.card ≤ 2 := cell_card_le_two (a := 5) (b := 5) G.T1
    (fun i hi => ⟨(G.ht1 i hi).1, by linarith [(G.ht1 i hi).2.1], (G.ht1 i hi).2.2.1.le, by linarith [(G.ht1 i hi).2.2.2]⟩)
    (fun i _ j _ h => G.hsep i j h)
  have ht2_le : G.T2.card ≤ 2 := cell_card_le_two (a := 10) (b := 5) G.T2
    (fun i hi => ⟨(G.ht2 i hi).1, by linarith [(G.ht2 i hi).2.1], (G.ht2 i hi).2.2.1.le, by linarith [(G.ht2 i hi).2.2.2]⟩)
    (fun i _ j _ h => G.hsep i j h)
  obtain ⟨b10, b11, hb10, hb11, hb1ne, hb1tp⟩ := pair_oriented_fin (a := 5) (b := 0) cb1
    (fun i hi => ⟨(G.hb1 i hi).1, by linarith [(G.hb1 i hi).2.1], (G.hb1 i hi).2.2.1, by linarith [(G.hb1 i hi).2.2.2]⟩) G.hsep
  obtain ⟨b20, b21, hb20, hb21, hb2ne, hb2tp⟩ := pair_oriented_fin (a := 10) (b := 0) cb2
    (fun i hi => ⟨(G.hb2 i hi).1, by linarith [(G.hb2 i hi).2.1], (G.hb2 i hi).2.2.1, by linarith [(G.hb2 i hi).2.2.2]⟩) G.hsep
  have ht1_not2 : G.T1.card ≠ 2 := by
    intro h2
    obtain ⟨t10, t11, ht10, ht11, _, ht1tp⟩ := pair_oriented_fin (a := 5) (b := 5) h2
      (fun i hi => ⟨(G.ht1 i hi).1, by linarith [(G.ht1 i hi).2.1], (G.ht1 i hi).2.2.1.le, by linarith [(G.ht1 i hi).2.2.2]⟩) G.hsep
    exact no_L_triple_2x2_at (a := 5) (b := 0) (a1 := 10) (b1 := 5) (by norm_num) (by norm_num)
      hb1tp hb2tp ht1tp
      (G.hsep b11 b20 (G.ne_of_cells (a := 1) (b := 2) (by decide) hb11 hb20))
      (G.hsep b11 t10 (G.ne_of_cells (a := 1) (b := 4) (by decide) hb11 ht10))
      (G.hsep b11 t11 (G.ne_of_cells (a := 1) (b := 4) (by decide) hb11 ht11))
      (G.hsep b10 t10 (G.ne_of_cells (a := 1) (b := 4) (by decide) hb10 ht10))
      (G.hsep b20 t11 (G.ne_of_cells (a := 2) (b := 4) (by decide) hb20 ht11))
  have ht2_not2 : G.T2.card ≠ 2 := by
    intro h2
    let Gf := G.flipX
    obtain ⟨p0, p1, hp0, hp1, _, hptp⟩ := pair_oriented_fin (a := 0) (b := 0) cb2
      (fun i hi => ⟨(Gf.hb0 i hi).1, by linarith [(Gf.hb0 i hi).2.1], (Gf.hb0 i hi).2.2.1, by linarith [(Gf.hb0 i hi).2.2.2]⟩) Gf.hsep
    obtain ⟨q0, q1, hq0, hq1, _, hqtp⟩ := pair_oriented_fin (a := 5) (b := 0) cb1
      (fun i hi => ⟨(Gf.hb1 i hi).1, by linarith [(Gf.hb1 i hi).2.1], (Gf.hb1 i hi).2.2.1, by linarith [(Gf.hb1 i hi).2.2.2]⟩) Gf.hsep
    obtain ⟨r0, r1, hr0, hr1, _, hrtp⟩ := pair_oriented_fin (a := 0) (b := 5) h2
      (fun i hi => ⟨(Gf.ht0 i hi).1, by linarith [(Gf.ht0 i hi).2.1], (Gf.ht0 i hi).2.2.1.le, by linarith [(Gf.ht0 i hi).2.2.2]⟩) Gf.hsep
    exact no_L_triple_2x2_at (a := 0) (b := 0) (a1 := 5) (b1 := 5) (by norm_num) (by norm_num)
      hptp hqtp hrtp
      (Gf.hsep p1 q0 (Gf.ne_of_cells (a := 0) (b := 1) (by decide) hp1 hq0))
      (Gf.hsep p1 r0 (Gf.ne_of_cells (a := 0) (b := 3) (by decide) hp1 hr0))
      (Gf.hsep p1 r1 (Gf.ne_of_cells (a := 0) (b := 3) (by decide) hp1 hr1))
      (Gf.hsep p0 r0 (Gf.ne_of_cells (a := 0) (b := 3) (by decide) hp0 hr0))
      (Gf.hsep q0 r1 (Gf.ne_of_cells (a := 1) (b := 3) (by decide) hq0 hr1))
  have ct0 : G.T0.card = 2 := by omega
  have ct1 : G.T1.card = 1 := by omega
  obtain ⟨b00, hb00⟩ := card_one_extract cb0
  obtain ⟨t10, ht10⟩ := card_one_extract ct1
  obtain ⟨t00, t01, ht00, ht01, ht0ne, ht0tp⟩ := pair_oriented_fin (a := 0) (b := 5) ct0
    (fun i hi => ⟨(G.ht0 i hi).1, by linarith [(G.ht0 i hi).2.1], (G.ht0 i hi).2.2.1.le, by linarith [(G.ht0 i hi).2.2.2]⟩) G.hsep
  rcases hb1tp with hb12 | hb13 <;> rcases hb2tp with hb22 | hb23
  · rcases ht0tp with ht02 | ht03
    · exact hdom_opp_corner_single (t01 := (x t01, y t01)) (t10 := (x t10, y t10)) hb12 hb22
        ⟨by linarith [ht02.2.2.2.2.1], by linarith [ht02.2.2.2.2.2.1], by linarith [ht02.2.2.2.2.2.2.1], by linarith [ht02.2.2.2.2.2.2.2]⟩
        ⟨(G.ht1 t10 ht10).1, (G.ht1 t10 ht10).2.1, (G.ht1 t10 ht10).2.2.1.le, (G.ht1 t10 ht10).2.2.2⟩
        (G.hsep b10 b11 hb1ne)
        (G.hsep b11 b20 (G.ne_of_cells (a := 1) (b := 2) (by decide) hb11 hb20))
        (G.hsep b20 b21 hb2ne)
        (G.hsep t01 t10 (G.ne_of_cells (a := 3) (b := 4) (by decide) ht01 ht10))
        (G.hsep b11 t10 (G.ne_of_cells (a := 1) (b := 4) (by decide) hb11 ht10))
    · exact p1_strict_impossible (t10 := (x t10, y t10)) hb12 hb22 ht03
        ⟨(G.ht1 t10 ht10).1, (G.ht1 t10 ht10).2⟩
        (G.ht0 t01 ht01).2.2.1
        (G.hsep b10 b11 hb1ne)
        (G.hsep b11 b20 (G.ne_of_cells (a := 1) (b := 2) (by decide) hb11 hb20))
        (G.hsep b20 b21 hb2ne)
        (G.hsep t00 t01 ht0ne)
        (G.hsep t01 t10 (G.ne_of_cells (a := 3) (b := 4) (by decide) ht01 ht10))
        (G.hsep t10 b11 (G.ne_of_cells (a := 4) (b := 1) (by decide) ht10 hb11))
        (G.hsep t01 b10 (G.ne_of_cells (a := 3) (b := 1) (by decide) ht01 hb10))
  · have hc := corner_conflict (x := x b11) (y := y b11) (X := x b20) (Y := y b20) (a := 10) (b := 5)
      (abs_le.mpr ⟨by linarith [hb12.2.2.2.2.1], by linarith [hb12.2.2.2.2.2.1]⟩)
      (abs_le.mpr ⟨by linarith [hb12.2.2.2.2.2.2.1], by linarith [hb12.2.2.2.2.2.2.2]⟩)
      (abs_le.mpr ⟨by linarith [hb23.1], by linarith [hb23.2.1]⟩)
      (abs_le.mpr ⟨by linarith [hb23.2.2.1], by linarith [hb23.2.2.2.1]⟩)
    linarith [G.hsep b20 b11 (G.ne_of_cells (a := 2) (b := 1) (by decide) hb20 hb11)]
  · have hc := corner_conflict (x := x b11) (y := y b11) (X := x b20) (Y := y b20) (a := 10) (b := 0)
      (abs_le.mpr ⟨by linarith [hb13.2.2.2.2.1], by linarith [hb13.2.2.2.2.2.1]⟩)
      (abs_le.mpr ⟨by linarith [hb13.2.2.2.2.2.2.1], by linarith [hb13.2.2.2.2.2.2.2]⟩)
      (abs_le.mpr ⟨by linarith [hb22.1], by linarith [hb22.2.1]⟩)
      (abs_le.mpr ⟨by linarith [hb22.2.2.1], by linarith [hb22.2.2.2.1]⟩)
    linarith [G.hsep b20 b11 (G.ne_of_cells (a := 2) (b := 1) (by decide) hb20 hb11)]
  · rcases ht0tp with ht02 | ht03
    · exact p2_strict_impossible (b00 := (x b00, y b00))
        (G.hb0 b00 hb00)
        hb13 hb23 ht02 (G.ht0 t00 ht00).2.2.1
        (G.hsep b10 b11 hb1ne)
        (G.hsep b11 b20 (G.ne_of_cells (a := 1) (b := 2) (by decide) hb11 hb20))
        (G.hsep b20 b21 hb2ne)
        (G.hsep t00 t01 ht0ne)
        (G.hsep t01 b10 (G.ne_of_cells (a := 3) (b := 1) (by decide) ht01 hb10))
        (G.hsep t00 b10 (G.ne_of_cells (a := 3) (b := 1) (by decide) ht00 hb10))
        (G.hsep b00 b10 (G.ne_of_cells (a := 0) (b := 1) (by decide) hb00 hb10))
        (G.hsep t00 b00 (G.ne_of_cells (a := 3) (b := 0) (by decide) ht00 hb00))
    · have hc := corner_conflict (x := x b10) (y := y b10) (X := x t01) (Y := y t01) (a := 5) (b := 5)
        (abs_le.mpr ⟨by linarith [hb13.1], by linarith [hb13.2.1]⟩)
        (abs_le.mpr ⟨by linarith [hb13.2.2.1], by linarith [hb13.2.2.2.1]⟩)
        (abs_le.mpr ⟨by linarith [ht03.2.2.2.2.1], by linarith [ht03.2.2.2.2.2.1]⟩)
        (abs_le.mpr ⟨by linarith [ht03.2.2.2.2.2.2.1], by linarith [ht03.2.2.2.2.2.2.2]⟩)
      linarith [G.hsep t01 b10 (G.ne_of_cells (a := 3) (b := 1) (by decide) ht01 hb10)]

private theorem no_nine_case_212_t0_2 {x y : Fin 12 → ℝ} (G : Grid32 x y)
    (cb0 : G.B0.card = 2) (cb1 : G.B1.card = 1) (cb2 : G.B2.card = 2)
    (ct0 : G.T0.card = 2) : False := by
  obtain ⟨b00, b01, hb00, hb01, hb0ne, hb0tp⟩ := pair_oriented_fin (a := 0) (b := 0) cb0
    (fun i hi => ⟨(G.hb0 i hi).1, by linarith [(G.hb0 i hi).2.1], (G.hb0 i hi).2.2.1, by linarith [(G.hb0 i hi).2.2.2]⟩) G.hsep
  obtain ⟨t00, t01, ht00, ht01, ht0ne, ht0tp⟩ := pair_oriented_fin (a := 0) (b := 5) ct0
    (fun i hi => ⟨(G.ht0 i hi).1, by linarith [(G.ht0 i hi).2.1], (G.ht0 i hi).2.2.1.le, by linarith [(G.ht0 i hi).2.2.2]⟩) G.hsep
  obtain ⟨m0, hm0⟩ := card_one_extract cb1
  obtain ⟨b20, b21, hb20, hb21, hb2ne, hb2tp⟩ := pair_oriented_fin (a := 10) (b := 0) cb2
    (fun i hi => ⟨(G.hb2 i hi).1, by linarith [(G.hb2 i hi).2.1], (G.hb2 i hi).2.2.1, by linarith [(G.hb2 i hi).2.2.2]⟩) G.hsep
  have hr0_box : ∃ r0 ∈ G.B2, 10 ≤ x r0 ∧ x r0 ≤ 12 ∧ 0 ≤ y r0 ∧ y r0 ≤ 5 := by
    rcases hb2tp with h | h
    · exact ⟨b20, hb20, h.1, by linarith [h.2.1], h.2.2.1, by linarith [h.2.2.2.1]⟩
    · exact ⟨b20, hb20, h.1, by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1]⟩
  obtain ⟨r0, hr0_mem, hr0_box⟩ := hr0_box
  rcases hb0tp with hb02 | hb03 <;> rcases ht0tp with ht02 | ht03
  · exact vdom22_mid1_fardouble (m := (x m0, y m0)) (r0 := (x r0, y r0)) hb02 ht02 (G.hb1 m0 hm0) hr0_box
      (G.hsep b00 b01 hb0ne)
      (G.hsep b01 t00 (G.ne_of_cells (a := 0) (b := 3) (by decide) hb01 ht00))
      (G.hsep t00 t01 ht0ne)
      (G.hsep b01 m0 (G.ne_of_cells (a := 0) (b := 1) (by decide) hb01 hm0))
      (G.hsep m0 r0 (G.ne_of_cells (a := 1) (b := 2) (by decide) hm0 hr0_mem))
  · have hc := corner_conflict (x := x b01) (y := y b01) (X := x t01) (Y := y t01) (a := 5) (b := 5)
      (abs_le.mpr ⟨by linarith [hb02.2.2.2.2.1], by linarith [hb02.2.2.2.2.2.1]⟩)
      (abs_le.mpr ⟨by linarith [hb02.2.2.2.2.2.2.1], by linarith [hb02.2.2.2.2.2.2.2]⟩)
      (abs_le.mpr ⟨by linarith [ht03.2.2.2.2.1], by linarith [ht03.2.2.2.2.2.1]⟩)
      (abs_le.mpr ⟨by linarith [ht03.2.2.2.2.2.2.1], by linarith [ht03.2.2.2.2.2.2.2]⟩)
    linarith [G.hsep t01 b01 (G.ne_of_cells (a := 3) (b := 0) (by decide) ht01 hb01)]
  · have hc := corner_conflict (x := x b00) (y := y b00) (X := x t00) (Y := y t00) (a := 0) (b := 5)
      (abs_le.mpr ⟨by linarith [hb03.1], by linarith [hb03.2.1]⟩)
      (abs_le.mpr ⟨by linarith [hb03.2.2.1], by linarith [hb03.2.2.2.1]⟩)
      (abs_le.mpr ⟨by linarith [ht02.1], by linarith [ht02.2.1]⟩)
      (abs_le.mpr ⟨by linarith [ht02.2.2.1], by linarith [ht02.2.2.2.1]⟩)
    linarith [G.hsep t00 b00 (G.ne_of_cells (a := 3) (b := 0) (by decide) ht00 hb00)]
  · exact vdom33_mid1_fardouble (m := (x m0, y m0)) (r0 := (x r0, y r0)) hb03 ht03 (G.hb1 m0 hm0) hr0_box
      (G.hsep b00 b01 hb0ne)
      (G.hsep b00 t01 (G.ne_of_cells (a := 0) (b := 3) (by decide) hb00 ht01))
      (G.hsep t01 t00 ht0ne.symm)
      (G.hsep b01 m0 (G.ne_of_cells (a := 0) (b := 1) (by decide) hb01 hm0))
      (G.hsep t01 m0 (G.ne_of_cells (a := 3) (b := 1) (by decide) ht01 hm0))
      (G.hsep m0 r0 (G.ne_of_cells (a := 1) (b := 2) (by decide) hm0 hr0_mem))

private theorem no_nine_case_212_t1_3 {x y : Fin 12 → ℝ} (G : Grid32 x y)
    (cb0 : G.B0.card = 2) (cb1 : G.B1.card = 1) (cb2 : G.B2.card = 2)
    (ct2 : G.T2.card = 1)
    {t10 t11 : Fin 12} (ht10 : t10 ∈ G.T1) (ht11 : t11 ∈ G.T1)
    (ht1_3 : CellType3 5 5 (x t10, y t10) (x t11, y t11)) : False := by
  obtain ⟨b00, b01, hb00, hb01, hb0ne, hb0tp⟩ := pair_oriented_fin (a := 0) (b := 0) cb0
    (fun i hi => ⟨(G.hb0 i hi).1, by linarith [(G.hb0 i hi).2.1], (G.hb0 i hi).2.2.1, by linarith [(G.hb0 i hi).2.2.2]⟩) G.hsep
  obtain ⟨m0, hm0⟩ := card_one_extract cb1
  obtain ⟨b20, b21, hb20, hb21, hb2ne, hb2tp⟩ := pair_oriented_fin (a := 10) (b := 0) cb2
    (fun i hi => ⟨(G.hb2 i hi).1, by linarith [(G.hb2 i hi).2.1], (G.hb2 i hi).2.2.1, by linarith [(G.hb2 i hi).2.2.2]⟩) G.hsep
  obtain ⟨t20, ht20⟩ := card_one_extract ct2
  rcases hb2tp with hb22 | hb23
  · rcases hb0tp with hb02 | hb03
    · refine p3_strict_impossible (b10 := (x m0, y m0)) (t20 := (x t20, y t20)) hb02 (G.hb1 m0 hm0) hb22 ht1_3 (G.ht2 t20 ht20)
        (G.ht1 t11 ht11).2.2.1 ?_
        (G.hsep b01 t10 (G.ne_of_cells (a := 0) (b := 4) (by decide) hb01 ht10))
        (G.hsep t10 t11 (fun h => by subst h; linarith [ht1_3.2.1, ht1_3.2.2.2.2.1]))
        (G.hsep m0 t11 (G.ne_of_cells (a := 1) (b := 4) (by decide) hm0 ht11))
        (G.hsep t11 b20 (G.ne_of_cells (a := 4) (b := 2) (by decide) ht11 hb20))
        (G.hsep t11 t20 (G.ne_of_cells (a := 4) (b := 5) (by decide) ht11 ht20))
        (G.hsep t20 b21 (G.ne_of_cells (a := 5) (b := 2) (by decide) ht20 hb21))
      intro i j hij
      let ids : Fin 5 → Fin 12 := ![b00, b01, m0, b20, b21]
      have hid_ne : ids i ≠ ids j := by
        fin_cases i <;> fin_cases j <;> first
          | exact (hij rfl).elim
          | exact hb0ne
          | exact hb0ne.symm
          | exact hb2ne
          | exact hb2ne.symm
          | exact G.ne_of_cells (a := 0) (b := 1) (by decide) hb00 hm0
          | exact G.ne_of_cells (a := 0) (b := 1) (by decide) hb01 hm0
          | exact G.ne_of_cells (a := 0) (b := 2) (by decide) hb00 hb20
          | exact G.ne_of_cells (a := 0) (b := 2) (by decide) hb00 hb21
          | exact G.ne_of_cells (a := 0) (b := 2) (by decide) hb01 hb20
          | exact G.ne_of_cells (a := 0) (b := 2) (by decide) hb01 hb21
          | exact G.ne_of_cells (a := 1) (b := 0) (by decide) hm0 hb00
          | exact G.ne_of_cells (a := 1) (b := 0) (by decide) hm0 hb01
          | exact G.ne_of_cells (a := 1) (b := 2) (by decide) hm0 hb20
          | exact G.ne_of_cells (a := 1) (b := 2) (by decide) hm0 hb21
          | exact G.ne_of_cells (a := 2) (b := 0) (by decide) hb20 hb00
          | exact G.ne_of_cells (a := 2) (b := 0) (by decide) hb20 hb01
          | exact G.ne_of_cells (a := 2) (b := 0) (by decide) hb21 hb00
          | exact G.ne_of_cells (a := 2) (b := 0) (by decide) hb21 hb01
          | exact G.ne_of_cells (a := 2) (b := 1) (by decide) hb20 hm0
          | exact G.ne_of_cells (a := 2) (b := 1) (by decide) hb21 hm0
      have hs := G.hsep (ids i) (ids j) hid_ne
      fin_cases i <;> fin_cases j <;> simpa [ids] using hs
    · exact triple_flank_mid (b01 := (x b01, y b01)) (b20 := (x b20, y b20))
        (t11 := (x t11, y t11)) (m := (x m0, y m0))
        ⟨by linarith [hb03.2.2.2.2.1], by linarith [hb03.2.2.2.2.2.1], by linarith [hb03.2.2.2.2.2.2.1], by linarith [hb03.2.2.2.2.2.2.2]⟩
        ⟨by linarith [hb22.1], by linarith [hb22.2.1], by linarith [hb22.2.2.1], by linarith [hb22.2.2.2.1]⟩
        ⟨by linarith [ht1_3.2.2.2.2.1], by linarith [ht1_3.2.2.2.2.2.1], by linarith [ht1_3.2.2.2.2.2.2.1], by linarith [ht1_3.2.2.2.2.2.2.2]⟩
        (G.hb1 m0 hm0)
        (G.hsep b01 m0 (G.ne_of_cells (a := 0) (b := 1) (by decide) hb01 hm0))
        (G.hsep m0 b20 (G.ne_of_cells (a := 1) (b := 2) (by decide) hm0 hb20))
        (G.hsep m0 t11 (G.ne_of_cells (a := 1) (b := 4) (by decide) hm0 ht11))
  · have hc := corner_conflict (x := x b20) (y := y b20) (X := x t11) (Y := y t11) (a := 10) (b := 5)
      (abs_le.mpr ⟨by linarith [hb23.1], by linarith [hb23.2.1]⟩)
      (abs_le.mpr ⟨by linarith [hb23.2.2.1], by linarith [hb23.2.2.2.1]⟩)
      (abs_le.mpr ⟨by linarith [ht1_3.2.2.2.2.1], by linarith [ht1_3.2.2.2.2.2.1]⟩)
      (abs_le.mpr ⟨by linarith [ht1_3.2.2.2.2.2.2.1], by linarith [ht1_3.2.2.2.2.2.2.2]⟩)
    linarith [G.hsep t11 b20 (G.ne_of_cells (a := 4) (b := 2) (by decide) ht11 hb20)]

private theorem no_nine_grid_core {x y : Fin 12 → ℝ} (G : Grid32 x y)
    (hB : G.B0.card + G.B1.card + G.B2.card = 5)
    (hT : G.T0.card + G.T1.card + G.T2.card = 4) : False := by
  have hb0_le : G.B0.card ≤ 2 := cell_card_le_two (a := 0) (b := 0) G.B0 (fun i hi => ⟨(G.hb0 i hi).1, by linarith [(G.hb0 i hi).2.1], (G.hb0 i hi).2.2.1, by linarith [(G.hb0 i hi).2.2.2]⟩) (fun i _ j _ h => G.hsep i j h)
  have hb1_le : G.B1.card ≤ 2 := cell_card_le_two (a := 5) (b := 0) G.B1 (fun i hi => ⟨(G.hb1 i hi).1, by linarith [(G.hb1 i hi).2.1], (G.hb1 i hi).2.2.1, by linarith [(G.hb1 i hi).2.2.2]⟩) (fun i _ j _ h => G.hsep i j h)
  have hb2_le : G.B2.card ≤ 2 := cell_card_le_two (a := 10) (b := 0) G.B2 (fun i hi => ⟨(G.hb2 i hi).1, by linarith [(G.hb2 i hi).2.1], (G.hb2 i hi).2.2.1, by linarith [(G.hb2 i hi).2.2.2]⟩) (fun i _ j _ h => G.hsep i j h)
  have ht0_le : G.T0.card ≤ 2 := cell_card_le_two (a := 0) (b := 5) G.T0 (fun i hi => ⟨(G.ht0 i hi).1, by linarith [(G.ht0 i hi).2.1], (G.ht0 i hi).2.2.1.le, by linarith [(G.ht0 i hi).2.2.2]⟩) (fun i _ j _ h => G.hsep i j h)
  have ht1_le : G.T1.card ≤ 2 := cell_card_le_two (a := 5) (b := 5) G.T1 (fun i hi => ⟨(G.ht1 i hi).1, by linarith [(G.ht1 i hi).2.1], (G.ht1 i hi).2.2.1.le, by linarith [(G.ht1 i hi).2.2.2]⟩) (fun i _ j _ h => G.hsep i j h)
  have ht2_le : G.T2.card ≤ 2 := cell_card_le_two (a := 10) (b := 5) G.T2 (fun i hi => ⟨(G.ht2 i hi).1, by linarith [(G.ht2 i hi).2.1], (G.ht2 i hi).2.2.1.le, by linarith [(G.ht2 i hi).2.2.2]⟩) (fun i _ j _ h => G.hsep i j h)
  by_cases c122 : G.B0.card = 1
  · have cb1 : G.B1.card = 2 := by omega
    have cb2 : G.B2.card = 2 := by omega
    exact no_nine_case_122 G c122 cb1 cb2 hT
  by_cases c221 : G.B2.card = 1
  · let Gf := G.flipX
    exact no_nine_case_122 Gf c221 (by change G.B1.card = 2; omega)
      (by change G.B0.card = 2; omega) (by change G.T2.card + G.T1.card + G.T0.card = 4; omega)
  have cb0 : G.B0.card = 2 := by omega
  have cb1 : G.B1.card = 1 := by omega
  have cb2 : G.B2.card = 2 := by omega
  by_cases ct0 : G.T0.card = 2
  · exact no_nine_case_212_t0_2 G cb0 cb1 cb2 ct0
  by_cases ct2 : G.T2.card = 2
  · exact no_nine_case_212_t0_2 G.flipX cb2 cb1 cb0 ct2
  have ct0_1 : G.T0.card = 1 := by omega
  have ct1_2 : G.T1.card = 2 := by omega
  have ct2_1 : G.T2.card = 1 := by omega
  obtain ⟨t10, t11, ht10, ht11, _, ht1tp⟩ := pair_oriented_fin (a := 5) (b := 5) ct1_2
    (fun i hi => ⟨(G.ht1 i hi).1, by linarith [(G.ht1 i hi).2.1], (G.ht1 i hi).2.2.1.le, by linarith [(G.ht1 i hi).2.2.2]⟩) G.hsep
  rcases ht1tp with ht1_2 | ht1_3
  · refine no_nine_case_212_t1_3 G.flipX cb2 cb1 cb0 ct0_1 ht11 ht10 ?_
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ht1_2
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · exact no_nine_case_212_t1_3 G cb0 cb1 cb2 ct2_1 ht10 ht11 ht1_3

private lemma make_grid32_from_BT {x y : Fin 12 → ℝ} (B T : Finset (Fin 12))
    (hdisj : Disjoint B T)
    (hbox_B : ∀ i ∈ B, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 5)
    (hbox_T : ∀ i ∈ T, 0 ≤ x i ∧ x i ≤ 15 ∧ 5 < y i ∧ y i ≤ 10)
    (hsep : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    ∃ G : Grid32 x y,
      G.B0.card + G.B1.card + G.B2.card = B.card ∧
      G.T0.card + G.T1.card + G.T2.card = T.card := by
  let B0 := B.filter (fun i => x i ≤ 5)
  let B1 := B.filter (fun i => 5 < x i ∧ x i ≤ 10)
  let B2 := B.filter (fun i => 10 < x i)
  let T0 := T.filter (fun i => x i ≤ 5)
  let T1 := T.filter (fun i => 5 < x i ∧ x i ≤ 10)
  let T2 := T.filter (fun i => 10 < x i)
  have hBpart : B0.card + B1.card + B2.card = B.card := by
    have hu1 : B0 ∪ B1 = B.filter (fun i => x i ≤ 10) := by
      ext i; simp only [B0, B1, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨hi, h1⟩ | ⟨hi, _, h2⟩) <;> exact ⟨hi, by linarith⟩
      · rintro ⟨hi, h⟩; rcases le_or_gt (x i) 5 with h1 | h1; exact Or.inl ⟨hi, h1⟩; exact Or.inr ⟨hi, h1, h⟩
    have hd01 : Disjoint B0 B1 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
      simp only [B0, B1, Finset.mem_filter] at hi1 hi2; linarith
    have hu2 : (B0 ∪ B1) ∪ B2 = B := by
      ext i; simp only [hu1, B2, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩); exact hi; exact hi
      · intro hi; rcases le_or_gt (x i) 10 with h | h; exact Or.inl ⟨hi, h⟩; exact Or.inr ⟨hi, h⟩
    have hd12 : Disjoint (B0 ∪ B1) B2 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
      simp only [hu1, B2, Finset.mem_filter] at hi1 hi2; linarith
    calc B0.card + B1.card + B2.card
        = (B0 ∪ B1).card + B2.card := by rw [Finset.card_union_of_disjoint hd01]
      _ = ((B0 ∪ B1) ∪ B2).card := by rw [Finset.card_union_of_disjoint hd12]
      _ = B.card := by rw [hu2]
  have hTpart : T0.card + T1.card + T2.card = T.card := by
    have hu1 : T0 ∪ T1 = T.filter (fun i => x i ≤ 10) := by
      ext i; simp only [T0, T1, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨hi, h1⟩ | ⟨hi, _, h2⟩) <;> exact ⟨hi, by linarith⟩
      · rintro ⟨hi, h⟩; rcases le_or_gt (x i) 5 with h1 | h1; exact Or.inl ⟨hi, h1⟩; exact Or.inr ⟨hi, h1, h⟩
    have hd01 : Disjoint T0 T1 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
      simp only [T0, T1, Finset.mem_filter] at hi1 hi2; linarith
    have hu2 : (T0 ∪ T1) ∪ T2 = T := by
      ext i; simp only [hu1, T2, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩); exact hi; exact hi
      · intro hi; rcases le_or_gt (x i) 10 with h | h; exact Or.inl ⟨hi, h⟩; exact Or.inr ⟨hi, h⟩
    have hd12 : Disjoint (T0 ∪ T1) T2 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
      simp only [hu1, T2, Finset.mem_filter] at hi1 hi2; linarith
    calc T0.card + T1.card + T2.card
        = (T0 ∪ T1).card + T2.card := by rw [Finset.card_union_of_disjoint hd01]
      _ = ((T0 ∪ T1) ∪ T2).card := by rw [Finset.card_union_of_disjoint hd12]
      _ = T.card := by rw [hu2]
  refine ⟨⟨B0, B1, B2, T0, T1, T2, hsep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hBpart, hTpart⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp at hab ⊢ <;> first
      | exact (hab rfl).elim
      | exact Finset.disjoint_left.mpr fun i hi hj => by
          simp only [B0, B1, B2, T0, T1, T2, Finset.mem_filter] at hi hj
          first | exact (Finset.disjoint_left.mp hdisj hi.1 hj.1).elim | exact (Finset.disjoint_left.mp hdisj hj.1 hi.1).elim | linarith
  · intro i hi; simp only [B0, Finset.mem_filter] at hi; exact ⟨(hbox_B i hi.1).1, hi.2, (hbox_B i hi.1).2.2⟩
  · intro i hi; simp only [B1, Finset.mem_filter] at hi; exact ⟨hi.2.1.le, hi.2.2, (hbox_B i hi.1).2.2⟩
  · intro i hi; simp only [B2, Finset.mem_filter] at hi; exact ⟨hi.2.le, (hbox_B i hi.1).2.1, (hbox_B i hi.1).2.2⟩
  · intro i hi; simp only [T0, Finset.mem_filter] at hi; exact ⟨(hbox_T i hi.1).1, hi.2, (hbox_T i hi.1).2.2⟩
  · intro i hi; simp only [T1, Finset.mem_filter] at hi; exact ⟨hi.2.1.le, hi.2.2, (hbox_T i hi.1).2.2⟩
  · intro i hi; simp only [T2, Finset.mem_filter] at hi; exact ⟨hi.2.le, (hbox_T i hi.1).2.1, (hbox_T i hi.1).2.2⟩

/-- **Theorem A (`no_nine_in_15x10_strict_cut`)**: No 9 points in `[0, 15] × [0, 10]`
can have 5 in `[0, 5]` and 4 strictly in `(5, 10]`. -/
theorem no_nine_in_15x10_strict_cut {x y : Fin 12 → ℝ} (B T : Finset (Fin 12))
    (hBcard : B.card = 5) (hTcard : T.card = 4)
    (hbox_B : ∀ i ∈ B, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 5)
    (hbox_T : ∀ i ∈ T, 0 ≤ x i ∧ x i ≤ 15 ∧ 5 < y i ∧ y i ≤ 10)
    (hsep : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) : False := by
  have hdisj : Disjoint B T := Finset.disjoint_left.mpr fun i hbi hti => by
    linarith [(hbox_B i hbi).2.2.2, (hbox_T i hti).2.2.1]
  obtain ⟨G, hBc, hTc⟩ := make_grid32_from_BT B T hdisj hbox_B hbox_T hsep
  exact no_nine_grid_core G (by omega) (by omega)

/-- **Standalone Elementary `2+5` Theorem (`no_ten_in_15x10`)**: Using ONLY `cell_card_le_two`,
`no_L_triple_2x2`, `corner_conflict`, and `vdom22/33_mid1_fardouble` (zero Farkas),
no 10 points in `[0, 15] × [0, 10]` can have 5 in `[0, 5]` and 5 in `(5, 10]`. -/
theorem no_ten_in_15x10 {x y : Fin 12 → ℝ} (B T : Finset (Fin 12))
    (hBcard : B.card = 5) (hTcard : T.card = 5)
    (hbox_B : ∀ i ∈ B, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 5)
    (hbox_T : ∀ i ∈ T, 0 ≤ x i ∧ x i ≤ 15 ∧ 5 < y i ∧ y i ≤ 10)
    (hsep : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) : False := by
  have hdisj : Disjoint B T := Finset.disjoint_left.mpr fun i hbi hti => by
    linarith [(hbox_B i hbi).2.2.2, (hbox_T i hti).2.2.1]
  obtain ⟨G, hBc, hTc⟩ := make_grid32_from_BT B T hdisj hbox_B hbox_T hsep
  have hb0_le : G.B0.card ≤ 2 := cell_card_le_two (a := 0) (b := 0) G.B0 (fun i hi => ⟨(G.hb0 i hi).1, by linarith [(G.hb0 i hi).2.1], (G.hb0 i hi).2.2.1, by linarith [(G.hb0 i hi).2.2.2]⟩) (fun i _ j _ h => G.hsep i j h)
  have hb1_le : G.B1.card ≤ 2 := cell_card_le_two (a := 5) (b := 0) G.B1 (fun i hi => ⟨(G.hb1 i hi).1, by linarith [(G.hb1 i hi).2.1], (G.hb1 i hi).2.2.1, by linarith [(G.hb1 i hi).2.2.2]⟩) (fun i _ j _ h => G.hsep i j h)
  have hb2_le : G.B2.card ≤ 2 := cell_card_le_two (a := 10) (b := 0) G.B2 (fun i hi => ⟨(G.hb2 i hi).1, by linarith [(G.hb2 i hi).2.1], (G.hb2 i hi).2.2.1, by linarith [(G.hb2 i hi).2.2.2]⟩) (fun i _ j _ h => G.hsep i j h)
  have ht0_le : G.T0.card ≤ 2 := cell_card_le_two (a := 0) (b := 5) G.T0 (fun i hi => ⟨(G.ht0 i hi).1, by linarith [(G.ht0 i hi).2.1], (G.ht0 i hi).2.2.1.le, by linarith [(G.ht0 i hi).2.2.2]⟩) (fun i _ j _ h => G.hsep i j h)
  have ht1_le : G.T1.card ≤ 2 := cell_card_le_two (a := 5) (b := 5) G.T1 (fun i hi => ⟨(G.ht1 i hi).1, by linarith [(G.ht1 i hi).2.1], (G.ht1 i hi).2.2.1.le, by linarith [(G.ht1 i hi).2.2.2]⟩) (fun i _ j _ h => G.hsep i j h)
  have ht2_le : G.T2.card ≤ 2 := cell_card_le_two (a := 10) (b := 5) G.T2 (fun i hi => ⟨(G.ht2 i hi).1, by linarith [(G.ht2 i hi).2.1], (G.ht2 i hi).2.2.1.le, by linarith [(G.ht2 i hi).2.2.2]⟩) (fun i _ j _ h => G.hsep i j h)
  by_cases ht0 : G.T0.card = 2
  · by_cases hb0 : G.B0.card = 2
    · by_cases hb1 : G.B1.card = 1
      · exact no_nine_case_212_t0_2 G hb0 hb1 (by omega) ht0
      · have hb1_2 : G.B1.card = 2 := by omega
        obtain ⟨p0, p1, hp0, hp1, _, hptp⟩ := pair_oriented_fin (a := 0) (b := 0) hb0 (fun i hi => ⟨(G.hb0 i hi).1, by linarith [(G.hb0 i hi).2.1], (G.hb0 i hi).2.2.1, by linarith [(G.hb0 i hi).2.2.2]⟩) G.hsep
        obtain ⟨q0, q1, hq0, hq1, _, hqtp⟩ := pair_oriented_fin (a := 5) (b := 0) hb1_2 (fun i hi => ⟨(G.hb1 i hi).1, by linarith [(G.hb1 i hi).2.1], (G.hb1 i hi).2.2.1, by linarith [(G.hb1 i hi).2.2.2]⟩) G.hsep
        obtain ⟨r0, r1, hr0, hr1, _, hrtp⟩ := pair_oriented_fin (a := 0) (b := 5) ht0 (fun i hi => ⟨(G.ht0 i hi).1, by linarith [(G.ht0 i hi).2.1], (G.ht0 i hi).2.2.1.le, by linarith [(G.ht0 i hi).2.2.2]⟩) G.hsep
        exact no_L_triple_2x2_at (a := 0) (b := 0) (a1 := 5) (b1 := 5) (by norm_num) (by norm_num) hptp hqtp hrtp
          (G.hsep p1 q0 (G.ne_of_cells (a := 0) (b := 1) (by decide) hp1 hq0))
          (G.hsep p1 r0 (G.ne_of_cells (a := 0) (b := 3) (by decide) hp1 hr0))
          (G.hsep p1 r1 (G.ne_of_cells (a := 0) (b := 3) (by decide) hp1 hr1))
          (G.hsep p0 r0 (G.ne_of_cells (a := 0) (b := 3) (by decide) hp0 hr0))
          (G.hsep q0 r1 (G.ne_of_cells (a := 1) (b := 3) (by decide) hq0 hr1))
    · have hb1_2 : G.B1.card = 2 := by omega
      have hb2_2 : G.B2.card = 2 := by omega
      have h_no_t1 : G.T1.card = 2 → False := fun ht1_2 => by
        obtain ⟨p0, p1, hp0, hp1, _, hptp⟩ := pair_oriented_fin (a := 5) (b := 0) hb1_2 (fun i hi => ⟨(G.hb1 i hi).1, by linarith [(G.hb1 i hi).2.1], (G.hb1 i hi).2.2.1, by linarith [(G.hb1 i hi).2.2.2]⟩) G.hsep
        obtain ⟨q0, q1, hq0, hq1, _, hqtp⟩ := pair_oriented_fin (a := 10) (b := 0) hb2_2 (fun i hi => ⟨(G.hb2 i hi).1, by linarith [(G.hb2 i hi).2.1], (G.hb2 i hi).2.2.1, by linarith [(G.hb2 i hi).2.2.2]⟩) G.hsep
        obtain ⟨r0, r1, hr0, hr1, _, hrtp⟩ := pair_oriented_fin (a := 5) (b := 5) ht1_2 (fun i hi => ⟨(G.ht1 i hi).1, by linarith [(G.ht1 i hi).2.1], (G.ht1 i hi).2.2.1.le, by linarith [(G.ht1 i hi).2.2.2]⟩) G.hsep
        exact no_L_triple_2x2_at (a := 5) (b := 0) (a1 := 10) (b1 := 5) (by norm_num) (by norm_num) hptp hqtp hrtp
          (G.hsep p1 q0 (G.ne_of_cells (a := 1) (b := 2) (by decide) hp1 hq0))
          (G.hsep p1 r0 (G.ne_of_cells (a := 1) (b := 4) (by decide) hp1 hr0))
          (G.hsep p1 r1 (G.ne_of_cells (a := 1) (b := 4) (by decide) hp1 hr1))
          (G.hsep p0 r0 (G.ne_of_cells (a := 1) (b := 4) (by decide) hp0 hr0))
          (G.hsep q0 r1 (G.ne_of_cells (a := 2) (b := 4) (by decide) hq0 hr1))
      have ht2_2 : G.T2.card = 2 := by
        by_contra h
        have : G.T1.card = 2 := by omega
        exact h_no_t1 this
      let Gf := G.flipX
      obtain ⟨p0, p1, hp0, hp1, _, hptp⟩ := pair_oriented_fin (a := 0) (b := 0) hb2_2 (fun i hi => ⟨(Gf.hb0 i hi).1, by linarith [(Gf.hb0 i hi).2.1], (Gf.hb0 i hi).2.2.1, by linarith [(Gf.hb0 i hi).2.2.2]⟩) Gf.hsep
      obtain ⟨q0, q1, hq0, hq1, _, hqtp⟩ := pair_oriented_fin (a := 5) (b := 0) hb1_2 (fun i hi => ⟨(Gf.hb1 i hi).1, by linarith [(Gf.hb1 i hi).2.1], (Gf.hb1 i hi).2.2.1, by linarith [(Gf.hb1 i hi).2.2.2]⟩) Gf.hsep
      obtain ⟨r0, r1, hr0, hr1, _, hrtp⟩ := pair_oriented_fin (a := 0) (b := 5) ht2_2 (fun i hi => ⟨(Gf.ht0 i hi).1, by linarith [(Gf.ht0 i hi).2.1], (Gf.ht0 i hi).2.2.1.le, by linarith [(Gf.ht0 i hi).2.2.2]⟩) Gf.hsep
      exact no_L_triple_2x2_at (a := 0) (b := 0) (a1 := 5) (b1 := 5) (by norm_num) (by norm_num) hptp hqtp hrtp
        (Gf.hsep p1 q0 (Gf.ne_of_cells (a := 0) (b := 1) (by decide) hp1 hq0))
        (Gf.hsep p1 r0 (Gf.ne_of_cells (a := 0) (b := 3) (by decide) hp1 hr0))
        (Gf.hsep p1 r1 (Gf.ne_of_cells (a := 0) (b := 3) (by decide) hp1 hr1))
        (Gf.hsep p0 r0 (Gf.ne_of_cells (a := 0) (b := 3) (by decide) hp0 hr0))
        (Gf.hsep q0 r1 (Gf.ne_of_cells (a := 1) (b := 3) (by decide) hq0 hr1))
  · have ht1_2 : G.T1.card = 2 := by omega
    have ht2_2 : G.T2.card = 2 := by omega
    let Gf := G.flipX
    by_cases hb2 : G.B2.card = 2
    · by_cases hb1 : G.B1.card = 1
      · exact no_nine_case_212_t0_2 Gf hb2 hb1 (by change G.B0.card = 2; omega) ht2_2
      · have hb1_2 : G.B1.card = 2 := by omega
        obtain ⟨p0, p1, hp0, hp1, _, hptp⟩ := pair_oriented_fin (a := 0) (b := 0) hb2 (fun i hi => ⟨(Gf.hb0 i hi).1, by linarith [(Gf.hb0 i hi).2.1], (Gf.hb0 i hi).2.2.1, by linarith [(Gf.hb0 i hi).2.2.2]⟩) Gf.hsep
        obtain ⟨q0, q1, hq0, hq1, _, hqtp⟩ := pair_oriented_fin (a := 5) (b := 0) hb1_2 (fun i hi => ⟨(Gf.hb1 i hi).1, by linarith [(Gf.hb1 i hi).2.1], (Gf.hb1 i hi).2.2.1, by linarith [(Gf.hb1 i hi).2.2.2]⟩) Gf.hsep
        obtain ⟨r0, r1, hr0, hr1, _, hrtp⟩ := pair_oriented_fin (a := 0) (b := 5) ht2_2 (fun i hi => ⟨(Gf.ht0 i hi).1, by linarith [(Gf.ht0 i hi).2.1], (Gf.ht0 i hi).2.2.1.le, by linarith [(Gf.ht0 i hi).2.2.2]⟩) Gf.hsep
        exact no_L_triple_2x2_at (a := 0) (b := 0) (a1 := 5) (b1 := 5) (by norm_num) (by norm_num) hptp hqtp hrtp
          (Gf.hsep p1 q0 (Gf.ne_of_cells (a := 0) (b := 1) (by decide) hp1 hq0))
          (Gf.hsep p1 r0 (Gf.ne_of_cells (a := 0) (b := 3) (by decide) hp1 hr0))
          (Gf.hsep p1 r1 (Gf.ne_of_cells (a := 0) (b := 3) (by decide) hp1 hr1))
          (Gf.hsep p0 r0 (Gf.ne_of_cells (a := 0) (b := 3) (by decide) hp0 hr0))
          (Gf.hsep q0 r1 (Gf.ne_of_cells (a := 1) (b := 3) (by decide) hq0 hr1))
    · have hb0_2 : G.B0.card = 2 := by omega
      have hb1_2 : G.B1.card = 2 := by omega
      obtain ⟨p0, p1, hp0, hp1, _, hptp⟩ := pair_oriented_fin (a := 5) (b := 0) hb1_2 (fun i hi => ⟨(Gf.hb1 i hi).1, by linarith [(Gf.hb1 i hi).2.1], (Gf.hb1 i hi).2.2.1, by linarith [(Gf.hb1 i hi).2.2.2]⟩) Gf.hsep
      obtain ⟨q0, q1, hq0, hq1, _, hqtp⟩ := pair_oriented_fin (a := 10) (b := 0) hb0_2 (fun i hi => ⟨(Gf.hb2 i hi).1, by linarith [(Gf.hb2 i hi).2.1], (Gf.hb2 i hi).2.2.1, by linarith [(Gf.hb2 i hi).2.2.2]⟩) Gf.hsep
      obtain ⟨r0, r1, hr0, hr1, _, hrtp⟩ := pair_oriented_fin (a := 5) (b := 5) ht1_2 (fun i hi => ⟨(Gf.ht1 i hi).1, by linarith [(Gf.ht1 i hi).2.1], (Gf.ht1 i hi).2.2.1.le, by linarith [(Gf.ht1 i hi).2.2.2]⟩) Gf.hsep
      exact no_L_triple_2x2_at (a := 5) (b := 0) (a1 := 10) (b1 := 5) (by norm_num) (by norm_num) hptp hqtp hrtp
        (Gf.hsep p1 q0 (Gf.ne_of_cells (a := 1) (b := 2) (by decide) hp1 hq0))
        (Gf.hsep p1 r0 (Gf.ne_of_cells (a := 1) (b := 4) (by decide) hp1 hr0))
        (Gf.hsep p1 r1 (Gf.ne_of_cells (a := 1) (b := 4) (by decide) hp1 hr1))
        (Gf.hsep p0 r0 (Gf.ne_of_cells (a := 1) (b := 4) (by decide) hp0 hr0))
        (Gf.hsep q0 r1 (Gf.ne_of_cells (a := 2) (b := 4) (by decide) hq0 hr1))

/-- Direct elementary `2+5` theorem via `no_ten_in_15x10` (no Farkas needed):
if 5 points lie in `[5, 10]` and 2 other points lie strictly below `5`, a 6-point vertical strip holds. -/
theorem middle_row_two_five_forces_strip (x y : Fin 12 → ℝ) (S : Finset (Fin 12))
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hsep : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (hS : S.card = 5) (hSy : ∀ i ∈ S, 5 ≤ y i ∧ y i ≤ 10)
    (hBot : (Finset.univ.filter fun i => i ∉ S ∧ y i < 5).card = 2) :
    HasSixInStrip y := by
  by_contra! hnoY
  let B := Finset.univ.filter fun i => i ∉ S ∧ y i < 5
  let T := Finset.univ.filter fun i => i ∉ S ∧ 10 < y i
  have hmid : ∀ i ∉ S, y i < 5 ∨ 10 < y i := by
    intro i hi
    by_contra! hband
    exact hnoY ⟨insert i S, 5, by simp [hi, hS], fun j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact ⟨hband.1, by linarith [hband.2]⟩
      · exact ⟨(hSy j hjS).1, by linarith [(hSy j hjS).2]⟩⟩
  have hd : Disjoint B T := Finset.disjoint_left.mpr fun i hb ht => by
    simp only [B, T, Finset.mem_filter] at hb ht; linarith
  have hu : B ∪ T = Finset.univ \ S := by
    ext i; simp only [B, T, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · intro hi; rcases hmid i hi with h1 | h2; exact Or.inl ⟨hi, h1⟩; exact Or.inr ⟨hi, h2⟩
  have hBT : B.card + T.card = 7 := by
    have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_left.mpr fun i hi hs => (Finset.mem_sdiff.mp hs).2 hi
    have hu_eq : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hsdiff : (Finset.univ \ S).card = 7 := by
      have hcard := congrArg Finset.card hu_eq
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin, hS] at hcard
      omega
    rw [← Finset.card_union_of_disjoint hd, hu, hsdiff]
  have hT5 : T.card = 5 := by change B.card = 2 at hBot; omega
  exact no_ten_in_15x10 (y := fun i => y i - 5) S T hS hT5
    (fun i hi => ⟨(hw i).1, (hw i).2.1, by linarith [(hSy i hi).1], by linarith [(hSy i hi).2]⟩)
    (fun i hi => by
      simp only [T, Finset.mem_filter] at hi
      exact ⟨(hw i).1, (hw i).2.1, by linarith [hi.2], by linarith [(hw i).2.2.2]⟩)
    (fun i j hij => by convert hsep i j hij using 1; ring)

/-- **Corollary A1 (`nine_in_15x10_has_six_in_half`)**: Any 9+ points in `[0, 15] × [a, a + 10]`
must put 6 points in `[a, a + 5]` or 6 points in `[a + 5, a + 10]`. -/
theorem nine_in_15x10_has_six_in_half {x y : Fin 12 → ℝ} {a : ℝ} (U : Finset (Fin 12))
    (hU : 9 ≤ U.card)
    (hbox : ∀ i ∈ U, 0 ≤ x i ∧ x i ≤ 15 ∧ a ≤ y i ∧ y i ≤ a + 10)
    (hsep : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    6 ≤ (U.filter fun i => y i ≤ a + 5).card ∨ 6 ≤ (U.filter fun i => a + 5 ≤ y i).card := by
  by_contra! hlt
  obtain ⟨hlo, hhi⟩ := hlt
  obtain ⟨U9, hU9sub, hU9card⟩ := Finset.exists_subset_card_eq hU
  let B := U9.filter fun i => y i ≤ a + 5
  let T := U9.filter fun i => a + 5 < y i
  have hdisj : Disjoint B T := Finset.disjoint_left.mpr fun i hbi hti => by
    simp only [B, T, Finset.mem_filter] at hbi hti; linarith
  have hpart : B.card + T.card = 9 := by
    have hu : B ∪ T = U9 := by
      ext i; simp only [B, T, Finset.mem_union, Finset.mem_filter]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h => by rcases le_or_gt (y i) (a + 5) with hle | hlt'; exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, hlt'⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hu, hU9card]
  have hB_le : B.card ≤ 5 := Nat.le_of_lt_succ ((Finset.card_le_card (Finset.filter_subset_filter _ hU9sub)).trans_lt hlo)
  have hT_le_all : (U9.filter fun i => a + 5 ≤ y i).card ≤ 5 :=
    Nat.le_of_lt_succ ((Finset.card_le_card (Finset.filter_subset_filter _ hU9sub)).trans_lt hhi)
  rcases Nat.eq_or_lt_of_le hB_le with hB5 | hB4
  · have hT4 : T.card = 4 := by omega
    exact no_nine_in_15x10_strict_cut (y := fun i => y i - a) B T hB5 hT4
      (fun i hi => let h := hbox i (hU9sub (Finset.mem_filter.mp hi).1); ⟨h.1, h.2.1, by linarith [h.2.2.1], by linarith [(Finset.mem_filter.mp hi).2]⟩)
      (fun i hi => let h := hbox i (hU9sub (Finset.mem_filter.mp hi).1); ⟨h.1, h.2.1, by linarith [(Finset.mem_filter.mp hi).2], by linarith [h.2.2.2]⟩)
      (fun i j hij => by convert hsep i j hij using 1; ring)
  · have hT_sub : T ⊆ U9.filter fun i => a + 5 ≤ y i := fun i hi => by
      simp only [T, Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.le⟩
    have hT_le : T.card ≤ 5 := (Finset.card_le_card hT_sub).trans hT_le_all
    have hB4' : B.card = 4 := by omega
    have hT5 : T.card = 5 := by omega
    have hno_eq : ∀ i ∈ B, y i < a + 5 := by
      intro i hi
      by_contra! hge
      have hie : i ∈ U9.filter (fun j => a + 5 ≤ y j) := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hge⟩
      have hiT : i ∉ T := fun ht => by linarith [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp ht).2]
      have hsub : insert i T ⊆ U9.filter (fun j => a + 5 ≤ y j) := by
        intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj'; exact hie; exact hT_sub hj'
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hiT, hT5] at hcard
      omega
    exact no_nine_in_15x10_strict_cut (y := fun i => a + 10 - y i) T B hT5 hB4'
      (fun i hi => let h := hbox i (hU9sub (Finset.mem_filter.mp hi).1); ⟨h.1, h.2.1, by linarith [h.2.2.2], by linarith [(Finset.mem_filter.mp hi).2]⟩)
      (fun i hi => let h := hbox i (hU9sub (Finset.mem_filter.mp hi).1); ⟨h.1, h.2.1, by linarith [hno_eq i hi], by linarith [h.2.2.1]⟩)
      (fun i j hij => by convert hsep i j hij using 1; ring)

/-- **Corollary A2 (`five_middle_row_forces_strip`)**: Five points in the closed middle row
`[5, 10]` unconditionally force a six-point strip in `y` (even of width `5`). -/
theorem five_middle_row_forces_strip : FiveRowTarget 5 := by
  intro x y S hw hsep hS hSy
  right
  let Ulo := Finset.univ.filter fun i => y i ≤ 10
  let Uhi := Finset.univ.filter fun i => 5 ≤ y i
  have hU_union : Ulo ∪ Uhi = Finset.univ := by
    ext i; simp only [Ulo, Uhi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total (y i) 10 |>.imp id (by intro h; linarith)
  have hS_inter : S ⊆ Ulo ∩ Uhi := fun i hi =>
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [(hSy i hi).2]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hSy i hi).1⟩⟩
  have hsum : Ulo.card + Uhi.card ≥ 17 := by
    have huc := Finset.card_union_add_card_inter Ulo Uhi
    rw [hU_union, Finset.card_univ, Fintype.card_fin] at huc
    have hic := Finset.card_le_card hS_inter
    omega
  have hhalf_to_strip : ∀ (T : Finset (Fin 12)) (b : ℝ), 6 ≤ T.card →
      (∀ i ∈ T, b ≤ y i ∧ y i ≤ b + 5) → HasSixInStrip y := by
    intro T b hcard hbox
    obtain ⟨T6, hsub, hc6⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨T6, b, hc6, fun i hi => ⟨(hbox i (hsub hi)).1, by linarith [(hbox i (hsub hi)).2]⟩⟩
  rcases le_or_gt 9 Ulo.card with h9 | h9
  · rcases nine_in_15x10_has_six_in_half (a := 0) Ulo h9
      (fun i hi => ⟨(hw i).1, (hw i).2.1, (hw i).2.2.1, by simpa using (Finset.mem_filter.mp hi).2⟩) hsep with h | h
    · exact hhalf_to_strip _ 0 h fun i hi => ⟨(hw i).2.2.1, by linarith [(Finset.mem_filter.mp hi).2]⟩
    · exact hhalf_to_strip _ 5 h fun i hi =>
        ⟨by linarith [(Finset.mem_filter.mp hi).2], by linarith [(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2]⟩
  · have hhi9 : 9 ≤ Uhi.card := by omega
    rcases nine_in_15x10_has_six_in_half (a := 5) Uhi hhi9
      (fun i hi => ⟨(hw i).1, (hw i).2.1, (Finset.mem_filter.mp hi).2, by linarith [(hw i).2.2.2]⟩) hsep with h | h
    · exact hhalf_to_strip _ 5 h fun i hi =>
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2, (Finset.mem_filter.mp hi).2⟩
    · exact hhalf_to_strip _ 10 h fun i hi =>
        ⟨by linarith [(Finset.mem_filter.mp hi).2], by linarith [(hw i).2.2.2]⟩

/-- Symmetry `y ↦ 15 - y`: closed top row reduces to closed bottom row. -/
theorem five_top_row_of_bottom : FiveRowTarget 0 → FiveRowTarget 10 := by
  intro hbot x y S hw hsep hS hSy
  have h := hbot x (fun i => 15 - y i) S
    (fun i => ⟨(hw i).1, (hw i).2.1, by linarith [(hw i).2.2.2], by linarith [(hw i).2.2.1]⟩)
    (fun i j hij => by convert hsep i j hij using 1; ring)
    hS
    (fun i hi => ⟨by linarith [(hSy i hi).2], by linarith [(hSy i hi).1]⟩)
  rcases h with hx | ⟨T, a, hT, hTa⟩
  · exact Or.inl hx
  · refine Or.inr ⟨T, 15 - a - 5 - 1 / 6000, hT, fun i hi => ?_⟩
    obtain ⟨hl, hr⟩ := hTa i hi
    exact ⟨by linarith, by linarith⟩

/-- Coordinate transpose `(x, y) ↦ (y, x)`: every column case reduces to the corresponding row case. -/
theorem five_col_of_row (a : ℝ) : FiveRowTarget a → FiveColTarget a := by
  intro hrow x y S hw hsep hS hSx
  have h := hrow y x S
    (fun i => ⟨(hw i).2.2.1, (hw i).2.2.2, (hw i).1, (hw i).2.1⟩)
    (fun i j hij => by convert hsep i j hij using 1; ring)
    hS hSx
  exact h.symm

/-- Closed middle column `[5, 10]` unconditionally forces a six-point strip. -/
theorem five_middle_col_forces_strip : FiveColTarget 5 :=
  five_col_of_row 5 five_middle_row_forces_strip

/-! ## Section 5: Bottom-Row Reductions, Special Case, Barrier & Counterexamples -/

private lemma has_six_of_card_ge_six {z : Fin 12 → ℝ} {T : Finset (Fin 12)} {b : ℝ}
    (hcard : 6 ≤ T.card) (hbox : ∀ i ∈ T, b ≤ z i ∧ z i ≤ b + 5) : HasSixInStrip z := by
  obtain ⟨U, hsub, hc6⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨U, b, hc6, fun i hi => ⟨(hbox i (hsub hi)).1, by linarith [(hbox i (hsub hi)).2]⟩⟩

private lemma card_univ_sdiff {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ \ S).card = n - S.card := by
  have h1 : Disjoint S (Finset.univ \ S) := Finset.disjoint_left.mpr fun i hi hs => (Finset.mem_sdiff.mp hs).2 hi
  have h2 : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hc := congrArg Finset.card h2
  rw [Finset.card_union_of_disjoint h1, Finset.card_univ, Fintype.card_fin] at hc
  have hle : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  omega

/-- Exact row and column count reduction for the closed bottom row `S ⊂ [0, 15] × [0, 5]`
under the assumption of no six-point strip. -/
theorem bottom_row_exact_reduction (x y : Fin 12 → ℝ) (S : Finset (Fin 12))
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hsep : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (hS : S.card = 5) (hSy : ∀ i ∈ S, 0 ≤ y i ∧ y i ≤ 5)
    (hnoX : ¬ HasSixInStrip x) (hnoY : ¬ HasSixInStrip y) :
    let m := (S.image y).min' (Finset.image_nonempty.mpr (Finset.card_pos.mp (by omega)))
    let Mid := Finset.univ.filter fun j => j ∉ S ∧ y j ≤ 10
    let Top := Finset.univ.filter fun j => j ∉ S ∧ 10 < y j
    let C0 := Finset.univ.filter fun i => x i ≤ 5
    let C1 := Finset.univ.filter fun i => 5 < x i ∧ x i ≤ 10
    let C2 := Finset.univ.filter fun i => 10 < x i
    (∀ j ∉ S, m + stripWidth < y j) ∧
    ((Mid.card = 2 ∧ Top.card = 5) ∨ (Mid.card = 3 ∧ Top.card = 4)) ∧
    (C0.card = 4 ∨ C0.card = 5) ∧ (C2.card = 4 ∨ C2.card = 5) ∧ C1.card ≤ 4 ∧
    (C0.card = 5 → C1.card ≤ 3) ∧ (C2.card = 5 → C1.card ≤ 3) := by
  intro m Mid Top C0 C1 C2
  have hnoY' : ¬ ∃ T : Finset (Fin 12), ∃ a : ℝ, T.card = 6 ∧ ∀ i ∈ T, a ≤ y i ∧ y i ≤ a + stripWidth :=
    fun ⟨T, a, hT, hTa⟩ => hnoY ⟨T, a, hT, fun i hi => by unfold stripWidth at hTa; exact ⟨(hTa i hi).1, by linarith [(hTa i hi).2]⟩⟩
  have hm_mem : m ∈ S.image y := Finset.min'_mem _ _
  have hm_ge : 0 ≤ m := by
    obtain ⟨i0, hi0, hi0eq⟩ := Finset.mem_image.mp hm_mem
    linarith [(hSy i0 hi0).1]
  have hm_le5 : m ≤ 5 := by
    obtain ⟨i0, hi0, hi0eq⟩ := Finset.mem_image.mp hm_mem
    linarith [(hSy i0 hi0).2]
  have hInside : ∀ i ∈ S, m ≤ y i ∧ y i ≤ 5 := fun i hi =>
    ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi), (hSy i hi).2⟩
  have hout : ∀ j ∉ S, m + stripWidth < y j := by
    intro j hj
    rcases five_residual y S hS hm_le5 (by linarith) hInside hnoY' hj with hlt | hgt
    · exfalso; unfold stripWidth at hlt; linarith [(hw j).2.2.1]
    · exact hgt
  have hMidTop_card : Mid.card + Top.card = 7 := by
    have hd : Disjoint Mid Top := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [Mid, Top, Finset.mem_filter] at h1 h2; linarith
    have hu : Mid ∪ Top = Finset.univ \ S := by
      ext i; simp only [Mid, Top, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro hi; rcases le_or_gt (y i) 10 with h | h; exact Or.inl ⟨hi, h⟩; exact Or.inr ⟨hi, h⟩
    rw [← Finset.card_union_of_disjoint hd, hu, card_univ_sdiff S, hS]
  have hTop_le : Top.card ≤ 5 := by
    by_contra! h6
    exact hnoY (has_six_of_card_ge_six h6 (b := 10) fun i hi => by
      simp only [Top, Finset.mem_filter] at hi; exact ⟨hi.2.2.le, by linarith [(hw i).2.2.2]⟩)
  have hMid_le : Mid.card ≤ 3 := by
    by_contra! h4
    have hdisj : Disjoint S Mid := Finset.disjoint_left.mpr fun i hi hmi => (Finset.mem_filter.mp hmi).2.1 hi
    have h9 : 9 ≤ (S ∪ Mid).card := by rw [Finset.card_union_of_disjoint hdisj, hS]; omega
    rcases nine_in_15x10_has_six_in_half (a := 0) (S ∪ Mid) h9
      (fun i hi => by
        rcases Finset.mem_union.mp hi with hiS | hiM
        · exact ⟨(hw i).1, (hw i).2.1, (hSy i hiS).1, by linarith [(hSy i hiS).2]⟩
        · exact ⟨(hw i).1, (hw i).2.1, (hw i).2.2.1, by linarith [(Finset.mem_filter.mp hiM).2.2]⟩) hsep with h | h
    · exact hnoY (has_six_of_card_ge_six h (b := 0) fun i hi => by
        simp only [Finset.mem_filter] at hi; exact ⟨(hw i).2.2.1, by linarith [hi.2]⟩)
    · exact hnoY (has_six_of_card_ge_six h (b := 5) fun i hi => by
        simp only [Finset.mem_filter] at hi
        rcases Finset.mem_union.mp hi.1 with hiS | hiM
        · exact ⟨by linarith [hi.2], by linarith [(hSy i hiS).2]⟩
        · exact ⟨by linarith [hi.2], by linarith [(Finset.mem_filter.mp hiM).2.2]⟩)
  have hC0_le : C0.card ≤ 5 := by
    by_contra! h6
    exact hnoX (has_six_of_card_ge_six h6 (b := 0) fun i hi => ⟨(hw i).1, by linarith [(Finset.mem_filter.mp hi).2]⟩)
  have hC1_le5 : C1.card ≤ 5 := by
    by_contra! h6
    exact hnoX (has_six_of_card_ge_six h6 (b := 5) fun i hi =>
      ⟨(Finset.mem_filter.mp hi).2.1.le, by linarith [(Finset.mem_filter.mp hi).2.2]⟩)
  have hC2_le : C2.card ≤ 5 := by
    by_contra! h6
    exact hnoX (has_six_of_card_ge_six h6 (b := 10) fun i hi =>
      ⟨(Finset.mem_filter.mp hi).2.le, by linarith [(hw i).2.1]⟩)
  have hC_sum : C0.card + C1.card + C2.card = 12 := by
    have hd01 : Disjoint C0 C1 := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [C0, C1, Finset.mem_filter] at h1 h2; linarith
    have hu01 : C0 ∪ C1 = Finset.univ.filter fun i => x i ≤ 10 := by
      ext i; simp only [C0, C1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | ⟨_, h⟩); linarith [h]; exact h
      · intro h; rcases le_or_gt (x i) 5 with h5 | h5; exact Or.inl h5; exact Or.inr ⟨h5, h⟩
    have hd012 : Disjoint (C0 ∪ C1) C2 := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [hu01, C2, Finset.mem_filter] at h1 h2; linarith
    have hu012 : (C0 ∪ C1) ∪ C2 = Finset.univ := by
      ext i; simp only [hu01, C2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt (x i) 10
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, hu012, Finset.card_univ, Fintype.card_fin]
  have hC01_le8 : C0.card + C1.card ≤ 8 := by
    by_contra! h9
    have hd01 : Disjoint C0 C1 := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [C0, C1, Finset.mem_filter] at h1 h2; linarith
    have h9' : 9 ≤ (C0 ∪ C1).card := by rw [Finset.card_union_of_disjoint hd01]; omega
    rcases nine_in_15x10_has_six_in_half (x := y) (y := x) (a := 0) (C0 ∪ C1) h9'
      (fun i hi => by
        rcases Finset.mem_union.mp hi with hi0 | hi1
        · exact ⟨(hw i).2.2.1, (hw i).2.2.2, (hw i).1, by linarith [(Finset.mem_filter.mp hi0).2]⟩
        · exact ⟨(hw i).2.2.1, (hw i).2.2.2, by linarith [(Finset.mem_filter.mp hi1).2.1], by linarith [(Finset.mem_filter.mp hi1).2.2]⟩)
      (fun i j hij => by convert hsep i j hij using 1; ring) with h | h
    · exact hnoX (has_six_of_card_ge_six h (b := 0) fun i hi => ⟨(hw i).1, by linarith [(Finset.mem_filter.mp hi).2]⟩)
    · exact hnoX (has_six_of_card_ge_six h (b := 5) fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_union] at hi
        rcases hi.1 with hi0 | hi1
        · exact ⟨by linarith [hi.2], by linarith [(Finset.mem_filter.mp hi0).2]⟩
        · exact ⟨by linarith [hi.2], by linarith [(Finset.mem_filter.mp hi1).2.2]⟩)
  have hC12_le8 : C1.card + C2.card ≤ 8 := by
    by_contra! h9
    have hd12 : Disjoint C1 C2 := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [C1, C2, Finset.mem_filter] at h1 h2; linarith
    have h9' : 9 ≤ (C1 ∪ C2).card := by rw [Finset.card_union_of_disjoint hd12]; omega
    rcases nine_in_15x10_has_six_in_half (x := y) (y := x) (a := 5) (C1 ∪ C2) h9'
      (fun i hi => by
        rcases Finset.mem_union.mp hi with hi1 | hi2
        · exact ⟨(hw i).2.2.1, (hw i).2.2.2, (Finset.mem_filter.mp hi1).2.1.le, by linarith [(Finset.mem_filter.mp hi1).2.2]⟩
        · exact ⟨(hw i).2.2.1, (hw i).2.2.2, by linarith [(Finset.mem_filter.mp hi2).2], by linarith [(hw i).2.1]⟩)
      (fun i j hij => by convert hsep i j hij using 1; ring) with h | h
    · exact hnoX (has_six_of_card_ge_six h (b := 5) fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_union] at hi
        rcases hi.1 with hi1 | hi2
        · exact ⟨(Finset.mem_filter.mp hi1).2.1.le, hi.2⟩
        · exact ⟨by linarith [(Finset.mem_filter.mp hi2).2], hi.2⟩)
    · exact hnoX (has_six_of_card_ge_six h (b := 10) fun i hi => by
        simp only [Finset.mem_filter] at hi; exact ⟨by linarith [hi.2], by linarith [(hw i).2.1]⟩)
  refine ⟨hout, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Task-Brief Bottom-Row Special Configuration (`bottom_row_special_five_forces_strip`)**:
If five points sit at `(0, 0), (3, 5), (6, 0), (9, 5), (12, 0)`, then any 12-point separation
configuration must contain a 6-point strip of width `W = 5 + 1/6000`. -/
theorem bottom_row_special_five_forces_strip (x y : Fin 12 → ℝ) (i0 i1 i2 i3 i4 : Fin 12)
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hsep : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (h0 : x i0 = 0 ∧ y i0 = 0) (h1 : x i1 = 3 ∧ y i1 = 5)
    (h2 : x i2 = 6 ∧ y i2 = 0) (h3 : x i3 = 9 ∧ y i3 = 5)
    (h4 : x i4 = 12 ∧ y i4 = 0) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  by_contra! hno
  rcases hno with ⟨_, hnoY⟩
  have hnoY' : ¬ ∃ T : Finset (Fin 12), ∃ a : ℝ, T.card = 6 ∧ ∀ i ∈ T, a ≤ y i ∧ y i ≤ a + stripWidth :=
    fun ⟨T, a, hT, hTa⟩ => hnoY ⟨T, a, hT, fun i hi => by unfold stripWidth at hTa; exact ⟨(hTa i hi).1, by linarith [(hTa i hi).2]⟩⟩
  let S : Finset (Fin 12) := {i0, i1, i2, i3, i4}
  have d01 : i0 ≠ i1 := fun h => by subst h; linarith [h0.1, h1.1]
  have d02 : i0 ≠ i2 := fun h => by subst h; linarith [h0.1, h2.1]
  have d03 : i0 ≠ i3 := fun h => by subst h; linarith [h0.1, h3.1]
  have d04 : i0 ≠ i4 := fun h => by subst h; linarith [h0.1, h4.1]
  have d12 : i1 ≠ i2 := fun h => by subst h; linarith [h1.1, h2.1]
  have d13 : i1 ≠ i3 := fun h => by subst h; linarith [h1.1, h3.1]
  have d14 : i1 ≠ i4 := fun h => by subst h; linarith [h1.1, h4.1]
  have d23 : i2 ≠ i3 := fun h => by subst h; linarith [h2.1, h3.1]
  have d24 : i2 ≠ i4 := fun h => by subst h; linarith [h2.1, h4.1]
  have d34 : i3 ≠ i4 := fun h => by subst h; linarith [h3.1, h4.1]
  have hScard : S.card = 5 := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Finset.card_insert_of_notMem,
      d01, d02, d03, d04, d12, d13, d14, d23, d24, d34, or_self, not_false_eq_true, Finset.card_singleton]
  have hSy : ∀ i ∈ S, 0 ≤ y i ∧ y i ≤ 5 := fun i hi => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith [h0.2, h1.2, h2.2, h3.2, h4.2]
  have hy_gt : ∀ j ∉ S, stripWidth < y j := by
    intro j hj
    rcases five_residual y S hScard (m := 0) (M := 5) (by norm_num) (by norm_num) hSy hnoY' hj with hlt | hgt
    · exfalso; unfold stripWidth at hlt; linarith [(hw j).2.2.1]
    · linarith
  let Low := (Finset.univ \ S).filter fun j => y j < 15 - stripWidth
  let High := (Finset.univ \ S).filter fun j => 15 - stripWidth ≤ y j
  have hLow_x : ∀ j ∈ Low, 12 < x j := by
    intro j hj
    obtain ⟨hjS, hjU⟩ := Finset.mem_filter.mp hj
    have hjnot : j ∉ S := (Finset.mem_sdiff.mp hjS).2
    have hloW := hy_gt j hjnot
    unfold stripWidth at hloW hjU
    have hji1 : j ≠ i1 := fun h => by subst h; exact hjnot (by simp [S])
    have hji3 : j ≠ i3 := fun h => by subst h; exact hjnot (by simp [S])
    by_contra! hx12
    rcases le_or_gt (x j) 6 with hx6 | hx6
    · have hdy : (y j - y i1) ^ 2 < 25 := by nlinarith only [h1.2, hloW, hjU]
      have hdx : (x j - x i1) ^ 2 ≤ 9 := by nlinarith only [(hw j).1, hx6, h1.1]
      linarith [hsep i1 j hji1.symm]
    · have hdy : (y j - y i3) ^ 2 < 25 := by nlinarith only [h3.2, hloW, hjU]
      have hdx : (x j - x i3) ^ 2 ≤ 9 := by nlinarith only [hx6, hx12, h3.1]
      linarith [hsep i3 j hji3.symm]
  have hLow_le1 : Low.card ≤ 1 := by
    by_contra! hgt1
    obtain ⟨L2, hL2sub, hL2card⟩ := Finset.exists_subset_card_eq hgt1
    obtain ⟨j1, j2, hj1L, hj2L, hjne⟩ := card_two_extract hL2card
    have hj1 := hL2sub hj1L; have hj2 := hL2sub hj2L
    have hx1 := hLow_x j1 hj1; have hx2 := hLow_x j2 hj2
    have hdx2 : (x j2 - x j1) ^ 2 < 9 := by
      have h1 : -3 < x j2 - x j1 := by linarith [(hw j1).2.1, hx2]
      have h2 : x j2 - x j1 < 3 := by linarith [(hw j2).2.1, hx1]
      nlinarith only [h1, h2]
    have hy1 := hy_gt j1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj1).1).2
    have hy2 := hy_gt j2 (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj2).1).2
    have hy1U := (Finset.mem_filter.mp hj1).2
    have hy2U := (Finset.mem_filter.mp hj2).2
    have hdy2 : (y j2 - y j1) ^ 2 < 25 := by
      unfold stripWidth at hy1 hy2 hy1U hy2U
      have h1 : -5 < y j2 - y j1 := by linarith
      have h2 : y j2 - y j1 < 5 := by linarith
      nlinarith only [h1, h2]
    linarith [hsep j1 j2 hjne]
  have hd : Disjoint Low High := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [Low, High, Finset.mem_filter] at h1 h2; linarith
  have hu : Low ∪ High = Finset.univ \ S := by
    ext i; simp only [Low, High, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_or_ge (y i) (15 - stripWidth) with hlt | hge; exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, hge⟩
  have hrem7 : Low.card + High.card = 7 := by
    rw [← Finset.card_union_of_disjoint hd, hu, card_univ_sdiff S, hScard]
  have hHigh6 : 6 ≤ High.card := by omega
  obtain ⟨H6, hH6sub, hH6card⟩ := Finset.exists_subset_card_eq hHigh6
  exact hnoY ⟨H6, 15 - stripWidth, hH6card, fun i hi => by
    have h := Finset.mem_filter.mp (hH6sub hi)
    unfold stripWidth at h ⊢
    exact ⟨by linarith [h.2], by linarith [(hw i).2.2.2]⟩⟩

/-- Exact verification of the task brief's 7-point local configuration:
`{(0,0), (3,5), (6,0), (9,5), (12,0), (15,6), (15,15)}` has `min d² ≥ 34` and no 6-point strip. -/
theorem bottom_row_special_seven_feasible :
    let px : Fin 7 → ℝ := ![0, 3, 6, 9, 12, 15, 15]
    let py : Fin 7 → ℝ := ![0, 5, 0, 5, 0, 6, 15]
    (∀ i, 0 ≤ px i ∧ px i ≤ 15 ∧ 0 ≤ py i ∧ py i ≤ 15) ∧
    (∀ i j, i ≠ j → 34 ≤ (px j - px i) ^ 2 + (py j - py i) ^ 2) ∧
    (¬ ∃ T : Finset (Fin 7), ∃ a : ℝ, T.card = 6 ∧ ∀ i ∈ T, a ≤ px i ∧ px i ≤ a + stripWidth) ∧
    (¬ ∃ T : Finset (Fin 7), ∃ a : ℝ, T.card = 6 ∧ ∀ i ∈ T, a ≤ py i ∧ py i ≤ a + stripWidth) := by
  intro px py
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [px, py]
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [px, py]
  · rintro ⟨T, a, hT, hTa⟩
    have hc : (Finset.univ \ T).card = 1 := by rw [card_univ_sdiff T, hT]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
    have hmem : ∀ i : Fin 7, i ≠ k → i ∈ T := fun i hik => by
      by_contra hi
      have h1 : i ∈ ({k} : Finset (Fin 7)) := by rw [← hk]; simp [hi]
      exact hik (Finset.mem_singleton.mp h1)
    unfold stripWidth at hTa
    fin_cases k
    · have h1 := hTa 1 (hmem 1 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h1 h5; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h0 h5; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h0 h5; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h0 h5; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h0 h5; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [px] at h0 h6; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h0 h5; linarith
  · rintro ⟨T, a, hT, hTa⟩
    have hc : (Finset.univ \ T).card = 1 := by rw [card_univ_sdiff T, hT]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
    have hmem : ∀ i : Fin 7, i ≠ k → i ∈ T := fun i hik => by
      by_contra hi
      have h1 : i ∈ ({k} : Finset (Fin 7)) := by rw [← hk]; simp [hi]
      exact hik (Finset.mem_singleton.mp h1)
    unfold stripWidth at hTa
    fin_cases k
    · have h2 := hTa 2 (hmem 2 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [py] at h2 h6; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [py] at h0 h6; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [py] at h0 h6; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [py] at h0 h6; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [py] at h0 h6; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [py] at h0 h6; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [py] at h0 h5; linarith

/-- **Exact Rational Counterexample CE(a)** (`7` pts: `5 bot + 2 low`, `Q1.y = 79/10`, `Q2.y = 999/100 < 15 - W`):
refutes any 7-point local lemma claiming `Q1.y > 79/10` or forcing an `x`-strip. -/
theorem ce_a_feasible :
    let px : Fin 7 → ℝ := ![0, 3, 13 / 2, 101 / 10, 15, 23 / 2, 4]
    let py : Fin 7 → ℝ := ![5, 0, 47 / 10, 0, 16 / 5, 79 / 10, 999 / 100]
    (∀ i, 0 ≤ px i ∧ px i ≤ 15 ∧ 0 ≤ py i ∧ py i ≤ 15) ∧
    (∀ i j, i ≠ j → 34 ≤ (px j - px i) ^ 2 + (py j - py i) ^ 2) ∧
    (∀ i : Fin 5, 0 ≤ py i.castSucc.castSucc ∧ py i.castSucc.castSucc ≤ 5) ∧
    (stripWidth < py 5 ∧ py 5 = 79 / 10 ∧ stripWidth < py 6 ∧ py 6 < 15 - stripWidth) ∧
    (¬ ∃ T : Finset (Fin 7), ∃ a : ℝ, T.card = 6 ∧ ∀ i ∈ T, a ≤ px i ∧ px i ≤ a + stripWidth) ∧
    (¬ ∃ T : Finset (Fin 7), ∃ a : ℝ, T.card = 6 ∧ ∀ i ∈ T, a ≤ py i ∧ py i ≤ a + stripWidth) := by
  intro px py
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [px, py]
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [px, py]
  · intro i; fin_cases i <;> norm_num [py]
  · simp [stripWidth, py]; norm_num
  · rintro ⟨T, a, hT, hTa⟩
    have hc : (Finset.univ \ T).card = 1 := by rw [card_univ_sdiff T, hT]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
    have hmem : ∀ i : Fin 7, i ≠ k → i ∈ T := fun i hik => by
      by_contra hi
      have h1 : i ∈ ({k} : Finset (Fin 7)) := by rw [← hk]; simp [hi]
      exact hik (Finset.mem_singleton.mp h1)
    unfold stripWidth at hTa
    fin_cases k
    · have h1 := hTa 1 (hmem 1 (by decide)); have h4 := hTa 4 (hmem 4 (by decide)); simp [px] at h1 h4; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h4 := hTa 4 (hmem 4 (by decide)); simp [px] at h0 h4; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h4 := hTa 4 (hmem 4 (by decide)); simp [px] at h0 h4; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h4 := hTa 4 (hmem 4 (by decide)); simp [px] at h0 h4; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h0 h5; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h4 := hTa 4 (hmem 4 (by decide)); simp [px] at h0 h4; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h4 := hTa 4 (hmem 4 (by decide)); simp [px] at h0 h4; linarith
  · rintro ⟨T, a, hT, hTa⟩
    have hc : (Finset.univ \ T).card = 1 := by rw [card_univ_sdiff T, hT]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
    have hmem : ∀ i : Fin 7, i ≠ k → i ∈ T := fun i hik => by
      by_contra hi
      have h1 : i ∈ ({k} : Finset (Fin 7)) := by rw [← hk]; simp [hi]
      exact hik (Finset.mem_singleton.mp h1)
    unfold stripWidth at hTa
    fin_cases k
    · have h1 := hTa 1 (hmem 1 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [py] at h1 h6; linarith
    · have h3 := hTa 3 (hmem 3 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [py] at h3 h6; linarith
    · have h1 := hTa 1 (hmem 1 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [py] at h1 h6; linarith
    · have h1 := hTa 1 (hmem 1 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [py] at h1 h6; linarith
    · have h1 := hTa 1 (hmem 1 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [py] at h1 h6; linarith
    · have h1 := hTa 1 (hmem 1 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [py] at h1 h6; linarith
    · have h1 := hTa 1 (hmem 1 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [py] at h1 h5; linarith

/-- **Exact Rational Counterexample CE(b)** (`8` pts: `5 bot + 3 mid`, `Q1.y = 79/10`):
refutes any 8-point local lemma claiming `5 bot + 3 mid` is impossible or `y_mid > 79/10`. -/
theorem ce_b_feasible :
    let px : Fin 8 → ℝ := ![0, 33 / 10, 63 / 10, 101 / 10, 15, 15, 0, 79 / 10]
    let py : Fin 8 → ℝ := ![0, 5, 0, 9 / 2, 0, 79 / 10, 10, 10]
    (∀ i, 0 ≤ px i ∧ px i ≤ 15 ∧ 0 ≤ py i ∧ py i ≤ 15) ∧
    (∀ i j, i ≠ j → 34 ≤ (px j - px i) ^ 2 + (py j - py i) ^ 2) ∧
    (∀ i : Fin 5, 0 ≤ py i.castSucc.castSucc.castSucc ∧ py i.castSucc.castSucc.castSucc ≤ 5) ∧
    (stripWidth < py 5 ∧ py 5 = 79 / 10 ∧ stripWidth < py 6 ∧ py 6 ≤ 10 ∧ stripWidth < py 7 ∧ py 7 ≤ 10) ∧
    (¬ ∃ T : Finset (Fin 8), ∃ a : ℝ, T.card = 6 ∧ ∀ i ∈ T, a ≤ px i ∧ px i ≤ a + stripWidth) ∧
    (¬ ∃ T : Finset (Fin 8), ∃ a : ℝ, T.card = 6 ∧ ∀ i ∈ T, a ≤ py i ∧ py i ≤ a + stripWidth) := by
  intro px py
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [px, py]
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [px, py]
  · intro i; fin_cases i <;> norm_num [py]
  · simp [stripWidth, py]; norm_num
  · rintro ⟨T, a, hT, hTa⟩
    unfold stripWidth at hTa
    have hdisj : ¬ ((∃ i ∈ T, i ∈ ({0, 1, 6} : Finset (Fin 8))) ∧
        (∃ j ∈ T, j ∈ ({3, 4, 5} : Finset (Fin 8)))) := by
      rintro ⟨⟨i, hiT, hiS⟩, ⟨j, hjT, hjS⟩⟩
      have hiB := hTa i hiT; have hjB := hTa j hjT
      rcases (by simp at hiS; exact hiS : i = 0 ∨ i = 1 ∨ i = 6) with rfl | rfl | rfl <;>
        rcases (by simp at hjS; exact hjS : j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl <;>
        simp [px] at hiB hjB <;> linarith
    by_cases hL : ∃ i ∈ T, i ∈ ({0, 1, 6} : Finset (Fin 8))
    · have hsub : T ⊆ ({0, 1, 2, 6, 7} : Finset (Fin 8)) := fun x hx => by
        fin_cases x
        · decide
        · decide
        · decide
        · exact False.elim (hdisj ⟨hL, ⟨_, hx, by decide⟩⟩)
        · exact False.elim (hdisj ⟨hL, ⟨_, hx, by decide⟩⟩)
        · exact False.elim (hdisj ⟨hL, ⟨_, hx, by decide⟩⟩)
        · decide
        · decide
      have hc : ({0, 1, 2, 6, 7} : Finset (Fin 8)).card = 5 := by decide
      have hle := Finset.card_le_card hsub
      omega
    · have hsub : T ⊆ ({2, 3, 4, 5, 7} : Finset (Fin 8)) := fun x hx => by
        fin_cases x
        · exact False.elim (hL ⟨_, hx, by decide⟩)
        · exact False.elim (hL ⟨_, hx, by decide⟩)
        · decide
        · decide
        · decide
        · decide
        · exact False.elim (hL ⟨_, hx, by decide⟩)
        · decide
      have hc : ({2, 3, 4, 5, 7} : Finset (Fin 8)).card = 5 := by decide
      have hle := Finset.card_le_card hsub
      omega
  · rintro ⟨T, a, hT, hTa⟩
    unfold stripWidth at hTa
    have hdisj : ¬ ((∃ i ∈ T, i ∈ ({0, 2, 4} : Finset (Fin 8))) ∧
        (∃ j ∈ T, j ∈ ({5, 6, 7} : Finset (Fin 8)))) := by
      rintro ⟨⟨i, hiT, hiS⟩, ⟨j, hjT, hjS⟩⟩
      have hiB := hTa i hiT; have hjB := hTa j hjT
      rcases (by simp at hiS; exact hiS : i = 0 ∨ i = 2 ∨ i = 4) with rfl | rfl | rfl <;>
        rcases (by simp at hjS; exact hjS : j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl <;>
        simp [py] at hiB hjB <;> linarith
    by_cases hL : ∃ i ∈ T, i ∈ ({0, 2, 4} : Finset (Fin 8))
    · have hsub : T ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 8)) := fun x hx => by
        fin_cases x
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact False.elim (hdisj ⟨hL, ⟨_, hx, by decide⟩⟩)
        · exact False.elim (hdisj ⟨hL, ⟨_, hx, by decide⟩⟩)
        · exact False.elim (hdisj ⟨hL, ⟨_, hx, by decide⟩⟩)
      have hc : ({0, 1, 2, 3, 4} : Finset (Fin 8)).card = 5 := by decide
      have hle := Finset.card_le_card hsub
      omega
    · have hsub : T ⊆ ({1, 3, 5, 6, 7} : Finset (Fin 8)) := fun x hx => by
        fin_cases x
        · exact False.elim (hL ⟨_, hx, by decide⟩)
        · decide
        · exact False.elim (hL ⟨_, hx, by decide⟩)
        · decide
        · exact False.elim (hL ⟨_, hx, by decide⟩)
        · decide
        · decide
        · decide
      have hc : ({1, 3, 5, 6, 7} : Finset (Fin 8)).card = 5 := by decide
      have hle := Finset.card_le_card hsub
      omega

/-- **Exact Rational Counterexample CE(c)** (`8` pts: `4 hdom + 4 upper` with 2 upper pts `< 15 - W`):
refutes naive 8-pt lemmas forbidding two low upper points above a horizontal domino. -/
theorem ce_c_feasible :
    let px : Fin 8 → ℝ := ![5, 17 / 2, 12, 15, 5, 113 / 10, 15, 73 / 10]
    let py : Fin 8 → ℝ := ![0, 47 / 10, 0, 5, 47 / 5, 197 / 20, 29 / 2, 15]
    (∀ i, 0 ≤ px i ∧ px i ≤ 15 ∧ 0 ≤ py i ∧ py i ≤ 15) ∧
    (∀ i j, i ≠ j → 34 ≤ (px j - px i) ^ 2 + (py j - py i) ^ 2) ∧
    (stripWidth < py 4 ∧ py 4 < 15 - stripWidth ∧ stripWidth < py 5 ∧ py 5 < 15 - stripWidth) ∧
    (¬ ∃ T : Finset (Fin 8), ∃ a : ℝ, T.card = 6 ∧ ∀ i ∈ T, a ≤ px i ∧ px i ≤ a + stripWidth) ∧
    (¬ ∃ T : Finset (Fin 8), ∃ a : ℝ, T.card = 6 ∧ ∀ i ∈ T, a ≤ py i ∧ py i ≤ a + stripWidth) := by
  intro px py
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [px, py]
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [px, py]
  · simp [stripWidth, py]; norm_num
  · rintro ⟨T, a, hT, hTa⟩
    unfold stripWidth at hTa
    have no04 : ¬ ((∃ i ∈ T, i ∈ ({0, 4} : Finset (Fin 8))) ∧
        (∃ j ∈ T, j ∈ ({2, 3, 5, 6} : Finset (Fin 8)))) := by
      rintro ⟨⟨i, hiT, hiS⟩, ⟨j, hjT, hjS⟩⟩
      have hiB := hTa i hiT; have hjB := hTa j hjT
      rcases (by simp at hiS; exact hiS : i = 0 ∨ i = 4) with rfl | rfl <;>
        rcases (by simp at hjS; exact hjS : j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl <;>
        simp [px] at hiB hjB <;> linarith
    have no17 : ¬ ((∃ i ∈ T, i ∈ ({1, 7} : Finset (Fin 8))) ∧
        (∃ j ∈ T, j ∈ ({3, 6} : Finset (Fin 8)))) := by
      rintro ⟨⟨i, hiT, hiS⟩, ⟨j, hjT, hjS⟩⟩
      have hiB := hTa i hiT; have hjB := hTa j hjT
      rcases (by simp at hiS; exact hiS : i = 1 ∨ i = 7) with rfl | rfl <;>
        rcases (by simp at hjS; exact hjS : j = 3 ∨ j = 6) with rfl | rfl <;>
        simp [px] at hiB hjB <;> linarith
    by_cases hA : ∃ i ∈ T, i ∈ ({0, 4} : Finset (Fin 8))
    · have hsub : T ⊆ ({0, 1, 4, 7} : Finset (Fin 8)) := fun x hx => by
        fin_cases x
        · decide
        · decide
        · exact False.elim (no04 ⟨hA, ⟨_, hx, by decide⟩⟩)
        · exact False.elim (no04 ⟨hA, ⟨_, hx, by decide⟩⟩)
        · decide
        · exact False.elim (no04 ⟨hA, ⟨_, hx, by decide⟩⟩)
        · exact False.elim (no04 ⟨hA, ⟨_, hx, by decide⟩⟩)
        · decide
      have hc : ({0, 1, 4, 7} : Finset (Fin 8)).card = 4 := by decide
      have hle := Finset.card_le_card hsub
      omega
    · by_cases hB : ∃ i ∈ T, i ∈ ({1, 7} : Finset (Fin 8))
      · have hsub : T ⊆ ({1, 2, 5, 7} : Finset (Fin 8)) := fun x hx => by
          fin_cases x
          · exact False.elim (hA ⟨_, hx, by decide⟩)
          · decide
          · decide
          · exact False.elim (no17 ⟨hB, ⟨_, hx, by decide⟩⟩)
          · exact False.elim (hA ⟨_, hx, by decide⟩)
          · decide
          · exact False.elim (no17 ⟨hB, ⟨_, hx, by decide⟩⟩)
          · decide
        have hc : ({1, 2, 5, 7} : Finset (Fin 8)).card = 4 := by decide
        have hle := Finset.card_le_card hsub
        omega
      · have hsub : T ⊆ ({2, 3, 5, 6} : Finset (Fin 8)) := fun x hx => by
          fin_cases x
          · exact False.elim (hA ⟨_, hx, by decide⟩)
          · exact False.elim (hB ⟨_, hx, by decide⟩)
          · decide
          · decide
          · exact False.elim (hA ⟨_, hx, by decide⟩)
          · decide
          · decide
          · exact False.elim (hB ⟨_, hx, by decide⟩)
        have hc : ({2, 3, 5, 6} : Finset (Fin 8)).card = 4 := by decide
        have hle := Finset.card_le_card hsub
        omega
  · rintro ⟨T, a, hT, hTa⟩
    unfold stripWidth at hTa
    have no02 : ¬ ((∃ i ∈ T, i ∈ ({0, 2} : Finset (Fin 8))) ∧
        (∃ j ∈ T, j ∈ ({4, 5, 6, 7} : Finset (Fin 8)))) := by
      rintro ⟨⟨i, hiT, hiS⟩, ⟨j, hjT, hjS⟩⟩
      have hiB := hTa i hiT; have hjB := hTa j hjT
      rcases (by simp at hiS; exact hiS : i = 0 ∨ i = 2) with rfl | rfl <;>
        rcases (by simp at hjS; exact hjS : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl <;>
        simp [py] at hiB hjB <;> linarith
    have no13 : ¬ ((∃ i ∈ T, i ∈ ({1, 3} : Finset (Fin 8))) ∧
        (∃ j ∈ T, j ∈ ({6, 7} : Finset (Fin 8)))) := by
      rintro ⟨⟨i, hiT, hiS⟩, ⟨j, hjT, hjS⟩⟩
      have hiB := hTa i hiT; have hjB := hTa j hjT
      rcases (by simp at hiS; exact hiS : i = 1 ∨ i = 3) with rfl | rfl <;>
        rcases (by simp at hjS; exact hjS : j = 6 ∨ j = 7) with rfl | rfl <;>
        simp [py] at hiB hjB <;> linarith
    by_cases hA : ∃ i ∈ T, i ∈ ({0, 2} : Finset (Fin 8))
    · have hsub : T ⊆ ({0, 1, 2, 3} : Finset (Fin 8)) := fun x hx => by
        fin_cases x
        · decide
        · decide
        · decide
        · decide
        · exact False.elim (no02 ⟨hA, ⟨_, hx, by decide⟩⟩)
        · exact False.elim (no02 ⟨hA, ⟨_, hx, by decide⟩⟩)
        · exact False.elim (no02 ⟨hA, ⟨_, hx, by decide⟩⟩)
        · exact False.elim (no02 ⟨hA, ⟨_, hx, by decide⟩⟩)
      have hc : ({0, 1, 2, 3} : Finset (Fin 8)).card = 4 := by decide
      have hle := Finset.card_le_card hsub
      omega
    · by_cases hB : ∃ i ∈ T, i ∈ ({1, 3} : Finset (Fin 8))
      · have hsub : T ⊆ ({1, 3, 4, 5} : Finset (Fin 8)) := fun x hx => by
          fin_cases x
          · exact False.elim (hA ⟨_, hx, by decide⟩)
          · decide
          · exact False.elim (hA ⟨_, hx, by decide⟩)
          · decide
          · decide
          · decide
          · exact False.elim (no13 ⟨hB, ⟨_, hx, by decide⟩⟩)
          · exact False.elim (no13 ⟨hB, ⟨_, hx, by decide⟩⟩)
        have hc : ({1, 3, 4, 5} : Finset (Fin 8)).card = 4 := by decide
        have hle := Finset.card_le_card hsub
        omega
      · have hsub : T ⊆ ({4, 5, 6, 7} : Finset (Fin 8)) := fun x hx => by
          fin_cases x
          · exact False.elim (hA ⟨_, hx, by decide⟩)
          · exact False.elim (hB ⟨_, hx, by decide⟩)
          · exact False.elim (hA ⟨_, hx, by decide⟩)
          · exact False.elim (hB ⟨_, hx, by decide⟩)
          · decide
          · decide
          · decide
          · decide
        have hc : ({4, 5, 6, 7} : Finset (Fin 8)).card = 4 := by decide
        have hle := Finset.card_le_card hsub
        omega

/-- **Exact Rational Counterexample CE(d)** (`7` pts inside `[0, 15] × [0, 29/4]`, height `7.25`):
proves 7 points can pack in a band of height `7.25 < 15 - 7.75` without any 6-point `x`-strip. -/
theorem ce_d_feasible :
    let px : Fin 7 → ℝ := ![0, 0, 23 / 5, 915 / 100, 93 / 10, 15, 15]
    let py : Fin 7 → ℝ := ![0, 29 / 4, 18 / 5, 29 / 4, 0, 7 / 5, 29 / 4]
    (∀ i, 0 ≤ px i ∧ px i ≤ 15 ∧ 0 ≤ py i ∧ py i ≤ 29 / 4) ∧
    (∀ i j, i ≠ j → 34 ≤ (px j - px i) ^ 2 + (py j - py i) ^ 2) ∧
    (¬ ∃ T : Finset (Fin 7), ∃ a : ℝ, T.card = 6 ∧ ∀ i ∈ T, a ≤ px i ∧ px i ≤ a + stripWidth) := by
  intro px py
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [px, py]
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [px, py]
  · rintro ⟨T, a, hT, hTa⟩
    have hc : (Finset.univ \ T).card = 1 := by rw [card_univ_sdiff T, hT]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
    have hmem : ∀ i : Fin 7, i ≠ k → i ∈ T := fun i hik => by
      by_contra hi
      have h1 : i ∈ ({k} : Finset (Fin 7)) := by rw [← hk]; simp [hi]
      exact hik (Finset.mem_singleton.mp h1)
    unfold stripWidth at hTa
    fin_cases k
    · have h1 := hTa 1 (hmem 1 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h1 h5; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h0 h5; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h0 h5; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h0 h5; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h0 h5; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h6 := hTa 6 (hmem 6 (by decide)); simp [px] at h0 h6; linarith
    · have h0 := hTa 0 (hmem 0 (by decide)); have h5 := hTa 5 (hmem 5 (by decide)); simp [px] at h0 h5; linarith

/-- Horizontal type-2 domino `[5, 15] × [0, 5]` forces every upper point `q ∈ [5, 15] × (5, 15]`
to satisfy `43 / 5 < q.2` (`y > 8.6`). -/
theorem bottom_hdom_upper_barrier {b10 b11 b20 b21 q : ℝ × ℝ}
    (h1 : CellType2 5 0 b10 b11) (h2 : CellType2 10 0 b20 b21)
    (hq : 5 ≤ q.1 ∧ q.1 ≤ 15 ∧ 5 < q.2 ∧ q.2 ≤ 15)
    (q12 : 34 ≤ (b11.1 - b10.1) ^ 2 + (b11.2 - b10.2) ^ 2)
    (q23 : 34 ≤ (b20.1 - b11.1) ^ 2 + (b20.2 - b11.2) ^ 2)
    (q34 : 34 ≤ (b21.1 - b20.1) ^ 2 + (b21.2 - b20.2) ^ 2)
    (hqb11 : 34 ≤ (q.1 - b11.1) ^ 2 + (q.2 - b11.2) ^ 2)
    (hqb21 : 34 ≤ (q.1 - b21.1) ^ 2 + (q.2 - b21.2) ^ 2) :
    43 / 5 < q.2 := by
  obtain ⟨ha0, ha0', ha1, ha1', hb0, hb0', hb1, hb1'⟩ := h1
  obtain ⟨hc0, hc0', hc1, hc1', hd0, hd0', hd1, hd1'⟩ := h2
  have dm := domino_slack
    (x1 := b10.2) (y1 := b10.1 - 5) (x2 := b11.2) (y2 := b11.1 - 5)
    (x3 := b20.2) (y3 := b20.1 - 5) (x4 := b21.2) (y4 := b21.1 - 5)
    ⟨ha1, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨hc1, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by convert q12 using 1; ring) (by convert q23 using 1; ring) (by convert q34 using 1; ring)
  by_contra! hy
  rcases le_or_gt q.1 12 with hx | hx
  · have hdx : -4 ≤ q.1 - b11.1 ∧ q.1 - b11.1 ≤ 4 :=
      ⟨by linarith [hq.1, dm.2.2.1.2.2.1], by linarith [hx, dm.2.2.1.2.1]⟩
    have hdy : 0 ≤ q.2 - b11.2 ∧ q.2 - b11.2 ≤ 41 / 10 :=
      ⟨by linarith [hq.2.2.1, hb1'], by linarith [hy, dm.2.1.2.1]⟩
    nlinarith only [hqb11, hdx.1, hdx.2, hdy.1, hdy.2]
  · have hdx : -3 ≤ q.1 - b21.1 ∧ q.1 - b21.1 ≤ 1 :=
      ⟨by linarith [hx, hd0'], by linarith [hq.2.1, dm.2.2.1.2.2.2.2.2]⟩
    have hdy : 0 ≤ q.2 - b21.2 ∧ q.2 - b21.2 ≤ 23 / 5 :=
      ⟨by linarith [hq.2.2.1, hd1'], by linarith [hy, dm.2.1.2.2.2]⟩
    nlinarith only [hqb21, hdx.1, hdx.2, hdy.1, hdy.2]

end PackingResearch.Twelve

import PackingResearch.TwelveStripHand

namespace PackingResearch.Twelve.BottomGrid

open StripResearch (secant_upper)

/-- The nine entries are in bottom-to-top row order, and left-to-right column order.
The codes 0 and 1 are empty and single cells. The codes 2 and 3 give the two diagonals. -/
abbrev Pattern := Fin 9 → Fin 4

structure CornerBox where
  xLo : ℕ
  xHi : ℕ
  yLo : ℕ
  yHi : ℕ
  deriving DecidableEq

/-- A double cell lists the left point before the right point. -/
def cellBoxes (c : Fin 9) (kind : Fin 4) : List CornerBox :=
  let a := 5 * (c.val % 3)
  let b := 5 * (c.val / 3)
  match kind.val with
  | 0 => []
  | 1 => [⟨a, a+5, b, b+5⟩]
  | 2 => [⟨a, a+2, b, b+2⟩, ⟨a+3, a+5, b+3, b+5⟩]
  | _ => [⟨a, a+2, b+3, b+5⟩, ⟨a+3, a+5, b, b+2⟩]

def boxes (p : Pattern) : List CornerBox :=
  (List.finRange 9).flatMap fun c => cellBoxes c (p c)

def pointBox (p : Pattern) (i : Fin 12) : CornerBox :=
  (boxes p)[i.val]?.getD ⟨0, 0, 0, 0⟩

def CornerBox.Contains (k : CornerBox) (x y : ℝ) : Prop :=
  (k.xLo : ℝ) ≤ x ∧ x ≤ (k.xHi : ℝ) ∧ (k.yLo : ℝ) ≤ y ∧ y ≤ (k.yHi : ℝ)

/-- Closed corner-box membership for twelve labelled points. -/
def Fits (p : Pattern) (x y : Fin 12 → ℝ) : Prop :=
  ∀ i, (pointBox p i).Contains (x i) (y i)

def SeparatedAt (s : ℝ) (x y : Fin 12 → ℝ) : Prop :=
  ∀ i j, i ≠ j → 34 * s ^ 2 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2

theorem sq_of_bounds {a b : ℝ} (lo : -b ≤ a) (hi : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ b + a by linarith)]

theorem directed_gap {s u v a b : ℝ}
    (sep : 34 * s ^ 2 ≤ u ^ 2 + v ^ 2) (reverse : -a ≤ u)
    (lo : -b ≤ v) (hi : v ≤ b) (excludes : a ^ 2 + b ^ 2 < 34 * s ^ 2) : a < u := by
  by_contra! upper
  linarith only [sep, sq_of_bounds reverse upper, sq_of_bounds lo hi, excludes]

theorem box_conflict {s u v a b : ℝ}
    (sep : 34 * s ^ 2 ≤ u ^ 2 + v ^ 2) (lx : -a ≤ u) (ux : u ≤ a)
    (ly : -b ≤ v) (uy : v ≤ b) (excludes : a ^ 2 + b ^ 2 < 34 * s ^ 2) : False := by
  linarith only [sep, sq_of_bounds lx ux, sq_of_bounds ly uy, excludes]

theorem scaled_secant {s u v a b c d : ℝ}
    (sep : 34 * s ^ 2 ≤ u ^ 2 + v ^ 2) (lx : a ≤ u) (ux : u ≤ b)
    (ly : c ≤ v) (uy : v ≤ d) : 34 * s ^ 2 + a * b + c * d ≤ (a + b) * u + (c + d) * v := by
  linarith only [sep, secant_upper lx ux, secant_upper ly uy]

theorem scale_sep (q : ℝ) {x y : Fin 12 → ℝ} (h : SeparatedAt 1 x y) :
    SeparatedAt q (fun i => q * x i) (fun i => q * y i) := by
  intro i j hij
  have hp := h i j hij
  have hs : 0 ≤ q ^ 2 * ((x j - x i) ^ 2 + (y j - y i) ^ 2 - 34) :=
    mul_nonneg (sq_nonneg q) (by linarith only [hp])
  nlinarith only [hs]

private theorem cellBox_high {c : Fin 9} {k : Fin 4} {b : CornerBox}
    (hb : b ∈ cellBoxes c k) : b.xHi ≤ 15 ∧ b.yHi ≤ 15 := by
  fin_cases k
  · simp [cellBoxes] at hb
  · simp [cellBoxes] at hb
    subst b
    have hc := c.isLt
    dsimp
    omega
  · simp [cellBoxes] at hb
    rcases hb with rfl | rfl <;> dsimp
    all_goals have hc := c.isLt; omega
  · simp [cellBoxes] at hb
    rcases hb with rfl | rfl <;> dsimp
    all_goals have hc := c.isLt; omega

theorem fits_walls {p : Pattern} {x y : Fin 12 → ℝ} (fit : Fits p x y) :
    ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15 := by
  intro i
  have hh : (pointBox p i).xHi ≤ 15 ∧ (pointBox p i).yHi ≤ 15 := by
    unfold pointBox
    cases h : (boxes p)[i.val]? with
    | none => decide
    | some b =>
      have hmem := List.mem_of_getElem? h
      obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hmem
      exact cellBox_high hc
  obtain ⟨hx, hx', hy, hy'⟩ := fit i
  exact ⟨(Nat.cast_nonneg _).trans hx, hx'.trans (by exact_mod_cast hh.1),
    (Nat.cast_nonneg _).trans hy, hy'.trans (by exact_mod_cast hh.2)⟩

theorem strip_of_embedding {z : Fin 12 → ℝ} (e : Fin 12 ↪ Fin 12)
    (h : HasSixInStrip (fun i => z (e i))) : HasSixInStrip z := by
  obtain ⟨S, a, hc, inBand⟩ := h
  refine ⟨S.map e, a, by simpa only [Finset.card_map] using hc, ?_⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact inBand j hj

theorem strip_of_flip {z : Fin 12 → ℝ} (h : HasSixInStrip (fun i => 15 - z i)) : HasSixInStrip z := by
  obtain ⟨S, a, hc, inBand⟩ := h
  refine ⟨S, 15 - a - 5 - 1/6000, hc, ?_⟩
  intro i hi
  obtain ⟨lo, up⟩ := inBand i hi
  constructor <;> linarith only [lo, up]

end PackingResearch.Twelve.BottomGrid

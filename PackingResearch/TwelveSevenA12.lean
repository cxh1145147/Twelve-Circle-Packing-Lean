import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

def sevenA1 : Pattern := ![1, 1, 2, 1, 2, 1, 2, 1, 1]
def sevenA2 : Pattern := ![1, 1, 2, 1, 2, 1, 3, 1, 1]

private abbrev InBox (a b c d : ℕ) (u v : ℝ) :=
  (CornerBox.mk a b c d).Contains u v

private theorem gap_of_sq {u v f m : ℝ} (dist : 34 ≤ u^2 + v^2)
    (hu : 0 ≤ u) (lo : -m ≤ v) (hi : v ≤ m) (hf : f^2 + m^2 ≤ 34) : f ≤ u := by
  by_contra! h
  nlinarith only [dist, sq_of_bounds lo hi, hf,
    mul_pos (sub_pos.mpr h) (show 0 < f + u by linarith)]

private theorem double_span {h k : ℝ} (dist : 34 ≤ h^2 + k^2)
    (hh : 3 ≤ h) (hh' : h ≤ 5) (hk : 3 ≤ k) (hk' : k ≤ 5) : 8 ≤ h + k := by
  linarith only [dist, StripResearch.secant_upper hh hh', StripResearch.secant_upper hk hk']

private structure CommonBounds (x y : Fin 12 → ℝ) : Prop where
  x0 : x 0 < 5/2
  x4 : x 4 < 5/2
  x1 : x 1 < 11/2
  y1 : y 1 < 1/2
  y5 : 29/5 < y 5
  x6 : x 6 < 46/5
  x5 : x 5 < 11/2
  y6 : 19/2 < y 6

/-- Only the bottom two rows enter the common offset bound. -/
private theorem commonBounds {x y : Fin 12 → ℝ} (sep : SeparatedAt 1 x y)
    (b0 : InBox 0 5 0 5 (x 0) (y 0)) (b1 : InBox 5 10 0 5 (x 1) (y 1))
    (b2 : InBox 10 12 0 2 (x 2) (y 2)) (b3 : InBox 13 15 3 5 (x 3) (y 3))
    (b4 : InBox 0 5 5 10 (x 4) (y 4)) (b5 : InBox 5 7 5 7 (x 5) (y 5))
    (b6 : InBox 8 10 8 10 (x 6) (y 6)) (b7 : InBox 10 15 5 10 (x 7) (y 7)) :
    CommonBounds x y := by
  norm_num [InBox, CornerBox.Contains] at b0 b1 b2 b3 b4 b5 b6 b7
  obtain ⟨_, x0h, y0l, y0h⟩ := b0
  obtain ⟨x1l, x1h, y1l, y1h⟩ := b1
  obtain ⟨x2l, x2h, y2l, y2h⟩ := b2
  obtain ⟨x3l, x3h, y3l, y3h⟩ := b3
  obtain ⟨_, x4h, y4l, y4h⟩ := b4
  obtain ⟨x5l, x5h, y5l, y5h⟩ := b5
  obtain ⟨x6l, x6h, y6l, y6h⟩ := b6
  obtain ⟨x7l, x7h, y7l, y7h⟩ := b7
  have dx (i j : Fin 12) (h : i ≠ j) : 34 ≤ (x j-x i)^2 + (y j-y i)^2 := by
    simpa using sep i j h
  have dy (i j : Fin 12) (h : i ≠ j) : 34 ≤ (y j-y i)^2 + (x j-x i)^2 := by
    rw [add_comm]; exact dx i j h
  have g01 : 3 ≤ x 1-x 0 := by
    apply gap_of_sq (dx 0 1 (by decide)) (m := 5) <;> linarith
  have g12 : 3 ≤ x 2-x 1 := by
    apply gap_of_sq (dx 1 2 (by decide)) (m := 5) <;> linarith
  have g23x : 3 ≤ x 3-x 2 := by
    apply gap_of_sq (dx 2 3 (by decide)) (m := 5) <;> linarith
  have g23y : 3 ≤ y 3-y 2 := by
    apply gap_of_sq (dy 2 3 (by decide)) (m := 5) <;> linarith
  have g45 : 3 ≤ x 5-x 4 := by
    apply gap_of_sq (dx 4 5 (by decide)) (m := 5) <;> linarith
  have g56x : 3 ≤ x 6-x 5 := by
    apply gap_of_sq (dx 5 6 (by decide)) (m := 5) <;> linarith
  have g56y : 3 ≤ y 6-y 5 := by
    apply gap_of_sq (dy 5 6 (by decide)) (m := 5) <;> linarith
  have g67 : 3 ≤ x 7-x 6 := by
    apply gap_of_sq (dx 6 7 (by decide)) (m := 5) <;> linarith
  have g15 : 3 ≤ y 5-y 1 := by
    apply gap_of_sq (dy 1 5 (by decide)) (m := 5) <;> linarith
  have g37 : 3 ≤ y 7-y 3 := by
    apply gap_of_sq (dy 3 7 (by decide)) (m := 5) <;> linarith
  have span23 := double_span (dx 2 3 (by decide)) g23x (by linarith) g23y (by linarith)
  have span56 := double_span (dx 5 6 (by decide)) g56x (by linarith) g56y (by linarith)
  let M := max (max (max (x 1-5) (10-y 7)) (max (y 2) (15-x 3)))
               (max (max (y 1) (15-x 7)) (max (x 5-5) (10-y 6)))
  have upper : M ≤ 4 := by
    simp only [M, max_le_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have cover : M ≤ M := le_rfl
  conv_lhs at cover => unfold M
  simp only [max_le_iff] at cover
  obtain ⟨⟨⟨m1, m7⟩, m2, m3⟩, ⟨n1, n7⟩, n5, n6⟩ := cover
  have nonneg : 0 ≤ M := by linarith only [m2, y2l]
  let F := Real.sqrt (34-M^2)
  have fsq : F^2 = 34-M^2 := Real.sq_sqrt (by
    linarith only [sq_of_bounds (show -(4:ℝ) ≤ M by linarith) upper])
  have f12 : F ≤ x 2-x 1 := by
    apply gap_of_sq (dx 1 2 (by decide)) (m := M) <;> linarith only [g12, m2, n1, y1l, y2l, fsq]
  have f37 : F ≤ y 7-y 3 := by
    apply gap_of_sq (dy 3 7 (by decide)) (m := M) <;> linarith only [g37, m3, n7, x3h, x7h, fsq]
  have f15 : F ≤ y 5-y 1 := by
    apply gap_of_sq (dy 1 5 (by decide)) (m := M) <;> linarith only [g15, m1, n5, x1l, x5l, fsq]
  have f67 : F ≤ x 7-x 6 := by
    apply gap_of_sq (dx 6 7 (by decide)) (m := M) <;> linarith only [g67, m7, n6, y6h, y7h, fsq]
  have sum23 : (x 1-5) + (10-y 7) + y 2 + (15-x 3) ≤ 12-2*F := by
    linarith only [span23, f12, f37]
  have sum56 : y 1 + (15-x 7) + (x 5-5) + (10-y 6) ≤ 12-2*F := by
    linarith only [span56, f15, f67]
  have tight : M ≤ 12-2*F := by
    simp only [M, max_le_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith only [sum23, sum56, x1l, y7h, y2l, x3h, y1l, x7h, x5l, y6h]
  have fpos : 0 ≤ F := Real.sqrt_nonneg _
  have q : 0 ≤ 5*M^2-24*M+8 := by
    nlinarith only [fsq, sq_of_bounds (a := 2*F) (b := 12-M) (by linarith) (by linarith)]
  have small : M < 1/2 := by
    by_contra! low
    nlinarith only [q, upper, mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr upper), low]
  have large : 29/5 < F := by
    by_contra! low
    linarith only [fsq, sq_of_bounds (show -(1/2:ℝ) ≤ M by linarith) small.le,
      sq_of_bounds (show -(29/5:ℝ) ≤ F by linarith) low]
  constructor <;> linarith only [small, large, m1, n1, n5, n6, g01, g45, f15, f67, y1l, x7h]

theorem sevenA1_impossible (x y : Fin 12 → ℝ) (fit : Fits sevenA1 x y)
    (sep : SeparatedAt 1 x y) : False := by
  obtain ⟨x0, x4, x1, y1, _, _, _, _⟩ := commonBounds sep
    (fit 0) (fit 1) (fit 2) (fit 3) (fit 4) (fit 5) (fit 6) (fit 7)
  have b8 : InBox 0 2 10 12 (x 8) (y 8) := fit 8
  have b0 : InBox 0 5 0 5 (x 0) (y 0) := fit 0
  have b4 : InBox 0 5 5 10 (x 4) (y 4) := fit 4
  have b1 : InBox 5 10 0 5 (x 1) (y 1) := fit 1
  norm_num [InBox, CornerBox.Contains] at b0 b1 b4 b8
  obtain ⟨x0l, _, y0l, y0h⟩ := b0
  obtain ⟨x1l, _, y1l, _⟩ := b1
  obtain ⟨x4l, _, y4l, y4h⟩ := b4
  obtain ⟨x8l, x8h, y8l, y8h⟩ := b8
  have rise (i j : Fin 12) (h : i ≠ j) (hl : -(5/2:ℝ) ≤ x j-x i)
      (hh : x j-x i ≤ 5/2) (hy : y i ≤ y j) : 21/4 < y j-y i := by
    apply directed_gap (b := 5/2) (by simpa only [add_comm] using sep i j h)
      (by linarith) hl hh (by norm_num)
  have h04 := rise 0 4 (by decide) (by linarith) (by linarith) (by linarith)
  have h48 := rise 4 8 (by decide) (by linarith) (by linarith) (by linarith)
  apply box_conflict (sep 0 1 (by decide)) (a := 11/2) (b := 3/2) <;> linarith

theorem sevenA2_impossible (x y : Fin 12 → ℝ) (fit : Fits sevenA2 x y)
    (sep : SeparatedAt 1 x y) : False := by
  obtain ⟨_, _, _, _, y5, x6, x5, y6⟩ := commonBounds sep
    (fit 0) (fit 1) (fit 2) (fit 3) (fit 4) (fit 5) (fit 6) (fit 7)
  have b8 : InBox 0 2 13 15 (x 8) (y 8) := fit 8
  have b9 : InBox 3 5 10 12 (x 9) (y 9) := fit 9
  have b5 : InBox 5 7 5 7 (x 5) (y 5) := fit 5
  have b6 : InBox 8 10 8 10 (x 6) (y 6) := fit 6
  norm_num [InBox, CornerBox.Contains] at b5 b6 b8 b9
  obtain ⟨x5l, _, _, y5h⟩ := b5
  obtain ⟨x6l, _, _, y6h⟩ := b6
  obtain ⟨x8l, x8h, y8l, y8h⟩ := b8
  obtain ⟨x9l, x9h, y9l, y9h⟩ := b9
  have g59 : 26/5 < y 9-y 5 := by
    apply directed_gap (b := 5/2) (by simpa only [add_comm] using sep 5 9 (by decide : (5 : Fin 12) ≠ 9)) <;> linarith
  have g96 : 26/5 < x 6-x 9 := by
    apply directed_gap (b := 5/2) (sep 9 6 (by decide)) <;> linarith
  apply box_conflict (sep 8 9 (by decide)) (a := 4) (b := 4) <;> linarith

end PackingResearch.Twelve.BottomGrid

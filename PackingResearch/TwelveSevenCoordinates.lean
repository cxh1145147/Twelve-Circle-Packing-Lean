import PackingResearch.TwelveSevenBounds

namespace PackingResearch.Twelve.BottomGrid

open SevenBounds

def sevenA3 : Pattern := ![1, 1, 2, 1, 3, 1, 2, 1, 1]
def sevenA4 : Pattern := ![1, 1, 3, 1, 2, 1, 3, 1, 1]
def sevenB1 : Pattern := ![1, 1, 2, 2, 1, 1, 1, 3, 1]

private def pointOf (k : I) : Point := ⟨k.val / 2, by omega⟩

/-- Real coordinates in LP order `x₀, y₀, …`, in units of 1/120000. -/
def scaledZ (x y : Point → ℝ) (k : I) : ℝ :=
  120000 * (if k.val % 2 = 0 then x (pointOf k) else y (pointOf k))

@[simp] theorem scaledZ_xi (x y : Point → ℝ) (i : Point) :
    scaledZ x y (xi i) = 120000 * x i := by
  have h : pointOf (xi i) = i := Fin.ext (by change 2 * i.val / 2 = i.val; omega)
  simp only [scaledZ, h]
  simp [xi]

@[simp] theorem scaledZ_yi (x y : Point → ℝ) (i : Point) :
    scaledZ x y (yi i) = 120000 * y i := by
  have h : pointOf (yi i) = i := Fin.ext (by change (2 * i.val + 1) / 2 = i.val; omega)
  simp only [scaledZ, h]
  simp [yi, Nat.add_mod]

variable {x y : Point → ℝ}

theorem scaledZ_apart (sep : SeparatedAt 1 x y) : apart (scaledZ x y) := by
  intro i j hij
  simp only [scaledZ_xi, scaledZ_yi]
  have h := scale_sep 120000 sep i j hij
  norm_num at h
  exact h

private def scaledSpan (p : Pattern) (k : I) : Span :=
  let b := pointBox p (pointOf k)
  if k.val % 2 = 0 then (120000 * (b.xLo : Int), 120000 * (b.xHi : Int))
  else (120000 * (b.yLo : Int), 120000 * (b.yHi : Int))

private theorem atCoord_ofFn (s : I → Span) (k : I) : atCoord (List.ofFn s) k = s k := by
  simp only [atCoord, List.getD, List.getElem?_ofFn, dif_pos k.isLt, Option.getD_some]

private theorem scaledSpan_inside {p : Pattern} (fit : Fits p x y) (k : I) :
    inside (scaledSpan p k) (scaledZ x y k) := by
  obtain ⟨xl, xu, yl, yu⟩ := fit (pointOf k)
  by_cases hk : k.val % 2 = 0 <;> simp [inside, scaledSpan, scaledZ, hk]
  · exact ⟨xl, xu⟩
  · exact ⟨yl, yu⟩

/-- Intersect one scaled coordinate interval with the indicated closed half-line. -/
private def splitBox (p : Pattern) (k : I) (cut : Int) (upper : Bool) : Box :=
  List.ofFn fun j =>
    let s := scaledSpan p j
    if j ≠ k then s else if upper then (s.1, min s.2 cut) else (max s.1 cut, s.2)

private theorem splitBox_encl {p : Pattern} (fit : Fits p x y) (k : I) (cut : Int) (upper : Bool)
    (hcut : if upper then scaledZ x y k ≤ cut else (cut : ℝ) ≤ scaledZ x y k) :
    encl (splitBox p k cut upper) (scaledZ x y) := by
  intro j
  have h := scaledSpan_inside fit j
  simp only [splitBox, atCoord_ofFn]
  by_cases hj : j = k
  · subst j
    cases upper <;> simp_all [inside]
  · simpa only [if_pos hj] using h

def boxA3L : Box := splitBox sevenA3 (xi 4) 180000 true
def boxA3R : Box := splitBox sevenA3 (xi 4) 180000 false
def boxA4L : Box := splitBox sevenA4 (xi 1) 840000 true
def boxA4R : Box := splitBox sevenA4 (xi 1) 840000 false
def boxB1 : Box := List.ofFn (scaledSpan sevenB1)

theorem boxA3L_encl (fit : Fits sevenA3 x y) (h : x 4 ≤ 3/2) : encl boxA3L (scaledZ x y) := by
  apply splitBox_encl fit
  simp only [if_true, scaledZ_xi, Int.cast_ofNat]
  linarith only [h]

theorem boxA3R_encl (fit : Fits sevenA3 x y) (h : 3/2 ≤ x 4) : encl boxA3R (scaledZ x y) := by
  apply splitBox_encl fit
  simp only [Bool.false_eq_true, if_false, scaledZ_xi, Int.cast_ofNat]
  linarith only [h]

theorem boxA4L_encl (fit : Fits sevenA4 x y) (h : x 1 ≤ 7) : encl boxA4L (scaledZ x y) := by
  apply splitBox_encl fit
  simp only [if_true, scaledZ_xi, Int.cast_ofNat]
  linarith only [h]

theorem boxA4R_encl (fit : Fits sevenA4 x y) (h : 7 ≤ x 1) : encl boxA4R (scaledZ x y) := by
  apply splitBox_encl fit
  simp only [Bool.false_eq_true, if_false, scaledZ_xi, Int.cast_ofNat]
  linarith only [h]

theorem boxB1_encl (fit : Fits sevenB1 x y) : encl boxB1 (scaledZ x y) := by
  intro k
  simpa only [boxB1, atCoord_ofFn] using scaledSpan_inside fit k

private theorem scaledZ_le_of_encl {box : Box} (hb : encl box (scaledZ x y)) (k : I)
    (hi : (atCoord box k).2 ≤ 600020) : scaledZ x y k ≤ 600020 :=
  (hb k).2.trans (by exact_mod_cast hi)

theorem x_le_of_encl {box : Box} (hb : encl box (scaledZ x y)) (i : Point)
    (hi : (atCoord box (xi i)).2 ≤ 600020) : x i ≤ 5 + 1/6000 := by
  have h := scaledZ_le_of_encl hb (xi i) hi
  rw [scaledZ_xi] at h
  linarith only [h]

theorem y_le_of_encl {box : Box} (hb : encl box (scaledZ x y)) (i : Point)
    (hi : (atCoord box (yi i)).2 ≤ 600020) : y i ≤ 5 + 1/6000 := by
  have h := scaledZ_le_of_encl hb (yi i) hi
  rw [scaledZ_yi] at h
  linarith only [h]

end PackingResearch.Twelve.BottomGrid

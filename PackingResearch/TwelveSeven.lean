import PackingResearch.TwelveSevenA12
import PackingResearch.TwelveSevenB23
import PackingResearch.TwelveSevenCoordinates
import PackingResearch.TwelveSevenRigidity
import PackingResearch.TwelveSevenA3LBounds
import PackingResearch.TwelveSevenA3RBounds
import PackingResearch.TwelveSevenA4LBounds
import PackingResearch.TwelveSevenA4RBounds
import PackingResearch.TwelveSevenB1Bounds

/-! Six-point strips for all seven outstanding nonempty-grid representatives.
The two splits are closed on both sides and use the original point labels. -/
namespace PackingResearch.Twelve.BottomGrid

open SevenBounds

abbrev UpperOn (z : Fin 12 → ℝ) (S : Finset (Fin 12)) := ∀ i ∈ S, z i ≤ 5 + 1/6000
abbrev LowerFiveBand (z : Fin 12 → ℝ) (S : Finset (Fin 12)) := ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ 5
abbrev leftSix : Finset (Fin 12) := {0,1,4,5,8,9}
abbrev bottomSixA3 : Finset (Fin 12) := {0,1,2,3,4,6}
abbrev bottomSixA4 : Finset (Fin 12) := {0,1,2,3,4,5}

private theorem x_upper {b x y} {S : Finset (Fin 12)} (hb : encl b (scaledZ x y))
    (check : ∀ i ∈ S, (atCoord b (xi i)).2 ≤ 600020) : UpperOn x S :=
  fun i hi => x_le_of_encl hb i (check i hi)

private theorem y_upper {b x y} {S : Finset (Fin 12)} (hb : encl b (scaledZ x y))
    (check : ∀ i ∈ S, (atCoord b (yi i)).2 ≤ 600020) : UpperOn y S :=
  fun i hi => y_le_of_encl hb i (check i hi)

private theorem exact_x_band {p x y S} (fit : Fits p x y) (sep : SeparatedAt 1 x y)
    (card : S.card = 6) (upper : UpperOn x S) : LowerFiveBand x S := by
  have h := seven_exact_strip_at_int (a := 0) (fits_walls fit) sep card
  simp only [Int.cast_zero, zero_add] at h
  exact h fun i hi => ⟨(fits_walls fit i).1, upper i hi⟩

private theorem exact_y_band {p x y S} (fit : Fits p x y) (sep : SeparatedAt 1 x y)
    (card : S.card = 6) (upper : UpperOn y S) : LowerFiveBand y S := by
  have walls (i) : 0 ≤ y i ∧ y i ≤ 15 ∧ 0 ≤ x i ∧ x i ≤ 15 := by
    obtain ⟨a,b,c,d⟩ := fits_walls fit i; exact ⟨c,d,a,b⟩
  have sep' : SeparatedAt 1 y x := fun i j h => by simpa only [add_comm] using sep i j h
  have h := seven_exact_strip_at_int (a := 0) walls sep' card
  simp only [Int.cast_zero, zero_add] at h
  exact h fun i hi => ⟨(walls i).1, upper i hi⟩

private theorem strip_of_lower_band {z S} (card : S.card = 6) (band : LowerFiveBand z S) : HasSixInStrip z := by
  refine ⟨S, 0, card, ?_⟩
  intro i hi; obtain ⟨lo,hh⟩ := band i hi
  exact ⟨lo, by linarith only [hh]⟩

theorem sevenA3_bands (x y : Fin 12 → ℝ) (fit : Fits sevenA3 x y) (sep : SeparatedAt 1 x y) :
    (x 4 ≤ 3/2 → LowerFiveBand x leftSix) ∧ (3/2 ≤ x 4 → LowerFiveBand y bottomSixA3) := by
  constructor <;> intro h
  · have hb := A3L.locate (by exact boxA3L_encl fit h) (scaledZ_apart sep)
    exact exact_x_band fit sep (by decide) (x_upper hb (by decide))
  · have hb := A3R.locate (by exact boxA3R_encl fit h) (scaledZ_apart sep)
    exact exact_y_band fit sep (by decide) (y_upper hb (by decide))

theorem sevenA3_force_strip (x y : Fin 12 → ℝ) (fit : Fits sevenA3 x y)
    (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  obtain ⟨left,right⟩ := sevenA3_bands x y fit sep
  rcases le_total (x 4) (3/2) with h|h
  · exact Or.inl (strip_of_lower_band (by decide) (left h))
  · exact Or.inr (strip_of_lower_band (by decide) (right h))

theorem sevenA4_bands (x y : Fin 12 → ℝ) (fit : Fits sevenA4 x y) (sep : SeparatedAt 1 x y) :
    (x 1 ≤ 7 → LowerFiveBand x leftSix) ∧ (7 ≤ x 1 → LowerFiveBand y bottomSixA4) := by
  constructor <;> intro h
  · have hb := A4L.locate (by exact boxA4L_encl fit h) (scaledZ_apart sep)
    exact exact_x_band fit sep (by decide) (x_upper hb (by decide))
  · have hb := A4R.locate (by exact boxA4R_encl fit h) (scaledZ_apart sep)
    exact exact_y_band fit sep (by decide) (y_upper hb (by decide))

theorem sevenA4_force_strip (x y : Fin 12 → ℝ) (fit : Fits sevenA4 x y)
    (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  obtain ⟨left,right⟩ := sevenA4_bands x y fit sep
  rcases le_total (x 1) 7 with h|h
  · exact Or.inl (strip_of_lower_band (by decide) (left h))
  · exact Or.inr (strip_of_lower_band (by decide) (right h))

theorem sevenB1_band (x y : Fin 12 → ℝ) (fit : Fits sevenB1 x y) (sep : SeparatedAt 1 x y) :
    LowerFiveBand x leftSix := by
  have hb := B1.locate (by exact boxB1_encl fit) (scaledZ_apart sep)
  exact exact_x_band fit sep (by decide) (x_upper hb (by decide))

theorem sevenB1_force_strip (x y : Fin 12 → ℝ) (fit : Fits sevenB1 x y)
    (sep : SeparatedAt 1 x y) : HasSixInStrip x :=
  strip_of_lower_band (by decide) (sevenB1_band x y fit sep)

def sevenRepresentatives : List Pattern :=
  [sevenA1, sevenA2, sevenA3, sevenA4, sevenB1, sevenB2, sevenB3]

/-- Ready for the nonempty-grid coverage step; the pattern is in bottom-to-top order. -/
theorem seven_representatives_force_strip {p : Pattern} (hp : p ∈ sevenRepresentatives)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  simp only [sevenRepresentatives,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (sevenA1_impossible x y fit sep).elim
  · exact (sevenA2_impossible x y fit sep).elim
  · exact sevenA3_force_strip x y fit sep
  · exact sevenA4_force_strip x y fit sep
  · exact Or.inl (sevenB1_force_strip x y fit sep)
  · exact (sevenB2_impossible x y fit sep).elim
  · exact Or.inr (sevenB3_strip x y fit sep)

theorem five_of_strip_alternative {p : Pattern} {x y : Fin 12 → ℝ} (fit : Fits p x y)
    (sep : SeparatedAt 1 x y) (h : HasSixInStrip x ∨ HasSixInStrip y) :
    HasSixInFive x ∨ HasSixInFive y := by
  have walls := fits_walls fit
  rcases h with hx|hy
  · exact Or.inl (seven_exact_strip walls sep hx)
  · apply Or.inr (seven_exact_strip (x := y) (y := x) _ _ hy)
    · intro i; obtain ⟨a,b,c,d⟩ := walls i; exact ⟨c,d,a,b⟩
    · intro i j hne; simpa only [add_comm] using sep i j hne

/-- The same six points lie in a closed strip of width five, without the localization slack. -/
theorem seven_representatives_force_five {p : Pattern} (hp : p ∈ sevenRepresentatives)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInFive x ∨ HasSixInFive y :=
  five_of_strip_alternative fit sep (seven_representatives_force_strip hp x y fit sep)

end PackingResearch.Twelve.BottomGrid

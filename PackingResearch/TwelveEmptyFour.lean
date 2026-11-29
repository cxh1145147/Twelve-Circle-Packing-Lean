import PackingResearch.TwelveEmptyClassification
import PackingResearch.TwelveEmptyAdapters
import PackingResearch.TwelveEmptyMotions

namespace PackingResearch.Twelve.BottomGrid

open EmptyGrid SevenSymmetry

private theorem corner_forces (a b c d : Bool) : Forces (oriented 6 a b c d) :=
  fun _ _ fit sep => (corner_empty_adapter a b c d fit sep).elim

private theorem edge_forces (a b c d : Bool) : Forces (oriented 7 a b c d) :=
  fun _ _ fit sep => Or.inl (edge_empty_adapter a b c d fit sep)

/-- Four in each band, with at least one vacancy: all nine locations and all diagonals. -/
theorem empty_four_force_strip {p : Pattern} (shape : FourGridShape p) (empty : ∃ e, p e = 0)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  obtain ⟨e,he⟩ := empty
  obtain ⟨a,b,c,d,rfl⟩ := oriented_of_empty shape he
  suffices h : Forces (oriented e a b c d) from h x y fit sep
  fin_cases e
  · exact transport (moveVacancy0 a b c d) (corner_forces _ _ _ _)
  · exact transport (moveVacancy1 a b c d) (edge_forces _ _ _ _)
  · exact transport (moveVacancy2 a b c d) (corner_forces _ _ _ _)
  · exact transport (moveVacancy3 a b c d) (edge_forces _ _ _ _)
  · exact fun _ _ f s => center_empty_adapter a b c d f s
  · exact transport (moveVacancy5 a b c d) (edge_forces _ _ _ _)
  · exact corner_forces a b c d
  · exact edge_forces a b c d
  · exact transport (moveVacancy8 a b c d) (corner_forces _ _ _ _)

end PackingResearch.Twelve.BottomGrid

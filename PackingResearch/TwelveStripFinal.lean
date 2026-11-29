import PackingResearch.TwelveEmptyFour
import PackingResearch.TwelveSevenNonempty

namespace PackingResearch.Twelve.StripResearch

open BottomGrid

/-- Every separated closed twelve-point configuration has an axial six-point strip. -/
theorem closed_strip_claim_hand : ClosedStripClaim := by
  apply four_grid_reduction
  intro p x y shape fit sep
  by_cases h : ∀ c, p c ≠ 0
  · exact nonempty_four_force_strip ⟨h, shape.rows, shape.columns⟩ x y fit sep
  · push_neg at h
    exact empty_four_force_strip shape h x y fit sep

theorem twelve_optimal_from_hand : PackingResearch.IsOptimal 12 PackingResearch.Twelve.radius :=
  optimal_from_closed closed_strip_claim_hand

theorem twelve_unique_from_hand (x y : Fin 12 → ℝ)
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j - x i)^2 + (y j - y i)^2) :
    IsDiamond x y ∨ IsDiamond y x :=
  unique_from_closed closed_strip_claim_hand x y walls pairs

end PackingResearch.Twelve.StripResearch

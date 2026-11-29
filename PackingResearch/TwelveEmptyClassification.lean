import PackingResearch.TwelveEmptyPatterns
import PackingResearch.TwelveEmptyPopulation

namespace PackingResearch.Twelve.BottomGrid.EmptyGrid

private def descending (p : Pattern) (i : Fin 9) := decide (p i = 3)

private theorem zero_code : ∀ k : Fin 4, min k.val 2 = 0 → k = 0 := by decide
private theorem single_code : ∀ k : Fin 4, min k.val 2 = 1 → k = 1 := by decide
private theorem double_code : ∀ k : Fin 4, min k.val 2 = 2 → k = diagonal (decide (k = 3)) := by decide

theorem oriented_of_empty {p : Pattern} (shape : FourGridShape p) {e : Fin 9} (he : p e = 0) :
    ∃ a b c d, p = oriented e a b c d := by
  have pop := congrFun (population_of_empty shape he)
  fin_cases e
  · refine ⟨descending p 1, descending p 2, descending p 3, descending p 6, ?_⟩
    funext i
    fin_cases i <;> first | exact zero_code _ (pop _) | exact single_code _ (pop _) | exact double_code _ (pop _)
  · refine ⟨descending p 0, descending p 2, descending p 4, descending p 7, ?_⟩
    funext i
    fin_cases i <;> first | exact zero_code _ (pop _) | exact single_code _ (pop _) | exact double_code _ (pop _)
  · refine ⟨descending p 0, descending p 1, descending p 5, descending p 8, ?_⟩
    funext i
    fin_cases i <;> first | exact zero_code _ (pop _) | exact single_code _ (pop _) | exact double_code _ (pop _)
  · refine ⟨descending p 0, descending p 4, descending p 5, descending p 6, ?_⟩
    funext i
    fin_cases i <;> first | exact zero_code _ (pop _) | exact single_code _ (pop _) | exact double_code _ (pop _)
  · refine ⟨descending p 1, descending p 3, descending p 5, descending p 7, ?_⟩
    funext i
    fin_cases i <;> first | exact zero_code _ (pop _) | exact single_code _ (pop _) | exact double_code _ (pop _)
  · refine ⟨descending p 2, descending p 3, descending p 4, descending p 8, ?_⟩
    funext i
    fin_cases i <;> first | exact zero_code _ (pop _) | exact single_code _ (pop _) | exact double_code _ (pop _)
  · refine ⟨descending p 0, descending p 3, descending p 7, descending p 8, ?_⟩
    funext i
    fin_cases i <;> first | exact zero_code _ (pop _) | exact single_code _ (pop _) | exact double_code _ (pop _)
  · refine ⟨descending p 1, descending p 4, descending p 6, descending p 8, ?_⟩
    funext i
    fin_cases i <;> first | exact zero_code _ (pop _) | exact single_code _ (pop _) | exact double_code _ (pop _)
  · refine ⟨descending p 2, descending p 5, descending p 6, descending p 7, ?_⟩
    funext i
    fin_cases i <;> first | exact zero_code _ (pop _) | exact single_code _ (pop _) | exact double_code _ (pop _)

end PackingResearch.Twelve.BottomGrid.EmptyGrid

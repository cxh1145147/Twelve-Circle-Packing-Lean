import PackingResearch.SevenBatchCatalog

namespace PackingResearch.Twelve.BottomGrid.SevenSymmetry

theorem checkedA1 : ∀ t ∈ rowA1, Matches t.2 (digits t.1) (sevenA1) := by
  decide +kernel

end PackingResearch.Twelve.BottomGrid.SevenSymmetry

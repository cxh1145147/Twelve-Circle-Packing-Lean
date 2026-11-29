import PackingResearch.SevenBatchCatalog

namespace PackingResearch.Twelve.BottomGrid.SevenSymmetry

theorem checkedA2 : ∀ t ∈ rowA2, Matches t.2 (digits t.1) (sevenA2) := by
  decide +kernel

end PackingResearch.Twelve.BottomGrid.SevenSymmetry

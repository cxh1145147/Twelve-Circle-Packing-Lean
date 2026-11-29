import PackingResearch.SevenBatchCatalog

namespace PackingResearch.Twelve.BottomGrid.SevenSymmetry

theorem checkedA4 : ∀ t ∈ rowA4, Matches t.2 (digits t.1) (sevenA4) := by
  decide +kernel

end PackingResearch.Twelve.BottomGrid.SevenSymmetry

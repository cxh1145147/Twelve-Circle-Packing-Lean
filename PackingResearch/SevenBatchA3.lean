import PackingResearch.SevenBatchCatalog

namespace PackingResearch.Twelve.BottomGrid.SevenSymmetry

theorem checkedA3 : ∀ t ∈ rowA3, Matches t.2 (digits t.1) (sevenA3) := by
  decide +kernel

end PackingResearch.Twelve.BottomGrid.SevenSymmetry

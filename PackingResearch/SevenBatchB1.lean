import PackingResearch.SevenBatchCatalog

namespace PackingResearch.Twelve.BottomGrid.SevenSymmetry

theorem checkedB1 : ∀ t ∈ rowB1, Matches t.2 (digits t.1) (sevenB1) := by
  decide +kernel

end PackingResearch.Twelve.BottomGrid.SevenSymmetry

import PackingResearch.SevenBatchCatalog

namespace PackingResearch.Twelve.BottomGrid.SevenSymmetry

theorem checkedB2 : ∀ t ∈ rowB2, Matches t.2 (digits t.1) (sevenB2) := by
  decide +kernel

end PackingResearch.Twelve.BottomGrid.SevenSymmetry

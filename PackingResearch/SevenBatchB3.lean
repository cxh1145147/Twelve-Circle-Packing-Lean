import PackingResearch.SevenBatchCatalog

namespace PackingResearch.Twelve.BottomGrid.SevenSymmetry

theorem checkedB3 : ∀ t ∈ rowB3, Matches t.2 (digits t.1) (sevenB3) := by
  decide +kernel

end PackingResearch.Twelve.BottomGrid.SevenSymmetry

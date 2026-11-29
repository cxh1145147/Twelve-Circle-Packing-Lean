import PackingResearch.SevenBatchGeometry

namespace PackingResearch.Twelve.BottomGrid.SevenSymmetry

theorem collisions_checked : ∀ t ∈ collisions, t.2.1 ≠ t.2.2 ∧
    Close (pointBox (digits t.1) t.2.1) (pointBox (digits t.1) t.2.2) := by decide +kernel


end PackingResearch.Twelve.BottomGrid.SevenSymmetry

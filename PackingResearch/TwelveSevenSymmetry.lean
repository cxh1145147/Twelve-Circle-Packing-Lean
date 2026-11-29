import PackingResearch.SevenBatchGeometry
import PackingResearch.SevenBatchCoverage
import PackingResearch.SevenBatchCollisions
import PackingResearch.SevenBatchA1
import PackingResearch.SevenBatchA2
import PackingResearch.SevenBatchA3
import PackingResearch.SevenBatchA4
import PackingResearch.SevenBatchB1
import PackingResearch.SevenBatchB2
import PackingResearch.SevenBatchB3
import PackingResearch.SevenBatchEighth

namespace PackingResearch.Twelve.BottomGrid.SevenSymmetry

theorem force_code {n : ℕ} (hn : n ∈ allNums) : Forces (digits n) := by
  simp only [allNums, List.mem_append, or_assoc] at hn
  rcases hn with h | h | h | h | h | h | h | h | h
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact conflict (collisions_checked t ht).1 (collisions_checked t ht).2
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact transport (checkedA1 t ht) (seven_representatives_force_strip (p := sevenA1) (by simp [sevenRepresentatives]))
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact transport (checkedA2 t ht) (seven_representatives_force_strip (p := sevenA2) (by simp [sevenRepresentatives]))
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact transport (checkedA3 t ht) (seven_representatives_force_strip (p := sevenA3) (by simp [sevenRepresentatives]))
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact transport (checkedA4 t ht) (seven_representatives_force_strip (p := sevenA4) (by simp [sevenRepresentatives]))
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact transport (checkedB1 t ht) (seven_representatives_force_strip (p := sevenB1) (by simp [sevenRepresentatives]))
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact transport (checkedB2 t ht) (seven_representatives_force_strip (p := sevenB2) (by simp [sevenRepresentatives]))
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact transport (checkedB3 t ht) (seven_representatives_force_strip (p := sevenB3) (by simp [sevenRepresentatives]))
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact transport (checkedEighth t ht) eighth

end PackingResearch.Twelve.BottomGrid.SevenSymmetry

namespace PackingResearch.Twelve.BottomGrid
theorem nonempty_four_list_force_strip {p : Pattern} (hp : p ∈ nonemptyFourPatterns)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  obtain ⟨n, hn, rfl⟩ := SevenSymmetry.code_of_pattern hp
  exact SevenSymmetry.force_code hn x y fit sep
end PackingResearch.Twelve.BottomGrid

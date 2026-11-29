import PackingResearch.SevenBatchCatalog

namespace PackingResearch.Twelve.BottomGrid.SevenSymmetry

private def enumNums : List ℕ := [211121112, 211121113, 211131112, 211131113, 211112121, 211112131, 211113121, 211113131, 311121112, 311121113, 311131112, 311131113, 311112121, 311112131, 311113121, 311113131, 121211112, 121211113, 121311112, 121311113, 121112211, 121112311, 121113211, 121113311, 131211112, 131211113, 131311112, 131311113, 131112211, 131112311, 131113211, 131113311, 112211121, 112211131, 112311121, 112311131, 112121211, 112121311, 112131211, 112131311, 113211121, 113211131, 113311121, 113311131, 113121211, 113121311, 113131211, 113131311]

private theorem ordered_eq : nonemptyFourPatterns.map List.ofFn =
    enumNums.map (fun n => List.ofFn (digits n)) := by decide +kernel

private theorem nums_covered : ∀ n ∈ enumNums, n ∈ allNums := by decide +kernel

theorem code_of_pattern {p : Pattern} (hp : p ∈ nonemptyFourPatterns) :
    ∃ n ∈ allNums, digits n = p := by
  have h := List.mem_map_of_mem (f := List.ofFn) hp
  rw [ordered_eq] at h
  obtain ⟨n,hn,he⟩ := List.mem_map.mp h
  exact ⟨n, nums_covered n hn, List.ofFn_injective he⟩

end PackingResearch.Twelve.BottomGrid.SevenSymmetry

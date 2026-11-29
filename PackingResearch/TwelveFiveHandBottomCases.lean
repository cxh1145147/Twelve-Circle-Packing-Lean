import PackingResearch.TwelveFiveHandBottomHandoff
import PackingResearch.TwelveFiveHandBottomGrid01
import PackingResearch.TwelveFiveHandBottomGrid02
import PackingResearch.TwelveFiveHandBottomGrid03
import PackingResearch.TwelveFiveHandBottomGrid04
import PackingResearch.TwelveFiveHandBottomGrid05
import PackingResearch.TwelveFiveHandBottomGrid06
import PackingResearch.TwelveFiveHandBottomGrid07
import PackingResearch.TwelveFiveHandBottomGrid08
import PackingResearch.TwelveFiveHandBottomGrid09
import PackingResearch.TwelveFiveHandBottomGrid10

namespace PackingResearch.Twelve.BottomGrid

private def patternBatches : List (List Pattern) :=
  [gridPatterns01, gridPatterns02, gridPatterns03, gridPatterns04, gridPatterns05,
   gridPatterns06, gridPatterns07, gridPatterns08, gridPatterns09, gridPatterns10]

/-- All 175 representatives outside the original handoff list. -/
def additionalPatterns : List Pattern := patternBatches.flatten

/-- The 195 representatives, with the original handoff cases first. -/
def representativePatterns : List Pattern := handoffPatterns ++ additionalPatterns

theorem additional_bottom_grids_force_strip {p : Pattern} (hp : p ∈ additionalPatterns)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  obtain ⟨batch, hb, hp⟩ := (List.mem_flatten (L := patternBatches)).mp hp
  simp only [patternBatches, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gridPatterns01_forces_strip hp x y fit sep
  · exact gridPatterns02_forces_strip hp x y fit sep
  · exact gridPatterns03_forces_strip hp x y fit sep
  · exact gridPatterns04_forces_strip hp x y fit sep
  · exact gridPatterns05_forces_strip hp x y fit sep
  · exact gridPatterns06_forces_strip hp x y fit sep
  · exact gridPatterns07_forces_strip hp x y fit sep
  · exact gridPatterns08_forces_strip hp x y fit sep
  · exact gridPatterns09_forces_strip hp x y fit sep
  · exact gridPatterns10_forces_strip hp x y fit sep

theorem all_bottom_grid_representatives_force_strip {p : Pattern}
    (hp : p ∈ representativePatterns)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  rcases (List.mem_append (s := handoffPatterns) (t := additionalPatterns)).mp hp with hp | hp
  · exact handoffPatterns_forces_strip hp x y fit sep
  · exact additional_bottom_grids_force_strip hp x y fit sep

theorem additionalPatterns_length : additionalPatterns.length = 175 := by
  simp only [additionalPatterns, patternBatches, List.flatten_cons, List.flatten_nil,
    List.length_append, List.length_nil]
  rfl

theorem representativePatterns_length : representativePatterns.length = 195 := by
  have handoffSize : handoffPatterns.length = 20 := rfl
  rw [representativePatterns, List.length_append, handoffSize, additionalPatterns_length]

end PackingResearch.Twelve.BottomGrid

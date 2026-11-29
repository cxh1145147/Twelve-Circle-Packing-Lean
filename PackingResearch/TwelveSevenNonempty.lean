import PackingResearch.TwelveSevenEnumeration
import PackingResearch.TwelveSevenSymmetry

namespace PackingResearch.Twelve.BottomGrid

/-- The complete nonempty branch: the pattern need not be in canonical orientation. -/
theorem nonempty_four_force_strip {p : Pattern} (shape : NonemptyFour p)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y :=
  nonempty_four_list_force_strip (mem_nonemptyFourPatterns shape) x y fit sep

theorem nonempty_four_force_five {p : Pattern} (shape : NonemptyFour p)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInFive x ∨ HasSixInFive y :=
  five_of_strip_alternative fit sep (nonempty_four_force_strip shape x y fit sep)

end PackingResearch.Twelve.BottomGrid

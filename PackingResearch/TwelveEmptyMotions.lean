import PackingResearch.TwelveEmptyPatterns
import PackingResearch.SevenBatchGeometry

namespace PackingResearch.Twelve.BottomGrid.EmptyGrid

open SevenSymmetry

theorem moveVacancy0 (a b c d : Bool) : Matches .idY
    (oriented 0 a b c d) (oriented 6 (!d) (!c) (!a) (!b)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem moveVacancy1 (a b c d : Bool) : Matches .idY
    (oriented 1 a b c d) (oriented 7 (!d) (!c) (!a) (!b)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem moveVacancy2 (a b c d : Bool) : Matches .idXY
    (oriented 2 a b c d) (oriented 6 d c b a) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem moveVacancy3 (a b c d : Bool) : Matches .swapY
    (oriented 3 a b c d) (oriented 7 (!c) (!b) (!a) (!d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem moveVacancy5 (a b c d : Bool) : Matches .transpose
    (oriented 5 a b c d) (oriented 7 b c a d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem moveVacancy8 (a b c d : Bool) : Matches .idX
    (oriented 8 a b c d) (oriented 6 (!a) (!b) (!d) (!c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel


end PackingResearch.Twelve.BottomGrid.EmptyGrid

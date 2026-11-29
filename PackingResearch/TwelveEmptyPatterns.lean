import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid.EmptyGrid

def diagonal (descending : Bool) : Fin 4 := if descending then 3 else 2

/-- The four diagonal choices are in increasing cell order. -/
def oriented (e : Fin 9) (a b c d : Bool) : Pattern :=
  let A := diagonal a
  let B := diagonal b
  let C := diagonal c
  let D := diagonal d
  match e with
  | 0 => ![0,A,B,C,1,1,D,1,1]
  | 1 => ![A,0,B,1,C,1,1,D,1]
  | 2 => ![A,B,0,1,1,C,1,1,D]
  | 3 => ![A,1,1,0,B,C,D,1,1]
  | 4 => ![1,A,1,B,0,C,1,D,1]
  | 5 => ![1,1,A,B,C,0,1,1,D]
  | 6 => ![A,1,1,B,1,1,0,C,D]
  | 7 => ![1,A,1,1,B,1,C,0,D]
  | 8 => ![1,1,A,1,1,B,C,D,0]

end PackingResearch.Twelve.BottomGrid.EmptyGrid

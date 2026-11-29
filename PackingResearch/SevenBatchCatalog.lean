import PackingResearch.TwelveSeven
import PackingResearch.TwelveSevenEnumeration

namespace PackingResearch.Twelve.BottomGrid.SevenSymmetry

abbrev Forces (p : Pattern) := ∀ (x y : Fin 12 → ℝ), Fits p x y → SeparatedAt 1 x y →
  HasSixInStrip x ∨ HasSixInStrip y

/-- Read the nine decimal digits from bottom left to top right. -/
def digits (n : ℕ) : Pattern := fun c =>
  ⟨(n / 10^(8-c.val) % 10) % 4, Nat.mod_lt _ (by decide)⟩

structure Motion where
  swap : Bool
  flipX : Bool
  flipY : Bool

abbrev Motion.id : Motion := ⟨false,false,false⟩
abbrev Motion.idX : Motion := ⟨false,true,false⟩
abbrev Motion.idY : Motion := ⟨false,false,true⟩
abbrev Motion.idXY : Motion := ⟨false,true,true⟩
abbrev Motion.transpose : Motion := ⟨true,false,false⟩
abbrev Motion.swapX : Motion := ⟨true,true,false⟩
abbrev Motion.swapY : Motion := ⟨true,false,true⟩
abbrev Motion.swapXY : Motion := ⟨true,true,true⟩

abbrev Interval := Int × Int
def xRange (b : CornerBox) : Interval := (b.xLo, b.xHi)
def yRange (b : CornerBox) : Interval := (b.yLo, b.yHi)
def imageRange (flip : Bool) (r : Interval) : Interval :=
  if flip then (15-r.2,15-r.1) else r

def imageBox (s : Motion) (b : CornerBox) : Interval × Interval :=
  (imageRange s.flipX (if s.swap then yRange b else xRange b),
   imageRange s.flipY (if s.swap then xRange b else yRange b))

def labels (s : Motion) (p q : Pattern) (i : Fin 12) : Fin 12 :=
  let b := pointBox q i
  ⟨((boxes p).map (imageBox s)).idxOf (xRange b, yRange b) % 12, Nat.mod_lt _ (by decide)⟩

def Matches (s : Motion) (p q : Pattern) : Prop :=
  (List.ofFn (labels s p q)).Nodup ∧ ∀ i,
    imageBox s (pointBox p (labels s p q i)) = (xRange (pointBox q i), yRange (pointBox q i))

instance (s : Motion) (p q : Pattern) : Decidable (Matches s p q) := by
  unfold Matches
  infer_instance

def collisions : List (ℕ × Fin 12 × Fin 12) := [
  (211121112,6,10), (211121113,1,5), (311121112,6,10), (211113131,6,10),
  (311113131,6,10), (131311112,1,5), (131311113,1,5), (121112211,2,6),
  (121112311,2,6), (112211121,5,9), (113211121,5,9), (112131311,5,9),
  (113131211,2,6), (113131311,5,9)]

def rowA1 : List (ℕ × Motion) := [(311131113, .idY), (112121211, .id)]
def rowA2 : List (ℕ × Motion) := [(211131113, .idY), (311131112, .idX), (112121311, .id), (113121211, .idXY)]
def rowA3 : List (ℕ × Motion) := [(311121113, .idY), (112131211, .id)]
def rowA4 : List (ℕ × Motion) := [(211131112, .idY), (113121311, .id)]
def rowB1 : List (ℕ × Motion) := [(311112131, .swapX), (311113121, .idX), (121311113, .idY), (131211113, .swapY), (121113211, .transpose), (131112211, .idXY), (112211131, .id), (112311121, .swapXY)]
def rowB2 : List (ℕ × Motion) := [(311112121, .idX), (121211113, .idY), (131113211, .idXY), (112311131, .id)]
def rowB3 : List (ℕ × Motion) := [(211112131, .swapX), (211113121, .idX), (121311112, .idY), (131211112, .swapY), (121113311, .transpose), (131112311, .idXY), (113211131, .id), (113311121, .swapXY)]
def rowEighth : List (ℕ × Motion) := [(211112121, .idX), (121211112, .idY), (131113311, .idXY), (113311131, .id)]

def collisionNums := collisions.map Prod.fst
def allNums := collisionNums ++ (rowA1.map Prod.fst) ++ (rowA2.map Prod.fst) ++ (rowA3.map Prod.fst) ++ (rowA4.map Prod.fst) ++ (rowB1.map Prod.fst) ++ (rowB2.map Prod.fst) ++ (rowB3.map Prod.fst) ++ (rowEighth.map Prod.fst)

end PackingResearch.Twelve.BottomGrid.SevenSymmetry

import PackingResearch.TwelveSeven

/-! Integer witnesses in the original point order, including a pair at distance squared 34
and six distinct points attaining both ends of the specified width-five interval. -/
namespace PackingResearch.Twelve.BottomGrid

abbrev SevenWitness := Fin 12 → ℤ × ℤ

def sevenWitnessA3 : SevenWitness :=
  ![(0,0),(5,3),(10,0),(15,3),(0,6),(5,9),(10,6),(15,9),(0,12),(5,15),(10,12),(15,15)]
def sevenWitnessA4 : SevenWitness :=
  ![(0,3),(5,0),(10,3),(15,0),(0,9),(5,6),(10,9),(15,6),(0,15),(5,12),(10,15),(15,12)]
def sevenWitnessB3 : SevenWitness :=
  ![(3,0),(9,0),(12,5),(15,0),(0,5),(3,10),(6,5),(15,10),(0,15),(6,15),(9,10),(12,15)]

namespace SevenWitness

def x (v : SevenWitness) (i : Fin 12) : ℝ := (v i).1
def y (v : SevenWitness) (i : Fin 12) : ℝ := (v i).2

def idsA : Finset (Fin 12) := {0,1,4,5,8,9}
def idsB : Finset (Fin 12) := {5,7,8,9,10,11}

structure Attains (v : SevenWitness) (p : Pattern) (S : Finset (Fin 12))
    (vertical : Bool) (a : ℤ) : Prop where
  fits : Fits p v.x v.y
  separated : SeparatedAt 1 v.x v.y
  contact : ∃ i j, i ≠ j ∧ (v.x j-v.x i)^2+(v.y j-v.y i)^2=34
  six : S.card = 6
  band : ∀ i ∈ S, (a : ℝ) ≤ (if vertical then v.x i else v.y i) ∧
    (if vertical then v.x i else v.y i) ≤ (a : ℝ)+5
  endpoints : ∃ i ∈ S, ∃ j ∈ S, (if vertical then v.x i else v.y i) = a ∧
    (if vertical then v.x j else v.y j) = (a : ℝ)+5

private def distSq (v : SevenWitness) (i j : Fin 12) : ℤ :=
  ((v j).1-(v i).1)^2+((v j).2-(v i).2)^2

private def axis (v : SevenWitness) (vertical : Bool) (i : Fin 12) :=
  if vertical then (v i).1 else (v i).2

private theorem axis_cast (v : SevenWitness) (vertical : Bool) (i : Fin 12) :
    ((axis v vertical i : ℤ) : ℝ) = (if vertical then v.x i else v.y i) := by
  cases vertical <;> rfl

private theorem of_integer_checks (v : SevenWitness) (p : Pattern) (S : Finset (Fin 12))
    (vertical : Bool) (a : ℤ)
    (box : ∀ i, let b := pointBox p i
      (b.xLo : ℤ) ≤ (v i).1 ∧ (v i).1 ≤ b.xHi ∧ (b.yLo : ℤ) ≤ (v i).2 ∧ (v i).2 ≤ b.yHi)
    (sep : ∀ i j, i ≠ j → 34 ≤ distSq v i j) (contact : ∃ i j, i ≠ j ∧ distSq v i j=34)
    (six : S.card = 6) (band : ∀ i ∈ S, a ≤ axis v vertical i ∧ axis v vertical i ≤ a+5)
    (ends : ∃ i ∈ S, ∃ j ∈ S, axis v vertical i=a ∧ axis v vertical j=a+5) :
    Attains v p S vertical a := by
  refine ⟨?_,?_,?_,six,?_,?_⟩
  · intro i; unfold CornerBox.Contains x y; exact_mod_cast box i
  · intro i j hij
    norm_num [x,y]; exact_mod_cast sep i j hij
  · obtain ⟨i,j,hij,he⟩ := contact
    refine ⟨i,j,hij,?_⟩; unfold x y; exact_mod_cast he
  · intro i hi; rw [← axis_cast]; exact_mod_cast band i hi
  · obtain ⟨i,hi,j,hj,h,h'⟩ := ends
    refine ⟨i,hi,j,hj,?_⟩; rw [← axis_cast,← axis_cast]; exact_mod_cast And.intro h h'

theorem a3_attains : Attains sevenWitnessA3 sevenA3 idsA true 0 := by
  apply of_integer_checks <;> decide +kernel
theorem a4_attains : Attains sevenWitnessA4 sevenA4 idsA true 0 := by
  apply of_integer_checks <;> decide +kernel
theorem b1_attains : Attains sevenWitnessA3 sevenB1 idsA true 0 := by
  apply of_integer_checks <;> decide +kernel
theorem b3_attains : Attains sevenWitnessB3 sevenB3 idsB false 10 := by
  apply of_integer_checks <;> decide +kernel

end SevenWitness
end PackingResearch.Twelve.BottomGrid

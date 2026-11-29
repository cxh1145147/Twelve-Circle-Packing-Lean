import PackingResearch.TwelveFiveHandReduction

namespace PackingResearch.Twelve.BottomGrid.EmptyGrid

/-- A single vacancy forces doubles along its row and column. -/
def layout (e i : Fin 9) : ℕ :=
  if i = e then 0 else if i.val / 3 = e.val / 3 ∨ i.val % 3 = e.val % 3 then 2 else 1

private abbrev Row := ℕ × ℕ × ℕ
private def row : Fin 6 → Row := ![(2,1,1),(1,2,1),(1,1,2),(0,2,2),(2,0,2),(2,2,0)]

private theorem row_cases : ∀ a b c : Fin 4,
    min a.val 2 + min b.val 2 + min c.val 2 = 4 →
    ∃ k, (min a.val 2,min b.val 2,min c.val 2) = row k := by decide

private def table (a b c : Fin 6) : Fin 9 → ℕ :=
  ![(row a).1,(row a).2.1,(row a).2.2,(row b).1,(row b).2.1,(row b).2.2,
    (row c).1,(row c).2.1,(row c).2.2]

private def columns (t : Fin 9 → ℕ) : Row :=
  (t 0+t 3+t 6,t 1+t 4+t 7,t 2+t 5+t 8)

private def count (t : Fin 9 → ℕ) (l : List (Fin 9)) := (l.filter fun i => decide (2 ≤ t i)).length

private theorem count_population (p : Pattern) (l : List (Fin 9)) :
    count (population p) l = doubleCount p l := by simp [count,population,doubleCount]

private def classified (a : Fin 6) : Prop := ∀ b c : Fin 6,
  let t := table a b c
  columns t = (4,4,4) → count t [0,1,3,4] ≤ 2 → count t [1,2,4,5] ≤ 2 →
  count t [3,4,6,7] ≤ 2 → count t [4,5,7,8] ≤ 2 → ∀ e, t e = 0 → ∀ i, t i = layout e i

private instance (a : Fin 6) : Decidable (classified a) := by unfold classified; infer_instance

private theorem classify (a : Fin 6) : classified a := by fin_cases a <;> decide +kernel

theorem population_of_empty {p : Pattern} (h : FourGridShape p) {e : Fin 9} (he : p e = 0) :
    population p = layout e := by
  obtain ⟨a,ha⟩ := row_cases _ _ _ (congrArg Prod.fst h.rows)
  obtain ⟨b,hb⟩ := row_cases _ _ _ (congrArg (fun t => t.2.1) h.rows)
  obtain ⟨c,hc⟩ := row_cases _ _ _ (congrArg (fun t => t.2.2) h.rows)
  have ht : population p = table a b c := by
    funext i
    fin_cases i
    · exact congrArg Prod.fst ha
    · exact congrArg (fun t => t.2.1) ha
    · exact congrArg (fun t => t.2.2) ha
    · exact congrArg Prod.fst hb
    · exact congrArg (fun t => t.2.1) hb
    · exact congrArg (fun t => t.2.2) hb
    · exact congrArg Prod.fst hc
    · exact congrArg (fun t => t.2.1) hc
    · exact congrArg (fun t => t.2.2) hc
  have zero : population p e = 0 := by simp [population,he]
  rw [ht]
  apply funext
  apply classify a b c _ _ _ _ _ e (ht ▸ zero)
  · rw [← ht]; exact h.columns
  all_goals rw [← ht, count_population]; first | exact h.lowerLeft | exact h.lowerRight | exact h.upperLeft | exact h.upperRight

end PackingResearch.Twelve.BottomGrid.EmptyGrid

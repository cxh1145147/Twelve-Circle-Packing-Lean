import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

/-- Six points whose coordinates on the chosen axis lie in a closed strip of width five. -/
def HasSixInFive (z : Fin 12 → ℝ) : Prop :=
  ∃ (S : Finset (Fin 12)) (a : ℝ), S.card = 6 ∧ ∀ i ∈ S, a ≤ z i ∧ z i ≤ a + 5

variable {x y : Fin 12 → ℝ} {S : Finset (Fin 12)}

private theorem strip_integer_coords
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (sep : SeparatedAt 1 x y) (card : S.card = 6) {a : ℝ}
    (inside : ∀ i ∈ S, a ≤ x i ∧ x i ≤ a + 5 + 1/6000) : ∀ i, ∃ n : ℤ, x i = n := by
  obtain ⟨e, flip, coords⟩ := one_strip_unique x y walls
    (fun i j h => by simpa using sep i j h) S card inside
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  have hx := (coords j).1
  cases flip with
  | false => exact ⟨(node j).1, hx⟩
  | true =>
    refine ⟨15 - (node j).1, ?_⟩
    change 15 - x (e j) = _ at hx
    push_cast; linarith

private theorem drop_slack {m n : ℤ} (h : (m : ℝ) ≤ n + 5 + 1/6000) : (m : ℝ) ≤ n + 5 := by
  have lt : (m : ℝ) < ((n + 6 : ℤ) : ℝ) := by push_cast; linarith
  have zlt : m < n + 6 := by exact_mod_cast lt
  exact_mod_cast (show m ≤ n + 5 by omega)

/-- Tighten the given six-point witness, taking its minimum coordinate as the new lower end. -/
theorem seven_exact_strip_same
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (sep : SeparatedAt 1 x y) (card : S.card = 6) {a : ℝ}
    (inside : ∀ i ∈ S, a ≤ x i ∧ x i ≤ a + 5 + 1/6000) :
    ∃ j ∈ S, ∀ i ∈ S, x j ≤ x i ∧ x i ≤ x j + 5 := by
  have integral := strip_integer_coords walls sep card inside
  obtain ⟨j, hj, least⟩ := Finset.exists_min_image S x (Finset.card_pos.mp (by omega))
  refine ⟨j, hj, fun i hi => ⟨least i hi, ?_⟩⟩
  obtain ⟨m, hm⟩ := integral i
  obtain ⟨n, hn⟩ := integral j
  rw [hm, hn]
  apply drop_slack
  linarith only [hm, hn, (inside i hi).2, (inside j hj).1]

/-- At an integer lower end (in particular `0` or `10`), both the end and the six points stay fixed. -/
theorem seven_exact_strip_at_int
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (sep : SeparatedAt 1 x y) (card : S.card = 6) {a : ℤ}
    (inside : ∀ i ∈ S, (a : ℝ) ≤ x i ∧ x i ≤ a + 5 + 1/6000) :
    ∀ i ∈ S, (a : ℝ) ≤ x i ∧ x i ≤ a + 5 := by
  intro i hi
  obtain ⟨m, hm⟩ := strip_integer_coords walls sep card inside i
  obtain ⟨lo, up⟩ := inside i hi
  refine ⟨lo, ?_⟩
  rw [hm] at up ⊢
  exact drop_slack up

/-- Remove the `1/6000` slack from a six-point strip on the chosen axis. -/
theorem seven_exact_strip
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (sep : SeparatedAt 1 x y) : HasSixInStrip x → HasSixInFive x := by
  rintro ⟨S, a, card, inside⟩
  obtain ⟨j, _, band⟩ := seven_exact_strip_same walls sep card inside
  exact ⟨S, x j, card, band⟩

end PackingResearch.Twelve.BottomGrid

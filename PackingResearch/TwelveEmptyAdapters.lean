import PackingResearch.TwelveEmptyPatterns

namespace PackingResearch.Twelve.BottomGrid.EmptyGrid

private def single (p : Pattern) (i : Fin 12) (a b : ℕ) :=
  pointBox p i = ⟨a,a+5,b,b+5⟩

private def pairBoxes (a b : ℕ) (down : Bool) : CornerBox × CornerBox :=
  if down then (⟨a,a+2,b+3,b+5⟩,⟨a+3,a+5,b,b+2⟩)
  else (⟨a,a+2,b,b+2⟩,⟨a+3,a+5,b+3,b+5⟩)

private def double (p : Pattern) (i j : Fin 12) (a b : ℕ) :=
  let bs := (pointBox p i,pointBox p j)
  bs = pairBoxes a b false ∨ bs = pairBoxes a b true

private def both (bs : CornerBox × CornerBox) (x y : Fin 12 → ℝ) (i j : Fin 12) :=
  bs.1.Contains (x i) (y i) ∧ bs.2.Contains (x j) (y j)

private theorem readSingle {p x y i a b} (fit : Fits p x y) (h : single p i a b) :
    (⟨a,a+5,b,b+5⟩ : CornerBox).Contains (x i) (y i) := h ▸ fit i

private theorem readDouble {p x y i j a b} (fit : Fits p x y) (h : double p i j a b) :
    both (pairBoxes a b false) x y i j ∨ both (pairBoxes a b true) x y i j := by
  have h' : both (pointBox p i,pointBox p j) x y i j := ⟨fit i,fit j⟩
  exact h.elim (fun he => Or.inl (he ▸ h')) (fun he => Or.inr (he ▸ h'))

private def corner (p : Pattern) :=
  double p 0 1 0 0 ∧ double p 4 5 0 5 ∧ double p 8 9 5 10 ∧ double p 10 11 10 10

private def edge (p : Pattern) :=
  single p 0 0 0 ∧ double p 1 2 5 0 ∧ single p 3 10 0 ∧ single p 4 0 5 ∧
  double p 5 6 5 5 ∧ single p 7 10 5 ∧ double p 8 9 0 10 ∧ double p 10 11 10 10

private def center (p : Pattern) :=
  single p 0 0 0 ∧ single p 3 10 0 ∧ single p 8 0 10 ∧ single p 11 10 10 ∧
  double p 9 10 5 10 ∧ double p 6 7 10 5 ∧ double p 1 2 5 0 ∧ double p 4 5 0 5

private instance (p : Pattern) : Decidable (corner p) := by unfold corner double; infer_instance
private instance (p : Pattern) : Decidable (edge p) := by unfold edge single double; infer_instance
private instance (p : Pattern) : Decidable (center p) := by unfold center single double; infer_instance

private theorem cornerCheck (a b c d : Bool) : corner (oriented 6 a b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem edgeCheck (a b c d : Bool) : edge (oriented 7 a b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem centerCheck (a b c d : Bool) : center (oriented 4 a b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private def cornerLabels : Fin 8 ↪ Fin 12 := ⟨![0,1,4,5,8,9,10,11], by decide⟩
private def centerLabels : Fin 12 ↪ Fin 12 := ⟨![0,3,8,11,9,10,6,7,1,2,4,5], by decide⟩

private theorem separated_image {n : ℕ} (e : Fin n ↪ Fin 12) {x y} (s : SeparatedAt 1 x y) :
    ∀ i j, i ≠ j → 34 ≤ (x (e j)-x (e i))^2 + (y (e j)-y (e i))^2 := by
  intro i j hij
  simpa only [one_pow,mul_one] using s (e i) (e j) (e.injective.ne hij)

private theorem separated {x y} (s : SeparatedAt 1 x y) :
    ∀ i j, i ≠ j → 34 ≤ (x j-x i)^2 + (y j-y i)^2 := by simpa [SeparatedAt] using s

local macro "read_cell " fit:term:max h:term:max : tactic => `(tactic| (
  first | have bounds := readDouble $fit $h | have bounds := readSingle $fit $h
  norm_num [both, pairBoxes, CornerBox.Contains, and_assoc] at bounds
  exact bounds))

theorem corner_empty_adapter (a b c d : Bool) {x y} (fit : Fits (oriented 6 a b c d) x y)
    (sep : SeparatedAt 1 x y) : False := by
  obtain ⟨h0,h1,h2,h3⟩ := cornerCheck a b c d
  apply StripResearch.corner_empty_impossible (x := fun i => x (cornerLabels i))
    (y := fun i => y (cornerLabels i)) (separated_image cornerLabels sep)
  · read_cell fit h0
  · read_cell fit h1
  · read_cell fit h2
  · read_cell fit h3

theorem edge_empty_adapter (a b c d : Bool) {x y} (fit : Fits (oriented 7 a b c d) x y)
    (sep : SeparatedAt 1 x y) : HasSixInStrip x := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := edgeCheck a b c d
  apply StripResearch.edge_empty_strip x y (fits_walls fit) (separated sep)
  · read_cell fit h0
  · read_cell fit h1
  · read_cell fit h2
  · read_cell fit h3
  · read_cell fit h4
  · read_cell fit h5
  · read_cell fit h6
  · read_cell fit h7

theorem center_empty_adapter (a b c d : Bool) {x y} (fit : Fits (oriented 4 a b c d) x y)
    (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := centerCheck a b c d
  apply Or.imp (strip_of_embedding centerLabels) (strip_of_embedding centerLabels)
  apply StripResearch.center_empty_strip _ _ (fun i => fits_walls fit (centerLabels i))
    (separated_image centerLabels sep)
  · read_cell fit h0
  · read_cell fit h1
  · read_cell fit h2
  · read_cell fit h3
  · read_cell fit h4
  · read_cell fit h5
  · read_cell fit h6
  · read_cell fit h7

end PackingResearch.Twelve.BottomGrid.EmptyGrid

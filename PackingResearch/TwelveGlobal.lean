import PackingResearch.TwelveCerts

namespace PackingResearch.Twelve

/-! ## D4 Symmetry Invariance -/

def flipXCoords (x y : Fin 12 → ℝ) : (Fin 12 → ℝ) × (Fin 12 → ℝ) :=
  (fun i => 15 - x i, y)

def flipYCoords (x y : Fin 12 → ℝ) : (Fin 12 → ℝ) × (Fin 12 → ℝ) :=
  (x, fun i => 15 - y i)

def swapXYCoords (x y : Fin 12 → ℝ) : (Fin 12 → ℝ) × (Fin 12 → ℝ) :=
  (y, x)

def symCoords (s : Fin 8) (x y : Fin 12 → ℝ) : (Fin 12 → ℝ) × (Fin 12 → ℝ) :=
  match s.val with
  | 0 => (x, y)
  | 1 => flipXCoords x y
  | 2 => flipYCoords x y
  | 3 => let p := flipXCoords x y; flipYCoords p.1 p.2
  | 4 => swapXYCoords x y
  | 5 => let p := swapXYCoords x y; flipXCoords p.1 p.2
  | 6 => let p := swapXYCoords x y; flipYCoords p.1 p.2
  | _ => let p := swapXYCoords x y; let q := flipXCoords p.1 p.2; flipYCoords q.1 q.2

private theorem walls_flipX {x y : Fin 12 → ℝ}
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15) :
    ∀ i, 0 ≤ (flipXCoords x y).1 i ∧ (flipXCoords x y).1 i ≤ 15 ∧
      0 ≤ (flipXCoords x y).2 i ∧ (flipXCoords x y).2 i ≤ 15 := by
  intro i
  obtain ⟨a, b, c, d⟩ := hw i
  dsimp [flipXCoords]
  exact ⟨by linarith, by linarith, c, d⟩

private theorem walls_flipY {x y : Fin 12 → ℝ}
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15) :
    ∀ i, 0 ≤ (flipYCoords x y).1 i ∧ (flipYCoords x y).1 i ≤ 15 ∧
      0 ≤ (flipYCoords x y).2 i ∧ (flipYCoords x y).2 i ≤ 15 := by
  intro i
  obtain ⟨a, b, c, d⟩ := hw i
  dsimp [flipYCoords]
  exact ⟨a, b, by linarith, by linarith⟩

private theorem walls_swapXY {x y : Fin 12 → ℝ}
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15) :
    ∀ i, 0 ≤ (swapXYCoords x y).1 i ∧ (swapXYCoords x y).1 i ≤ 15 ∧
      0 ≤ (swapXYCoords x y).2 i ∧ (swapXYCoords x y).2 i ≤ 15 := by
  intro i
  obtain ⟨a, b, c, d⟩ := hw i
  exact ⟨c, d, a, b⟩

theorem symCoords_walls (s : Fin 8) {x y : Fin 12 → ℝ}
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15) :
    ∀ i, 0 ≤ (symCoords s x y).1 i ∧ (symCoords s x y).1 i ≤ 15 ∧
      0 ≤ (symCoords s x y).2 i ∧ (symCoords s x y).2 i ≤ 15 := by
  fin_cases s <;> dsimp [symCoords]
  · exact hw
  · exact walls_flipX hw
  · exact walls_flipY hw
  · exact walls_flipY (walls_flipX hw)
  · exact walls_swapXY hw
  · exact walls_flipX (walls_swapXY hw)
  · exact walls_flipY (walls_swapXY hw)
  · exact walls_flipY (walls_flipX (walls_swapXY hw))

theorem symCoords_pairs (s : Fin 8) {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    ∀ i j, i ≠ j →
      34 ≤ ((symCoords s x y).1 j - (symCoords s x y).1 i) ^ 2 +
           ((symCoords s x y).2 j - (symCoords s x y).2 i) ^ 2 := by
  intro i j hij
  have h := hp i j hij
  fin_cases s <;> dsimp [symCoords, flipXCoords, flipYCoords, swapXYCoords] <;> nlinarith only [h]

private theorem isDiamond_flipX_back {x y : Fin 12 → ℝ}
    (h : IsDiamond (fun i => 15 - x i) y) : IsDiamond x y := by
  rcases h with ⟨e, flip, h⟩
  refine ⟨e, !flip, fun i => ?_⟩
  obtain ⟨hx, hy⟩ := h i
  cases flip <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx ⊢
  · exact ⟨hx, hy⟩
  · exact ⟨by linarith, hy⟩

private def rev12 (i : Fin 12) : Fin 12 := ⟨11 - i.val, by have := i.isLt; omega⟩

private def revPerm : Equiv.Perm (Fin 12) where
  toFun := rev12
  invFun := rev12
  left_inv i := Fin.ext (by dsimp [rev12]; omega)
  right_inv i := Fin.ext (by dsimp [rev12]; omega)

private theorem node_rev (i : Fin 12) :
    (node (revPerm i)).1 = 15 - (node i).1 ∧ (node (revPerm i)).2 = 15 - (node i).2 := by
  fin_cases i <;> decide

private theorem isDiamond_flipY_back {x y : Fin 12 → ℝ}
    (h : IsDiamond x (fun i => 15 - y i)) : IsDiamond x y := by
  rcases h with ⟨e, flip, h⟩
  refine ⟨revPerm.trans e, !flip, fun i => ?_⟩
  obtain ⟨hx, hy⟩ := h (revPerm i)
  have hnr := node_rev i
  have hnx : ((node (revPerm i)).1 : ℝ) = 15 - ((node i).1 : ℝ) := by exact_mod_cast hnr.1
  have hny : ((node (revPerm i)).2 : ℝ) = 15 - ((node i).2 : ℝ) := by exact_mod_cast hnr.2
  dsimp at hy ⊢
  constructor
  · cases flip <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    · linarith
    · linarith
  · linarith

private theorem diamond_or_flipX_back {x y : Fin 12 → ℝ}
    (h : IsDiamond (flipXCoords x y).1 (flipXCoords x y).2 ∨
         IsDiamond (flipXCoords x y).2 (flipXCoords x y).1) :
    IsDiamond x y ∨ IsDiamond y x := by
  rcases h with h | h
  · exact Or.inl (isDiamond_flipX_back h)
  · exact Or.inr (isDiamond_flipY_back h)

private theorem diamond_or_flipY_back {x y : Fin 12 → ℝ}
    (h : IsDiamond (flipYCoords x y).1 (flipYCoords x y).2 ∨
         IsDiamond (flipYCoords x y).2 (flipYCoords x y).1) :
    IsDiamond x y ∨ IsDiamond y x := by
  rcases h with h | h
  · exact Or.inl (isDiamond_flipY_back h)
  · exact Or.inr (isDiamond_flipX_back h)

theorem symCoords_diamond_back (s : Fin 8) {x y : Fin 12 → ℝ}
    (h : IsDiamond (symCoords s x y).1 (symCoords s x y).2 ∨
         IsDiamond (symCoords s x y).2 (symCoords s x y).1) :
    IsDiamond x y ∨ IsDiamond y x := by
  fin_cases s <;> dsimp [symCoords] at h
  · exact h
  · exact diamond_or_flipX_back h
  · exact diamond_or_flipY_back h
  · exact diamond_or_flipX_back (diamond_or_flipY_back h)
  · exact h.symm
  · exact (diamond_or_flipX_back h).symm
  · exact (diamond_or_flipY_back h).symm
  · exact (diamond_or_flipX_back (diamond_or_flipY_back h)).symm

/-! ## Box-List Realization and Transport Across Grid Symmetries -/

def RealizesGrid (g : Grid) (x y : Fin 12 → ℝ) : Prop :=
  ∃ e : Equiv.Perm (Fin 12), inBoxes (initBoxes g) (x ∘ e) (y ∘ e)

private def liftFinEquiv {m n : Nat} (σ : Fin m ≃ Fin n) : Fin (m + 1) ≃ Fin (n + 1) where
  toFun := Fin.cases 0 (fun k => (σ k).succ)
  invFun := Fin.cases 0 (fun k => (σ.symm k).succ)
  left_inv := Fin.cases (by simp) (fun k => by simp)
  right_inv := Fin.cases (by simp) (fun k => by simp)

private def swap01Equiv (n : Nat) : Fin (n + 2) ≃ Fin (n + 2) where
  toFun k := if k.val = 0 then ⟨1, by omega⟩ else if k.val = 1 then 0 else k
  invFun k := if k.val = 0 then ⟨1, by omega⟩ else if k.val = 1 then 0 else k
  left_inv k := by
    by_cases h0 : k.val = 0
    · simp [h0]
      exact Fin.ext h0.symm
    · by_cases h1 : k.val = 1
      · simp [h1]
        exact Fin.ext h1.symm
      · simp [h0, h1]
  right_inv k := by
    by_cases h0 : k.val = 0
    · simp [h0]
      exact Fin.ext h0.symm
    · by_cases h1 : k.val = 1
      · simp [h1]
        exact Fin.ext h1.symm
      · simp [h0, h1]

private theorem perm_exists_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ σ : Fin l₂.length ≃ Fin l₁.length, ∀ k : Fin l₂.length, l₂[k.val] = l₁[(σ k).val] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun k => Fin.elim0 k⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨liftFinEquiv σ, Fin.cases ?_ ?_⟩
    · simp [liftFinEquiv]
    · intro k
      simp only [liftFinEquiv, Fin.val_succ, List.length_cons, List.getElem_cons_succ]
      exact hσ k
  | swap x y l =>
    refine ⟨swap01Equiv l.length, fun k => ?_⟩
    dsimp [swap01Equiv]
    by_cases h0 : k.val = 0
    · simp [h0]
    · by_cases h1 : k.val = 1
      · simp [h1]
      · simp [h0, h1]
        have hk2 : 2 ≤ k.val := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk2
        simp_rw [hm]
        rfl
  | trans _ _ ih1 ih2 =>
    obtain ⟨σ1, h1⟩ := ih1
    obtain ⟨σ2, h2⟩ := ih2
    exact ⟨σ2.trans σ1, fun k => (h2 k).trans (h1 (σ2 k))⟩

private theorem boxesOfList_get (L : List Box) (hL : L.length = 12) (i : Idx) :
    (boxesOfList L).get i = L[i.toFin.val]'(by omega) := by
  match L with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] =>
    cases i <;> rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hL

private theorem list_perm_three_rev {α : Type*} (a b c : List α) :
    (a ++ b ++ c).Perm (c ++ b ++ a) := by
  have h1 : (a ++ b ++ c).Perm (c ++ (a ++ b)) := List.perm_append_comm
  have h2 : (a ++ b).Perm (b ++ a) := List.perm_append_comm
  simpa [List.append_assoc] using h1.trans (List.Perm.append_left c h2)

private theorem list_perm_swap_mid {α : Type*} (a b c d : List α) :
    (a ++ b ++ c ++ d).Perm (a ++ c ++ b ++ d) := by
  have h : (b ++ c).Perm (c ++ b) := List.perm_append_comm
  simpa [List.append_assoc] using ((List.Perm.append_left a h).append_right d)

private theorem list_perm_swapXY {α : Type*}
    (c00 c10 c20 c01 c11 c21 c02 c12 c22 : List α) :
    (c00 ++ c10 ++ c20 ++ c01 ++ c11 ++ c21 ++ c02 ++ c12 ++ c22).Perm
      (c00 ++ c01 ++ c02 ++ c10 ++ c11 ++ c12 ++ c20 ++ c21 ++ c22) := by
  have s1 : (c00 ++ c10 ++ c20 ++ c01 ++ c11 ++ c21 ++ c02 ++ c12 ++ c22).Perm
      (c00 ++ c10 ++ c01 ++ c20 ++ c11 ++ c21 ++ c02 ++ c12 ++ c22) := by
    simpa [List.append_assoc] using
      list_perm_swap_mid (c00 ++ c10) c20 c01 (c11 ++ c21 ++ c02 ++ c12 ++ c22)
  have s2 : (c00 ++ c10 ++ c01 ++ c20 ++ c11 ++ c21 ++ c02 ++ c12 ++ c22).Perm
      (c00 ++ c01 ++ c10 ++ c20 ++ c11 ++ c21 ++ c02 ++ c12 ++ c22) := by
    simpa [List.append_assoc] using
      list_perm_swap_mid c00 c10 c01 (c20 ++ c11 ++ c21 ++ c02 ++ c12 ++ c22)
  have s3 : (c00 ++ c01 ++ c10 ++ c20 ++ c11 ++ c21 ++ c02 ++ c12 ++ c22).Perm
      (c00 ++ c01 ++ c10 ++ c20 ++ c11 ++ c02 ++ c21 ++ c12 ++ c22) := by
    simpa [List.append_assoc] using
      list_perm_swap_mid (c00 ++ c01 ++ c10 ++ c20 ++ c11) c21 c02 (c12 ++ c22)
  have s4 : (c00 ++ c01 ++ c10 ++ c20 ++ c11 ++ c02 ++ c21 ++ c12 ++ c22).Perm
      (c00 ++ c01 ++ c10 ++ (c20 ++ c11) ++ c02 ++ (c21 ++ c12 ++ c22)) := by
    simp [List.append_assoc]
  have s4b : (c00 ++ c01 ++ c10 ++ (c20 ++ c11) ++ c02 ++ (c21 ++ c12 ++ c22)).Perm
      (c00 ++ c01 ++ c10 ++ c02 ++ (c20 ++ c11) ++ (c21 ++ c12 ++ c22)) := by
    simpa [List.append_assoc] using
      list_perm_swap_mid (c00 ++ c01 ++ c10) (c20 ++ c11) c02 (c21 ++ c12 ++ c22)
  have s5 : (c00 ++ c01 ++ c10 ++ c02 ++ (c20 ++ c11) ++ (c21 ++ c12 ++ c22)).Perm
      (c00 ++ c01 ++ c02 ++ c10 ++ c20 ++ c11 ++ c21 ++ c12 ++ c22) := by
    simpa [List.append_assoc] using
      list_perm_swap_mid (c00 ++ c01) c10 c02 (c20 ++ c11 ++ c21 ++ c12 ++ c22)
  have s6 : (c00 ++ c01 ++ c02 ++ c10 ++ c20 ++ c11 ++ c21 ++ c12 ++ c22).Perm
      (c00 ++ c01 ++ c02 ++ c10 ++ c11 ++ c20 ++ c21 ++ c12 ++ c22) := by
    simpa [List.append_assoc] using
      list_perm_swap_mid (c00 ++ c01 ++ c02 ++ c10) c20 c11 (c21 ++ c12 ++ c22)
  have s7 : (c00 ++ c01 ++ c02 ++ c10 ++ c11 ++ c20 ++ c21 ++ c12 ++ c22).Perm
      (c00 ++ c01 ++ c02 ++ c10 ++ c11 ++ (c20 ++ c21) ++ c12 ++ c22) := by
    simp [List.append_assoc]
  have s8 : (c00 ++ c01 ++ c02 ++ c10 ++ c11 ++ (c20 ++ c21) ++ c12 ++ c22).Perm
      (c00 ++ c01 ++ c02 ++ c10 ++ c11 ++ c12 ++ c20 ++ c21 ++ c22) := by
    simpa [List.append_assoc] using
      list_perm_swap_mid (c00 ++ c01 ++ c02 ++ c10 ++ c11) (c20 ++ c21) c12 c22
  exact (((((((s1.trans s2).trans s3).trans s4).trans s4b).trans s5).trans s6).trans s7).trans s8

private def flipXBox (b : Box) : Box :=
  ⟨30000 - b.xhi, 30000 - b.xlo, b.ylo, b.yhi⟩

private def flipYBox (b : Box) : Box :=
  ⟨b.xlo, b.xhi, 30000 - b.yhi, 30000 - b.ylo⟩

private def swapXYBox (b : Box) : Box :=
  ⟨b.ylo, b.yhi, b.xlo, b.xhi⟩

private theorem inBox_flipX {b : Box} {x y : ℝ}
    (hb : b.xhi ≤ 30000) (hin : inBox b x y) :
    inBox (flipXBox b) (15 - x) y := by
  rcases hin with ⟨hx0, hx1, hy0, hy1⟩
  have hxlo : b.xlo ≤ 30000 := le_trans (by exact_mod_cast (show (b.xlo : ℝ) ≤ b.xhi by linarith)) hb
  have hQ : (Q : ℝ) = 2000 := by norm_num [Q]
  dsimp [inBox, flipXBox]
  rw [Nat.cast_sub hb, Nat.cast_sub hxlo, hQ]
  rw [hQ] at hx0 hx1
  norm_num
  refine ⟨?_, ?_, hy0, hy1⟩ <;> linarith

private theorem inBox_flipY {b : Box} {x y : ℝ}
    (hb : b.yhi ≤ 30000) (hin : inBox b x y) :
    inBox (flipYBox b) x (15 - y) := by
  rcases hin with ⟨hx0, hx1, hy0, hy1⟩
  have hylo : b.ylo ≤ 30000 := le_trans (by exact_mod_cast (show (b.ylo : ℝ) ≤ b.yhi by linarith)) hb
  have hQ : (Q : ℝ) = 2000 := by norm_num [Q]
  dsimp [inBox, flipYBox]
  rw [Nat.cast_sub hb, Nat.cast_sub hylo, hQ]
  rw [hQ] at hy0 hy1
  norm_num
  refine ⟨hx0, hx1, ?_, ?_⟩ <;> linarith

private theorem inBox_swapXY {b : Box} {x y : ℝ} (hin : inBox b x y) :
    inBox (swapXYBox b) y x :=
  ⟨hin.2.2.1, hin.2.2.2, hin.1, hin.2.1⟩

private theorem cellBoxes_le30000 (c r : Fin 3) {s : Nat} (hs : s < 4) :
    ∀ b ∈ cellBoxes c.val r.val s, b.xhi ≤ 30000 ∧ b.yhi ≤ 30000 := by
  fin_cases c <;> fin_cases r <;> interval_cases s <;> simp [cellBoxes, Q]

private theorem cellBoxes_length (c r : Nat) {s : Nat} (hs : s < 4) :
    (cellBoxes c r s).length = cellCnt s := by
  interval_cases s <;> rfl

private theorem cellBoxes_flipX (c r : Fin 3) {s : Nat} (hs : s < 4) :
    ((cellBoxes c.val r.val s).map flipXBox).Perm (cellBoxes (2 - c.val) r.val (flipD s)) := by
  fin_cases c <;> fin_cases r <;> interval_cases s <;>
    simp [cellBoxes, flipXBox, flipD, Q]
  all_goals exact List.Perm.swap _ _ []

private theorem cellBoxes_flipY (c r : Fin 3) {s : Nat} (hs : s < 4) :
    ((cellBoxes c.val r.val s).map flipYBox).Perm (cellBoxes c.val (2 - r.val) (flipD s)) := by
  fin_cases c <;> fin_cases r <;> interval_cases s <;>
    simp [cellBoxes, flipYBox, flipD, Q]

private theorem cellBoxes_swapXY (c r : Fin 3) {s : Nat} (hs : s < 4) :
    ((cellBoxes c.val r.val s).map swapXYBox).Perm (cellBoxes r.val c.val s) := by
  fin_cases c <;> fin_cases r <;> interval_cases s <;>
    simp [cellBoxes, swapXYBox, Q]
  all_goals exact List.Perm.swap _ _ []

private theorem initBoxesList_le30000 {g : Grid} (hg : g.inRange) :
    ∀ b ∈ initBoxesList g, b.xhi ≤ 30000 ∧ b.yhi ≤ 30000 := by
  rcases hg with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  intro b hb
  simp only [initBoxesList, List.mem_append] at hb
  rcases hb with (((((((hb | hb) | hb) | hb) | hb) | hb) | hb) | hb) | hb
  · exact cellBoxes_le30000 0 0 h00 b hb
  · exact cellBoxes_le30000 1 0 h10 b hb
  · exact cellBoxes_le30000 2 0 h20 b hb
  · exact cellBoxes_le30000 0 1 h01 b hb
  · exact cellBoxes_le30000 1 1 h11 b hb
  · exact cellBoxes_le30000 2 1 h21 b hb
  · exact cellBoxes_le30000 0 2 h02 b hb
  · exact cellBoxes_le30000 1 2 h12 b hb
  · exact cellBoxes_le30000 2 2 h22 b hb

private theorem initBoxesList_length {g : Grid} (hg : g.inRange)
    (htot : cellCnt g.c00 + cellCnt g.c10 + cellCnt g.c20 +
      cellCnt g.c01 + cellCnt g.c11 + cellCnt g.c21 +
      cellCnt g.c02 + cellCnt g.c12 + cellCnt g.c22 = 12) :
    (initBoxesList g).length = 12 := by
  rcases hg with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  simp only [initBoxesList, List.length_append,
    cellBoxes_length 0 0 h00, cellBoxes_length 1 0 h10, cellBoxes_length 2 0 h20,
    cellBoxes_length 0 1 h01, cellBoxes_length 1 1 h11, cellBoxes_length 2 1 h21,
    cellBoxes_length 0 2 h02, cellBoxes_length 1 2 h12, cellBoxes_length 2 2 h22]
  exact htot

private theorem cellCnt_flipD {s : Nat} (hs : s < 4) : cellCnt (flipD s) = cellCnt s := by
  interval_cases s <;> rfl

private theorem initBoxesList_flipX {g : Grid} (hg : g.inRange) :
    ((initBoxesList g).map flipXBox).Perm (initBoxesList g.flipX) := by
  rcases hg with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  dsimp [initBoxesList, Grid.flipX]
  simp only [List.map_append]
  have r0 : ((cellBoxes 0 0 g.c00).map flipXBox ++ (cellBoxes 1 0 g.c10).map flipXBox ++
      (cellBoxes 2 0 g.c20).map flipXBox).Perm
      (cellBoxes 0 0 (flipD g.c20) ++ cellBoxes 1 0 (flipD g.c10) ++ cellBoxes 2 0 (flipD g.c00)) :=
    (list_perm_three_rev _ _ _).trans
      (((cellBoxes_flipX 2 0 h20).append (cellBoxes_flipX 1 0 h10)).append (cellBoxes_flipX 0 0 h00))
  have r1 : ((cellBoxes 0 1 g.c01).map flipXBox ++ (cellBoxes 1 1 g.c11).map flipXBox ++
      (cellBoxes 2 1 g.c21).map flipXBox).Perm
      (cellBoxes 0 1 (flipD g.c21) ++ cellBoxes 1 1 (flipD g.c11) ++ cellBoxes 2 1 (flipD g.c01)) :=
    (list_perm_three_rev _ _ _).trans
      (((cellBoxes_flipX 2 1 h21).append (cellBoxes_flipX 1 1 h11)).append (cellBoxes_flipX 0 1 h01))
  have r2 : ((cellBoxes 0 2 g.c02).map flipXBox ++ (cellBoxes 1 2 g.c12).map flipXBox ++
      (cellBoxes 2 2 g.c22).map flipXBox).Perm
      (cellBoxes 0 2 (flipD g.c22) ++ cellBoxes 1 2 (flipD g.c12) ++ cellBoxes 2 2 (flipD g.c02)) :=
    (list_perm_three_rev _ _ _).trans
      (((cellBoxes_flipX 2 2 h22).append (cellBoxes_flipX 1 2 h12)).append (cellBoxes_flipX 0 2 h02))
  simpa [List.append_assoc] using (r0.append r1).append r2

private theorem initBoxesList_flipY {g : Grid} (hg : g.inRange) :
    ((initBoxesList g).map flipYBox).Perm (initBoxesList g.flipY) := by
  rcases hg with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  dsimp [initBoxesList, Grid.flipY]
  simp only [List.map_append]
  have r0 : ((cellBoxes 0 0 g.c00).map flipYBox ++ (cellBoxes 1 0 g.c10).map flipYBox ++
      (cellBoxes 2 0 g.c20).map flipYBox).Perm
      (cellBoxes 0 2 (flipD g.c00) ++ cellBoxes 1 2 (flipD g.c10) ++ cellBoxes 2 2 (flipD g.c20)) :=
    ((cellBoxes_flipY 0 0 h00).append (cellBoxes_flipY 1 0 h10)).append (cellBoxes_flipY 2 0 h20)
  have r1 : ((cellBoxes 0 1 g.c01).map flipYBox ++ (cellBoxes 1 1 g.c11).map flipYBox ++
      (cellBoxes 2 1 g.c21).map flipYBox).Perm
      (cellBoxes 0 1 (flipD g.c01) ++ cellBoxes 1 1 (flipD g.c11) ++ cellBoxes 2 1 (flipD g.c21)) :=
    ((cellBoxes_flipY 0 1 h01).append (cellBoxes_flipY 1 1 h11)).append (cellBoxes_flipY 2 1 h21)
  have r2 : ((cellBoxes 0 2 g.c02).map flipYBox ++ (cellBoxes 1 2 g.c12).map flipYBox ++
      (cellBoxes 2 2 g.c22).map flipYBox).Perm
      (cellBoxes 0 0 (flipD g.c02) ++ cellBoxes 1 0 (flipD g.c12) ++ cellBoxes 2 0 (flipD g.c22)) :=
    ((cellBoxes_flipY 0 2 h02).append (cellBoxes_flipY 1 2 h12)).append (cellBoxes_flipY 2 2 h22)
  have hrev := list_perm_three_rev
    ((cellBoxes 0 0 g.c00).map flipYBox ++ (cellBoxes 1 0 g.c10).map flipYBox ++ (cellBoxes 2 0 g.c20).map flipYBox)
    ((cellBoxes 0 1 g.c01).map flipYBox ++ (cellBoxes 1 1 g.c11).map flipYBox ++ (cellBoxes 2 1 g.c21).map flipYBox)
    ((cellBoxes 0 2 g.c02).map flipYBox ++ (cellBoxes 1 2 g.c12).map flipYBox ++ (cellBoxes 2 2 g.c22).map flipYBox)
  simpa [List.append_assoc] using hrev.trans ((r2.append r1).append r0)

private theorem initBoxesList_swapXY {g : Grid} (hg : g.inRange) :
    ((initBoxesList g).map swapXYBox).Perm (initBoxesList g.swapXY) := by
  rcases hg with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  dsimp [initBoxesList, Grid.swapXY]
  simp only [List.map_append]
  have hsw := list_perm_swapXY
    ((cellBoxes 0 0 g.c00).map swapXYBox) ((cellBoxes 1 0 g.c10).map swapXYBox) ((cellBoxes 2 0 g.c20).map swapXYBox)
    ((cellBoxes 0 1 g.c01).map swapXYBox) ((cellBoxes 1 1 g.c11).map swapXYBox) ((cellBoxes 2 1 g.c21).map swapXYBox)
    ((cellBoxes 0 2 g.c02).map swapXYBox) ((cellBoxes 1 2 g.c12).map swapXYBox) ((cellBoxes 2 2 g.c22).map swapXYBox)
  have hall :
      ((cellBoxes 0 0 g.c00).map swapXYBox ++ (cellBoxes 0 1 g.c01).map swapXYBox ++ (cellBoxes 0 2 g.c02).map swapXYBox ++
       (cellBoxes 1 0 g.c10).map swapXYBox ++ (cellBoxes 1 1 g.c11).map swapXYBox ++ (cellBoxes 1 2 g.c12).map swapXYBox ++
       (cellBoxes 2 0 g.c20).map swapXYBox ++ (cellBoxes 2 1 g.c21).map swapXYBox ++ (cellBoxes 2 2 g.c22).map swapXYBox).Perm
      (cellBoxes 0 0 g.c00 ++ cellBoxes 1 0 g.c01 ++ cellBoxes 2 0 g.c02 ++
       cellBoxes 0 1 g.c10 ++ cellBoxes 1 1 g.c11 ++ cellBoxes 2 1 g.c12 ++
       cellBoxes 0 2 g.c20 ++ cellBoxes 1 2 g.c21 ++ cellBoxes 2 2 g.c22) :=
    ((((((((cellBoxes_swapXY 0 0 h00).append (cellBoxes_swapXY 0 1 h01)).append (cellBoxes_swapXY 0 2 h02)).append
      (cellBoxes_swapXY 1 0 h10)).append (cellBoxes_swapXY 1 1 h11)).append (cellBoxes_swapXY 1 2 h12)).append
      (cellBoxes_swapXY 2 0 h20)).append (cellBoxes_swapXY 2 1 h21)).append (cellBoxes_swapXY 2 2 h22)
  exact hsw.trans hall

private theorem realizesGrid_transport {g g' : Grid} {T : Box → Box}
    {tx ty : ℝ → ℝ → ℝ}
    (hL1 : (initBoxesList g).length = 12)
    (hperm : ((initBoxesList g).map T).Perm (initBoxesList g'))
    (hT : ∀ b ∈ initBoxesList g, ∀ u v : ℝ, inBox b u v → inBox (T b) (tx u v) (ty u v))
    {x y : Fin 12 → ℝ} (hr : RealizesGrid g x y) :
    RealizesGrid g' (fun i => tx (x i) (y i)) (fun i => ty (x i) (y i)) := by
  rcases hr with ⟨e, he⟩
  have hmap_len : ((initBoxesList g).map T).length = 12 := by simp [hL1]
  have hL2 : (initBoxesList g').length = 12 := by
    have := hperm.length_eq.symm
    omega
  obtain ⟨σ, hσ⟩ := perm_exists_equiv hperm
  have hσ_len : ∀ k : Fin 12, (σ ⟨k.val, by omega⟩).val < 12 := by
    intro k
    have := (σ ⟨k.val, by omega⟩).isLt
    omega
  let σ12 : Equiv.Perm (Fin 12) :=
    ⟨fun k => ⟨(σ ⟨k.val, by omega⟩).val, hσ_len k⟩,
     fun k => ⟨(σ.symm ⟨k.val, by omega⟩).val, by
       have := (σ.symm ⟨k.val, by omega⟩).isLt
       omega⟩,
     fun k => Fin.ext (by
       have := congrArg Fin.val (σ.symm_apply_apply ⟨k.val, by omega⟩)
       dsimp at this ⊢
       exact this),
     fun k => Fin.ext (by
       have := congrArg Fin.val (σ.apply_symm_apply ⟨k.val, by omega⟩)
       dsimp at this ⊢
       exact this)⟩
  refine ⟨σ12.trans e, ?_⟩
  intro i
  dsimp [initBoxes, Function.comp_def]
  rw [boxesOfList_get _ hL2 i]
  have hget := hσ ⟨i.toFin.val, by omega⟩
  rw [hget]
  have hlt1 : (σ ⟨i.toFin.val, by omega⟩).val < (initBoxesList g).length := by
    have := hσ_len i.toFin; omega
  have hmap : ((initBoxesList g).map T)[(σ ⟨i.toFin.val, by omega⟩).val] =
      T ((initBoxesList g)[(σ12 i.toFin).val]'(by omega)) := by
    rw [List.getElem_map]
    rfl
  rw [hmap]
  have hmem : (initBoxesList g)[(σ12 i.toFin).val]'(by omega) ∈ initBoxesList g :=
    List.getElem_mem _
  have hbox_orig := he (Idx.ofFin (σ12 i.toFin))
  have hget_orig := boxesOfList_get (initBoxesList g) hL1 (Idx.ofFin (σ12 i.toFin))
  dsimp [initBoxes] at hbox_orig
  rw [hget_orig] at hbox_orig
  simp only [Idx.toFin_ofFin] at hbox_orig
  exact hT _ hmem (x (e (σ12 i.toFin))) (y (e (σ12 i.toFin))) hbox_orig

private theorem realizesGrid_flipX {g : Grid} (hg : g.inRange)
    (hL : (initBoxesList g).length = 12) {x y : Fin 12 → ℝ} (hr : RealizesGrid g x y) :
    RealizesGrid g.flipX (flipXCoords x y).1 (flipXCoords x y).2 := by
  refine realizesGrid_transport (tx := fun u _ => 15 - u) (ty := fun _ v => v)
    hL (initBoxesList_flipX hg) ?_ hr
  intro b hb u v hin
  exact inBox_flipX (initBoxesList_le30000 hg b hb).1 hin

private theorem realizesGrid_flipY {g : Grid} (hg : g.inRange)
    (hL : (initBoxesList g).length = 12) {x y : Fin 12 → ℝ} (hr : RealizesGrid g x y) :
    RealizesGrid g.flipY (flipYCoords x y).1 (flipYCoords x y).2 := by
  refine realizesGrid_transport (tx := fun u _ => u) (ty := fun _ v => 15 - v)
    hL (initBoxesList_flipY hg) ?_ hr
  intro b hb u v hin
  exact inBox_flipY (initBoxesList_le30000 hg b hb).2 hin

private theorem realizesGrid_swapXY {g : Grid} (hg : g.inRange)
    (hL : (initBoxesList g).length = 12) {x y : Fin 12 → ℝ} (hr : RealizesGrid g x y) :
    RealizesGrid g.swapXY (swapXYCoords x y).1 (swapXYCoords x y).2 := by
  refine realizesGrid_transport (tx := fun _ v => v) (ty := fun u _ => u)
    hL (initBoxesList_swapXY hg) ?_ hr
  intro b _ u v hin
  exact inBox_swapXY hin

private theorem total_flipX {g : Grid} (hg : g.inRange)
    (htot : cellCnt g.c00 + cellCnt g.c10 + cellCnt g.c20 +
      cellCnt g.c01 + cellCnt g.c11 + cellCnt g.c21 +
      cellCnt g.c02 + cellCnt g.c12 + cellCnt g.c22 = 12) :
    cellCnt g.flipX.c00 + cellCnt g.flipX.c10 + cellCnt g.flipX.c20 +
      cellCnt g.flipX.c01 + cellCnt g.flipX.c11 + cellCnt g.flipX.c21 +
      cellCnt g.flipX.c02 + cellCnt g.flipX.c12 + cellCnt g.flipX.c22 = 12 := by
  rcases hg with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  dsimp [Grid.flipX]
  rw [cellCnt_flipD h20, cellCnt_flipD h10, cellCnt_flipD h00,
      cellCnt_flipD h21, cellCnt_flipD h11, cellCnt_flipD h01,
      cellCnt_flipD h22, cellCnt_flipD h12, cellCnt_flipD h02]
  omega

private theorem total_swapXY {g : Grid}
    (htot : cellCnt g.c00 + cellCnt g.c10 + cellCnt g.c20 +
      cellCnt g.c01 + cellCnt g.c11 + cellCnt g.c21 +
      cellCnt g.c02 + cellCnt g.c12 + cellCnt g.c22 = 12) :
    cellCnt g.swapXY.c00 + cellCnt g.swapXY.c10 + cellCnt g.swapXY.c20 +
      cellCnt g.swapXY.c01 + cellCnt g.swapXY.c11 + cellCnt g.swapXY.c21 +
      cellCnt g.swapXY.c02 + cellCnt g.swapXY.c12 + cellCnt g.swapXY.c22 = 12 := by
  dsimp [Grid.swapXY]
  omega

theorem realizesGrid_sym {g : Grid} (hg : g.inRange)
    (htot : cellCnt g.c00 + cellCnt g.c10 + cellCnt g.c20 +
      cellCnt g.c01 + cellCnt g.c11 + cellCnt g.c21 +
      cellCnt g.c02 + cellCnt g.c12 + cellCnt g.c22 = 12)
    (s : Fin 8) {x y : Fin 12 → ℝ} (hr : RealizesGrid g x y) :
    RealizesGrid (g.sym s) (symCoords s x y).1 (symCoords s x y).2 := by
  have hL := initBoxesList_length hg htot
  fin_cases s <;> dsimp [Grid.sym, symCoords]
  · exact hr
  · exact realizesGrid_flipX hg hL hr
  · exact realizesGrid_flipY hg hL hr
  · exact realizesGrid_flipY (Grid.flipX_inRange hg)
      (initBoxesList_length (Grid.flipX_inRange hg) (total_flipX hg htot))
      (realizesGrid_flipX hg hL hr)
  · exact realizesGrid_swapXY hg hL hr
  · exact realizesGrid_flipX (Grid.swapXY_inRange hg)
      (initBoxesList_length (Grid.swapXY_inRange hg) (total_swapXY htot))
      (realizesGrid_swapXY hg hL hr)
  · exact realizesGrid_flipY (Grid.swapXY_inRange hg)
      (initBoxesList_length (Grid.swapXY_inRange hg) (total_swapXY htot))
      (realizesGrid_swapXY hg hL hr)
  · exact realizesGrid_flipY (Grid.flipX_inRange (Grid.swapXY_inRange hg))
      (initBoxesList_length (Grid.flipX_inRange (Grid.swapXY_inRange hg))
        (total_flipX (Grid.swapXY_inRange hg) (total_swapXY htot)))
      (realizesGrid_flipX (Grid.swapXY_inRange hg)
        (initBoxesList_length (Grid.swapXY_inRange hg) (total_swapXY htot))
        (realizesGrid_swapXY hg hL hr))

/-! ## 3x3 Coarse Partition and Geometric Pruning -/

noncomputable def thirdIdx (z : ℝ) : Fin 3 :=
  if z ≤ 5 then 0 else if z ≤ 10 then 1 else 2

private theorem thirdIdx_bounds {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 15) :
    5 * ((thirdIdx z).val : ℝ) ≤ z ∧ z ≤ 5 * ((thirdIdx z).val : ℝ) + 5 := by
  unfold thirdIdx
  split_ifs with h1 h2
  · exact ⟨by simp; linarith, by simp; linarith⟩
  · exact ⟨by simp; linarith, by simp; linarith⟩
  · exact ⟨by simp; linarith, by simp; linarith⟩

private theorem cell_card_le_two {x y : Fin 12 → ℝ}
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (c r : Fin 3) :
    (Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = r).card ≤ 2 := by
  by_contra! hgt
  let S := Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = r
  have hc3 : 3 ≤ S.card := hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hc3
  have hb : ∀ i ∈ T, 5 * (c.val : ℝ) ≤ x i ∧ x i ≤ 5 * (c.val : ℝ) + 5 ∧
      5 * (r.val : ℝ) ≤ y i ∧ y i ≤ 5 * (r.val : ℝ) + 5 := by
    intro i hi
    have hm := Finset.mem_filter.mp (hTS hi)
    have bx := thirdIdx_bounds ⟨(hw i).1, (hw i).2.1⟩
    have by' := thirdIdx_bounds ⟨(hw i).2.2.1, (hw i).2.2.2⟩
    rw [hm.2.1] at bx
    rw [hm.2.2] at by'
    exact ⟨bx.1, bx.2, by'.1, by'.2⟩
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hiT⟩ := hTne
  have hT1 : (T.erase i).card = 2 := by rw [Finset.card_erase_of_mem hiT, hTcard]
  obtain ⟨j, hjT1⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase i).card)
  have hij : j ≠ i := (Finset.mem_erase.mp hjT1).1
  have hjT : j ∈ T := (Finset.mem_erase.mp hjT1).2
  have hT2 : ((T.erase i).erase j).card = 1 := by rw [Finset.card_erase_of_mem hjT1, hT1]
  obtain ⟨k, hkT2⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase i).erase j).card)
  have hkj : k ≠ j := (Finset.mem_erase.mp hkT2).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkT2).2).1
  have hkT : k ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hkT2).2).2
  have sep_x {a b : Fin 12} (ha : a ∈ T) (hb' : b ∈ T) (hab : a ≠ b) : 3 ≤ |x a - x b| := by
    have ba := hb a ha
    have bb := hb b hb'
    have hdx : |x b - x a| ≤ 5 := by rw [abs_le]; constructor <;> linarith
    have hdy : |y b - y a| ≤ 5 := by rw [abs_le]; constructor <;> linarith
    have hdc := (double_cell hdx hdy (hp a b hab)).1
    simpa [abs_sub_comm] using hdc
  have d1 := sep_x hiT hjT hij.symm
  have d2 := sep_x hjT hkT hkj.symm
  have d3 := sep_x hiT hkT hki.symm
  have hxi := hb i hiT
  have hxj := hb j hjT
  have hxk := hb k hkT
  rw [le_abs'] at d1 d2 d3
  rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2 <;> rcases d3 with d3 | d3 <;> linarith

private theorem double_cell_diag {x y : Fin 12 → ℝ} {i j : Fin 12}
    {a b : ℝ}
    (hi : a ≤ x i ∧ x i ≤ a + 5 ∧ b ≤ y i ∧ y i ≤ b + 5)
    (hj : a ≤ x j ∧ x j ≤ a + 5 ∧ b ≤ y j ∧ y j ≤ b + 5)
    (hsep : 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    ((x i ≤ a + 2 ∧ y i ≤ b + 2 ∧ a + 3 ≤ x j ∧ b + 3 ≤ y j) ∨
     (x j ≤ a + 2 ∧ y j ≤ b + 2 ∧ a + 3 ≤ x i ∧ b + 3 ≤ y i)) ∨
    ((x i ≤ a + 2 ∧ b + 3 ≤ y i ∧ a + 3 ≤ x j ∧ y j ≤ b + 2) ∨
     (x j ≤ a + 2 ∧ b + 3 ≤ y j ∧ a + 3 ≤ x i ∧ y i ≤ b + 2)) := by
  have hdx : |x j - x i| ≤ 5 := by rw [abs_le]; constructor <;> linarith
  have hdy : |y j - y i| ≤ 5 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨sx, sy⟩ := double_cell hdx hdy hsep
  rw [le_abs'] at sx sy
  rcases sx with sx | sx <;> rcases sy with sy | sy
  · left; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · right; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem strip_of_six_col {x y : Fin 12 → ℝ}
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {c : Fin 3}
    (hc : 6 ≤ (Finset.univ.filter fun i => thirdIdx (x i) = c).card) :
    IsDiamond x y := by
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hc
  refine one_strip_unique x y hw hp S hScard (a := 5 * (c.val : ℝ)) ?_
  intro i hi
  have hmem := (Finset.mem_filter.mp (hSsub hi)).2
  have bx := thirdIdx_bounds ⟨(hw i).1, (hw i).2.1⟩
  rw [hmem] at bx
  exact ⟨bx.1, by linarith [bx.2]⟩

private theorem no_L_triple_geom {px py qx qy rx ry : ℝ}
    (hpx : 3 ≤ px ∧ px ≤ 5) (hpy : 3 ≤ py ∧ py ≤ 5)
    (hqx : 5 ≤ qx ∧ qx ≤ 7) (hqy : 0 ≤ qy ∧ qy ≤ 2)
    (hrx : 0 ≤ rx ∧ rx ≤ 2) (hry : 5 ≤ ry ∧ ry ≤ 7)
    (hpq : 34 ≤ (qx - px) ^ 2 + (qy - py) ^ 2)
    (hpr : 34 ≤ (rx - px) ^ 2 + (ry - py) ^ 2) : False := by
  have qx2 : (qx - px) ^ 2 ≤ (7 - px) ^ 2 :=
    sq_span (a := qx) (b := px) (lo := px) (w := 7 - px)
      ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
  have qy2 : (qy - py) ^ 2 ≤ py ^ 2 := by
    have := sq_span (a := qy) (b := py) (lo := 0) (w := py)
      ⟨hqy.1, by linarith⟩ ⟨by linarith, by linarith⟩
    simpa using this
  have rx2 : (rx - px) ^ 2 ≤ px ^ 2 := by
    have := sq_span (a := rx) (b := px) (lo := 0) (w := px)
      ⟨hrx.1, by linarith⟩ ⟨by linarith, by linarith⟩
    simpa using this
  have ry2 : (ry - py) ^ 2 ≤ (7 - py) ^ 2 :=
    sq_span (a := ry) (b := py) (lo := py) (w := 7 - py)
      ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
  have bx : px ^ 2 + (7 - px) ^ 2 ≤ 29 := by
    nlinarith only [mul_nonneg (show 0 ≤ px - 3 by linarith) (show 0 ≤ 5 - px by linarith)]
  have by' : py ^ 2 + (7 - py) ^ 2 ≤ 29 := by
    nlinarith only [mul_nonneg (show 0 ≤ py - 3 by linarith) (show 0 ≤ 5 - py by linarith)]
  linarith

private theorem inBox_to_real {b : Box} {x y : ℝ} (h : inBox b x y) :
    (b.xlo : ℝ) / (Q : ℝ) ≤ x ∧ x ≤ (b.xhi : ℝ) / (Q : ℝ) ∧
    (b.ylo : ℝ) / (Q : ℝ) ≤ y ∧ y ≤ (b.yhi : ℝ) / (Q : ℝ) := by
  have hQ : (0 : ℝ) < (Q : ℝ) := by norm_num [Q]
  refine ⟨(div_le_iff₀ hQ).mpr ?_, (le_div_iff₀ hQ).mpr ?_,
          (div_le_iff₀ hQ).mpr ?_, (le_div_iff₀ hQ).mpr ?_⟩ <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem forall₂_two_mem {α β : Type*} {R : α → β → Prop} {ps : List α} {b0 b1 : β}
    (h : List.Forall₂ R ps [b0, b1]) : ∃ p0 p1, ps = [p0, p1] ∧ R p0 b0 ∧ R p1 b1 := by
  cases h with
  | cons h0 h =>
    cases h with
    | cons h1 h2 =>
      cases h2
      exact ⟨_, _, rfl, h0, h1⟩

private theorem corner_of_cell_2 {c r : Fin 3} {x y : Fin 12 → ℝ}
    {ps : List (Fin 12)}
    (hf : List.Forall₂ (fun i b => inBox b (x i) (y i)) ps (cellBoxes c.val r.val 2)) :
    ∃ p0 p1 : Fin 12, ps = [p0, p1] ∧ p0 ≠ p1 ∧
      5 * (c.val : ℝ) ≤ x p0 ∧ x p0 ≤ 5 * (c.val : ℝ) + 2 ∧
      5 * (r.val : ℝ) ≤ y p0 ∧ y p0 ≤ 5 * (r.val : ℝ) + 2 ∧
      5 * (c.val : ℝ) + 3 ≤ x p1 ∧ x p1 ≤ 5 * (c.val : ℝ) + 5 ∧
      5 * (r.val : ℝ) + 3 ≤ y p1 ∧ y p1 ≤ 5 * (r.val : ℝ) + 5 := by
  dsimp [cellBoxes] at hf
  obtain ⟨p0, p1, hps, h0, h1⟩ := forall₂_two_mem hf
  have b0 := inBox_to_real h0
  have b1 := inBox_to_real h1
  dsimp [Q] at b0 b1
  push_cast at b0 b1
  have hne : p0 ≠ p1 := by
    rintro rfl
    linarith [b0.2.1, b1.1]
  refine ⟨p0, p1, hps, hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [b0.1, b0.2.1, b0.2.2.1, b0.2.2.2, b1.1, b1.2.1, b1.2.2.1, b1.2.2.2]

private theorem corner_of_cell_3 {c r : Fin 3} {x y : Fin 12 → ℝ}
    {ps : List (Fin 12)}
    (hf : List.Forall₂ (fun i b => inBox b (x i) (y i)) ps (cellBoxes c.val r.val 3)) :
    ∃ p0 p1 : Fin 12, ps = [p0, p1] ∧ p0 ≠ p1 ∧
      5 * (c.val : ℝ) ≤ x p0 ∧ x p0 ≤ 5 * (c.val : ℝ) + 2 ∧
      5 * (r.val : ℝ) + 3 ≤ y p0 ∧ y p0 ≤ 5 * (r.val : ℝ) + 5 ∧
      5 * (c.val : ℝ) + 3 ≤ x p1 ∧ x p1 ≤ 5 * (c.val : ℝ) + 5 ∧
      5 * (r.val : ℝ) ≤ y p1 ∧ y p1 ≤ 5 * (r.val : ℝ) + 2 := by
  dsimp [cellBoxes] at hf
  obtain ⟨p0, p1, hps, h0, h1⟩ := forall₂_two_mem hf
  have b0 := inBox_to_real h0
  have b1 := inBox_to_real h1
  dsimp [Q] at b0 b1
  push_cast at b0 b1
  have hne : p0 ≠ p1 := by
    rintro rfl
    linarith [b0.2.1, b1.1]
  refine ⟨p0, p1, hps, hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [b0.1, b0.2.1, b0.2.2.1, b0.2.2.2, b1.1, b1.2.1, b1.2.2.1, b1.2.2.2]

private theorem corner_conflict_cells {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {i j : Fin 12} (hdisj : i ≠ j)
    {ax bx : ℝ} (hxi : |x i - ax| ≤ 2) (hyi : |y i - bx| ≤ 2)
    (hxj : |x j - ax| ≤ 2) (hyj : |y j - bx| ≤ 2) : False := by
  have hc := corner_conflict hxi hyi hxj hyj
  have hs := hp j i hdisj.symm
  linarith

private structure CellInfo (x y : Fin 12 → ℝ) (c r : Fin 3) where
  s : Nat
  s_lt : s < 4
  ps : List (Fin 12)
  nodup : ps.Nodup
  mem_iff : ∀ i : Fin 12, i ∈ ps ↔ thirdIdx (x i) = c ∧ thirdIdx (y i) = r
  realizes : List.Forall₂ (fun i b => inBox b (x i) (y i)) ps (cellBoxes c.val r.val s)

private theorem cellInfo_len {x y : Fin 12 → ℝ} {c r : Fin 3} (info : CellInfo x y c r) :
    info.ps.length = cellCnt info.s := by
  rw [info.realizes.length_eq, cellBoxes_length c.val r.val info.s_lt]

private theorem cellInfo_card {x y : Fin 12 → ℝ} {c r : Fin 3} (info : CellInfo x y c r) :
    cellCnt info.s = (Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = r).card := by
  rw [← cellInfo_len info, ← List.toFinset_card_of_nodup info.nodup]
  congr 1
  ext i
  simp [info.mem_iff]

private theorem classifyCell {x y : Fin 12 → ℝ}
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (c r : Fin 3) : Nonempty (CellInfo x y c r) := by
  classical
  let S := Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = r
  have hle : S.card ≤ 2 := cell_card_le_two hw hp c r
  by_cases h0 : S.card = 0
  · have hEmpty : ∀ i, ¬ (thirdIdx (x i) = c ∧ thirdIdx (y i) = r) := by
      intro i hi
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [Finset.card_eq_zero.mp h0] at this
      exact Finset.notMem_empty i this
    exact ⟨⟨0, by decide, [], List.nodup_nil, fun i => by simp [hEmpty i], List.Forall₂.nil⟩⟩
  · by_cases h1 : S.card = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hmem : thirdIdx (x i) = c ∧ thirdIdx (y i) = r := by
        have : i ∈ S := hi ▸ Finset.mem_singleton_self i
        exact (Finset.mem_filter.mp this).2
      have hiff : ∀ k, k ∈ [i] ↔ thirdIdx (x k) = c ∧ thirdIdx (y k) = r := by
        intro k
        constructor
        · intro hk; simp only [List.mem_singleton] at hk; subst hk; exact hmem
        · intro hk
          have : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          rw [hi, Finset.mem_singleton] at this
          simp [this]
      have bx := thirdIdx_bounds ⟨(hw i).1, (hw i).2.1⟩
      have by' := thirdIdx_bounds ⟨(hw i).2.2.1, (hw i).2.2.2⟩
      rw [hmem.1] at bx
      rw [hmem.2] at by'
      have hin : inBox ⟨5 * c.val * Q, 5 * c.val * Q + 5 * Q, 5 * r.val * Q, 5 * r.val * Q + 5 * Q⟩ (x i) (y i) := by
        dsimp [inBox, Q]
        push_cast
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bx.1, bx.2, by'.1, by'.2]
      exact ⟨⟨1, by decide, [i], List.nodup_singleton i, hiff,
        List.Forall₂.cons hin List.Forall₂.nil⟩⟩
    · have h2 : S.card = 2 := by omega
      obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp h2
      have hiS : i ∈ S := hS ▸ Finset.mem_insert_self i {j}
      have hjS : j ∈ S := hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      have hmi := (Finset.mem_filter.mp hiS).2
      have hmj := (Finset.mem_filter.mp hjS).2
      have bxi := thirdIdx_bounds ⟨(hw i).1, (hw i).2.1⟩
      have byi := thirdIdx_bounds ⟨(hw i).2.2.1, (hw i).2.2.2⟩
      have bxj := thirdIdx_bounds ⟨(hw j).1, (hw j).2.1⟩
      have byj := thirdIdx_bounds ⟨(hw j).2.2.1, (hw j).2.2.2⟩
      rw [hmi.1] at bxi; rw [hmi.2] at byi
      rw [hmj.1] at bxj; rw [hmj.2] at byj
      have hdiag := double_cell_diag
        ⟨bxi.1, bxi.2, byi.1, byi.2⟩ ⟨bxj.1, bxj.2, byj.1, byj.2⟩ (hp i j hij)
      have hiff_ij : ∀ k, k ∈ [i, j] ↔ thirdIdx (x k) = c ∧ thirdIdx (y k) = r := by
        intro k
        constructor
        · intro hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl <;> assumption
        · intro hk
          have : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          rw [hS, Finset.mem_insert, Finset.mem_singleton] at this
          simpa using this
      have hiff_ji : ∀ k, k ∈ [j, i] ↔ thirdIdx (x k) = c ∧ thirdIdx (y k) = r := by
        intro k; simpa [or_comm] using hiff_ij k
      have hnodup_ij : ([i, j] : List (Fin 12)).Nodup := by simp [hij]
      have hnodup_ji : ([j, i] : List (Fin 12)).Nodup := by simp [hij.symm]
      by_cases h2case : (x i ≤ 5 * (c.val : ℝ) + 2 ∧ y i ≤ 5 * (r.val : ℝ) + 2 ∧
          5 * (c.val : ℝ) + 3 ≤ x j ∧ 5 * (r.val : ℝ) + 3 ≤ y j) ∨
          (x j ≤ 5 * (c.val : ℝ) + 2 ∧ y j ≤ 5 * (r.val : ℝ) + 2 ∧
          5 * (c.val : ℝ) + 3 ≤ x i ∧ 5 * (r.val : ℝ) + 3 ≤ y i)
      · by_cases hij_ord : x i ≤ 5 * (c.val : ℝ) + 2 ∧ y i ≤ 5 * (r.val : ℝ) + 2 ∧
            5 * (c.val : ℝ) + 3 ≤ x j ∧ 5 * (r.val : ℝ) + 3 ≤ y j
        · refine ⟨⟨2, by decide, [i, j], hnodup_ij, hiff_ij, ?_⟩⟩
          refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
          · dsimp [inBox, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxi.1, byi.1, hij_ord.1, hij_ord.2.1]
          · dsimp [inBox, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxj.2, byj.2, hij_ord.2.2.1, hij_ord.2.2.2]
        · have hji_ord := h2case.resolve_left hij_ord
          refine ⟨⟨2, by decide, [j, i], hnodup_ji, hiff_ji, ?_⟩⟩
          refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
          · dsimp [inBox, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxj.1, byj.1, hji_ord.1, hji_ord.2.1]
          · dsimp [inBox, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxi.2, byi.2, hji_ord.2.2.1, hji_ord.2.2.2]
      · have h3case := hdiag.resolve_left h2case
        by_cases hij_ord : x i ≤ 5 * (c.val : ℝ) + 2 ∧ 5 * (r.val : ℝ) + 3 ≤ y i ∧
            5 * (c.val : ℝ) + 3 ≤ x j ∧ y j ≤ 5 * (r.val : ℝ) + 2
        · refine ⟨⟨3, by decide, [i, j], hnodup_ij, hiff_ij, ?_⟩⟩
          refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
          · dsimp [inBox, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxi.1, byi.2, hij_ord.1, hij_ord.2.1]
          · dsimp [inBox, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxj.2, byj.1, hij_ord.2.2.1, hij_ord.2.2.2]
        · have hji_ord := h3case.resolve_left hij_ord
          refine ⟨⟨3, by decide, [j, i], hnodup_ji, hiff_ji, ?_⟩⟩
          refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
          · dsimp [inBox, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxj.1, byj.2, hji_ord.1, hji_ord.2.1]
          · dsimp [inBox, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxi.2, byi.1, hji_ord.2.2.1, hji_ord.2.2.2]

private theorem disjoint_cellInfos {x y : Fin 12 → ℝ} {c1 r1 c2 r2 : Fin 3}
    (hdiff : (c1, r1) ≠ (c2, r2))
    (i1 : CellInfo x y c1 r1) (i2 : CellInfo x y c2 r2) :
    List.Disjoint i1.ps i2.ps := by
  intro k hk1 hk2
  have m1 := (i1.mem_iff k).mp hk1
  have m2 := (i2.mem_iff k).mp hk2
  apply hdiff
  exact Prod.ext (m1.1.symm.trans m2.1) (m1.2.symm.trans m2.2)

private theorem cellInfo_disj_pt {x y : Fin 12 → ℝ} {c1 r1 c2 r2 : Fin 3}
    (hdiff : (c1, r1) ≠ (c2, r2))
    (i1 : CellInfo x y c1 r1) (i2 : CellInfo x y c2 r2)
    {p q : Fin 12} (hp : p ∈ i1.ps) (hq : q ∈ i2.ps) : p ≠ q := by
  rintro rfl
  exact disjoint_cellInfos hdiff i1 i2 hp hq

private theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private theorem row_sum_eq {x y : Fin 12 → ℝ} (r : Fin 3)
    (i0 : CellInfo x y 0 r) (i1 : CellInfo x y 1 r) (i2 : CellInfo x y 2 r) :
    cellCnt i0.s + cellCnt i1.s + cellCnt i2.s =
      (Finset.univ.filter fun i => thirdIdx (y i) = r).card := by
  rw [cellInfo_card i0, cellInfo_card i1, cellInfo_card i2]
  have hpart : (Finset.univ.filter fun i => thirdIdx (y i) = r) =
      (Finset.univ.filter fun i => thirdIdx (x i) = 0 ∧ thirdIdx (y i) = r) ∪
      (Finset.univ.filter fun i => thirdIdx (x i) = 1 ∧ thirdIdx (y i) = r) ∪
      (Finset.univ.filter fun i => thirdIdx (x i) = 2 ∧ thirdIdx (y i) = r) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hr
      rcases fin3_cases (thirdIdx (x i)) with h | h | h
      · left; left; exact ⟨h, hr⟩
      · left; right; exact ⟨h, hr⟩
      · right; exact ⟨h, hr⟩
    · rintro ((⟨_, hr⟩ | ⟨_, hr⟩) | ⟨_, hr⟩) <;> exact hr
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rw [Finset.disjoint_left]
    intro i ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha.1] at hb; exact absurd hb.1 (by decide)
  · rw [Finset.disjoint_left]
    intro i ha hb
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases ha with ⟨hx, _⟩ | ⟨hx, _⟩
    · rw [hx] at hb; exact absurd hb.1 (by decide)
    · rw [hx] at hb; exact absurd hb.1 (by decide)

private theorem col_sum_eq {x y : Fin 12 → ℝ} (c : Fin 3)
    (i0 : CellInfo x y c 0) (i1 : CellInfo x y c 1) (i2 : CellInfo x y c 2) :
    cellCnt i0.s + cellCnt i1.s + cellCnt i2.s =
      (Finset.univ.filter fun i => thirdIdx (x i) = c).card := by
  rw [cellInfo_card i0, cellInfo_card i1, cellInfo_card i2]
  have hpart : (Finset.univ.filter fun i => thirdIdx (x i) = c) =
      (Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = 0) ∪
      (Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = 1) ∪
      (Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = 2) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hc
      rcases fin3_cases (thirdIdx (y i)) with h | h | h
      · left; left; exact ⟨hc, h⟩
      · left; right; exact ⟨hc, h⟩
      · right; exact ⟨hc, h⟩
    · rintro ((⟨hc, _⟩ | ⟨hc, _⟩) | ⟨hc, _⟩) <;> exact hc
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rw [Finset.disjoint_left]
    intro i ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha.2] at hb; exact absurd hb.2 (by decide)
  · rw [Finset.disjoint_left]
    intro i ha hb
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases ha with ⟨_, hy⟩ | ⟨_, hy⟩
    · rw [hy] at hb; exact absurd hb.2 (by decide)
    · rw [hy] at hb; exact absurd hb.2 (by decide)

private theorem horiz_no_conflict {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {c r : Fin 3} (hc : c.val + 1 < 3)
    (iL : CellInfo x y c r) (iR : CellInfo x y ⟨c.val + 1, hc⟩ r) :
    ¬ ((iL.s = 2 ∧ iR.s = 3) ∨ (iL.s = 3 ∧ iR.s = 2)) := by
  have hdiff : (c, r) ≠ (⟨c.val + 1, hc⟩, r) := by
    intro h; have := congrArg (fun p : Fin 3 × Fin 3 => p.1.val) h; dsimp at this; omega
  rintro (⟨hsL, hsR⟩ | ⟨hsL, hsR⟩)
  · have hfL := iL.realizes; rw [hsL] at hfL
    have hfR := iR.realizes; rw [hsR] at hfR
    obtain ⟨_, pL, hpsL, _, _, _, _, _, hxL1, hxL2, hyL1, hyL2⟩ := corner_of_cell_2 hfL
    obtain ⟨pR, _, hpsR, _, hxR1, hxR2, hyR1, hyR2, _, _, _, _⟩ := corner_of_cell_3 hfR
    have hpL : pL ∈ iL.ps := by simp [hpsL]
    have hpR : pR ∈ iR.ps := by simp [hpsR]
    have hne := cellInfo_disj_pt hdiff iL iR hpL hpR
    have hc1 : ((⟨c.val + 1, hc⟩ : Fin 3).val : ℝ) = (c.val : ℝ) + 1 := by simp
    rw [hc1] at hxR1 hxR2
    exact corner_conflict_cells hp hne
      (ax := 5 * (c.val : ℝ) + 5) (bx := 5 * (r.val : ℝ) + 5)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have hfL := iL.realizes; rw [hsL] at hfL
    have hfR := iR.realizes; rw [hsR] at hfR
    obtain ⟨_, pL, hpsL, _, _, _, _, _, hxL1, hxL2, hyL1, hyL2⟩ := corner_of_cell_3 hfL
    obtain ⟨pR, _, hpsR, _, hxR1, hxR2, hyR1, hyR2, _, _, _, _⟩ := corner_of_cell_2 hfR
    have hpL : pL ∈ iL.ps := by simp [hpsL]
    have hpR : pR ∈ iR.ps := by simp [hpsR]
    have hne := cellInfo_disj_pt hdiff iL iR hpL hpR
    have hc1 : ((⟨c.val + 1, hc⟩ : Fin 3).val : ℝ) = (c.val : ℝ) + 1 := by simp
    rw [hc1] at hxR1 hxR2
    exact corner_conflict_cells hp hne
      (ax := 5 * (c.val : ℝ) + 5) (bx := 5 * (r.val : ℝ))
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem vert_no_conflict {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {c r : Fin 3} (hr : r.val + 1 < 3)
    (iB : CellInfo x y c r) (iT : CellInfo x y c ⟨r.val + 1, hr⟩) :
    ¬ ((iB.s = 2 ∧ iT.s = 3) ∨ (iB.s = 3 ∧ iT.s = 2)) := by
  have hdiff : (c, r) ≠ (c, ⟨r.val + 1, hr⟩) := by
    intro h; have := congrArg (fun p : Fin 3 × Fin 3 => p.2.val) h; dsimp at this; omega
  rintro (⟨hsB, hsT⟩ | ⟨hsB, hsT⟩)
  · have hfB := iB.realizes; rw [hsB] at hfB
    have hfT := iT.realizes; rw [hsT] at hfT
    obtain ⟨_, pB, hpsB, _, _, _, _, _, hxB1, hxB2, hyB1, hyB2⟩ := corner_of_cell_2 hfB
    obtain ⟨_, pT, hpsT, _, _, _, _, _, hxT1, hxT2, hyT1, hyT2⟩ := corner_of_cell_3 hfT
    have hpB : pB ∈ iB.ps := by simp [hpsB]
    have hpT : pT ∈ iT.ps := by simp [hpsT]
    have hne := cellInfo_disj_pt hdiff iB iT hpB hpT
    have hr1 : ((⟨r.val + 1, hr⟩ : Fin 3).val : ℝ) = (r.val : ℝ) + 1 := by simp
    rw [hr1] at hyT1 hyT2
    exact corner_conflict_cells hp hne
      (ax := 5 * (c.val : ℝ) + 5) (bx := 5 * (r.val : ℝ) + 5)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have hfB := iB.realizes; rw [hsB] at hfB
    have hfT := iT.realizes; rw [hsT] at hfT
    obtain ⟨pB, _, hpsB, _, hxB1, hxB2, hyB1, hyB2, _, _, _, _⟩ := corner_of_cell_3 hfB
    obtain ⟨pT, _, hpsT, _, hxT1, hxT2, hyT1, hyT2, _, _, _, _⟩ := corner_of_cell_2 hfT
    have hpB : pB ∈ iB.ps := by simp [hpsB]
    have hpT : pT ∈ iT.ps := by simp [hpsT]
    have hne := cellInfo_disj_pt hdiff iB iT hpB hpT
    have hr1 : ((⟨r.val + 1, hr⟩ : Fin 3).val : ℝ) = (r.val : ℝ) + 1 := by simp
    rw [hr1] at hyT1 hyT2
    exact corner_conflict_cells hp hne
      (ax := 5 * (c.val : ℝ)) (bx := 5 * (r.val : ℝ) + 5)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem diag2_no_conflict {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {c r : Fin 3} (hc : c.val + 1 < 3) (hr : r.val + 1 < 3)
    (iBL : CellInfo x y c r) (iTR : CellInfo x y ⟨c.val + 1, hc⟩ ⟨r.val + 1, hr⟩) :
    ¬ (iBL.s = 2 ∧ iTR.s = 2) := by
  have hdiff : (c, r) ≠ (⟨c.val + 1, hc⟩, ⟨r.val + 1, hr⟩) := by
    intro h; have := congrArg (fun p : Fin 3 × Fin 3 => p.1.val) h; dsimp at this; omega
  rintro ⟨hsBL, hsTR⟩
  have hfBL := iBL.realizes; rw [hsBL] at hfBL
  have hfTR := iTR.realizes; rw [hsTR] at hfTR
  obtain ⟨_, pBL, hpsBL, _, _, _, _, _, hxBL1, hxBL2, hyBL1, hyBL2⟩ := corner_of_cell_2 hfBL
  obtain ⟨pTR, _, hpsTR, _, hxTR1, hxTR2, hyTR1, hyTR2, _, _, _, _⟩ := corner_of_cell_2 hfTR
  have hpBL : pBL ∈ iBL.ps := by simp [hpsBL]
  have hpTR : pTR ∈ iTR.ps := by simp [hpsTR]
  have hne := cellInfo_disj_pt hdiff iBL iTR hpBL hpTR
  have hc1 : ((⟨c.val + 1, hc⟩ : Fin 3).val : ℝ) = (c.val : ℝ) + 1 := by simp
  have hr1 : ((⟨r.val + 1, hr⟩ : Fin 3).val : ℝ) = (r.val : ℝ) + 1 := by simp
  rw [hc1] at hxTR1 hxTR2; rw [hr1] at hyTR1 hyTR2
  exact corner_conflict_cells hp hne
    (ax := 5 * (c.val : ℝ) + 5) (bx := 5 * (r.val : ℝ) + 5)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem diag3_no_conflict {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {c r : Fin 3} (hc : c.val + 1 < 3) (hr : r.val + 1 < 3)
    (iBR : CellInfo x y ⟨c.val + 1, hc⟩ r) (iTL : CellInfo x y c ⟨r.val + 1, hr⟩) :
    ¬ (iBR.s = 3 ∧ iTL.s = 3) := by
  have hdiff : (⟨c.val + 1, hc⟩, r) ≠ (c, ⟨r.val + 1, hr⟩) := by
    intro h; have := congrArg (fun p : Fin 3 × Fin 3 => p.1.val) h; dsimp at this; omega
  rintro ⟨hsBR, hsTL⟩
  have hfBR := iBR.realizes; rw [hsBR] at hfBR
  have hfTL := iTL.realizes; rw [hsTL] at hfTL
  obtain ⟨pBR, _, hpsBR, _, hxBR1, hxBR2, hyBR1, hyBR2, _, _, _, _⟩ := corner_of_cell_3 hfBR
  obtain ⟨_, pTL, hpsTL, _, _, _, _, _, hxTL1, hxTL2, hyTL1, hyTL2⟩ := corner_of_cell_3 hfTL
  have hpBR : pBR ∈ iBR.ps := by simp [hpsBR]
  have hpTL : pTL ∈ iTL.ps := by simp [hpsTL]
  have hne := cellInfo_disj_pt hdiff iBR iTL hpBR hpTL
  have hc1 : ((⟨c.val + 1, hc⟩ : Fin 3).val : ℝ) = (c.val : ℝ) + 1 := by simp
  have hr1 : ((⟨r.val + 1, hr⟩ : Fin 3).val : ℝ) = (r.val : ℝ) + 1 := by simp
  rw [hc1] at hxBR1 hxBR2; rw [hr1] at hyTL1 hyTL2
  exact corner_conflict_cells hp hne
    (ax := 5 * (c.val : ℝ) + 5) (bx := 5 * (r.val : ℝ) + 5)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem no_L_triple_combinatorial {a b c d : Nat}
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (h1 : ¬ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)))
    (h2 : ¬ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2)))
    (h3 : ¬ ((a = 2 ∧ c = 3) ∨ (a = 3 ∧ c = 2)))
    (h4 : ¬ ((b = 2 ∧ d = 3) ∨ (b = 3 ∧ d = 2)))
    (h5 : ¬ (a = 2 ∧ d = 2))
    (h6 : ¬ (b = 3 ∧ c = 3))
    (h7 : ¬ (a = 2 ∧ b = 2 ∧ c = 2))
    (h8 : ¬ (d = 2 ∧ b = 2 ∧ c = 2))
    (h9 : ¬ (b = 3 ∧ a = 3 ∧ d = 3))
    (h10 : ¬ (c = 3 ∧ a = 3 ∧ d = 3)) :
    (if 2 ≤ a then 1 else 0) + (if 2 ≤ b then 1 else 0) +
      (if 2 ≤ c then 1 else 0) + (if 2 ≤ d then 1 else 0) ≤ 2 := by
  by_cases ha2 : 2 ≤ a <;> by_cases hb2 : 2 ≤ b <;> by_cases hc2 : 2 ≤ c <;> by_cases hd2 : 2 ≤ d <;>
    simp only [ha2, hb2, hc2, hd2, ↓reduceIte]
  · rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl <;>
      rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl <;>
      rcases (show c = 2 ∨ c = 3 by omega) with rfl | rfl <;> simp_all
  · rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl <;>
      rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl <;>
      rcases (show c = 2 ∨ c = 3 by omega) with rfl | rfl <;> simp_all
  · rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl <;>
      rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl <;>
      rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl <;> simp_all
  · decide
  · rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl <;>
      rcases (show c = 2 ∨ c = 3 by omega) with rfl | rfl <;>
      rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl <;> simp_all
  · decide
  · decide
  · decide
  · rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl <;>
      rcases (show c = 2 ∨ c = 3 by omega) with rfl | rfl <;>
      rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl <;> simp_all
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem no_L_triple_block {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {c r : Fin 3} (hc : c.val + 1 < 3) (hr : r.val + 1 < 3)
    (i00 : CellInfo x y c r)
    (i10 : CellInfo x y ⟨c.val + 1, hc⟩ r)
    (i01 : CellInfo x y c ⟨r.val + 1, hr⟩)
    (i11 : CellInfo x y ⟨c.val + 1, hc⟩ ⟨r.val + 1, hr⟩) :
    (if 2 ≤ i00.s then 1 else 0) + (if 2 ≤ i10.s then 1 else 0) +
      (if 2 ≤ i01.s then 1 else 0) + (if 2 ≤ i11.s then 1 else 0) ≤ 2 := by
  have h00_lt := i00.s_lt
  have h10_lt := i10.s_lt
  have h01_lt := i01.s_lt
  have h11_lt := i11.s_lt
  have hc1 : ((⟨c.val + 1, hc⟩ : Fin 3).val : ℝ) = (c.val : ℝ) + 1 := by simp
  have hr1 : ((⟨r.val + 1, hr⟩ : Fin 3).val : ℝ) = (r.val : ℝ) + 1 := by simp
  have hc_00_10 := horiz_no_conflict hp hc i00 i10
  have hc_01_11 := horiz_no_conflict hp hc i01 i11
  have vc_00_01 := vert_no_conflict hp hr i00 i01
  have vc_10_11 := vert_no_conflict hp hr i10 i11
  have dc_2 := diag2_no_conflict hp hc hr i00 i11
  have dc_3 := diag3_no_conflict hp hc hr i10 i01
  have hd_00_10_01 : ¬ (i00.s = 2 ∧ i10.s = 2 ∧ i01.s = 2) := by
    rintro ⟨s00, s10, s01⟩
    have f00 := i00.realizes; rw [s00] at f00
    have f10 := i10.realizes; rw [s10] at f10
    have f01 := i01.realizes; rw [s01] at f01
    obtain ⟨_, p, hpp_s, _, _, _, _, _, px1, px2, py1, py2⟩ := corner_of_cell_2 f00
    obtain ⟨q, _, hqq_s, _, qx1, qx2, qy1, qy2, _, _, _, _⟩ := corner_of_cell_2 f10
    obtain ⟨t, _, hrr_s, _, rx1, rx2, ry1, ry2, _, _, _, _⟩ := corner_of_cell_2 f01
    rw [hc1] at qx1 qx2; rw [hr1] at ry1 ry2
    have hpp : p ∈ i00.ps := by simp [hpp_s]
    have hqq : q ∈ i10.ps := by simp [hqq_s]
    have hrr : t ∈ i01.ps := by simp [hrr_s]
    have hpq_ne := cellInfo_disj_pt (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.1.val) h; dsimp at this; omega) i00 i10 hpp hqq
    have hpr_ne := cellInfo_disj_pt (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.2.val) h; dsimp at this; omega) i00 i01 hpp hrr
    apply no_L_triple_geom (px := x p - 5 * (c.val : ℝ)) (py := y p - 5 * (r.val : ℝ))
      (qx := x q - 5 * (c.val : ℝ)) (qy := y q - 5 * (r.val : ℝ))
      (rx := x t - 5 * (c.val : ℝ)) (ry := y t - 5 * (r.val : ℝ))
      ⟨by linarith only [px1], by linarith only [px2]⟩ ⟨by linarith only [py1], by linarith only [py2]⟩
      ⟨by linarith only [qx1], by linarith only [qx2]⟩ ⟨by linarith only [qy1], by linarith only [qy2]⟩
      ⟨by linarith only [rx1], by linarith only [rx2]⟩ ⟨by linarith only [ry1], by linarith only [ry2]⟩
    · nlinarith only [hp p q hpq_ne]
    · nlinarith only [hp p t hpr_ne]
  have hd_11_10_01 : ¬ (i11.s = 2 ∧ i10.s = 2 ∧ i01.s = 2) := by
    rintro ⟨s11, s10, s01⟩
    have f11 := i11.realizes; rw [s11] at f11
    have f10 := i10.realizes; rw [s10] at f10
    have f01 := i01.realizes; rw [s01] at f01
    obtain ⟨p, _, hpp_s, _, px1, px2, py1, py2, _, _, _, _⟩ := corner_of_cell_2 f11
    obtain ⟨_, q, hqq_s, _, _, _, _, _, qx1, qx2, qy1, qy2⟩ := corner_of_cell_2 f10
    obtain ⟨_, t, hrr_s, _, _, _, _, _, rx1, rx2, ry1, ry2⟩ := corner_of_cell_2 f01
    rw [hc1] at px1 px2 qx1 qx2; rw [hr1] at py1 py2 ry1 ry2
    have hpp : p ∈ i11.ps := by simp [hpp_s]
    have hqq : q ∈ i10.ps := by simp [hqq_s]
    have hrr : t ∈ i01.ps := by simp [hrr_s]
    have hpq_ne := cellInfo_disj_pt (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.2.val) h; dsimp at this; omega) i11 i10 hpp hqq
    have hpr_ne := cellInfo_disj_pt (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.1.val) h; dsimp at this; omega) i11 i01 hpp hrr
    apply no_L_triple_geom (px := 5 * (c.val : ℝ) + 10 - x p) (py := 5 * (r.val : ℝ) + 10 - y p)
      (qx := 5 * (c.val : ℝ) + 10 - x t) (qy := 5 * (r.val : ℝ) + 10 - y t)
      (rx := 5 * (c.val : ℝ) + 10 - x q) (ry := 5 * (r.val : ℝ) + 10 - y q)
      ⟨by linarith only [px2], by linarith only [px1]⟩ ⟨by linarith only [py2], by linarith only [py1]⟩
      ⟨by linarith only [rx2], by linarith only [rx1]⟩ ⟨by linarith only [ry2], by linarith only [ry1]⟩
      ⟨by linarith only [qx2], by linarith only [qx1]⟩ ⟨by linarith only [qy2], by linarith only [qy1]⟩
    · nlinarith only [hp p t hpr_ne]
    · nlinarith only [hp p q hpq_ne]
  have hd_10_00_11 : ¬ (i10.s = 3 ∧ i00.s = 3 ∧ i11.s = 3) := by
    rintro ⟨s10, s00, s11⟩
    have f10 := i10.realizes; rw [s10] at f10
    have f00 := i00.realizes; rw [s00] at f00
    have f11 := i11.realizes; rw [s11] at f11
    obtain ⟨p, _, hpp_s, _, px1, px2, py1, py2, _, _, _, _⟩ := corner_of_cell_3 f10
    obtain ⟨_, q, hqq_s, _, _, _, _, _, qx1, qx2, qy1, qy2⟩ := corner_of_cell_3 f00
    obtain ⟨_, t, hrr_s, _, _, _, _, _, rx1, rx2, ry1, ry2⟩ := corner_of_cell_3 f11
    rw [hc1] at px1 px2 rx1 rx2; rw [hr1] at ry1 ry2
    have hpp : p ∈ i10.ps := by simp [hpp_s]
    have hqq : q ∈ i00.ps := by simp [hqq_s]
    have hrr : t ∈ i11.ps := by simp [hrr_s]
    have hpq_ne := cellInfo_disj_pt (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.1.val) h; dsimp at this; omega) i10 i00 hpp hqq
    have hpr_ne := cellInfo_disj_pt (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.2.val) h; dsimp at this; omega) i10 i11 hpp hrr
    apply no_L_triple_geom (px := 5 * (c.val : ℝ) + 10 - x p) (py := y p - 5 * (r.val : ℝ))
      (qx := 5 * (c.val : ℝ) + 10 - x q) (qy := y q - 5 * (r.val : ℝ))
      (rx := 5 * (c.val : ℝ) + 10 - x t) (ry := y t - 5 * (r.val : ℝ))
      ⟨by linarith only [px2], by linarith only [px1]⟩ ⟨by linarith only [py1], by linarith only [py2]⟩
      ⟨by linarith only [qx2], by linarith only [qx1]⟩ ⟨by linarith only [qy1], by linarith only [qy2]⟩
      ⟨by linarith only [rx2], by linarith only [rx1]⟩ ⟨by linarith only [ry1], by linarith only [ry2]⟩
    · nlinarith only [hp p q hpq_ne]
    · nlinarith only [hp p t hpr_ne]
  have hd_01_00_11 : ¬ (i01.s = 3 ∧ i00.s = 3 ∧ i11.s = 3) := by
    rintro ⟨s01, s00, s11⟩
    have f01 := i01.realizes; rw [s01] at f01
    have f00 := i00.realizes; rw [s00] at f00
    have f11 := i11.realizes; rw [s11] at f11
    obtain ⟨_, p, hpp_s, _, _, _, _, _, px1, px2, py1, py2⟩ := corner_of_cell_3 f01
    obtain ⟨q, _, hqq_s, _, qx1, qx2, qy1, qy2, _, _, _, _⟩ := corner_of_cell_3 f00
    obtain ⟨t, _, hrr_s, _, rx1, rx2, ry1, ry2, _, _, _, _⟩ := corner_of_cell_3 f11
    rw [hc1] at rx1 rx2; rw [hr1] at py1 py2 ry1 ry2
    have hpp : p ∈ i01.ps := by simp [hpp_s]
    have hqq : q ∈ i00.ps := by simp [hqq_s]
    have hrr : t ∈ i11.ps := by simp [hrr_s]
    have hpq_ne := cellInfo_disj_pt (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.2.val) h; dsimp at this; omega) i01 i00 hpp hqq
    have hpr_ne := cellInfo_disj_pt (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.1.val) h; dsimp at this; omega) i01 i11 hpp hrr
    apply no_L_triple_geom (px := x p - 5 * (c.val : ℝ)) (py := 5 * (r.val : ℝ) + 10 - y p)
      (qx := x t - 5 * (c.val : ℝ)) (qy := 5 * (r.val : ℝ) + 10 - y t)
      (rx := x q - 5 * (c.val : ℝ)) (ry := 5 * (r.val : ℝ) + 10 - y q)
      ⟨by linarith only [px1], by linarith only [px2]⟩ ⟨by linarith only [py2], by linarith only [py1]⟩
      ⟨by linarith only [rx1], by linarith only [rx2]⟩ ⟨by linarith only [ry2], by linarith only [ry1]⟩
      ⟨by linarith only [qx1], by linarith only [qx2]⟩ ⟨by linarith only [qy2], by linarith only [qy1]⟩
    · nlinarith only [hp p t hpr_ne]
    · nlinarith only [hp p q hpq_ne]
  exact no_L_triple_combinatorial h00_lt h10_lt h01_lt h11_lt
    hc_00_10 hc_01_11 vc_00_01 vc_10_11 dc_2 dc_3
    hd_00_10_01 hd_11_10_01 hd_10_00_11 hd_01_00_11

private theorem validRow_of_props {a b c : Nat}
    (hsum : cellCnt a + cellCnt b + cellCnt c ≤ 5)
    (hab : ¬ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)))
    (hbc : ¬ ((b = 2 ∧ c = 3) ∨ (b = 3 ∧ c = 2))) :
    validRow a b c = true := by
  dsimp [validRow]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, Nat.ble_eq]
  simp only [not_or, not_and_or] at hab hbc
  exact ⟨hsum, ⟨⟨⟨hab.1, hab.2⟩, hbc.1⟩, hbc.2⟩⟩

private theorem compatRows_of_props {a0 b0 c0 a1 b1 c1 : Nat}
    (v0 : ¬ ((a0 = 2 ∧ a1 = 3) ∨ (a0 = 3 ∧ a1 = 2)))
    (v1 : ¬ ((b0 = 2 ∧ b1 = 3) ∨ (b0 = 3 ∧ b1 = 2)))
    (v2 : ¬ ((c0 = 2 ∧ c1 = 3) ∨ (c0 = 3 ∧ c1 = 2)))
    (d2a : ¬ (a0 = 2 ∧ b1 = 2))
    (d2b : ¬ (b0 = 2 ∧ c1 = 2))
    (d3a : ¬ (b0 = 3 ∧ a1 = 3))
    (d3b : ¬ (c0 = 3 ∧ b1 = 3))
    (l0 : (if 2 ≤ a0 then 1 else 0) + (if 2 ≤ b0 then 1 else 0) +
      (if 2 ≤ a1 then 1 else 0) + (if 2 ≤ b1 then 1 else 0) ≤ 2)
    (l1 : (if 2 ≤ b0 then 1 else 0) + (if 2 ≤ c0 then 1 else 0) +
      (if 2 ≤ b1 then 1 else 0) + (if 2 ≤ c1 then 1 else 0) ≤ 2) :
    compatRows (a0, b0, c0) (a1, b1, c1) = true := by
  dsimp [compatRows]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, Nat.ble_eq]
  simp only [not_or, not_and_or] at v0 v1 v2 d2a d2b d3a d3b
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0.1, v0.2⟩, v1.1⟩, v1.2⟩, v2.1⟩, v2.2⟩, d2a⟩, d2b⟩, d3a⟩, d3b⟩, l0, l1⟩

private theorem forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => simpa using h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

private theorem nodup_append_disjoint {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : List.Disjoint l₁ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha, ht⟩
    refine List.nodup_cons.mpr ⟨?_, ih ht fun k hk => hd (List.mem_cons_of_mem a hk)⟩
    intro hmem
    rcases List.mem_append.mp hmem with hat | hal2
    · exact ha hat
    · exact hd (List.Mem.head t) hal2

private theorem nodup_cell_append {x y : Fin 12 → ℝ} {l : List (Fin 12)} {S : List (Fin 3 × Fin 3)}
    (hl : l.Nodup ∧ ∀ k ∈ l, (thirdIdx (x k), thirdIdx (y k)) ∈ S)
    {c r : Fin 3} (info : CellInfo x y c r) (hnot : (c, r) ∉ S) :
    (l ++ info.ps).Nodup ∧ ∀ k ∈ l ++ info.ps, (thirdIdx (x k), thirdIdx (y k)) ∈ (c, r) :: S := by
  refine ⟨nodup_append_disjoint hl.1 info.nodup ?_, ?_⟩
  · intro k hkl hkinfo
    have hkS := hl.2 k hkl
    have hkcr := (info.mem_iff k).mp hkinfo
    rw [hkcr.1, hkcr.2] at hkS
    exact hnot hkS
  · intro k hk
    rcases List.mem_append.mp hk with hkl | hkinfo
    · exact List.mem_cons_of_mem _ (hl.2 k hkl)
    · have hkcr := (info.mem_iff k).mp hkinfo
      rw [hkcr.1, hkcr.2]
      exact List.Mem.head S

private theorem forall₂_getElem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (k : Nat) (hk1 : k < l₁.length) (hk2 : k < l₂.length) :
    R l₁[k] l₂[k] := by
  induction h generalizing k with
  | nil => simp at hk1
  | cons hab htl ih =>
    cases k with
    | zero => exact hab
    | succ m => exact ih m (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

theorem extract_valid_grid (x y : Fin 12 → ℝ)
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    (IsDiamond x y ∨ IsDiamond y x) ∨
      ∃ g : Grid, validGrid g = true ∧ g.inRange ∧ RealizesGrid g x y := by
  by_cases hcol : ∃ c : Fin 3, 6 ≤ (Finset.univ.filter fun i => thirdIdx (x i) = c).card
  · obtain ⟨c, hc⟩ := hcol
    exact Or.inl (Or.inl (strip_of_six_col hw hp hc))
  by_cases hrow : ∃ r : Fin 3, 6 ≤ (Finset.univ.filter fun i => thirdIdx (y i) = r).card
  · obtain ⟨r, hr⟩ := hrow
    have hw' : ∀ i, 0 ≤ y i ∧ y i ≤ 15 ∧ 0 ≤ x i ∧ x i ≤ 15 :=
      fun i => ⟨(hw i).2.2.1, (hw i).2.2.2, (hw i).1, (hw i).2.1⟩
    exact Or.inl (Or.inr (strip_of_six_col hw' (fun i j h => by nlinarith only [hp i j h]) hr))
  push_neg at hcol hrow
  have hcol_le : ∀ c : Fin 3, (Finset.univ.filter fun i => thirdIdx (x i) = c).card ≤ 5 :=
    fun c => Nat.lt_succ_iff.mp (hcol c)
  have hrow_le : ∀ r : Fin 3, (Finset.univ.filter fun i => thirdIdx (y i) = r).card ≤ 5 :=
    fun r => Nat.lt_succ_iff.mp (hrow r)
  obtain ⟨i00⟩ := classifyCell hw hp 0 0
  obtain ⟨i10⟩ := classifyCell hw hp 1 0
  obtain ⟨i20⟩ := classifyCell hw hp 2 0
  obtain ⟨i01⟩ := classifyCell hw hp 0 1
  obtain ⟨i11⟩ := classifyCell hw hp 1 1
  obtain ⟨i21⟩ := classifyCell hw hp 2 1
  obtain ⟨i02⟩ := classifyCell hw hp 0 2
  obtain ⟨i12⟩ := classifyCell hw hp 1 2
  obtain ⟨i22⟩ := classifyCell hw hp 2 2
  let g : Grid := ⟨i00.s, i10.s, i20.s, i01.s, i11.s, i21.s, i02.s, i12.s, i22.s⟩
  have hg_range : g.inRange :=
    ⟨i00.s_lt, i10.s_lt, i20.s_lt, i01.s_lt, i11.s_lt, i21.s_lt, i02.s_lt, i12.s_lt, i22.s_lt⟩
  have hr0 : cellCnt i00.s + cellCnt i10.s + cellCnt i20.s ≤ 5 := by
    rw [row_sum_eq 0 i00 i10 i20]; exact hrow_le 0
  have hr1 : cellCnt i01.s + cellCnt i11.s + cellCnt i21.s ≤ 5 := by
    rw [row_sum_eq 1 i01 i11 i21]; exact hrow_le 1
  have hr2 : cellCnt i02.s + cellCnt i12.s + cellCnt i22.s ≤ 5 := by
    rw [row_sum_eq 2 i02 i12 i22]; exact hrow_le 2
  have hc0 : cellCnt i00.s + cellCnt i01.s + cellCnt i02.s ≤ 5 := by
    rw [col_sum_eq 0 i00 i01 i02]; exact hcol_le 0
  have hc1 : cellCnt i10.s + cellCnt i11.s + cellCnt i12.s ≤ 5 := by
    rw [col_sum_eq 1 i10 i11 i12]; exact hcol_le 1
  have hc2 : cellCnt i20.s + cellCnt i21.s + cellCnt i22.s ≤ 5 := by
    rw [col_sum_eq 2 i20 i21 i22]; exact hcol_le 2
  have htot : cellCnt i00.s + cellCnt i10.s + cellCnt i20.s +
      cellCnt i01.s + cellCnt i11.s + cellCnt i21.s +
      cellCnt i02.s + cellCnt i12.s + cellCnt i22.s = 12 := by
    have hpart : (Finset.univ : Finset (Fin 12)) =
        (Finset.univ.filter fun i => thirdIdx (y i) = 0) ∪
        (Finset.univ.filter fun i => thirdIdx (y i) = 1) ∪
        (Finset.univ.filter fun i => thirdIdx (y i) = 2) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases fin3_cases (thirdIdx (y i)) with h | h | h
      · left; left; exact h
      · left; right; exact h
      · right; exact h
    have h12 : (Finset.univ : Finset (Fin 12)).card = 12 := by simp
    have r0e := row_sum_eq 0 i00 i10 i20
    have r1e := row_sum_eq 1 i01 i11 i21
    have r2e := row_sum_eq 2 i02 i12 i22
    have hdisj1 : Disjoint
        (Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 0)
        (Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 1) := by
      rw [Finset.disjoint_left]; intro i ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [ha] at hb; exact absurd hb (by decide)
    have hdisj2 : Disjoint
        ((Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 0) ∪
         (Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 1))
        (Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 2) := by
      rw [Finset.disjoint_left]; intro i ha hb
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases ha with h0 | h1
      · rw [h0] at hb; exact absurd hb (by decide)
      · rw [h1] at hb; exact absurd hb (by decide)
    have hsum : ((Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 0) ∪
        (Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 1) ∪
        (Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 2)).card = 12 := by
      rw [← hpart]; simp
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at hsum
    omega
  have hvalid : validGrid g = true := by
    dsimp [validGrid, g]
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i00.s_lt, i10.s_lt⟩, i20.s_lt⟩, i01.s_lt⟩, i11.s_lt⟩, i21.s_lt⟩,
      i02.s_lt⟩, i12.s_lt⟩, i22.s_lt⟩,
      validRow_of_props hr0 (horiz_no_conflict hp (c := 0) (r := 0) (by decide) i00 i10)
        (horiz_no_conflict hp (c := 1) (r := 0) (by decide) i10 i20)⟩,
      validRow_of_props hr1 (horiz_no_conflict hp (c := 0) (r := 1) (by decide) i01 i11)
        (horiz_no_conflict hp (c := 1) (r := 1) (by decide) i11 i21)⟩,
      validRow_of_props hr2 (horiz_no_conflict hp (c := 0) (r := 2) (by decide) i02 i12)
        (horiz_no_conflict hp (c := 1) (r := 2) (by decide) i12 i22)⟩,
      compatRows_of_props
        (vert_no_conflict hp (c := 0) (r := 0) (by decide) i00 i01)
        (vert_no_conflict hp (c := 1) (r := 0) (by decide) i10 i11)
        (vert_no_conflict hp (c := 2) (r := 0) (by decide) i20 i21)
        (diag2_no_conflict hp (c := 0) (r := 0) (by decide) (by decide) i00 i11)
        (diag2_no_conflict hp (c := 1) (r := 0) (by decide) (by decide) i10 i21)
        (diag3_no_conflict hp (c := 0) (r := 0) (by decide) (by decide) i10 i01)
        (diag3_no_conflict hp (c := 1) (r := 0) (by decide) (by decide) i20 i11)
        (no_L_triple_block hp (c := 0) (r := 0) (by decide) (by decide) i00 i10 i01 i11)
        (no_L_triple_block hp (c := 1) (r := 0) (by decide) (by decide) i10 i20 i11 i21)⟩,
      compatRows_of_props
        (vert_no_conflict hp (c := 0) (r := 1) (by decide) i01 i02)
        (vert_no_conflict hp (c := 1) (r := 1) (by decide) i11 i12)
        (vert_no_conflict hp (c := 2) (r := 1) (by decide) i21 i22)
        (diag2_no_conflict hp (c := 0) (r := 1) (by decide) (by decide) i01 i12)
        (diag2_no_conflict hp (c := 1) (r := 1) (by decide) (by decide) i11 i22)
        (diag3_no_conflict hp (c := 0) (r := 1) (by decide) (by decide) i11 i02)
        (diag3_no_conflict hp (c := 1) (r := 1) (by decide) (by decide) i21 i12)
        (no_L_triple_block hp (c := 0) (r := 1) (by decide) (by decide) i01 i11 i02 i12)
        (no_L_triple_block hp (c := 1) (r := 1) (by decide) (by decide) i11 i21 i12 i22)⟩,
      htot⟩, hc0⟩, hc1⟩, hc2⟩
  let psAll : List (Fin 12) :=
    i00.ps ++ i10.ps ++ i20.ps ++ i01.ps ++ i11.ps ++ i21.ps ++ i02.ps ++ i12.ps ++ i22.ps
  have hfor : List.Forall₂ (fun i b => inBox b (x i) (y i)) psAll (initBoxesList g) := by
    dsimp [psAll, initBoxesList, g]
    exact forall₂_append (forall₂_append (forall₂_append (forall₂_append (forall₂_append
      (forall₂_append (forall₂_append (forall₂_append i00.realizes i10.realizes)
        i20.realizes) i01.realizes) i11.realizes) i21.realizes) i02.realizes)
      i12.realizes) i22.realizes
  have hpsLen : psAll.length = 12 := by
    rw [hfor.length_eq]
    exact initBoxesList_length hg_range htot
  have hnodup : psAll.Nodup := by
    have h0 : i00.ps.Nodup ∧ ∀ k ∈ i00.ps, (thirdIdx (x k), thirdIdx (y k)) ∈ [(0, 0)] :=
      ⟨i00.nodup, fun k hk => by
        have hm := (i00.mem_iff k).mp hk
        rw [hm.1, hm.2]
        exact List.Mem.head []⟩
    have h1 := nodup_cell_append h0 i10 (by decide)
    have h2 := nodup_cell_append h1 i20 (by decide)
    have h3 := nodup_cell_append h2 i01 (by decide)
    have h4 := nodup_cell_append h3 i11 (by decide)
    have h5 := nodup_cell_append h4 i21 (by decide)
    have h6 := nodup_cell_append h5 i02 (by decide)
    have h7 := nodup_cell_append h6 i12 (by decide)
    exact (nodup_cell_append h7 i22 (by decide)).1
  let getPt : Fin 12 → Fin 12 := fun k => psAll[k.val]'(by omega)
  have hinj : Function.Injective getPt := by
    intro a b hab
    have h : (⟨a.val, by omega⟩ : Fin psAll.length) = ⟨b.val, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hnodup hab
    have hval := congrArg Fin.val h
    exact Fin.ext hval
  let e := Equiv.ofBijective getPt ((Fintype.bijective_iff_injective_and_card getPt).2 ⟨hinj, rfl⟩)
  refine Or.inr ⟨g, hvalid, hg_range, e, fun i => ?_⟩
  have hL := initBoxesList_length hg_range htot
  dsimp [initBoxes, Function.comp_def]
  rw [boxesOfList_get _ hL i]
  exact forall₂_getElem hfor i.toFin.val (by omega) (by omega)

/-! ## Global Optimality, Strip Alternative, and Global Uniqueness -/

private theorem isDiamond_comp_perm {x y : Fin 12 → ℝ} {e : Equiv.Perm (Fin 12)}
    (h : IsDiamond (x ∘ e) (y ∘ e)) : IsDiamond x y := by
  rcases h with ⟨e2, fl, h2⟩
  exact ⟨e2.trans e, fl, fun i => by simpa [Equiv.trans_apply, Function.comp_def] using h2 i⟩

theorem global_unique (x y : Fin 12 → ℝ)
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    IsDiamond x y ∨ IsDiamond y x := by
  rcases extract_valid_grid x y walls pairs with hdiam | ⟨g, hg, hg_range, hreal⟩
  · exact hdiam
  · obtain ⟨c, hc⟩ := all_valid_grids_certified g hg
    rw [decodeKey_canonKey hg_range] at hc
    let s := g.canonSym
    let x' := (symCoords s x y).1
    let y' := (symCoords s x y).2
    have htot : cellCnt g.c00 + cellCnt g.c10 + cellCnt g.c20 +
        cellCnt g.c01 + cellCnt g.c11 + cellCnt g.c21 +
        cellCnt g.c02 + cellCnt g.c12 + cellCnt g.c22 = 12 := by
      dsimp [validGrid] at hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      exact hg.1.1.1.2
    have hreal' : RealizesGrid g.canon x' y' := realizesGrid_sym hg_range htot s hreal
    rcases hreal' with ⟨e, he⟩
    have hw' := symCoords_walls s walls
    have hp' := symCoords_pairs s pairs
    have hdiam' := Cert.sound c hc
      (fun i => hw' (e i))
      (fun i j hij => hp' (e i) (e j) (e.injective.ne hij))
      he
    have hdiam'' : IsDiamond x' y' ∨ IsDiamond y' x' :=
      hdiam'.imp isDiamond_comp_perm isDiamond_comp_perm
    exact symCoords_diamond_back s hdiam''

def StripAlternative : Prop :=
  ∀ x y : Fin 12 → ℝ,
    (∀ i, 0 < x i ∧ x i < 15 ∧ 0 < y i ∧ y i < 15) →
    (∀ i j, i ≠ j → 34 < (x j - x i) ^ 2 + (y j - y i) ^ 2) →
    HasSixInStrip x ∨ HasSixInStrip y

theorem strip_alternative : StripAlternative := by
  intro x y hw hp
  exfalso
  have hw0 : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15 :=
    fun i => ⟨(hw i).1.le, (hw i).2.1.le, (hw i).2.2.1.le, (hw i).2.2.2.le⟩
  have hp0 : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2 :=
    fun i j h => (hp i j h).le
  rcases global_unique x y hw0 hp0 with ⟨e, flip, h⟩ | ⟨e, flip, h⟩
  · have hy0 := (h 0).2
    norm_num [node] at hy0
    linarith [(hw (e 0)).2.2.1]
  · have hy0 := (h 0).2
    norm_num [node] at hy0
    linarith [(hw (e 0)).1]

end PackingResearch.Twelve

namespace PackingResearch

noncomputable def twelveRadius : ℝ := Twelve.radius

theorem twelveFeasible : Feasible 12 twelveRadius := Twelve.feasible

theorem twelveOptimal : IsOptimal 12 twelveRadius :=
  Twelve.optimal_of_strip_alternative Twelve.strip_alternative

theorem twelveUpperBound : GlobalUpperBound 12 twelveRadius := twelveOptimal.2

theorem twelveUnique {p : Fin 12 → ℝ × ℝ} (hp : ValidPacking twelveRadius p) :
    ∃ (e : Equiv.Perm (Fin 12)) (flip swap : Bool), ∀ i,
      let c := if swap then ((p (e i)).2, (p (e i)).1) else p (e i)
      (if flip then 1 - c.1 else c.1) = twelveRadius + (Twelve.node i).1 * Twelve.unit ∧
      c.2 = twelveRadius + (Twelve.node i).2 * Twelve.unit := by
  obtain ⟨_, walls, pairs⟩ := hp
  have hu : 0 < Twelve.unit := by unfold Twelve.unit; positivity
  have scale : 15 * Twelve.unit + 2 * twelveRadius = 1 := by
    unfold twelveRadius Twelve.radius Twelve.unit
    field_simp
  have rr : (2 * twelveRadius) ^ 2 = 34 * Twelve.unit ^ 2 := by
    unfold twelveRadius Twelve.radius
    ring_nf
    nlinarith only [congrArg (fun z : ℝ => Twelve.unit ^ 2 * z)
      (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 34))]
  let x (i : Fin 12) : ℝ := ((p i).1 - twelveRadius) / Twelve.unit
  let y (i : Fin 12) : ℝ := ((p i).2 - twelveRadius) / Twelve.unit
  have hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15 := by
    intro i
    obtain ⟨a, b, c, d⟩ := walls i
    dsimp [x, y]
    exact ⟨div_nonneg (by linarith) hu.le, (div_le_iff₀ hu).mpr (by linarith),
           div_nonneg (by linarith) hu.le, (div_le_iff₀ hu).mpr (by linarith)⟩
  have hp' : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2 := by
    intro i j hij
    dsimp [x, y]
    rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div, le_div_iff₀ (sq_pos_of_pos hu)]
    nlinarith only [pairs j i hij.symm, rr]
  rcases Twelve.global_unique x y hw hp' with ⟨e, flip, h⟩ | ⟨e, flip, h⟩
  · refine ⟨e, flip, false, fun i => ?_⟩
    obtain ⟨hx, hy⟩ := h i
    dsimp [x, y] at hx hy
    have hy' : (p (e i)).2 = twelveRadius + (Twelve.node i).2 * Twelve.unit := by
      have := (div_eq_iff hu.ne').mp hy
      linarith
    refine ⟨?_, hy'⟩
    cases flip <;> dsimp at hx ⊢
    · have := (div_eq_iff hu.ne').mp hx
      linarith
    · have h15 : 15 - ((p (e i)).1 - twelveRadius) / Twelve.unit =
          (1 - (p (e i)).1 - twelveRadius) / Twelve.unit := by
        rw [← scale]
        field_simp [hu.ne']
        ring
      rw [h15] at hx
      have := (div_eq_iff hu.ne').mp hx
      linarith
  · refine ⟨e, flip, true, fun i => ?_⟩
    obtain ⟨hy, hx⟩ := h i
    dsimp [x, y] at hx hy
    have hx' : (p (e i)).1 = twelveRadius + (Twelve.node i).2 * Twelve.unit := by
      have := (div_eq_iff hu.ne').mp hx
      linarith
    refine ⟨?_, hx'⟩
    cases flip <;> dsimp at hy ⊢
    · have := (div_eq_iff hu.ne').mp hy
      linarith
    · have h15 : 15 - ((p (e i)).2 - twelveRadius) / Twelve.unit =
          (1 - (p (e i)).2 - twelveRadius) / Twelve.unit := by
        rw [← scale]
        field_simp [hu.ne']
        ring
      rw [h15] at hy
      have := (div_eq_iff hu.ne').mp hy
      linarith

end PackingResearch

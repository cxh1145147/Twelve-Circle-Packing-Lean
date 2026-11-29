import PackingResearch.TwelveFiveHand
import PackingResearch.TwelveFiveHandBottomCoverage

namespace PackingResearch.Twelve.BottomGrid

private noncomputable def bandIndex (t : ℝ) : Fin 3 :=
  if t ≤ 5 then 0 else if t ≤ 10 then 1 else 2

private theorem bandIndex_zero (t : ℝ) : bandIndex t = 0 ↔ t ≤ 5 := by
  unfold bandIndex
  split_ifs <;> simp_all

private theorem bandIndex_one (t : ℝ) : bandIndex t = 1 ↔ 5 < t ∧ t ≤ 10 := by
  unfold bandIndex
  split_ifs <;> simp_all [not_le]

private theorem bandIndex_two (t : ℝ) : bandIndex t = 2 ↔ 10 < t := by
  by_cases h5 : t ≤ 5
  · have h10 : ¬ (10 < t) := by linarith only [h5]
    simp [bandIndex,h5,h10]
  · by_cases h10 : t ≤ 10
    · simp [bandIndex,h5,h10,not_lt_of_ge h10]
    · simp [bandIndex,h5,h10,lt_of_not_ge h10]

private def cellIndex (r c : Fin 3) : Fin 9 :=
  ⟨3 * r.val + c.val, by have hr := r.isLt; have hc := c.isLt; omega⟩

private theorem cellIndex_eq {r c r' c' : Fin 3} :
    cellIndex r c = cellIndex r' c' ↔ r = r' ∧ c = c' := by
  constructor
  · intro he
    have hv := congrArg Fin.val he
    change 3 * r.val + c.val = 3 * r'.val + c'.val at hv
    have hc := c.isLt
    have hc' := c'.isLt
    constructor <;> apply Fin.ext <;> omega
  · rintro ⟨rfl,rfl⟩
    rfl

private noncomputable def pointCell (x y : Fin 12 → ℝ) (i : Fin 12) : Fin 9 :=
  cellIndex (bandIndex (y i)) (bandIndex (x i))

private noncomputable def inCell (x y : Fin 12 → ℝ) (c : Fin 9) : Finset (Fin 12) :=
  Finset.univ.filter fun i => pointCell x y i = c

private noncomputable def inBand (z : Fin 12 → ℝ) (r : Fin 3) : Finset (Fin 12) :=
  Finset.univ.filter fun i => bandIndex (z i) = r

private def InBox (x y : Fin 12 → ℝ) (a b : ℝ) (T : Finset (Fin 12)) : Prop :=
  ∀ i ∈ T, a ≤ x i ∧ x i ≤ a + 5 ∧ b ≤ y i ∧ y i ≤ b + 5

private def Walls (x y : Fin 12 → ℝ) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15

private def Separated (x y : Fin 12 → ℝ) : Prop :=
  ∀ i j, i ≠ j → 34 ≤ (x j - x i)^2 + (y j - y i)^2

private theorem mem_inCell {x y : Fin 12 → ℝ} {i : Fin 12} {c : Fin 9} :
    i ∈ inCell x y c ↔ pointCell x y i = c := by
  simp [inCell]

private theorem mem_inBand {z : Fin 12 → ℝ} {i : Fin 12} {r : Fin 3} :
    i ∈ inBand z r ↔ bandIndex (z i) = r := by
  simp [inBand]

private theorem inCell_disjoint {x y : Fin 12 → ℝ} {c d : Fin 9} (h : c ≠ d) :
    Disjoint (inCell x y c) (inCell x y d) :=
  Finset.disjoint_left.mpr fun _ hi hj => h ((mem_inCell.mp hi).symm.trans (mem_inCell.mp hj))

private theorem band_bounds {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 15) :
    ((5 * (bandIndex t).val : ℕ) : ℝ) ≤ t ∧ t ≤ ((5 * (bandIndex t).val : ℕ) : ℝ) + 5 := by
  unfold bandIndex
  split_ifs <;> norm_num <;> constructor <;> linarith

private theorem inCell_bounds {x y : Fin 12 → ℝ} (hw : Walls x y) (c : Fin 9) :
    InBox x y ((5 * (c.val % 3) : ℕ) : ℝ) ((5 * (c.val / 3) : ℕ) : ℝ) (inCell x y c) := by
  intro i hi
  have hw' := hw i
  have hx := band_bounds hw'.1 hw'.2.1
  have hy := band_bounds hw'.2.2.1 hw'.2.2.2
  have e := congrArg Fin.val (mem_inCell.mp hi)
  change 3 * (bandIndex (y i)).val + (bandIndex (x i)).val = c.val at e
  have hx3 := (bandIndex (x i)).isLt
  have col : c.val % 3 = (bandIndex (x i)).val := by omega
  have row : c.val / 3 = (bandIndex (y i)).val := by omega
  rw [col,row]
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

private theorem pair_in_box {x y : Fin 12 → ℝ} {a b : ℝ} {T : Finset (Fin 12)}
    (shape : InBox x y a b T) (sep : Separated x y) (hc : T.card = 2) :
    ∃ i j : Fin 12, i ≠ j ∧ T = {i,j} ∧
      (CellType2 a b (x i,y i) (x j,y j) ∨ CellType3 a b (x i,y i) (x j,y j)) := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
  have hi := shape i (by simp)
  have hj := shape j (by simp)
  rcases double_cell_corners (p := (x i,y i)) (q := (x j,y j)) hi hj (sep i j hij) with
    (h | h) | (h | h)
  · exact ⟨i,j,hij,rfl,Or.inl h⟩
  · exact ⟨j,i,hij.symm,Finset.pair_comm _ _,Or.inl h⟩
  · exact ⟨i,j,hij,rfl,Or.inr h⟩
  · exact ⟨j,i,hij.symm,Finset.pair_comm _ _,Or.inr h⟩

private structure Placement (x y : Fin 12 → ℝ) where
  pattern : Pattern
  labels : Fin 9 → List (Fin 12)
  labelSet : ∀ c, (labels c).toFinset = inCell x y c
  noDuplicate : ∀ c, (labels c).Nodup
  cellFits : ∀ c, List.Forall₂ (fun i b => b.Contains (x i) (y i)) (labels c) (cellBoxes c (pattern c))

private theorem place_cell {x y : Fin 12 → ℝ} (hw : Walls x y) (sep : Separated x y)
    (c : Fin 9) : ∃ (kind : Fin 4) (labels : List (Fin 12)),
    labels.toFinset = inCell x y c ∧ labels.Nodup ∧
    List.Forall₂ (fun i b => b.Contains (x i) (y i)) labels (cellBoxes c kind) := by
  let T := inCell x y c
  have hbox := inCell_bounds hw c
  have le2 : T.card ≤ 2 := cell_card_le_two T hbox (fun i _ j _ hij => sep i j hij)
  have cardCases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases cardCases with h0 | h1 | h2
  · exact ⟨0, [], (Finset.card_eq_zero.mp h0).symm, by simp, List.Forall₂.nil⟩
  · obtain ⟨i,heq⟩ := Finset.card_eq_one.mp h1
    have bound := hbox i (by change i ∈ T; rw [heq]; simp)
    refine ⟨1,[i],?_,by simp,List.Forall₂.cons ?_ List.Forall₂.nil⟩
    · change [i].toFinset = T
      rw [heq]
      rfl
    · simpa [CornerBox.Contains, Nat.cast_add] using bound
  · obtain ⟨i,j,ne,hs,oriented⟩ := pair_in_box hbox sep h2
    have labelsMatch : [i,j].toFinset = inCell x y c := by simp [hs]
    rcases oriented with ha | hb
    · refine ⟨2,[i,j],labelsMatch,by simpa using ne,List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)⟩
      · exact ⟨ha.1, by simpa [Nat.cast_add] using ha.2.1, ha.2.2.1,
          by simpa [Nat.cast_add] using ha.2.2.2.1⟩
      · exact ⟨by simpa [Nat.cast_add] using ha.2.2.2.2.1, by simpa [Nat.cast_add] using ha.2.2.2.2.2.1,
          by simpa [Nat.cast_add] using ha.2.2.2.2.2.2.1, by simpa [Nat.cast_add] using ha.2.2.2.2.2.2.2⟩
    · refine ⟨3,[i,j],labelsMatch,by simpa using ne,List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)⟩
      · exact ⟨hb.1, by simpa [Nat.cast_add] using hb.2.1,
          by simpa [Nat.cast_add] using hb.2.2.1, by simpa [Nat.cast_add] using hb.2.2.2.1⟩
      · exact ⟨by simpa [Nat.cast_add] using hb.2.2.2.2.1, by simpa [Nat.cast_add] using hb.2.2.2.2.2.1,
          hb.2.2.2.2.2.2.1, by simpa [Nat.cast_add] using hb.2.2.2.2.2.2.2⟩

private theorem place_all {x y : Fin 12 → ℝ} (hw : Walls x y) (sep : Separated x y) :
    Nonempty (Placement x y) := by
  choose p labels hset hn hf using place_cell hw sep
  exact ⟨⟨p,labels,hset,hn,hf⟩⟩

private theorem cellBoxes_length (c : Fin 9) (k : Fin 4) :
    (cellBoxes c k).length = min k.val 2 := by
  fin_cases k <;> rfl

private theorem Placement.population_eq_card {x y : Fin 12 → ℝ} (P : Placement x y) (c : Fin 9) :
    population P.pattern c = (inCell x y c).card := by
  rw [← P.labelSet c, List.toFinset_card_of_nodup (P.noDuplicate c), (P.cellFits c).length_eq,
    cellBoxes_length]
  rfl

private theorem paired_flatMap {α β γ : Type*} {R : β → γ → Prop}
    (L : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ a ∈ L, List.Forall₂ R (f a) (g a)) : List.Forall₂ R (L.flatMap f) (L.flatMap g) := by
  have append : ∀ {l₁ l₂ l₃ l₄}, List.Forall₂ R l₁ l₂ → List.Forall₂ R l₃ l₄ →
      List.Forall₂ R (l₁ ++ l₃) (l₂ ++ l₄) := by
    intro _ _ _ _ h₁ h₂
    induction h₁ with
    | nil => exact h₂
    | cons hp _ ih => exact List.Forall₂.cons hp ih
  induction L with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem Placement.relabel {x y : Fin 12 → ℝ} (P : Placement x y) :
    ∃ e : Fin 12 ↪ Fin 12, Fits P.pattern (fun i => x (e i)) (fun i => y (e i)) := by
  let L := (List.finRange 9).flatMap P.labels
  have hall : L.toFinset = Finset.univ := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    refine List.mem_flatMap.mpr ⟨pointCell x y i,List.mem_finRange _,?_⟩
    rw [← List.mem_toFinset, P.labelSet]
    exact mem_inCell.mpr rfl
  have hn : L.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun c _ => P.noDuplicate c, (List.nodup_finRange 9).imp ?_⟩
    intro c d hcd i hic hid
    exact Finset.disjoint_left.mp (inCell_disjoint hcd)
      (by rw [← P.labelSet]; exact List.mem_toFinset.mpr hic)
      (by rw [← P.labelSet]; exact List.mem_toFinset.mpr hid)
  have hL : L.length = 12 := by
    rw [← List.toFinset_card_of_nodup hn, hall, Finset.card_univ, Fintype.card_fin]
  have hmatch : List.Forall₂ (fun i b => b.Contains (x i) (y i)) L (boxes P.pattern) :=
    paired_flatMap (List.finRange 9) P.labels (fun c => cellBoxes c (P.pattern c)) (fun c _ => P.cellFits c)
  let e : Fin 12 ↪ Fin 12 := ⟨fun i => L.get (i.cast hL.symm), fun _ _ eq => by
    have he := hn.get_inj_iff.mp eq
    exact Fin.ext (congrArg (fun i : Fin L.length => i.val) he)⟩
  refine ⟨e,?_⟩
  intro i
  have hboxes : i.val < (boxes P.pattern).length := by rw [← hmatch.length_eq, hL]; exact i.isLt
  unfold pointBox
  rw [List.getElem?_eq_getElem hboxes]
  exact hmatch.get (by rw [hL]; exact i.isLt) hboxes

private theorem sharedVertex_box {c : Fin 9} {kind : Fin 4} {v : ℕ × ℕ}
    (hv : v ∈ cellVertices c kind) :
    ∃ k ∈ cellBoxes c kind,
      5 * v.1 ≤ k.xLo + 2 ∧ k.xHi ≤ 5 * v.1 + 2 ∧
      5 * v.2 ≤ k.yLo + 2 ∧ k.yHi ≤ 5 * v.2 + 2 := by
  let a := c.val % 3
  let b := c.val / 3
  fin_cases kind
  · simp [cellVertices] at hv
  · simp [cellVertices] at hv
  · change v ∈ [(a,b), (a+1,b+1)] at hv
    simp at hv
    rcases hv with rfl | rfl
    · refine ⟨⟨5*a,5*a+2,5*b,5*b+2⟩,?_,?_⟩
      · simp [cellBoxes,a,b]
      · dsimp; omega
    · refine ⟨⟨5*a+3,5*a+5,5*b+3,5*b+5⟩,?_,?_⟩
      · simp [cellBoxes,a,b]
      · dsimp; omega
  · change v ∈ [(a,b+1), (a+1,b)] at hv
    simp at hv
    rcases hv with rfl | rfl
    · refine ⟨⟨5*a,5*a+2,5*b+3,5*b+5⟩,?_,?_⟩
      · simp [cellBoxes,a,b]
      · dsimp; omega
    · refine ⟨⟨5*a+3,5*a+5,5*b,5*b+2⟩,?_,?_⟩
      · simp [cellBoxes,a,b]
      · dsimp; omega

private theorem matched_label {α β : Type*} {R : α → β → Prop} {l : List α} {k : List β}
    (h : List.Forall₂ R l k) {b : β} (hb : b ∈ k) : ∃ i ∈ l, R i b := by
  induction h with
  | nil => simp at hb
  | @cons i q _ _ hi _ ih =>
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hmem
    · exact ⟨i,List.mem_cons_self,hi⟩
    · obtain ⟨j,hj,hR⟩ := ih hmem
      exact ⟨j,List.mem_cons_of_mem _ hj,hR⟩

private theorem Placement.vertex_label {x y : Fin 12 → ℝ} (P : Placement x y)
    {c : Fin 9} {v : ℕ × ℕ} (hv : v ∈ cellVertices c (P.pattern c)) :
    ∃ i ∈ inCell x y c, |x i - ((5 * v.1 : ℕ) : ℝ)| ≤ 2 ∧ |y i - ((5 * v.2 : ℕ) : ℝ)| ≤ 2 := by
  obtain ⟨k,hk,hxl,hxu,hyl,hyu⟩ := sharedVertex_box hv
  obtain ⟨i,hi,bounds⟩ := matched_label (P.cellFits c) hk
  refine ⟨i,by rw [← P.labelSet]; exact List.mem_toFinset.mpr hi,?_⟩
  obtain ⟨xl,xu,yl,yu⟩ := bounds
  have xl' : ((5 * v.1 : ℕ) : ℝ) ≤ (k.xLo : ℝ) + 2 := by exact_mod_cast hxl
  have xu' : (k.xHi : ℝ) ≤ ((5 * v.1 : ℕ) : ℝ) + 2 := by exact_mod_cast hxu
  have yl' : ((5 * v.2 : ℕ) : ℝ) ≤ (k.yLo : ℝ) + 2 := by exact_mod_cast hyl
  have yu' : (k.yHi : ℝ) ≤ ((5 * v.2 : ℕ) : ℝ) + 2 := by exact_mod_cast hyu
  exact ⟨abs_le.mpr ⟨by linarith only [xl,xl'], by linarith only [xu,xu']⟩,
    abs_le.mpr ⟨by linarith only [yl,yl'], by linarith only [yu,yu']⟩⟩

private theorem Placement.vertices_nodup {x y : Fin 12 → ℝ} (P : Placement x y)
    (sep : Separated x y) : (occupiedVertices P.pattern).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,(List.nodup_finRange 9).imp ?_⟩
  · intro c _
    generalize P.pattern c = k
    fin_cases c <;> fin_cases k <;> decide
  · intro c d hcd v hcv hdv
    obtain ⟨i,hi,hix,hiy⟩ := P.vertex_label hcv
    obtain ⟨j,hj,hjx,hjy⟩ := P.vertex_label hdv
    have ne : i ≠ j := fun e => Finset.disjoint_left.mp (inCell_disjoint hcd) hi (e ▸ hj)
    exact (not_lt_of_ge (sep j i ne.symm)) (corner_conflict hix hiy hjx hjy)

private theorem no_lower_left_triple {x y : Fin 12 → ℝ} {a b : ℝ} {A B C : Finset (Fin 12)}
    (sep : Separated x y)
    (ha : InBox x y a b A) (hb : InBox x y (a+5) b B) (hc : InBox x y a (b+5) C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ca : A.card = 2) (cb : B.card = 2) (cc : C.card = 2) : False := by
  obtain ⟨p₀,p₁,_,hp,op⟩ := pair_in_box ha sep ca
  obtain ⟨q₀,q₁,_,hq,oq⟩ := pair_in_box hb sep cb
  obtain ⟨r₀,r₁,_,hr,orr⟩ := pair_in_box hc sep cc
  have diff {T U : Finset (Fin 12)} {i j : Fin 12} (h : Disjoint T U) (hi : i ∈ T) (hj : j ∈ U) :
      i ≠ j := fun equal => Finset.disjoint_left.mp h hi (equal ▸ hj)
  exact no_L_triple_2x2 op oq orr
    (sep _ _ (diff ab (by simp [hp]) (by simp [hq])))
    (sep _ _ (diff ac (by simp [hp]) (by simp [hr])))
    (sep _ _ (diff ac (by simp [hp]) (by simp [hr])))
    (sep _ _ (diff ac (by simp [hp]) (by simp [hr])))
    (sep _ _ (diff bc (by simp [hq]) (by simp [hr])))

private def orient (flip : Bool) (z : ℝ) : ℝ := if flip then -z else z

private def orientBase (flip : Bool) (a : ℝ) : ℝ := if flip then -a-5 else a

private def nearbyBase (flip : Bool) (a : ℝ) : ℝ := if flip then a-5 else a+5

private theorem orient_box {x y : Fin 12 → ℝ} {a b : ℝ} {T : Finset (Fin 12)}
    (fx fy : Bool) (h : InBox x y a b T) :
    InBox (fun i => orient fx (x i)) (fun i => orient fy (y i)) (orientBase fx a) (orientBase fy b) T := by
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h i hi
  cases fx <;> cases fy <;> simp only [orient,orientBase,Bool.false_eq_true,if_false,if_true] <;>
    exact ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂],by linarith only [h₃,h₄],by linarith only [h₃,h₄]⟩

private theorem orient_nearby (flip : Bool) (a : ℝ) :
    orientBase flip (nearbyBase flip a) = orientBase flip a + 5 := by
  cases flip <;> simp [orientBase,nearbyBase]

private theorem no_oriented_triple {x y : Fin 12 → ℝ} {a b : ℝ} {A B C : Finset (Fin 12)}
    (fx fy : Bool) (sep : Separated x y)
    (ha : InBox x y a b A) (hb : InBox x y (nearbyBase fx a) b B)
    (hc : InBox x y a (nearbyBase fy b) C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ca : A.card = 2) (cb : B.card = 2) (cc : C.card = 2) : False := by
  have sb : Separated (fun i => orient fx (x i)) (fun i => orient fy (y i)) := by
    intro i j ne
    have h := sep i j ne
    cases fx <;> cases fy <;> simp [orient] <;> nlinarith only [h]
  have hb' := orient_box fx fy hb
  have hc' := orient_box fx fy hc
  rw [orient_nearby] at hb' hc'
  exact no_lower_left_triple sb (orient_box fx fy ha) hb' hc' ab ac bc ca cb cc

private theorem Placement.block_le_two {x y : Fin 12 → ℝ} (P : Placement x y)
    (hw : Walls x y) (sep : Separated x y) (a b : ℕ) (cells : Fin 4 → Fin 9)
    (different : Function.Injective cells)
    (located : ∀ q : Fin 4, 5 * ((cells q).val % 3) = a + 5 * (q.val % 2) ∧
      5 * ((cells q).val / 3) = b + 5 * (q.val / 2)) :
    doubleCount P.pattern [cells 0,cells 1,cells 2,cells 3] ≤ 2 := by
  let T (q : Fin 4) := inCell x y (cells q)
  have shape (q : Fin 4) : InBox x y ((a : ℝ) + 5 * ((q.val % 2 : ℕ) : ℝ))
      ((b : ℝ) + 5 * ((q.val / 2 : ℕ) : ℝ)) (T q) := by
    have h := inCell_bounds hw (cells q)
    rw [(located q).1,(located q).2] at h
    push_cast at h
    exact h
  have box0 : InBox x y a b (T 0) := by simpa using shape 0
  have box1 : InBox x y ((a : ℝ)+5) b (T 1) := by simpa using shape 1
  have box2 : InBox x y a ((b : ℝ)+5) (T 2) := by simpa using shape 2
  have box3 : InBox x y ((a : ℝ)+5) ((b : ℝ)+5) (T 3) := by simpa using shape 3
  have apart {i j : Fin 4} (ne : i ≠ j) : Disjoint (T i) (T j) := inCell_disjoint (different.ne ne)
  let isDouble (i : Fin 4) : Prop := 2 ≤ (P.pattern (cells i)).val
  have card2 (i : Fin 4) (h : isDouble i) : (T i).card = 2 := by
    change (inCell x y (cells i)).card = 2
    rw [← P.population_eq_card, population, Nat.min_eq_right h]
  have minus5 (r : ℝ) : nearbyBase true (r+5) = r := by simp [nearbyBase]
  have no012 (h0 : isDouble 0) (h1 : isDouble 1) (h2 : isDouble 2) : False :=
    no_oriented_triple false false sep box0 box1 box2 (apart (by decide)) (apart (by decide))
      (apart (by decide)) (card2 0 h0) (card2 1 h1) (card2 2 h2)
  have no013 (h0 : isDouble 0) (h1 : isDouble 1) (h3 : isDouble 3) : False :=
    no_oriented_triple true false sep box1 (by rw [minus5]; exact box0) box3
      (apart (by decide)) (apart (by decide)) (apart (by decide)) (card2 1 h1) (card2 0 h0) (card2 3 h3)
  have no023 (h0 : isDouble 0) (h2 : isDouble 2) (h3 : isDouble 3) : False :=
    no_oriented_triple false true sep box2 box3 (by rw [minus5]; exact box0)
      (apart (by decide)) (apart (by decide)) (apart (by decide)) (card2 2 h2) (card2 3 h3) (card2 0 h0)
  have no123 (h1 : isDouble 1) (h2 : isDouble 2) (h3 : isDouble 3) : False :=
    no_oriented_triple true true sep box3 (by rw [minus5]; exact box2) (by rw [minus5]; exact box1)
      (apart (by decide)) (apart (by decide)) (apart (by decide)) (card2 3 h3) (card2 2 h2) (card2 1 h1)
  by_cases h0 : 2 ≤ (P.pattern (cells 0)).val <;>
    by_cases h1 : 2 ≤ (P.pattern (cells 1)).val <;>
    by_cases h2 : 2 ≤ (P.pattern (cells 2)).val <;>
    by_cases h3 : 2 ≤ (P.pattern (cells 3)).val
  all_goals first | exact (no012 h0 h1 h2).elim | exact (no013 h0 h1 h3).elim |
    exact (no023 h0 h2 h3).elim | exact (no123 h1 h2 h3).elim | simp [doubleCount,h0,h1,h2,h3]

private theorem row_card (x y : Fin 12 → ℝ) (r : Fin 3) :
    (inBand y r).card = ∑ c : Fin 3, (inCell x y (cellIndex r c)).card := by
  calc
    _ = ∑ c : Fin 3, ((inBand y r).filter fun i => bandIndex (x i) = c).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      congr 1
      ext i
      simp [mem_inBand,mem_inCell,pointCell,cellIndex_eq]

private theorem column_card (x y : Fin 12 → ℝ) (c : Fin 3) :
    (inBand x c).card = ∑ r : Fin 3, (inCell x y (cellIndex r c)).card := by
  calc
    _ = ∑ r : Fin 3, ((inBand x c).filter fun i => bandIndex (y i) = r).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      ext i
      simp [mem_inBand,mem_inCell,pointCell,cellIndex_eq,and_comm]

private theorem Placement.rowTotals_eq {x y : Fin 12 → ℝ} (P : Placement x y) :
    rowTotals P.pattern = ((inBand y 0).card,(inBand y 1).card,(inBand y 2).card) := by
  have h := row_card x y
  simp_rw [← P.population_eq_card, Fin.sum_univ_three] at h
  exact Prod.ext (h 0).symm (Prod.ext (h 1).symm (h 2).symm)

private theorem Placement.columnTotals_eq {x y : Fin 12 → ℝ} (P : Placement x y) :
    columnTotals P.pattern = ((inBand x 0).card,(inBand x 1).card,(inBand x 2).card) := by
  have h := column_card x y
  simp_rw [← P.population_eq_card, Fin.sum_univ_three] at h
  exact Prod.ext (h 0).symm (Prod.ext (h 1).symm (h 2).symm)

private theorem band_sum (z : Fin 12 → ℝ) :
    (inBand z 0).card + (inBand z 1).card + (inBand z 2).card = 12 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 12)))
    (t := (Finset.univ : Finset (Fin 3))) (f := fun i => bandIndex (z i)) (fun _ _ => Finset.mem_univ _)
  simpa only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three, inBand, add_assoc] using h.symm

private theorem all_bottom_labels {y : Fin 12 → ℝ} (S : Finset (Fin 12))
    (wall : ∀ i, 0 ≤ y i) (hS : S.card = 5) (hSy : ∀ i ∈ S, y i ≤ 5) (noY : ¬ HasSixInStrip y) :
    S = inBand y 0 := by
  apply Finset.eq_of_subset_of_card_le (fun i hi => mem_inBand.mpr ((bandIndex_zero _).mpr (hSy i hi)))
  by_contra! large
  obtain ⟨T, sub, eq6⟩ := Finset.exists_subset_card_eq (show 6 ≤ (inBand y 0).card by omega)
  refine noY ⟨T,0,eq6,fun i hi => ⟨wall i,?_⟩⟩
  have hu := (bandIndex_zero (y i)).mp (mem_inBand.mp (sub hi))
  linarith only [hu]

private theorem band_counts {x y : Fin 12 → ℝ} (S : Finset (Fin 12))
    (hw : Walls x y) (sep : Separated x y) (hS : S.card = 5)
    (hSy : ∀ i ∈ S, 0 ≤ y i ∧ y i ≤ 5) (noX : ¬ HasSixInStrip x) (noY : ¬ HasSixInStrip y) :
    (((inBand y 0).card, (inBand y 1).card, (inBand y 2).card) = (5,2,5) ∨
      ((inBand y 0).card, (inBand y 1).card, (inBand y 2).card) = (5,3,4)) ∧
    (((inBand x 0).card, (inBand x 1).card, (inBand x 2).card) = (4,4,4) ∨
      ((inBand x 0).card, (inBand x 1).card, (inBand x 2).card) = (5,2,5) ∨
      ((inBand x 0).card, (inBand x 1).card, (inBand x 2).card) = (5,3,4) ∨
      ((inBand x 0).card, (inBand x 1).card, (inBand x 2).card) = (4,3,5)) := by
  classical
  have hbottom := all_bottom_labels S (fun i => (hw i).2.2.1) hS (fun i hi => (hSy i hi).2) noY
  have mid : (Finset.univ.filter fun i => i ∉ S ∧ y i ≤ 10) = inBand y 1 := by
    ext i
    simp [hbottom,mem_inBand,bandIndex_zero,bandIndex_one,not_le]
  have top : (Finset.univ.filter fun i => i ∉ S ∧ 10 < y i) = inBand y 2 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,hbottom,mem_inBand,
      bandIndex_zero,bandIndex_two,not_le]
    exact ⟨And.right,fun h => ⟨by linarith only [h],h⟩⟩
  have col0 : (Finset.univ.filter fun i => x i ≤ 5) = inBand x 0 := by
    ext i
    simp [mem_inBand,bandIndex_zero]
  have col2 : (Finset.univ.filter fun i => 10 < x i) = inBand x 2 := by
    ext i
    simp [mem_inBand,bandIndex_two]
  obtain ⟨_, hrow, hc0, hc2, _, _, _⟩ := bottom_row_exact_reduction x y S hw sep hS hSy noX noY
  rw [mid,top] at hrow
  rw [col0] at hc0
  rw [col2] at hc2
  have row0 : (inBand y 0).card = 5 := hbottom ▸ hS
  have hsum := band_sum x
  constructor
  · rcases hrow with ⟨m,t⟩ | ⟨m,t⟩
    · exact Or.inl (Prod.ext row0 (Prod.ext m t))
    · exact Or.inr (Prod.ext row0 (Prod.ext m t))
  · rcases hc0 with a | a <;> rcases hc2 with c | c
    · have m : (inBand x 1).card = 4 := by omega
      exact Or.inl (Prod.ext a (Prod.ext m c))
    · have m : (inBand x 1).card = 3 := by omega
      exact Or.inr (Or.inr (Or.inr (Prod.ext a (Prod.ext m c))))
    · have m : (inBand x 1).card = 3 := by omega
      exact Or.inr (Or.inr (Or.inl (Prod.ext a (Prod.ext m c))))
    · have m : (inBand x 1).card = 2 := by omega
      exact Or.inr (Or.inl (Prod.ext a (Prod.ext m c)))

private theorem Placement.admissible {x y : Fin 12 → ℝ} (P : Placement x y)
    (hw : Walls x y) (sep : Separated x y)
    (hcols : columnTotals P.pattern = (4,4,4) ∨ columnTotals P.pattern = (5,2,5) ∨
      columnTotals P.pattern = (5,3,4) ∨ columnTotals P.pattern = (4,3,5)) :
    AdmissibleShape P.pattern := by
  exact ⟨hcols, P.vertices_nodup sep,
    P.block_le_two hw sep 0 0 ![0,1,3,4] (by decide) (by decide),
    P.block_le_two hw sep 5 0 ![1,2,4,5] (by decide) (by decide),
    P.block_le_two hw sep 0 5 ![3,4,6,7] (by decide) (by decide),
    P.block_le_two hw sep 5 5 ![4,5,7,8] (by decide) (by decide)⟩

end PackingResearch.Twelve.BottomGrid

namespace PackingResearch.Twelve

open BottomGrid

/-- Five points in the closed bottom row force a horizontal or vertical six-point strip. -/
theorem five_bottom_row_forces_strip : FiveRowTarget 0 := by
  intro x y S hw sep hS hSy
  by_contra h
  have noX : ¬ HasSixInStrip x := fun hx => h (Or.inl hx)
  have noY : ¬ HasSixInStrip y := fun hy => h (Or.inr hy)
  obtain ⟨rows,cols⟩ := band_counts S hw sep hS (by simpa only [zero_add] using hSy) noX noY
  obtain ⟨placement⟩ := place_all hw sep
  obtain ⟨e,fit⟩ := placement.relabel
  have sep' : SeparatedAt 1 (fun i => x (e i)) (fun i => y (e i)) := by
    intro i j ne
    simpa only [one_pow,mul_one] using sep (e i) (e j) (e.injective.ne ne)
  have rows' : rowTotals placement.pattern = (5,2,5) ∨ rowTotals placement.pattern = (5,3,4) := by
    rw [placement.rowTotals_eq]
    exact rows
  have shape := placement.admissible hw sep (by rw [placement.columnTotals_eq]; exact cols)
  rcases admissible_bottom_grids_force_strip rows' shape _ _ fit sep' with hx | hy
  · exact noX (strip_of_embedding e hx)
  · exact noY (strip_of_embedding e hy)

theorem five_top_row_forces_strip : FiveRowTarget 10 :=
  five_top_row_of_bottom five_bottom_row_forces_strip

theorem five_left_col_forces_strip : FiveColTarget 0 :=
  five_col_of_row 0 five_bottom_row_forces_strip

theorem five_right_col_forces_strip : FiveColTarget 10 :=
  five_col_of_row 10 five_top_row_forces_strip

/-- Both directions of the five-point assertion at each of the three grid bands. -/
theorem five_grid_lines_force_strip {a : ℝ} (band : a = 0 ∨ a = 5 ∨ a = 10) :
    FiveRowTarget a ∧ FiveColTarget a := by
  rcases band with rfl | rfl | rfl
  · exact ⟨five_bottom_row_forces_strip, five_left_col_forces_strip⟩
  · exact ⟨five_middle_row_forces_strip, five_middle_col_forces_strip⟩
  · exact ⟨five_top_row_forces_strip, five_right_col_forces_strip⟩

end PackingResearch.Twelve

namespace PackingResearch.Twelve.BottomGrid

structure FourGridShape (p : Pattern) : Prop where
  rows : rowTotals p = (4,4,4)
  columns : columnTotals p = (4,4,4)
  lowerLeft : doubleCount p [0,1,3,4] ≤ 2
  lowerRight : doubleCount p [1,2,4,5] ≤ 2
  upperLeft : doubleCount p [3,4,6,7] ≤ 2
  upperRight : doubleCount p [4,5,7,8] ≤ 2

private theorem four_per_band (z : Fin 12 → ℝ) (wall : ∀ i, 0 ≤ z i ∧ z i ≤ 15)
    (exclude : ∀ a : ℝ, (a = 0 ∨ a = 5 ∨ a = 10) → ∀ S : Finset (Fin 12),
      S.card = 5 → (∀ i ∈ S, a ≤ z i ∧ z i ≤ a+5) → False) :
    ((inBand z 0).card,(inBand z 1).card,(inBand z 2).card) = (4,4,4) := by
  have bound (r : Fin 3) : (inBand z r).card ≤ 4 := by
    by_contra! h
    obtain ⟨S, sub, count⟩ := Finset.exists_subset_card_eq (show 5 ≤ (inBand z r).card by omega)
    apply exclude ((5*r.val : ℕ) : ℝ) (by fin_cases r <;> norm_num) S count
    intro i hi
    have hb := band_bounds (wall i).1 (wall i).2
    rwa [mem_inBand.mp (sub hi)] at hb
  have h := band_sum z
  have h0 := bound 0
  have h1 := bound 1
  have h2 := bound 2
  simp only [Prod.mk.injEq]
  omega

/-- Reduce a closed configuration without a five-point grid line to its labelled pattern. -/
theorem four_grid_reduction (handle : ∀ (p : Pattern) (u v : Fin 12 → ℝ),
    FourGridShape p → Fits p u v → SeparatedAt 1 u v → HasSixInStrip u ∨ HasSixInStrip v) :
    StripResearch.ClosedStripClaim := by
  intro x y hw sep
  by_contra h
  obtain ⟨P⟩ := place_all hw sep
  have rows : rowTotals P.pattern = (4,4,4) := P.rowTotals_eq.trans <|
    four_per_band y (fun i => (hw i).2.2) fun _ ha S hc hb =>
      h ((five_grid_lines_force_strip ha).1 x y S hw sep hc hb)
  have cols : columnTotals P.pattern = (4,4,4) := P.columnTotals_eq.trans <|
    four_per_band x (fun i => ⟨(hw i).1,(hw i).2.1⟩) fun _ ha S hc hb =>
      h ((five_grid_lines_force_strip ha).2 x y S hw sep hc hb)
  have blocks := (P.admissible hw sep (Or.inl cols)).2.2
  obtain ⟨e, fit⟩ := P.relabel
  apply h
  apply Or.imp (strip_of_embedding e) (strip_of_embedding e)
  apply handle P.pattern _ _ ⟨rows, cols, blocks.1, blocks.2.1, blocks.2.2.1, blocks.2.2.2⟩ fit
  intro i j hij
  simpa only [one_pow, mul_one] using sep (e i) (e j) (e.injective.ne hij)

end PackingResearch.Twelve.BottomGrid

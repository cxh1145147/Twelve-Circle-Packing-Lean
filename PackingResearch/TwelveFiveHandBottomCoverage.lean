import PackingResearch.TwelveFiveHandBottomCases

namespace PackingResearch.Twelve.BottomGrid

def population (p : Pattern) (c : Fin 9) : ℕ := min (p c).val 2

def rowTotals (p : Pattern) : ℕ × ℕ × ℕ :=
  (population p 0 + population p 1 + population p 2,
   population p 3 + population p 4 + population p 5,
   population p 6 + population p 7 + population p 8)

def columnTotals (p : Pattern) : ℕ × ℕ × ℕ :=
  (population p 0 + population p 3 + population p 6,
   population p 1 + population p 4 + population p 7,
   population p 2 + population p 5 + population p 8)

def cellVertices (c : Fin 9) (k : Fin 4) : List (ℕ × ℕ) :=
  let a := c.val % 3
  let b := c.val / 3
  match k.val with
  | 2 => [(a,b), (a+1,b+1)]
  | 3 => [(a,b+1), (a+1,b)]
  | _ => []

def occupiedVertices (p : Pattern) : List (ℕ × ℕ) :=
  (List.finRange 9).flatMap fun c => cellVertices c (p c)

def doubleCount (p : Pattern) (block : List (Fin 9)) : ℕ :=
  (block.filter fun c => decide (2 ≤ (p c).val)).length

/-- The column counts, distinct corner vertices, and four L-shape tests. -/
def AdmissibleShape (p : Pattern) : Prop :=
  (columnTotals p = (4,4,4) ∨ columnTotals p = (5,2,5) ∨
    columnTotals p = (5,3,4) ∨ columnTotals p = (4,3,5)) ∧
  (occupiedVertices p).Nodup ∧
  doubleCount p [0,1,3,4] ≤ 2 ∧ doubleCount p [1,2,4,5] ≤ 2 ∧
    doubleCount p [3,4,6,7] ≤ 2 ∧ doubleCount p [4,5,7,8] ≤ 2

instance (p : Pattern) : Decidable (AdmissibleShape p) := by
  unfold AdmissibleShape
  infer_instance

def mirroredPattern (p : Pattern) : Pattern := fun c =>
  (![0, 1, 3, 2] : Fin 4 → Fin 4) (p ((![2,1,0,5,4,3,8,7,6] : Fin 9 → Fin 9) c))

def CornerBox.flip (b : CornerBox) : CornerBox := ⟨15-b.xHi, 15-b.xLo, b.yLo, b.yHi⟩

def mirrorLabels (p : Pattern) (i : Fin 12) : Fin 12 :=
  ⟨(boxes p).idxOf ((pointBox (mirroredPattern p) i).flip) % 12, Nat.mod_lt _ (by decide)⟩

structure MirrorLabelsCorrect (p : Pattern) : Prop where
  injective : Function.Injective (mirrorLabels p)
  matching : ∀ i, pointBox p (mirrorLabels p i) = (pointBox (mirroredPattern p) i).flip

instance (p : Pattern) : Decidable (MirrorLabelsCorrect p) :=
  decidable_of_iff
    ((List.ofFn (mirrorLabels p)).Nodup ∧
      ∀ i, pointBox p (mirrorLabels p i) = (pointBox (mirroredPattern p) i).flip)
    ⟨fun h => ⟨List.nodup_ofFn.mp h.1,h.2⟩,
      fun h => ⟨List.nodup_ofFn.mpr h.injective,h.matching⟩⟩

private def rowDigit (k : Fin 64) (c : Fin 3) : Fin 4 :=
  ⟨k.val / 4^(2-c.val) % 4, Nat.mod_lt _ (by decide)⟩

private def rowEntry (p : Pattern) (r c : Fin 3) : Fin 4 :=
  p ⟨3*r.val+c.val, by have hr := r.isLt; have hc := c.isLt; omega⟩

private def rowKey (p : Pattern) (r : Fin 3) : Fin 64 :=
  ⟨16*(rowEntry p r 0).val + 4*(rowEntry p r 1).val + (rowEntry p r 2).val, by
    have h0 := (rowEntry p r 0).isLt
    have h1 := (rowEntry p r 1).isLt
    have h2 := (rowEntry p r 2).isLt
    omega⟩

private theorem rowDigit_rowKey (p : Pattern) (r c : Fin 3) :
    rowDigit (rowKey p r) c = rowEntry p r c := by
  have h0 := (rowEntry p r 0).isLt
  have h1 := (rowEntry p r 1).isLt
  have h2 := (rowEntry p r 2).isLt
  let z := 16*(rowEntry p r 0).val + 4*(rowEntry p r 1).val + (rowEntry p r 2).val
  fin_cases c
  · apply Fin.ext
    change z / 16 % 4 = (rowEntry p r 0).val
    dsimp only [z]
    omega
  · apply Fin.ext
    change z / 4 % 4 = (rowEntry p r 1).val
    dsimp only [z]
    omega
  · apply Fin.ext
    change (z / 1) % 4 = (rowEntry p r 2).val
    rw [Nat.div_one]
    dsimp only [z]
    omega

private def fromRows (a b c : Fin 64) : Pattern :=
  ![rowDigit a 0, rowDigit a 1, rowDigit a 2,
    rowDigit b 0, rowDigit b 1, rowDigit b 2,
    rowDigit c 0, rowDigit c 1, rowDigit c 2]

private theorem fromRows_roundtrip (p : Pattern) :
    fromRows (rowKey p 0) (rowKey p 1) (rowKey p 2) = p := by
  funext c
  fin_cases c <;> simp [fromRows, rowDigit_rowKey, rowEntry, Fin.isValue]

private def rowCount (q : Fin 64) : ℕ :=
  min (rowDigit q 0).val 2 + min (rowDigit q 1).val 2 + min (rowDigit q 2).val 2

private theorem rowTotals_fromRows (a b c : Fin 64) :
    rowTotals (fromRows a b c) = (rowCount a, rowCount b, rowCount c) := by
  rfl

private def keys (p : Pattern) : Fin 64 × Fin 64 × Fin 64 := (rowKey p 0, rowKey p 1, rowKey p 2)

private theorem keys_injective : Function.Injective keys := by
  intro p q h
  calc
    p = fromRows (keys p).1 (keys p).2.1 (keys p).2.2 := (fromRows_roundtrip p).symm
    _ = fromRows (keys q).1 (keys q).2.1 (keys q).2.2 := by rw [h]
    _ = q := fromRows_roundtrip q

private def representativeKeys : List (Fin 64 × Fin 64 × Fin 64) := representativePatterns.map keys

private theorem key_mem {p : Pattern} (h : keys p ∈ representativeKeys) : p ∈ representativePatterns := by
  obtain ⟨q,hq,he⟩ := List.mem_map.mp h
  rwa [← keys_injective he]

private def rowsOfSize (n : ℕ) : List (Fin 64) :=
  (List.finRange 64).filter fun r => decide (rowCount r = n)

private theorem mem_rowsOfSize {n : ℕ} {r : Fin 64} (h : rowCount r = n) : r ∈ rowsOfSize n := by
  simp [rowsOfSize, h]

private def middleAndTop : List (Fin 64 × Fin 64) :=
  (rowsOfSize 2).flatMap (fun m => (rowsOfSize 5).map fun t => (m,t)) ++
  (rowsOfSize 3).flatMap (fun m => (rowsOfSize 4).map fun t => (m,t))

private theorem mem_middleAndTop {m t : Fin 64}
    (h : (rowCount m = 2 ∧ rowCount t = 5) ∨ (rowCount m = 3 ∧ rowCount t = 4)) :
    (m,t) ∈ middleAndTop := by
  rcases h with ⟨hm,ht⟩ | ⟨hm,ht⟩
  · apply List.mem_append.mpr
    exact Or.inl (List.mem_flatMap.mpr ⟨m,mem_rowsOfSize hm,List.mem_map.mpr ⟨t,mem_rowsOfSize ht,rfl⟩⟩)
  · apply List.mem_append.mpr
    exact Or.inr (List.mem_flatMap.mpr ⟨m,mem_rowsOfSize hm,List.mem_map.mpr ⟨t,mem_rowsOfSize ht,rfl⟩⟩)

private def covered (p : Pattern) : Prop :=
  keys p ∈ representativeKeys ∨
  (keys (mirroredPattern p) ∈ representativeKeys ∧ MirrorLabelsCorrect p)

private instance (p : Pattern) : Decidable (covered p) := by
  unfold covered
  infer_instance

private def checkBucket (bottom : Fin 64) : Bool :=
  middleAndTop.all fun (mid,top) =>
    let p := fromRows bottom mid top
    !decide (AdmissibleShape p) || decide (covered p)

-- Bottom row codes of population five, ordered in base four.
private theorem bottom_row_codes :
    ∀ q : Fin 64, rowCount q = 5 → q ∈ [26,27,30,31,38,39,41,45,54,55,57,61] := by
  decide

private theorem bucket26 : checkBucket 26 = true := by decide +kernel
private theorem bucket27 : checkBucket 27 = true := by decide +kernel
private theorem bucket30 : checkBucket 30 = true := by decide +kernel
private theorem bucket31 : checkBucket 31 = true := by decide +kernel
private theorem bucket38 : checkBucket 38 = true := by decide +kernel
private theorem bucket39 : checkBucket 39 = true := by decide +kernel
private theorem bucket41 : checkBucket 41 = true := by decide +kernel
private theorem bucket45 : checkBucket 45 = true := by decide +kernel
private theorem bucket54 : checkBucket 54 = true := by decide +kernel
private theorem bucket55 : checkBucket 55 = true := by decide +kernel
private theorem bucket57 : checkBucket 57 = true := by decide +kernel
private theorem bucket61 : checkBucket 61 = true := by decide +kernel

private theorem every_bottom_bucket (bottom : Fin 64) (h : rowCount bottom = 5) :
    checkBucket bottom = true := by
  have hs := bottom_row_codes bottom h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [bucket26, bucket27, bucket30, bucket31, bucket38, bucket39, bucket41,
    bucket45, bucket54, bucket55, bucket57, bucket61]

/-- The finite grid tests cover every admitted pattern, including reflected orientations. -/
theorem admissible_pattern_coverage {p : Pattern}
    (rows : rowTotals p = (5,2,5) ∨ rowTotals p = (5,3,4))
    (shape : AdmissibleShape p) :
    p ∈ representativePatterns ∨ (mirroredPattern p ∈ representativePatterns ∧ MirrorLabelsCorrect p) := by
  let a := rowKey p 0
  let b := rowKey p 1
  let c := rowKey p 2
  have hp : fromRows a b c = p := fromRows_roundtrip p
  have totals : rowTotals p = (rowCount a,rowCount b,rowCount c) := hp ▸ rowTotals_fromRows a b c
  rw [totals] at rows
  have bot : rowCount a = 5 := by
    rcases rows with h | h <;> exact congrArg Prod.fst h
  have ht : (rowCount b = 2 ∧ rowCount c = 5) ∨ (rowCount b = 3 ∧ rowCount c = 4) := by
    rcases rows with h | h
    · exact Or.inl ⟨congrArg (fun q => q.2.1) h,congrArg (fun q => q.2.2) h⟩
    · exact Or.inr ⟨congrArg (fun q => q.2.1) h,congrArg (fun q => q.2.2) h⟩
  have ha := List.all_eq_true.mp (every_bottom_bucket a bot) (b,c) (mem_middleAndTop ht)
  change (!decide (AdmissibleShape (fromRows a b c)) || decide (covered (fromRows a b c))) = true at ha
  rw [hp] at ha
  have covered_p : covered p := of_decide_eq_true (by simpa [shape] using ha)
  exact covered_p.elim (fun h => Or.inl (key_mem h)) (fun h => Or.inr ⟨key_mem h.1,h.2⟩)

private theorem CornerBox.contains_flip {b : CornerBox} {u v : ℝ}
    (hb : b.xLo ≤ 15 ∧ b.xHi ≤ 15) (h : b.flip.Contains u v) : b.Contains (15-u) v := by
  obtain ⟨hx,hX,hy,hY⟩ := h
  change ((15 - b.xHi : ℕ) : ℝ) ≤ u at hx
  change u ≤ ((15 - b.xLo : ℕ) : ℝ) at hX
  rw [Nat.cast_sub hb.2] at hx
  rw [Nat.cast_sub hb.1] at hX
  exact ⟨by push_cast at hX; linarith only [hX], by push_cast at hx; linarith only [hx], hy,hY⟩

private theorem cell_x_endpoints {c : Fin 9} {k : Fin 4} {b : CornerBox}
    (hb : b ∈ cellBoxes c k) : b.xLo ≤ 15 ∧ b.xHi ≤ 15 := by
  fin_cases k
  · simp [cellBoxes] at hb
  · simp [cellBoxes] at hb
    subst b
    dsimp
    omega
  · simp [cellBoxes] at hb
    rcases hb with rfl | rfl <;> dsimp <;> omega
  · simp [cellBoxes] at hb
    rcases hb with rfl | rfl <;> dsimp <;> omega

private theorem pointBox_x_endpoints (p : Pattern) (i : Fin 12) :
    (pointBox p i).xLo ≤ 15 ∧ (pointBox p i).xHi ≤ 15 := by
  unfold pointBox
  cases h : (boxes p)[i.val]? with
  | none => decide
  | some b =>
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp (List.mem_of_getElem? h)
    exact cell_x_endpoints hc

/-- Both orientations of every admitted grid force a horizontal or vertical six-point strip. -/
theorem admissible_bottom_grids_force_strip {p : Pattern}
    (rows : rowTotals p = (5,2,5) ∨ rowTotals p = (5,3,4)) (shape : AdmissibleShape p)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  rcases admissible_pattern_coverage rows shape with rep | ⟨mirrored, cert⟩
  · exact all_bottom_grid_representatives_force_strip rep x y fit sep
  · let e : Fin 12 ↪ Fin 12 := ⟨mirrorLabels p,cert.injective⟩
    let u (i : Fin 12) := 15 - x (e i)
    let v (i : Fin 12) := y (e i)
    have hm : Fits (mirroredPattern p) u v := by
      intro i
      have h := fit (e i)
      change (pointBox p (mirrorLabels p i)).Contains (x (e i)) (y (e i)) at h
      rw [cert.matching i] at h
      exact CornerBox.contains_flip (pointBox_x_endpoints _ _) h
    have hs : SeparatedAt 1 u v := by
      intro i j h
      dsimp only [u,v]
      nlinarith only [sep (e i) (e j) (e.injective.ne h)]
    rcases all_bottom_grid_representatives_force_strip mirrored u v hm hs with h | h
    · exact Or.inl (strip_of_flip (strip_of_embedding e h))
    · exact Or.inr (strip_of_embedding e h)

end PackingResearch.Twelve.BottomGrid

import PackingResearch.SevenBatchCatalog

namespace PackingResearch.Twelve.BottomGrid.SevenSymmetry

def reflect (flip : Bool) (t : ℝ) : ℝ := if flip then 15-t else t

theorem image_inside (flip : Bool) {r : Interval} {t : ℝ} (h : SevenBounds.inside r t) :
    SevenBounds.inside (imageRange flip r) (reflect flip t) := by
  cases flip
  · exact h
  · simp only [imageRange, reflect, if_true, SevenBounds.inside, Int.cast_sub, Int.cast_ofNat]
    constructor <;> linarith only [h.1, h.2]

theorem reflect_sq (flip : Bool) (a b : ℝ) :
    (reflect flip a - reflect flip b)^2 = (a-b)^2 := by
  cases flip <;> simp [reflect]
  ring

theorem unreflect_strip (flip : Bool) {z : Fin 12 → ℝ}
    (h : HasSixInStrip (fun i => reflect flip (z i))) : HasSixInStrip z := by
  cases flip
  · exact h
  · exact strip_of_flip h

theorem transport {p q : Pattern} {s : Motion} (m : Matches s p q) (force : Forces q) :
    Forces p := by
  intro x y fit sep
  let e : Fin 12 ↪ Fin 12 := ⟨labels s p q, List.nodup_ofFn.mp m.1⟩
  let X := if s.swap then y else x
  let Y := if s.swap then x else y
  let u i := reflect s.flipX (X (e i))
  let v i := reflect s.flipY (Y (e i))
  have hf : Fits q u v := by
    intro i
    let b := pointBox p (e i)
    have f := fit (e i)
    have hx : SevenBounds.inside (xRange b) (x (e i)) := by
      simpa [SevenBounds.inside, xRange, b] using And.intro f.1 f.2.1
    have hy : SevenBounds.inside (yRange b) (y (e i)) := by
      simpa [SevenBounds.inside, yRange, b] using f.2.2
    have hX : SevenBounds.inside (imageBox s b).1 (u i) := by
      apply image_inside
      cases hs : s.swap <;> simp [X, hs] <;> assumption
    have hY : SevenBounds.inside (imageBox s b).2 (v i) := by
      apply image_inside
      cases hs : s.swap <;> simp [Y, hs] <;> assumption
    have he : imageBox s b = _ := m.2 i
    rw [he] at hX hY
    simpa [SevenBounds.inside, CornerBox.Contains, xRange, yRange] using
      And.intro hX.1 (And.intro hX.2 hY)
  have hs : SeparatedAt 1 u v := by
    intro i j hij
    have h := sep (e i) (e j) (e.injective.ne hij)
    simp only [u, v, reflect_sq]
    cases sw : s.swap <;> simpa [X,Y,sw,add_comm] using h
  have h : HasSixInStrip X ∨ HasSixInStrip Y :=
    (force u v hf hs).imp
      (fun h => strip_of_embedding e (unreflect_strip s.flipX h))
      (fun h => strip_of_embedding e (unreflect_strip s.flipY h))
  cases sw : s.swap <;> simpa [X,Y,sw,or_comm] using h

/-- For the eighth representative the opposite-flank lemma uses swapped coordinates. -/
theorem eighth : Forces (digits 113311131) := by
  intro x y fit sep
  let z (i : Fin 12) := (y i,x i)
  apply False.elim
  apply StripResearch.no_empty_cs5_impossible (p := z 6) (a := z 5) (b := z 10) (c := z 2)
  · have h := fit 6
    exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
  · have h := fit 5
    exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
  · have h := fit 10
    exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
  · have h := fit 2
    exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
  · simpa [z,add_comm] using sep 5 6 (by decide)
  · simpa [z,add_comm] using sep 10 6 (by decide)
  · simpa [z,add_comm] using sep 2 6 (by decide)

def Close (a b : CornerBox) : Prop :=
  a.xHi ≤ b.xLo+4 ∧ b.xHi ≤ a.xLo+4 ∧ a.yHi ≤ b.yLo+4 ∧ b.yHi ≤ a.yLo+4

instance (a b : CornerBox) : Decidable (Close a b) := by unfold Close; infer_instance

theorem real_gap {a b : ℕ} (h : a ≤ b+4) : (a : ℝ) ≤ (b : ℝ)+4 := by exact_mod_cast h

theorem conflict {p : Pattern} {i j : Fin 12} (ne : i ≠ j)
    (h : Close (pointBox p i) (pointBox p j)) : Forces p := by
  intro x y fit sep
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨xi,xI,yi,yI⟩ := fit i
  obtain ⟨xj,xJ,yj,yJ⟩ := fit j
  apply False.elim
  apply box_conflict (a := 4) (b := 4) (sep i j ne)
  · linarith only [xI,xj,real_gap a]
  · linarith only [xJ,xi,real_gap b]
  · linarith only [yI,yj,real_gap c]
  · linarith only [yJ,yi,real_gap d]
  · norm_num


end PackingResearch.Twelve.BottomGrid.SevenSymmetry

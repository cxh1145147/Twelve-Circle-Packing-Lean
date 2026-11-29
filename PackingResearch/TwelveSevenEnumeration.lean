import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

/-- Population along three consecutive entries of a row or column. -/
def sevenLinePopulation (a b c : Fin 4) : ℕ := min a.val 2 + min b.val 2 + min c.val 2

/-- Nine nonempty cells, four points in each row and four in each column.
Rows run bottom-to-top and columns left-to-right, as in `cellBoxes`. -/
structure NonemptyFour (p : Pattern) : Prop where
  nonempty : ∀ i, p i ≠ 0
  rows : (sevenLinePopulation (p 0) (p 1) (p 2), sevenLinePopulation (p 3) (p 4) (p 5),
    sevenLinePopulation (p 6) (p 7) (p 8)) = (4, 4, 4)
  columns : (sevenLinePopulation (p 0) (p 3) (p 6), sevenLinePopulation (p 1) (p 4) (p 7),
    sevenLinePopulation (p 2) (p 5) (p 8)) = (4, 4, 4)

private abbrev Row := Fin 4 × Fin 4 × Fin 4
private abbrev Rows := Row × Row × Row

private def fourRows : List Row :=
  [(2,1,1), (3,1,1), (1,2,1), (1,3,1), (1,1,2), (1,1,3)]

private theorem fourRows_spec : ∀ a b c : Fin 4, (a,b,c) ∈ fourRows ↔
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ sevenLinePopulation a b c = 4 := by decide

private def pack (r : Rows) : Pattern :=
  ![r.1.1, r.1.2.1, r.1.2.2, r.2.1.1, r.2.1.2.1, r.2.1.2.2, r.2.2.1, r.2.2.2.1, r.2.2.2.2]

private def unpack (p : Pattern) : Rows :=
  ((p 0, p 1, p 2), (p 3, p 4, p 5), (p 6, p 7, p 8))

private theorem pack_unpack (p : Pattern) : pack (unpack p) = p := by
  funext i; fin_cases i <;> rfl

private def columnCounts (r : Rows) : ℕ × ℕ × ℕ :=
  (sevenLinePopulation r.1.1 r.2.1.1 r.2.2.1,
   sevenLinePopulation r.1.2.1 r.2.1.2.1 r.2.2.2.1,
   sevenLinePopulation r.1.2.2 r.2.1.2.2 r.2.2.2.2)

private def balancedRows : List Rows :=
  (fourRows.product (fourRows.product fourRows)).filter fun r => columnCounts r == (4,4,4)

/-- All 48 oriented patterns, before testing for shared vertices or taking symmetries. -/
def nonemptyFourPatterns : List Pattern := balancedRows.map pack

theorem mem_nonemptyFourPatterns {p : Pattern} (h : NonemptyFour p) : p ∈ nonemptyFourPatterns := by
  refine List.mem_map.mpr ⟨unpack p, ?_, pack_unpack p⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_product.mpr ⟨?_, List.mem_product.mpr ⟨?_, ?_⟩⟩, beq_iff_eq.mpr h.columns⟩
  · exact (fourRows_spec _ _ _).mpr ⟨h.nonempty 0, h.nonempty 1, h.nonempty 2, congrArg Prod.fst h.rows⟩
  · exact (fourRows_spec _ _ _).mpr ⟨h.nonempty 3, h.nonempty 4, h.nonempty 5,
      congrArg (fun t => t.2.1) h.rows⟩
  · exact (fourRows_spec _ _ _).mpr ⟨h.nonempty 6, h.nonempty 7, h.nonempty 8,
      congrArg (fun t => t.2.2) h.rows⟩

theorem mem_nonemptyFourPatterns_iff {p : Pattern} : p ∈ nonemptyFourPatterns ↔ NonemptyFour p := by
  refine ⟨?_, mem_nonemptyFourPatterns⟩
  intro hp
  obtain ⟨⟨a,b,c⟩, hr, rfl⟩ := List.mem_map.mp hp
  obtain ⟨habc, hc⟩ := List.mem_filter.mp hr
  obtain ⟨ha, hbc⟩ := List.mem_product.mp habc
  obtain ⟨hb, hc'⟩ := List.mem_product.mp hbc
  obtain ⟨a0, a1, a2, sa⟩ := (fourRows_spec _ _ _).mp ha
  obtain ⟨b0, b1, b2, sb⟩ := (fourRows_spec _ _ _).mp hb
  obtain ⟨c0, c1, c2, sc⟩ := (fourRows_spec _ _ _).mp hc'
  constructor
  · intro i; fin_cases i <;> assumption
  · exact Prod.ext sa (Prod.ext sb sc)
  · exact beq_iff_eq.mp hc

theorem nonemptyFourPatterns_length : nonemptyFourPatterns.length = 48 := by
  rw [nonemptyFourPatterns, List.length_map]
  decide

theorem nonemptyFourPatterns_nodup : nonemptyFourPatterns.Nodup := by
  have hr : fourRows.Nodup := by decide
  have inj : Function.Injective pack := fun _ _ h => congrArg unpack h
  exact List.Nodup.map inj ((hr.product (hr.product hr)).filter _)

end PackingResearch.Twelve.BottomGrid

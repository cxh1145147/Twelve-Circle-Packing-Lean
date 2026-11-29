import PackingResearch.Model
import PackingResearch.Witnesses.Four

namespace PackingResearch

noncomputable def fourRadius : ℝ := 1 / 4

theorem fourFeasible : Feasible 4 fourRadius := by
  have h := Witnesses.searchLowerFour
  norm_num [Witnesses.searchLowerFourScale, Witnesses.searchLowerFourRadiusNum] at h
  exact h

-- Work in [-1,1]², assigning both coordinate axes to the nonpositive side.
private noncomputable def side (x : ℝ) : Bool := decide (0 < x)

private theorem half_bounds {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) (b : Bool)
    (hb : side x = b) : 0 ≤ (if b then x else -x) ∧ (if b then x else -x) ≤ 1 := by
  cases b <;> simp_all [side] <;> linarith

private theorem same_half {x y : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1)
    (h : side x = side y) : (x - y)^2 ≤ 1 := by
  have bx := half_bounds hx (side y) h
  have by' := half_bounds hy (side y) rfl
  cases hs : side y <;> simp [hs] at bx by' <;>
    nlinarith only [mul_nonneg (show 0 ≤ 1 - (x-y) by linarith)
                               (show 0 ≤ 1 + (x-y) by linarith)]

-- One coordinate's four squared edge lengths, in cyclic quadrant order.
private def edges (a b c d : ℝ) : ℝ :=
  (a+b)^2 + (b-c)^2 + (c+d)^2 + (d-a)^2

-- After subtracting the four endpoint deficits, the remaining slack is the
-- square below, plus three times each u*(1-u) and twice each opposite-pair product.
private theorem edge_bound {a b c d : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    edges a b c d + (1-a) + (1-b) + (1-c) + (1-d) ≤ 8 := by
  unfold edges
  nlinarith only [sq_nonneg ((a-c)-(b-d)),
    mul_nonneg (sub_nonneg.mpr ha.2) ha.1, mul_nonneg (sub_nonneg.mpr hb.2) hb.1,
    mul_nonneg (sub_nonneg.mpr hc.2) hc.1, mul_nonneg (sub_nonneg.mpr hd.2) hd.1,
    mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hc.2),
    mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hd.2)]

/-- At the optimum, indexing the circles by their quadrants gives the four corners. -/
theorem fourUnique {p : Fin 4 → ℝ × ℝ} (hp : ValidPacking fourRadius p) :
    ∃ e : (Bool × Bool) ≃ Fin 4, ∀ a b : Bool,
      p (e (a,b)) = (if a then 3/4 else 1/4, if b then 3/4 else 1/4) := by
  obtain ⟨_, walls, pairs⟩ := hp
  let x (i : Fin 4) := 4 * (p i).1 - 2
  let y (i : Fin 4) := 4 * (p i).2 - 2
  have bounds (i : Fin 4) : (-1 ≤ x i ∧ x i ≤ 1) ∧ (-1 ≤ y i ∧ y i ≤ 1) := by
    obtain ⟨hx, hx', hy, hy'⟩ := walls i
    unfold fourRadius at hx hx' hy hy'
    exact ⟨⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩,
           ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩⟩
  have sep (i j : Fin 4) (h : i ≠ j) : 4 ≤ (x i-x j)^2 + (y i-y j)^2 := by
    dsimp [x, y]
    have h' := pairs i j h
    unfold fourRadius at h'
    nlinarith only [h']
  let quad (i : Fin 4) := (side (x i), side (y i))
  have injective : Function.Injective quad := by
    intro i j h
    by_contra hij
    have dx := same_half (bounds i).1 (bounds j).1 (congrArg Prod.fst h)
    have dy := same_half (bounds i).2 (bounds j).2 (congrArg Prod.snd h)
    linarith only [dx, dy, sep i j hij]
  let e := (Equiv.ofBijective quad
    ((Fintype.bijective_iff_injective_and_card quad).2 ⟨injective, by decide⟩)).symm
  refine ⟨e, ?_⟩
  have sides (a b : Bool) : quad (e (a,b)) = (a,b) := e.symm_apply_apply _
  let X (a b : Bool) := x (e (a,b))
  let Y (a b : Bool) := y (e (a,b))
  have bx (a b : Bool) : 0 ≤ (if a then X a b else -X a b) ∧
      (if a then X a b else -X a b) ≤ 1 :=
    half_bounds (bounds (e (a,b))).1 a (congrArg Prod.fst (sides a b))
  have by' (a b : Bool) : 0 ≤ (if b then Y a b else -Y a b) ∧
      (if b then Y a b else -Y a b) ≤ 1 :=
    half_bounds (bounds (e (a,b))).2 b (congrArg Prod.snd (sides a b))
  have ex := edge_bound (bx false false) (bx true false) (bx true true) (bx false true)
  have ey := edge_bound (by' true false) (by' true true) (by' false true) (by' false false)
  have neighbor (a b c d : Bool) (h : (a,b) ≠ (c,d)) :
      4 ≤ (X a b-X c d)^2 + (Y a b-Y c d)^2 := sep _ _ (e.injective.ne h)
  have perimeter := add_le_add (add_le_add (neighbor false false true false (by decide))
      (neighbor true false true true (by decide)))
      (add_le_add (neighbor true true false true (by decide))
      (neighbor false true false false (by decide)))
  -- The minimum squared separation is four on each edge of the quadrant cycle.
  -- Summing the coordinate bounds therefore forces all eight magnitudes to one.
  have total : 8 ≤ -X false false + X true false + X true true - X false true
      - Y true false + Y true true + Y false true - Y false false := by
    simp only [Bool.false_eq_true, ↓reduceIte, edges] at ex ey
    linarith only [ex, ey, perimeter]
  have h00 := bounds (e (false,false))
  have h10 := bounds (e (true,false))
  have h11 := bounds (e (true,true))
  have h01 := bounds (e (false,true))
  dsimp [X, Y, x, y] at total h00 h10 h11 h01
  intro a b
  cases a <;> cases b <;> apply Prod.ext <;> dsimp <;> linarith

theorem fourUpperBound : GlobalUpperBound 4 fourRadius := by
  rintro r ⟨p, hr, walls, pairs⟩
  by_contra! h
  have shrink : ValidPacking fourRadius p := by
    refine ⟨by norm_num [fourRadius], ?_, ?_⟩
    · intro i
      obtain ⟨hx, hx', hy, hy'⟩ := walls i
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro i j hij
      exact le_trans (by gcongr; norm_num [fourRadius]) (pairs i j hij)
  obtain ⟨e, corners⟩ := fourUnique shrink
  have hx := (walls (e (false,false))).1
  rw [corners] at hx
  exact (not_le.mpr h) hx

theorem fourOptimal : IsOptimal 4 fourRadius := ⟨fourFeasible, fourUpperBound⟩

end PackingResearch

import PackingResearch.Model

namespace PackingResearch

noncomputable def twoRadius : ℝ := 1 - Real.sqrt 2 / 2

private theorem root_bounds : 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith

theorem twoFeasible : Feasible 2 twoRadius := by
  obtain ⟨hlo, hhi⟩ := root_bounds
  have hr : 0 ≤ twoRadius := by unfold twoRadius; linarith
  have hw : twoRadius ≤ 1 - twoRadius := by unfold twoRadius; linarith
  have ht : 4 * twoRadius ^ 2 = 2 * (1 - 2 * twoRadius) ^ 2 := by
    unfold twoRadius
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let p : Fin 2 → ℝ × ℝ := ![(twoRadius, twoRadius), (1 - twoRadius, 1 - twoRadius)]
  refine ⟨p, hr, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [p, hw]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p] <;> nlinarith only [ht]

private theorem coordinate_span {a b r : ℝ}
    (ha : r ≤ a) (ha' : a ≤ 1 - r) (hb : r ≤ b) (hb' : b ≤ 1 - r) :
    (a - b) ^ 2 ≤ (1 - 2 * r) ^ 2 := by
  have hl : 0 ≤ (1 - 2 * r) - (a - b) := by linarith
  have hu : 0 ≤ (1 - 2 * r) + (a - b) := by linarith
  nlinarith only [mul_nonneg hl hu]

theorem twoUpperBound : GlobalUpperBound 2 twoRadius := by
  intro r feasible
  obtain ⟨p, _, walls, pairs⟩ := feasible
  obtain ⟨hx₀, hx₀', hy₀, hy₀'⟩ := walls 0
  obtain ⟨hx₁, hx₁', hy₁, hy₁'⟩ := walls 1
  have dx := coordinate_span hx₀ hx₀' hx₁ hx₁'
  have dy := coordinate_span hy₀ hy₀' hy₁ hy₁'
  have hp := pairs 0 1 (by decide)
  have gap : 4 * r ^ 2 ≤ 2 * (1 - 2 * r) ^ 2 := by linarith
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlen : 0 ≤ 2 * (1 - r) := by linarith
  unfold twoRadius
  by_contra! h
  have hd : 0 < Real.sqrt 2 - 2 * (1 - r) := by linarith
  have hsum : 0 < Real.sqrt 2 + 2 * (1 - r) := by linarith
  nlinarith only [mul_pos hd hsum, gap, hs]

theorem twoOptimal : IsOptimal 2 twoRadius := ⟨twoFeasible, twoUpperBound⟩

end PackingResearch

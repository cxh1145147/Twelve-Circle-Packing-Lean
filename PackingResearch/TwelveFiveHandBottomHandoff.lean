import PackingResearch.TwelveFiveHandBottomGeometry
import PackingResearch.TwelveFiveHandBottom

namespace PackingResearch.Twelve.BottomGrid

/-- Use handoff class 1 after aligning the corner labels. -/
theorem grid_pattern_122101221 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 0, 1, 2, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 0 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12 := by
        have h := fit 7
        change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((7 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((8 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((10 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 0 u v hfit hsep
  exact h

/-- Use handoff class 2 after aligning the corner labels. -/
theorem grid_pattern_122110212 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 0, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 1 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12 := by
        have h := fit 7
        change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
        have h := fit 10
        change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (13 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (13 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 1 u v hfit hsep
  exact h

/-- Use handoff class 3 after aligning the corner labels. -/
theorem grid_pattern_122110213 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 2 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12 := by
        have h := fit 7
        change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
        have h := fit 11
        change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 2 u v hfit hsep
  exact h

/-- Use handoff class 11 after aligning the corner labels. -/
theorem grid_pattern_122111211 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 10 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
        have h := fit 7
        change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
        have h := fit 8
        change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((5 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((10 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 10 u v hfit hsep
  exact h

/-- Use handoff class 4 after aligning the corner labels. -/
theorem grid_pattern_122200133 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 0, 1, 3, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 3 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 7 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((2 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((7 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 7
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 6 ∧ x 6 ≤ 5 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((3 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((5 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 6 ∧ x 6 ≤ 5 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 5 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 15 := by
        have h := fit 7
        change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 5 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 8 ∧ x 8 ≤ 7 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((5 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((7 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 8 ∧ x 8 ≤ 7 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
        have h := fit 9
        change ((8 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
        have h := fit 11
        change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 3 u v hfit hsep
  exact h

/-- Use handoff class 12 after aligning the corner labels. -/
theorem grid_pattern_122201131 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 1, 1, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 11 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 7 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((2 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((7 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 7
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 6 ∧ x 6 ≤ 5 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((3 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((5 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 6 ∧ x 6 ≤ 5 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
        have h := fit 7
        change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((7 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
        have h := fit 10
        change ((8 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((10 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 11 u v hfit hsep
  exact h

/-- Use handoff class 13 after aligning the corner labels. -/
theorem grid_pattern_122301121 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 1, 1, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 12 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((2 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 6 ∧ x 6 ≤ 5 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7 := by
        have h := fit 6
        change ((3 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((7 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 6 ∧ x 6 ≤ 5 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
        have h := fit 7
        change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((7 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((8 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((10 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 12 u v hfit hsep
  exact h

/-- Use handoff class 14 after aligning the corner labels. -/
theorem grid_pattern_122301131 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 1, 1, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 13 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((2 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 6 ∧ x 6 ≤ 5 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7 := by
        have h := fit 6
        change ((3 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((7 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 6 ∧ x 6 ≤ 5 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
        have h := fit 7
        change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((7 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
        have h := fit 10
        change ((8 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((10 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 13 u v hfit hsep
  exact h

/-- Use handoff class 5 after aligning the corner labels. -/
theorem grid_pattern_133101331 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 0, 1, 3, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 4 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 2 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (13 : ℝ) ≤ y 7 ∧ y 7 ≤ 15 := by
        have h := fit 7
        change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (13 : ℝ) ≤ y 7 ∧ y 7 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
        have h := fit 8
        change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((7 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
        have h := fit 10
        change ((8 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((10 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 4 u v hfit hsep
  exact h

/-- Use handoff class 6 after aligning the corner labels. -/
theorem grid_pattern_133110213 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 5 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 2 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12 := by
        have h := fit 7
        change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
        have h := fit 11
        change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 5 u v hfit hsep
  exact h

/-- Use handoff class 7 after aligning the corner labels. -/
theorem grid_pattern_133110313 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 0, 3, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 6 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 2 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (13 : ℝ) ≤ y 7 ∧ y 7 ≤ 15 := by
        have h := fit 7
        change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (13 : ℝ) ≤ y 7 ∧ y 7 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
        have h := fit 8
        change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
        have h := fit 11
        change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 6 u v hfit hsep
  exact h

/-- Use handoff class 15 after aligning the corner labels. -/
theorem grid_pattern_133111211 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 14 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 2 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
        have h := fit 7
        change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
        have h := fit 8
        change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((5 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((10 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 14 u v hfit hsep
  exact h

/-- Use handoff class 16 after aligning the corner labels. -/
theorem grid_pattern_133111311 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 1, 3, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 15 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
        have h := fit 1
        change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 2 := by
        have h := fit 2
        change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
        have h := fit 7
        change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
        have h := fit 9
        change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((5 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((10 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 15 u v hfit hsep
  exact h

/-- Use handoff class 8 after aligning the corner labels. -/
theorem grid_pattern_212030212 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 3, 0, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 7 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
        have h := fit 1
        change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 5 ∧ x 5 ≤ 7 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((5 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((7 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 5 ∧ x 5 ≤ 7 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7 := by
        have h := fit 6
        change ((8 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((7 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12 := by
        have h := fit 7
        change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
        have h := fit 10
        change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (13 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (13 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 7 u v hfit hsep
  exact h

/-- Use handoff class 17 after aligning the corner labels. -/
theorem grid_pattern_212031211 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 3, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 16 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
        have h := fit 1
        change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 5 ∧ x 5 ≤ 7 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((5 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((7 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 5 ∧ x 5 ≤ 7 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7 := by
        have h := fit 6
        change ((8 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((7 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
        have h := fit 7
        change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
        have h := fit 8
        change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((5 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((10 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 16 u v hfit hsep
  exact h

/-- Use handoff class 18 after aligning the corner labels. -/
theorem grid_pattern_212111121 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 1, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 17 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
        have h := fit 1
        change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
        have h := fit 7
        change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((7 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((8 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((10 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 17 u v hfit hsep
  exact h

/-- Use handoff class 19 after aligning the corner labels. -/
theorem grid_pattern_212130112 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 3, 0, 1, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 18 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
        have h := fit 1
        change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 7 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((7 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 7 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 7 ∧ x 7 ≤ 10 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 7 := by
        have h := fit 7
        change ((8 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((7 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 7 ∧ x 7 ≤ 10 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 7
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
        have h := fit 10
        change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (13 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (13 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 18 u v hfit hsep
  exact h

/-- Use handoff class 20 after aligning the corner labels. -/
theorem grid_pattern_212130113 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 3, 0, 1, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 19 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
        have h := fit 1
        change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 7 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((7 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 7 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (8 : ℝ) ≤ x 7 ∧ x 7 ≤ 10 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 7 := by
        have h := fit 7
        change ((8 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((7 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (8 : ℝ) ≤ x 7 ∧ x 7 ≤ 10 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 7
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
        have h := fit 11
        change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 19 u v hfit hsep
  exact h

/-- Use handoff class 9 after aligning the corner labels. -/
theorem grid_pattern_213101312 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 8 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
        have h := fit 1
        change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (13 : ℝ) ≤ y 7 ∧ y 7 ≤ 15 := by
        have h := fit 7
        change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (13 : ℝ) ≤ y 7 ∧ y 7 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
        have h := fit 8
        change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
        have h := fit 10
        change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (13 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
        have h := fit 11
        change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (13 : ℝ) ≤ y 11 ∧ y 11 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 8 u v hfit hsep
  exact h

/-- Use handoff class 10 after aligning the corner labels. -/
theorem grid_pattern_312101213 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  let u := x
  let v := y
  have hfit : FitsBottomCase 9 u v := by
    intro i
    fin_cases i
    · have hk : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (3 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
        have h := fit 0
        change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (3 : ℝ) ≤ y 0 ∧ y 0 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
        have h := fit 1
        change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
        have h := fit 2
        change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
        have h := fit 3
        change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
        have h := fit 4
        change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
        have h := fit 5
        change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
        have h := fit 6
        change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12 := by
        have h := fit 7
        change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
        have h := fit 8
        change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
        have h := fit 9
        change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
        have h := fit 10
        change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
    · have hk : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
        have h := fit 11
        change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
        norm_num at h
        exact h
      change (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12
      exact ⟨by linarith only [hk.1, hk.2.1], by linarith only [hk.1, hk.2.1],
        hk.2.2.1, hk.2.2.2⟩
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i)^2 + (v j - v i)^2 := by
    intro i j hij
    simpa only [one_pow, mul_one] using sep i j hij
  have h := twenty_bottom_patterns_force_strip 9 u v hfit hsep
  exact h

def handoffPatterns : List Pattern := [
  ![1, 2, 2, 1, 0, 1, 2, 2, 1],
  ![1, 2, 2, 1, 1, 0, 2, 1, 2],
  ![1, 2, 2, 1, 1, 0, 2, 1, 3],
  ![1, 2, 2, 1, 1, 1, 2, 1, 1],
  ![1, 2, 2, 2, 0, 0, 1, 3, 3],
  ![1, 2, 2, 2, 0, 1, 1, 3, 1],
  ![1, 2, 2, 3, 0, 1, 1, 2, 1],
  ![1, 2, 2, 3, 0, 1, 1, 3, 1],
  ![1, 3, 3, 1, 0, 1, 3, 3, 1],
  ![1, 3, 3, 1, 1, 0, 2, 1, 3],
  ![1, 3, 3, 1, 1, 0, 3, 1, 3],
  ![1, 3, 3, 1, 1, 1, 2, 1, 1],
  ![1, 3, 3, 1, 1, 1, 3, 1, 1],
  ![2, 1, 2, 0, 3, 0, 2, 1, 2],
  ![2, 1, 2, 0, 3, 1, 2, 1, 1],
  ![2, 1, 2, 1, 1, 1, 1, 2, 1],
  ![2, 1, 2, 1, 3, 0, 1, 1, 2],
  ![2, 1, 2, 1, 3, 0, 1, 1, 3],
  ![2, 1, 3, 1, 0, 1, 3, 1, 2],
  ![3, 1, 2, 1, 0, 1, 2, 1, 3]
]

theorem handoffPatterns_forces_strip {p : Pattern} (hp : p ∈ handoffPatterns)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  simp only [handoffPatterns, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_pattern_122101221 x y fit sep
  · exact grid_pattern_122110212 x y fit sep
  · exact grid_pattern_122110213 x y fit sep
  · exact grid_pattern_122111211 x y fit sep
  · exact grid_pattern_122200133 x y fit sep
  · exact grid_pattern_122201131 x y fit sep
  · exact grid_pattern_122301121 x y fit sep
  · exact grid_pattern_122301131 x y fit sep
  · exact grid_pattern_133101331 x y fit sep
  · exact grid_pattern_133110213 x y fit sep
  · exact grid_pattern_133110313 x y fit sep
  · exact grid_pattern_133111211 x y fit sep
  · exact grid_pattern_133111311 x y fit sep
  · exact grid_pattern_212030212 x y fit sep
  · exact grid_pattern_212031211 x y fit sep
  · exact grid_pattern_212111121 x y fit sep
  · exact grid_pattern_212130112 x y fit sep
  · exact grid_pattern_212130113 x y fit sep
  · exact grid_pattern_213101312 x y fit sep
  · exact grid_pattern_312101213 x y fit sep

end PackingResearch.Twelve.BottomGrid

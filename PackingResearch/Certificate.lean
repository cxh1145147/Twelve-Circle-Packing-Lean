import PackingResearch.Model

namespace PackingResearch

noncomputable def scaledPoint (D : ℤ) (c : ℤ × ℤ) : ℝ × ℝ :=
  ((c.1 : ℝ) / (D : ℝ), (c.2 : ℝ) / (D : ℝ))

def ScaledValid {n : ℕ} (D R : ℤ) (centers : Fin n → ℤ × ℤ) : Prop :=
  0 < D ∧
  0 ≤ R ∧
  (∀ i : Fin n,
    R ≤ (centers i).1 ∧ (centers i).1 ≤ D - R ∧
    R ≤ (centers i).2 ∧ (centers i).2 ≤ D - R) ∧
  (∀ i j : Fin n, i < j →
    4 * R ^ 2 ≤ ((centers i).1 - (centers j).1) ^ 2 + ((centers i).2 - (centers j).2) ^ 2)

theorem scaledPacking_sound {n : ℕ} {D R : ℤ} {centers : Fin n → ℤ × ℤ}
    (h : ScaledValid D R centers) :
    ValidPacking ((R : ℝ) / (D : ℝ)) (fun i => scaledPoint D (centers i)) := by
  rcases h with ⟨hD_int, hR_int, hwall, hpair⟩
  have hD : (0 : ℝ) < D := by exact_mod_cast hD_int
  have hD_nonneg : (0 : ℝ) ≤ D := hD.le
  have hD_ne : (D : ℝ) ≠ 0 := hD.ne'
  have hR : (0 : ℝ) ≤ R := by exact_mod_cast hR_int
  have hD2 : (0 : ℝ) ≤ (D : ℝ) ^ 2 := sq_nonneg (D : ℝ)
  refine ⟨div_nonneg hR hD_nonneg, ?_, ?_⟩
  · intro i
    rcases hwall i with ⟨hx1, hx2, hy1, hy2⟩
    have hx1' : (R : ℝ) ≤ ((centers i).1 : ℝ) := by exact_mod_cast hx1
    have hx2' : ((centers i).1 : ℝ) ≤ (D : ℝ) - (R : ℝ) := by exact_mod_cast hx2
    have hy1' : (R : ℝ) ≤ ((centers i).2 : ℝ) := by exact_mod_cast hy1
    have hy2' : ((centers i).2 : ℝ) ≤ (D : ℝ) - (R : ℝ) := by exact_mod_cast hy2
    have hrewrite : ((D : ℝ) - (R : ℝ)) / (D : ℝ) = 1 - (R : ℝ) / (D : ℝ) := by
      field_simp
    have h1x : (R : ℝ) / (D : ℝ) ≤ ((centers i).1 : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_right hx1' hD_nonneg
    have h2x : ((centers i).1 : ℝ) / (D : ℝ) ≤ 1 - (R : ℝ) / (D : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hx2' hD_nonneg
      linarith
    have h1y : (R : ℝ) / (D : ℝ) ≤ ((centers i).2 : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_right hy1' hD_nonneg
    have h2y : ((centers i).2 : ℝ) / (D : ℝ) ≤ 1 - (R : ℝ) / (D : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hy2' hD_nonneg
      linarith
    exact ⟨h1x, h2x, h1y, h2y⟩
  · intro i j hij
    have hpair_int :
        4 * R ^ 2 ≤ ((centers i).1 - (centers j).1) ^ 2 + ((centers i).2 - (centers j).2) ^ 2 := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpair i j hlt
      · have hsym := hpair j i hgt
        have heq :
            ((centers j).1 - (centers i).1) ^ 2 + ((centers j).2 - (centers i).2) ^ 2 =
            ((centers i).1 - (centers j).1) ^ 2 + ((centers i).2 - (centers j).2) ^ 2 := by ring
        linarith
    have hpair_real :
        4 * (R : ℝ) ^ 2 ≤
          (((centers i).1 : ℝ) - ((centers j).1 : ℝ)) ^ 2 +
          (((centers i).2 : ℝ) - ((centers j).2 : ℝ)) ^ 2 := by
      exact_mod_cast hpair_int
    have hdiv := div_le_div_of_nonneg_right hpair_real hD2
    have hleft : 4 * ((R : ℝ) / (D : ℝ)) ^ 2 = (4 * (R : ℝ) ^ 2) / (D : ℝ) ^ 2 := by
      field_simp
    have hright :
        (((centers i).1 : ℝ) / (D : ℝ) - ((centers j).1 : ℝ) / (D : ℝ)) ^ 2 +
        (((centers i).2 : ℝ) / (D : ℝ) - ((centers j).2 : ℝ) / (D : ℝ)) ^ 2 =
        ((((centers i).1 : ℝ) - ((centers j).1 : ℝ)) ^ 2 +
         (((centers i).2 : ℝ) - ((centers j).2 : ℝ)) ^ 2) / (D : ℝ) ^ 2 := by
      field_simp
    dsimp [scaledPoint]
    rw [hleft, hright]
    exact hdiv

theorem scaledPacking_feasible {n : ℕ} {D R : ℤ} {centers : Fin n → ℤ × ℤ}
    (h : ScaledValid D R centers) :
    Feasible n ((R : ℝ) / (D : ℝ)) :=
  ⟨fun i => scaledPoint D (centers i), scaledPacking_sound h⟩

end PackingResearch

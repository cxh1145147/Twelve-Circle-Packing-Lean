import Mathlib

namespace PackingResearch

def ValidPacking {n : ℕ} (r : ℝ) (p : Fin n → ℝ × ℝ) : Prop :=
  0 ≤ r ∧
  (∀ i, r ≤ (p i).1 ∧ (p i).1 ≤ 1 - r ∧
        r ≤ (p i).2 ∧ (p i).2 ≤ 1 - r) ∧
  (∀ i j, i ≠ j →
    4 * r ^ 2 ≤ ((p i).1 - (p j).1) ^ 2 + ((p i).2 - (p j).2) ^ 2)

def Feasible (n : ℕ) (r : ℝ) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, ValidPacking r p

def GlobalUpperBound (n : ℕ) (u : ℝ) : Prop :=
  ∀ r : ℝ, Feasible n r → r ≤ u

def IsOptimal (n : ℕ) (r : ℝ) : Prop :=
  Feasible n r ∧ GlobalUpperBound n r

end PackingResearch

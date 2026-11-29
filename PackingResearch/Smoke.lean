import PackingResearch.Model

namespace PackingResearch

theorem oneOptimal : IsOptimal 1 (1 / 2 : ℝ) := by
  unfold IsOptimal
  constructor
  · unfold Feasible
    refine ⟨fun _ => (1 / 2, 1 / 2), ?_⟩
    refine ⟨by norm_num, ?_, ?_⟩
    · intro i
      norm_num
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
  · unfold GlobalUpperBound
    intro r feasible
    rcases feasible with ⟨p, valid⟩
    rcases valid with ⟨_, inside, _⟩
    obtain ⟨lo, hi, _, _⟩ := inside (0 : Fin 1)
    linarith

end PackingResearch

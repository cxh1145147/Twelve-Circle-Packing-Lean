import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

private theorem cut_122111302_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 60 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : 124 ≤ X 6 ∧ 185 ≤ Y 6 ∧ X 6 ≤ 138 := by
  have h0048 : 84 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 80) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0008, h0009]
    · linarith only [h0012, h0013, h0008, h0009]
    · norm_num
  have h0049 : Y 3 ≤ 16 := by
    linarith only [h0048, h0011]
  have h0050 : 84 ≤ Y 2 := by
    linarith only [h0048, h0014]
  have h0051 : 59 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0026]
    · linarith only [h0008, h0009, h0024, h0025]
    · linarith only [h0008, h0009, h0024, h0025]
    · norm_num
  have h0052 : 143 ≤ Y 6 := by
    linarith only [h0051, h0050]
  have h0053 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0050, h0011, h0014, h0049]
    · linarith only [h0050, h0011, h0014, h0049]
    · norm_num
  have h0054 : X 2 ≤ 181 := by
    linarith only [h0053, h0013]
  have h0056 : 64 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 97) (dp 9 6 (by decide))
    · linarith only [h0037, h0024]
    · linarith only [h0038, h0039, h0052, h0027]
    · linarith only [h0038, h0039, h0052, h0027]
    · norm_num
  have h0057 : 124 ≤ X 6 := by
    linarith only [h0056, h0036]
  have h0058 : 101 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 57) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0052]
    · linarith only [h0008, h0054, h0057, h0025]
    · linarith only [h0008, h0054, h0057, h0025]
    · norm_num
  have h0060 : 185 ≤ Y 6 := by
    linarith only [h0058, h0050]
  have h0061 : 102 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 55) (dp 6 10 (by decide))
    · linarith only [h0025, h0040]
    · linarith only [h0060, h0027, h0042, h0043]
    · linarith only [h0060, h0027, h0042, h0043]
    · norm_num
  have h0062 : X 6 ≤ 138 := by
    linarith only [h0061, h0041]
  exact ⟨h0057, h0060, h0062⟩

private theorem cut_122111302_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0027 : Y 6 ≤ 200)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0057 : 124 ≤ X 6)
    (h0060 : 185 ≤ Y 6)
    (h0062 : X 6 ≤ 138)
    : False := by
  have h0064 : False := by
    apply box_conflict (a := 78) (b := 55) (dp 6 9 (by decide))
    · linarith only [h0057, h0062, h0060, h0027, h0036, h0037, h0038, h0039]
    · linarith only [h0057, h0062, h0060, h0027, h0036, h0037, h0038, h0039]
    · linarith only [h0057, h0062, h0060, h0027, h0036, h0037, h0038, h0039]
    · linarith only [h0057, h0062, h0060, h0027, h0036, h0037, h0038, h0039]
    · norm_num
  exact h0064

private theorem case_122111302 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p2 : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
    have h := fit 9
    change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0008 : 160 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 60 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0024 : 100 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 200 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 100 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0036 : 60 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 100 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 200 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 240 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0040 : 200 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 240 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 240 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  obtain ⟨h0057, h0060, h0062⟩ :=
    cut_122111302_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0064 :=
    cut_122111302_02 X Y dp
      h0027 h0036 h0037 h0038 h0039 h0057 h0060 h0062
  exact h0064

/-- Closed corner boxes for `122 / 111 / 302` force a six-point strip. -/
theorem grid_pattern_122111302 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122111302 x y fit sep).elim

private theorem cut_122301303_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 60 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 40)
    (h0022 : 160 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 60 ≤ X 6)
    (h0025 : X 6 ≤ 100)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    : False := by
  have h0048 : 84 < (X 9 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 5)) (b := 80) (dp 5 9 (by decide))
    · linarith only [h0021, h0036]
    · linarith only [h0022, h0023, h0038, h0039]
    · linarith only [h0022, h0023, h0038, h0039]
    · norm_num
  have h0049 : X 5 ≤ 16 := by
    linarith only [h0048, h0037]
  have h0050 : 84 ≤ X 9 := by
    linarith only [h0048, h0020]
  have h0051 : 84 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 80) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0008, h0009]
    · linarith only [h0012, h0013, h0008, h0009]
    · norm_num
  have h0052 : Y 3 ≤ 16 := by
    linarith only [h0051, h0011]
  have h0053 : 84 ≤ Y 2 := by
    linarith only [h0051, h0014]
  have h0054 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0049, h0050, h0037]
    · linarith only [h0020, h0049, h0050, h0037]
    · norm_num
  have h0055 : Y 5 ≤ 181 := by
    linarith only [h0054, h0039]
  have h0057 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0053, h0011, h0014, h0052]
    · linarith only [h0053, h0011, h0014, h0052]
    · norm_num
  have h0058 : X 2 ≤ 181 := by
    linarith only [h0057, h0013]
  have h0062 : 102 < (X 2 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 6)) (b := 56) (dp 6 2 (by decide))
    · linarith only [h0025, h0008]
    · linarith only [h0026, h0027, h0053, h0011]
    · linarith only [h0026, h0027, h0053, h0011]
    · norm_num
  have h0063 : X 6 ≤ 79 := by
    linarith only [h0062, h0058]
  have h0065 : False := by
    apply box_conflict (a := 79) (b := 81) (dp 5 6 (by decide))
    · linarith only [h0020, h0049, h0022, h0055, h0024, h0063, h0026, h0027]
    · linarith only [h0020, h0049, h0022, h0055, h0024, h0063, h0026, h0027]
    · linarith only [h0020, h0049, h0022, h0055, h0024, h0063, h0026, h0027]
    · linarith only [h0020, h0049, h0022, h0055, h0024, h0063, h0026, h0027]
    · norm_num
  exact h0065

private theorem case_122301303 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 1, 3, 0, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p2 : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((2 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (3 : ℝ) ≤ x 6 ∧ x 6 ≤ 5 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7 := by
    have h := fit 6
    change ((3 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((7 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
    have h := fit 9
    change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0008 : 160 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 60 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0020 : 0 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 40 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 160 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0024 : 60 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 100 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 100 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 140 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0036 : 60 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 100 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 200 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 240 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0065 :=
    cut_122301303_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023
      h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039
  exact h0065

/-- Closed corner boxes for `122 / 301 / 303` force a six-point strip. -/
theorem grid_pattern_122301303 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 1, 3, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122301303 x y fit sep).elim

private theorem cut_122310112_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0008 : 800 ≤ X 2)
    (h0009 : X 2 ≤ 1000)
    (h0010 : 300 ≤ Y 2)
    (h0011 : Y 2 ≤ 500)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 200)
    (h0024 : 300 ≤ X 6)
    (h0025 : X 6 ≤ 500)
    (h0026 : 500 ≤ Y 6)
    (h0027 : Y 6 ≤ 700)
    (h0028 : 500 ≤ X 7)
    (h0029 : X 7 ≤ 1000)
    (h0030 : 500 ≤ Y 7)
    (h0031 : Y 7 ≤ 1000)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    : Y 3 ≤ 76 ∧ 424 ≤ Y 2 ∧ 723 ≤ Y 7 ∧ X 2 ≤ 901 ∧ 1099 ≤ X 3 ∧ X 7 ≤ 865 ∧ X 6 ≤ 388 ∧ 813 ≤ X 2 := by
  have h0048 : 424 < (Y 2 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 2 - X 3)) (b := 400) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0008, h0009]
    · linarith only [h0012, h0013, h0008, h0009]
    · norm_num
  have h0049 : Y 3 ≤ 76 := by
    linarith only [h0048, h0011]
  have h0050 : 424 ≤ Y 2 := by
    linarith only [h0048, h0014]
  have h0051 : 299 < (Y 7 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 7 - X 2)) (b := 500) (by simpa only [add_comm] using dp 2 7 (by decide : (2 : Fin 12) ≠ 7))
    · linarith only [h0011, h0030]
    · linarith only [h0008, h0009, h0028, h0029]
    · linarith only [h0008, h0009, h0028, h0029]
    · norm_num
  have h0052 : 723 ≤ Y 7 := by
    linarith only [h0051, h0050]
  have h0053 : 299 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 500) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0050, h0011, h0014, h0049]
    · linarith only [h0050, h0011, h0014, h0049]
    · norm_num
  have h0054 : X 2 ≤ 901 := by
    linarith only [h0053, h0013]
  have h0055 : 1099 ≤ X 3 := by
    linarith only [h0053, h0008]
  have h0056 : 335 < (X 10 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 7)) (b := 477) (dp 7 10 (by decide))
    · linarith only [h0029, h0040]
    · linarith only [h0052, h0031, h0042, h0043]
    · linarith only [h0052, h0031, h0042, h0043]
    · norm_num
  have h0057 : X 7 ≤ 865 := by
    linarith only [h0056, h0041]
  have h0058 : 513 < (X 2 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 6)) (b := 276) (dp 6 2 (by decide))
    · linarith only [h0025, h0008]
    · linarith only [h0026, h0027, h0050, h0011]
    · linarith only [h0026, h0027, h0050, h0011]
    · norm_num
  have h0059 : X 6 ≤ 388 := by
    linarith only [h0058, h0054]
  have h0060 : 813 ≤ X 2 := by
    linarith only [h0058, h0024]
  exact ⟨h0049, h0050, h0052, h0054, h0055, h0057, h0059, h0060⟩

private theorem cut_122310112_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 500)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 500)
    (h0004 : 500 ≤ X 1)
    (h0005 : X 1 ≤ 700)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 200)
    (h0011 : Y 2 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 800 ≤ Y 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0027 : Y 6 ≤ 700)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0050 : 424 ≤ Y 2)
    (h0054 : X 2 ≤ 901)
    (h0059 : X 6 ≤ 388)
    (h0060 : 813 ≤ X 2)
    : Y 6 ≤ 565 ∧ 935 ≤ Y 5 ∧ Y 0 ≤ 130 ∧ X 0 ≤ 153 ∧ 547 ≤ X 1 ∧ 1234 ≤ Y 8 ∧ Y 1 ≤ 37 ∧ 463 ≤ Y 2 := by
  have h0061 : 435 < (Y 5 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 5 - X 6)) (b := 388) (by simpa only [add_comm] using dp 6 5 (by decide : (6 : Fin 12) ≠ 5))
    · linarith only [h0027, h0022]
    · linarith only [h0024, h0059, h0020, h0021]
    · linarith only [h0024, h0059, h0020, h0021]
    · norm_num
  have h0062 : Y 6 ≤ 565 := by
    linarith only [h0061, h0023]
  have h0063 : 935 ≤ Y 5 := by
    linarith only [h0061, h0026]
  have h0064 : 435 < (Y 6 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 6 - X 0)) (b := 388) (by simpa only [add_comm] using dp 0 6 (by decide : (0 : Fin 12) ≠ 6))
    · linarith only [h0003, h0026]
    · linarith only [h0000, h0001, h0024, h0059]
    · linarith only [h0000, h0001, h0024, h0059]
    · norm_num
  have h0065 : Y 0 ≤ 130 := by
    linarith only [h0064, h0062]
  have h0066 : 547 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 200) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0065, h0006, h0007]
    · linarith only [h0002, h0065, h0006, h0007]
    · norm_num
  have h0067 : X 0 ≤ 153 := by
    linarith only [h0066, h0005]
  have h0068 : 547 ≤ X 1 := by
    linarith only [h0066, h0000]
  have h0069 : 299 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 500) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0033]
    · linarith only [h0020, h0021, h0032, h0033]
    · norm_num
  have h0070 : 1234 ≤ Y 8 := by
    linarith only [h0069, h0063]
  have h0071 : 463 < (Y 2 - Y 1) := by
    apply directed_gap (s := 100) (v := (X 2 - X 1)) (b := 354) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0050]
    · linarith only [h0068, h0005, h0060, h0054]
    · linarith only [h0068, h0005, h0060, h0054]
    · norm_num
  have h0072 : Y 1 ≤ 37 := by
    linarith only [h0071, h0011]
  have h0073 : 463 ≤ Y 2 := by
    linarith only [h0071, h0006]
  exact ⟨h0062, h0063, h0065, h0067, h0068, h0070, h0072, h0073⟩

private theorem cut_122310112_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0011 : Y 2 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0028 : 500 ≤ X 7)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0037 : X 9 ≤ 1000)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0052 : 723 ≤ Y 7)
    (h0054 : X 2 ≤ 901)
    (h0057 : X 7 ≤ 865)
    (h0059 : X 6 ≤ 388)
    (h0060 : 813 ≤ X 2)
    (h0062 : Y 6 ≤ 565)
    (h0063 : 935 ≤ Y 5)
    (h0070 : 1234 ≤ Y 8)
    (h0073 : 463 ≤ Y 2)
    : X 7 ≤ 674 ∧ Y 6 ≤ 553 ∧ 947 ≤ Y 7 ∧ 1246 ≤ Y 9 ∧ 684 ≤ X 9 ∧ X 5 ≤ 95 ∧ 579 ≤ X 7 ∧ 144 < (X 8 - X 5) := by
  have h0074 : 227 < (X 2 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 7)) (b := 537) (dp 7 2 (by decide))
    · linarith only [h0057, h0060]
    · linarith only [h0052, h0031, h0073, h0011]
    · linarith only [h0052, h0031, h0073, h0011]
    · norm_num
  have h0075 : X 7 ≤ 674 := by
    linarith only [h0074, h0054]
  have h0076 : 447 < (Y 7 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 7 - X 6)) (b := 374) (by simpa only [add_comm] using dp 6 7 (by decide : (6 : Fin 12) ≠ 7))
    · linarith only [h0062, h0052]
    · linarith only [h0024, h0059, h0028, h0075]
    · linarith only [h0024, h0059, h0028, h0075]
    · norm_num
  have h0077 : Y 6 ≤ 553 := by
    linarith only [h0076, h0031]
  have h0078 : 947 ≤ Y 7 := by
    linarith only [h0076, h0026]
  have h0079 : 299 < (Y 9 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 9 - X 7)) (b := 500) (by simpa only [add_comm] using dp 7 9 (by decide : (7 : Fin 12) ≠ 9))
    · linarith only [h0031, h0038]
    · linarith only [h0028, h0075, h0036, h0037]
    · linarith only [h0028, h0075, h0036, h0037]
    · norm_num
  have h0080 : 1246 ≤ Y 9 := by
    linarith only [h0079, h0078]
  have h0081 : 184 < (X 9 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 7)) (b := 553) (dp 7 9 (by decide))
    · linarith only [h0075, h0036]
    · linarith only [h0078, h0031, h0080, h0039]
    · linarith only [h0078, h0031, h0080, h0039]
    · norm_num
  have h0082 : 684 ≤ X 9 := by
    linarith only [h0081, h0028]
  have h0083 : 579 < (X 7 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 5)) (b := 65) (dp 5 7 (by decide))
    · linarith only [h0021, h0028]
    · linarith only [h0063, h0023, h0078, h0031]
    · linarith only [h0063, h0023, h0078, h0031]
    · norm_num
  have h0084 : X 5 ≤ 95 := by
    linarith only [h0083, h0075]
  have h0085 : 579 ≤ X 7 := by
    linarith only [h0083, h0020]
  have h0086 : 144 < (X 8 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 5)) (b := 565) (dp 5 8 (by decide))
    · linarith only [h0084, h0032]
    · linarith only [h0063, h0023, h0070, h0035]
    · linarith only [h0063, h0023, h0070, h0035]
    · norm_num
  exact ⟨h0075, h0077, h0078, h0080, h0082, h0084, h0085, h0086⟩

private theorem cut_122310112_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0005 : X 1 ≤ 700)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 500)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 300 ≤ Y 4)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0049 : Y 3 ≤ 76)
    (h0054 : X 2 ≤ 901)
    (h0055 : 1099 ≤ X 3)
    (h0059 : X 6 ≤ 388)
    (h0060 : 813 ≤ X 2)
    (h0065 : Y 0 ≤ 130)
    (h0067 : X 0 ≤ 153)
    (h0068 : 547 ≤ X 1)
    (h0072 : Y 1 ≤ 37)
    (h0073 : 463 ≤ Y 2)
    (h0077 : Y 6 ≤ 553)
    (h0086 : 144 < (X 8 - X 5))
    : 144 ≤ X 8 ∧ X 1 ≤ 602 ∧ 846 ≤ X 2 ∧ 568 ≤ X 1 ∧ 423 ≤ Y 4 ∧ 1423 ≤ X 4 ∧ 656658 ≤ 1136 * (X 1 - X 0) + (-93 : ℝ) * (Y 1 - Y 0) ∧ 647818 ≤ 654 * (X 6 - X 0) + 923 * (Y 6 - Y 0) := by
  have h0087 : 144 ≤ X 8 := by
    linarith only [h0086, h0020]
  have h0088 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0005, h0060]
    · linarith only [h0006, h0072, h0073, h0011]
    · linarith only [h0006, h0072, h0073, h0011]
    · norm_num
  have h0089 : X 1 ≤ 602 := by
    linarith only [h0088, h0054]
  have h0090 : 846 ≤ X 2 := by
    linarith only [h0088, h0068]
  have h0091 : 568 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 130) (dp 0 1 (by decide))
    · linarith only [h0067, h0068]
    · linarith only [h0002, h0065, h0006, h0072]
    · linarith only [h0002, h0065, h0006, h0072]
    · norm_num
  have h0092 : X 0 ≤ 34 := by
    linarith only [h0091, h0089]
  have h0093 : 568 ≤ X 1 := by
    linarith only [h0091, h0000]
  have h0094 : 423 < (Y 4 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 4 - X 3)) (b := 401) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0049, h0018]
    · linarith only [h0055, h0013, h0016, h0017]
    · linarith only [h0055, h0013, h0016, h0017]
    · norm_num
  have h0095 : 423 ≤ Y 4 := by
    linarith only [h0094, h0014]
  have h0096 : 577 < (X 4 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 2)) (b := 77) (dp 2 4 (by decide))
    · linarith only [h0054, h0016]
    · linarith only [h0073, h0011, h0095, h0019]
    · linarith only [h0073, h0011, h0095, h0019]
    · norm_num
  have h0097 : 1423 ≤ X 4 := by
    linarith only [h0096, h0090]
  have h0098 : 656658 ≤ 1136 * (X 1 - X 0) + (-93 : ℝ) * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 534) (b := 602) (c := (-130 : ℝ)) (d := 37)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0092, h0002, h0065, h0093, h0089, h0006, h0072])
      (by linarith only [h0000, h0092, h0002, h0065, h0093, h0089, h0006, h0072])
      (by linarith only [h0000, h0092, h0002, h0065, h0093, h0089, h0006, h0072])
      (by linarith only [h0000, h0092, h0002, h0065, h0093, h0089, h0006, h0072])
    linarith only [step]
  have h0103 : 647818 ≤ 654 * (X 6 - X 0) + 923 * (Y 6 - Y 0) := by
    have step := scaled_secant (a := 266) (b := 388) (c := 370) (d := 553)
      (dp 0 6 (by decide))
      (by linarith only [h0000, h0092, h0002, h0065, h0024, h0059, h0026, h0077])
      (by linarith only [h0000, h0092, h0002, h0065, h0024, h0059, h0026, h0077])
      (by linarith only [h0000, h0092, h0002, h0065, h0024, h0059, h0026, h0077])
      (by linarith only [h0000, h0092, h0002, h0065, h0024, h0059, h0026, h0077])
    linarith only [step]
  exact ⟨h0087, h0089, h0090, h0093, h0095, h0097, h0098, h0103⟩

private theorem cut_122310112_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 500)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1000)
    (h0033 : X 8 ≤ 500)
    (h0035 : Y 8 ≤ 1500)
    (h0037 : X 9 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0049 : Y 3 ≤ 76)
    (h0054 : X 2 ≤ 901)
    (h0055 : 1099 ≤ X 3)
    (h0059 : X 6 ≤ 388)
    (h0063 : 935 ≤ Y 5)
    (h0070 : 1234 ≤ Y 8)
    (h0072 : Y 1 ≤ 37)
    (h0073 : 463 ≤ Y 2)
    (h0075 : X 7 ≤ 674)
    (h0077 : Y 6 ≤ 553)
    (h0078 : 947 ≤ Y 7)
    (h0080 : 1246 ≤ Y 9)
    (h0082 : 684 ≤ X 9)
    (h0084 : X 5 ≤ 95)
    (h0085 : 579 ≤ X 7)
    (h0087 : 144 ≤ X 8)
    (h0089 : X 1 ≤ 602)
    (h0090 : 846 ≤ X 2)
    (h0093 : 568 ≤ X 1)
    (h0095 : 423 ≤ Y 4)
    (h0097 : 1423 ≤ X 4)
    : 634252 ≤ 577 * (X 2 - X 1) + 926 * (Y 2 - Y 1) ∧ 650399 ≤ (-482 : ℝ) * (X 6 - X 1) + 1016 * (Y 6 - Y 1) ∧ 603592 ≤ 552 * (X 3 - X 2) + (-887 : ℝ) * (Y 3 - Y 2) ∧ 615258 ≤ (-1059 : ℝ) * (X 6 - X 2) + 90 * (Y 6 - Y 2) ∧ 635423 ≤ (-494 : ℝ) * (X 7 - X 2) + 984 * (Y 7 - Y 2) ∧ 743546 ≤ 453 * (X 10 - X 2) + 1237 * (Y 10 - Y 2) ∧ 602923 ≤ 624 * (X 4 - X 3) + 847 * (Y 4 - Y 3) ∧ 610540 ≤ 593 * (X 6 - X 5) + (-882 : ℝ) * (Y 6 - Y 5) ∧ 496710 ≤ 549 * (X 8 - X 5) + 799 * (Y 8 - Y 5) ∧ 608434 ≤ 565 * (X 7 - X 6) + 894 * (Y 7 - Y 6) ∧ 511272 ≤ (-609 : ℝ) * (X 8 - X 7) + 787 * (Y 8 - Y 7) ∧ 480248 ≤ 431 * (X 9 - X 7) + 799 * (Y 9 - Y 7) ∧ 542446 ≤ 947 * (X 10 - X 7) + 253 * (Y 10 - Y 7) := by
  have h0109 : 634252 ≤ 577 * (X 2 - X 1) + 926 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 244) (b := 333) (c := 426) (d := 500)
      (dp 1 2 (by decide))
      (by linarith only [h0093, h0089, h0006, h0072, h0090, h0054, h0073, h0011])
      (by linarith only [h0093, h0089, h0006, h0072, h0090, h0054, h0073, h0011])
      (by linarith only [h0093, h0089, h0006, h0072, h0090, h0054, h0073, h0011])
      (by linarith only [h0093, h0089, h0006, h0072, h0090, h0054, h0073, h0011])
    linarith only [step]
  have h0113 : 650399 ≤ (-482 : ℝ) * (X 6 - X 1) + 1016 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-180 : ℝ)) (c := 463) (d := 553)
      (dp 1 6 (by decide))
      (by linarith only [h0093, h0089, h0006, h0072, h0024, h0059, h0026, h0077])
      (by linarith only [h0093, h0089, h0006, h0072, h0024, h0059, h0026, h0077])
      (by linarith only [h0093, h0089, h0006, h0072, h0024, h0059, h0026, h0077])
      (by linarith only [h0093, h0089, h0006, h0072, h0024, h0059, h0026, h0077])
    linarith only [step]
  have h0119 : 603592 ≤ 552 * (X 3 - X 2) + (-887 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 198) (b := 354) (c := (-500 : ℝ)) (d := (-387 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0090, h0054, h0073, h0011, h0055, h0013, h0014, h0049])
      (by linarith only [h0090, h0054, h0073, h0011, h0055, h0013, h0014, h0049])
      (by linarith only [h0090, h0054, h0073, h0011, h0055, h0013, h0014, h0049])
      (by linarith only [h0090, h0054, h0073, h0011, h0055, h0013, h0014, h0049])
    linarith only [step]
  have h0122 : 615258 ≤ (-1059 : ℝ) * (X 6 - X 2) + 90 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := (-601 : ℝ)) (b := (-458 : ℝ)) (c := 0) (d := 90)
      (dp 2 6 (by decide))
      (by linarith only [h0090, h0054, h0073, h0011, h0024, h0059, h0026, h0077])
      (by linarith only [h0090, h0054, h0073, h0011, h0024, h0059, h0026, h0077])
      (by linarith only [h0090, h0054, h0073, h0011, h0024, h0059, h0026, h0077])
      (by linarith only [h0090, h0054, h0073, h0011, h0024, h0059, h0026, h0077])
    linarith only [step]
  have h0123 : 635423 ≤ (-494 : ℝ) * (X 7 - X 2) + 984 * (Y 7 - Y 2) := by
    have step := scaled_secant (a := (-322 : ℝ)) (b := (-172 : ℝ)) (c := 447) (d := 537)
      (dp 2 7 (by decide))
      (by linarith only [h0090, h0054, h0073, h0011, h0085, h0075, h0078, h0031])
      (by linarith only [h0090, h0054, h0073, h0011, h0085, h0075, h0078, h0031])
      (by linarith only [h0090, h0054, h0073, h0011, h0085, h0075, h0078, h0031])
      (by linarith only [h0090, h0054, h0073, h0011, h0085, h0075, h0078, h0031])
    linarith only [step]
  have h0126 : 743546 ≤ 453 * (X 10 - X 2) + 1237 * (Y 10 - Y 2) := by
    have step := scaled_secant (a := 99) (b := 354) (c := 500) (d := 737)
      (dp 2 10 (by decide))
      (by linarith only [h0090, h0054, h0073, h0011, h0040, h0041, h0042, h0043])
      (by linarith only [h0090, h0054, h0073, h0011, h0040, h0041, h0042, h0043])
      (by linarith only [h0090, h0054, h0073, h0011, h0040, h0041, h0042, h0043])
      (by linarith only [h0090, h0054, h0073, h0011, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0128 : 602923 ≤ 624 * (X 4 - X 3) + 847 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 223) (b := 401) (c := 347) (d := 500)
      (dp 3 4 (by decide))
      (by linarith only [h0055, h0013, h0014, h0049, h0097, h0017, h0095, h0019])
      (by linarith only [h0055, h0013, h0014, h0049, h0097, h0017, h0095, h0019])
      (by linarith only [h0055, h0013, h0014, h0049, h0097, h0017, h0095, h0019])
      (by linarith only [h0055, h0013, h0014, h0049, h0097, h0017, h0095, h0019])
    linarith only [step]
  have h0143 : 610540 ≤ 593 * (X 6 - X 5) + (-882 : ℝ) * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 205) (b := 388) (c := (-500 : ℝ)) (d := (-382 : ℝ))
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0084, h0063, h0023, h0024, h0059, h0026, h0077])
      (by linarith only [h0020, h0084, h0063, h0023, h0024, h0059, h0026, h0077])
      (by linarith only [h0020, h0084, h0063, h0023, h0024, h0059, h0026, h0077])
      (by linarith only [h0020, h0084, h0063, h0023, h0024, h0059, h0026, h0077])
    linarith only [step]
  have h0145 : 496710 ≤ 549 * (X 8 - X 5) + 799 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := 49) (b := 500) (c := 234) (d := 565)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0084, h0063, h0023, h0087, h0033, h0070, h0035])
      (by linarith only [h0020, h0084, h0063, h0023, h0087, h0033, h0070, h0035])
      (by linarith only [h0020, h0084, h0063, h0023, h0087, h0033, h0070, h0035])
      (by linarith only [h0020, h0084, h0063, h0023, h0087, h0033, h0070, h0035])
    linarith only [step]
  have h0149 : 608434 ≤ 565 * (X 7 - X 6) + 894 * (Y 7 - Y 6) := by
    have step := scaled_secant (a := 191) (b := 374) (c := 394) (d := 500)
      (dp 6 7 (by decide))
      (by linarith only [h0024, h0059, h0026, h0077, h0085, h0075, h0078, h0031])
      (by linarith only [h0024, h0059, h0026, h0077, h0085, h0075, h0078, h0031])
      (by linarith only [h0024, h0059, h0026, h0077, h0085, h0075, h0078, h0031])
      (by linarith only [h0024, h0059, h0026, h0077, h0085, h0075, h0078, h0031])
    linarith only [step]
  have h0154 : 511272 ≤ (-609 : ℝ) * (X 8 - X 7) + 787 * (Y 8 - Y 7) := by
    have step := scaled_secant (a := (-530 : ℝ)) (b := (-79 : ℝ)) (c := 234) (d := 553)
      (dp 7 8 (by decide))
      (by linarith only [h0085, h0075, h0078, h0031, h0087, h0033, h0070, h0035])
      (by linarith only [h0085, h0075, h0078, h0031, h0087, h0033, h0070, h0035])
      (by linarith only [h0085, h0075, h0078, h0031, h0087, h0033, h0070, h0035])
      (by linarith only [h0085, h0075, h0078, h0031, h0087, h0033, h0070, h0035])
    linarith only [step]
  have h0155 : 480248 ≤ 431 * (X 9 - X 7) + 799 * (Y 9 - Y 7) := by
    have step := scaled_secant (a := 10) (b := 421) (c := 246) (d := 553)
      (dp 7 9 (by decide))
      (by linarith only [h0085, h0075, h0078, h0031, h0082, h0037, h0080, h0039])
      (by linarith only [h0085, h0075, h0078, h0031, h0082, h0037, h0080, h0039])
      (by linarith only [h0085, h0075, h0078, h0031, h0082, h0037, h0080, h0039])
      (by linarith only [h0085, h0075, h0078, h0031, h0082, h0037, h0080, h0039])
    linarith only [step]
  have h0156 : 542446 ≤ 947 * (X 10 - X 7) + 253 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := 326) (b := 621) (c := 0) (d := 253)
      (dp 7 10 (by decide))
      (by linarith only [h0085, h0075, h0078, h0031, h0040, h0041, h0042, h0043])
      (by linarith only [h0085, h0075, h0078, h0031, h0040, h0041, h0042, h0043])
      (by linarith only [h0085, h0075, h0078, h0031, h0040, h0041, h0042, h0043])
      (by linarith only [h0085, h0075, h0078, h0031, h0040, h0041, h0042, h0043])
    linarith only [step]
  exact ⟨h0109, h0113, h0119, h0122, h0123, h0126, h0128, h0143, h0145, h0149, h0154, h0155, h0156⟩

private theorem cut_122310112_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 500)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0031 : Y 7 ≤ 1000)
    (h0037 : X 9 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1300 ≤ Y 11)
    (h0047 : Y 11 ≤ 1500)
    (h0054 : X 2 ≤ 901)
    (h0080 : 1246 ≤ Y 9)
    (h0082 : 684 ≤ X 9)
    (h0089 : X 1 ≤ 602)
    (h0098 : 656658 ≤ 1136 * (X 1 - X 0) + (-93 : ℝ) * (Y 1 - Y 0))
    (h0103 : 647818 ≤ 654 * (X 6 - X 0) + 923 * (Y 6 - Y 0))
    (h0109 : 634252 ≤ 577 * (X 2 - X 1) + 926 * (Y 2 - Y 1))
    (h0113 : 650399 ≤ (-482 : ℝ) * (X 6 - X 1) + 1016 * (Y 6 - Y 1))
    (h0119 : 603592 ≤ 552 * (X 3 - X 2) + (-887 : ℝ) * (Y 3 - Y 2))
    (h0122 : 615258 ≤ (-1059 : ℝ) * (X 6 - X 2) + 90 * (Y 6 - Y 2))
    (h0123 : 635423 ≤ (-494 : ℝ) * (X 7 - X 2) + 984 * (Y 7 - Y 2))
    (h0128 : 602923 ≤ 624 * (X 4 - X 3) + 847 * (Y 4 - Y 3))
    (h0143 : 610540 ≤ 593 * (X 6 - X 5) + (-882 : ℝ) * (Y 6 - Y 5))
    (h0149 : 608434 ≤ 565 * (X 7 - X 6) + 894 * (Y 7 - Y 6))
    : 363000 ≤ 516 * (X 10 - X 9) + (-546 : ℝ) * (Y 10 - Y 9) ∧ 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) ∧ X 0 ≤ 25 ∧ Y 0 ≤ 36 ∧ 575 ≤ X 1 ∧ Y 1 ≤ 9 ∧ 880 ≤ X 2 ∧ 488 ≤ Y 2 ∧ 1173 ≤ X 3 ∧ Y 3 ≤ 14 ∧ 1460 ≤ X 4 ∧ 470 ≤ Y 4 ∧ X 5 ≤ 25 := by
  have h0161 : 363000 ≤ 516 * (X 10 - X 9) + (-546 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 0) (b := 516) (c := (-500 : ℝ)) (d := (-46 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0082, h0037, h0080, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0082, h0037, h0080, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0082, h0037, h0080, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0082, h0037, h0080, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0163 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := 100) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0164 : X 0 ≤ 25 := by
    linarith only [h0089, h0006, h0054, h0031, h0098, h0103, h0109, h0113, h0123, h0149]
  have h0165 : Y 0 ≤ 36 := by
    linarith only [h0000, h0006, h0013, h0014, h0031, h0098, h0103, h0109, h0119, h0122, h0123, h0149]
  have h0166 : 575 ≤ X 1 := by
    linarith only [h0000, h0006, h0013, h0014, h0031, h0098, h0103, h0109, h0119, h0122, h0123, h0149]
  have h0167 : Y 1 ≤ 9 := by
    linarith only [h0054, h0011, h0020, h0023, h0031, h0109, h0113, h0123, h0143, h0149]
  have h0168 : 880 ≤ X 2 := by
    linarith only [h0000, h0006, h0024, h0031, h0098, h0103, h0109, h0113, h0123, h0149]
  have h0169 : 488 ≤ Y 2 := by
    linarith only [h0000, h0006, h0013, h0014, h0031, h0098, h0103, h0109, h0119, h0122, h0123, h0149]
  have h0170 : 1173 ≤ X 3 := by
    linarith only [h0006, h0011, h0014, h0024, h0031, h0109, h0113, h0119, h0123, h0149]
  have h0171 : Y 3 ≤ 14 := by
    linarith only [h0006, h0011, h0017, h0019, h0024, h0031, h0109, h0113, h0119, h0123, h0128, h0149]
  have h0172 : 1460 ≤ X 4 := by
    linarith only [h0006, h0011, h0014, h0019, h0024, h0031, h0109, h0113, h0119, h0123, h0128, h0149]
  have h0173 : 470 ≤ Y 4 := by
    linarith only [h0006, h0011, h0014, h0017, h0024, h0031, h0109, h0113, h0119, h0123, h0128, h0149]
  have h0174 : X 5 ≤ 25 := by
    linarith only [h0089, h0006, h0054, h0023, h0031, h0109, h0113, h0123, h0143, h0149]
  exact ⟨h0161, h0163, h0164, h0165, h0166, h0167, h0168, h0169, h0170, h0171, h0172, h0173, h0174⟩

private theorem cut_122310112_07 (X Y : Fin 12 → ℝ)
    (h0000 : 0 ≤ X 0)
    (h0006 : 0 ≤ Y 1)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1000)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0054 : X 2 ≤ 901)
    (h0089 : X 1 ≤ 602)
    (h0098 : 656658 ≤ 1136 * (X 1 - X 0) + (-93 : ℝ) * (Y 1 - Y 0))
    (h0103 : 647818 ≤ 654 * (X 6 - X 0) + 923 * (Y 6 - Y 0))
    (h0109 : 634252 ≤ 577 * (X 2 - X 1) + 926 * (Y 2 - Y 1))
    (h0113 : 650399 ≤ (-482 : ℝ) * (X 6 - X 1) + 1016 * (Y 6 - Y 1))
    (h0119 : 603592 ≤ 552 * (X 3 - X 2) + (-887 : ℝ) * (Y 3 - Y 2))
    (h0122 : 615258 ≤ (-1059 : ℝ) * (X 6 - X 2) + 90 * (Y 6 - Y 2))
    (h0123 : 635423 ≤ (-494 : ℝ) * (X 7 - X 2) + 984 * (Y 7 - Y 2))
    (h0143 : 610540 ≤ 593 * (X 6 - X 5) + (-882 : ℝ) * (Y 6 - Y 5))
    (h0145 : 496710 ≤ 549 * (X 8 - X 5) + 799 * (Y 8 - Y 5))
    (h0149 : 608434 ≤ 565 * (X 7 - X 6) + 894 * (Y 7 - Y 6))
    (h0154 : 511272 ≤ (-609 : ℝ) * (X 8 - X 7) + 787 * (Y 8 - Y 7))
    (h0155 : 480248 ≤ 431 * (X 9 - X 7) + 799 * (Y 9 - Y 7))
    (h0156 : 542446 ≤ 947 * (X 10 - X 7) + 253 * (Y 10 - Y 7))
    (h0161 : 363000 ≤ 516 * (X 10 - X 9) + (-546 : ℝ) * (Y 10 - Y 9))
    (h0163 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10))
    : 983 ≤ Y 5 ∧ X 6 ≤ 321 ∧ Y 6 ≤ 518 ∧ 585 ≤ X 7 ∧ X 7 ≤ 625 ∧ 989 ≤ Y 7 ∧ 153 ≤ X 8 ∧ X 8 ≤ 431 ∧ 1401 ≤ Y 8 ∧ 770 ≤ X 9 ∧ 1412 ≤ Y 9 ∧ 1119 ≤ X 10 ∧ Y 10 ≤ 1148 := by
  have h0175 : 983 ≤ Y 5 := by
    linarith only [h0089, h0006, h0054, h0020, h0031, h0109, h0113, h0123, h0143, h0149]
  have h0176 : X 6 ≤ 321 := by
    linarith only [h0006, h0054, h0013, h0014, h0031, h0109, h0113, h0119, h0123, h0149]
  have h0177 : Y 6 ≤ 518 := by
    linarith only [h0000, h0006, h0013, h0014, h0020, h0023, h0031, h0098, h0103, h0109, h0119, h0123, h0143, h0149]
  have h0178 : 585 ≤ X 7 := by
    linarith only [h0024, h0026, h0031, h0149]
  have h0179 : X 7 ≤ 625 := by
    linarith only [h0000, h0006, h0013, h0014, h0031, h0098, h0103, h0109, h0119, h0122, h0123, h0149]
  have h0180 : 989 ≤ Y 7 := by
    linarith only [h0006, h0054, h0013, h0014, h0024, h0109, h0113, h0119, h0123, h0149]
  have h0181 : 153 ≤ X 8 := by
    linarith only [h0089, h0006, h0054, h0020, h0031, h0035, h0109, h0113, h0123, h0143, h0145, h0149]
  have h0182 : X 8 ≤ 431 := by
    linarith only [h0000, h0006, h0013, h0014, h0031, h0035, h0098, h0103, h0109, h0119, h0122, h0123, h0149, h0154]
  have h0183 : 1401 ≤ Y 8 := by
    linarith only [h0006, h0054, h0013, h0014, h0020, h0031, h0109, h0113, h0119, h0123, h0143, h0145, h0149, h0154]
  have h0184 : 770 ≤ X 9 := by
    linarith only [h0006, h0054, h0024, h0026, h0039, h0109, h0113, h0123, h0149, h0155]
  have h0185 : 1412 ≤ Y 9 := by
    linarith only [h0006, h0054, h0024, h0026, h0041, h0042, h0109, h0113, h0123, h0149, h0155, h0161]
  have h0186 : 1119 ≤ X 10 := by
    linarith only [h0024, h0026, h0031, h0045, h0047, h0149, h0156, h0163]
  have h0187 : Y 10 ≤ 1148 := by
    linarith only [h0024, h0026, h0031, h0045, h0047, h0149, h0156, h0163]
  exact ⟨h0175, h0176, h0177, h0178, h0179, h0180, h0181, h0182, h0183, h0184, h0185, h0186, h0187⟩

private theorem cut_122310112_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0006 : 0 ≤ Y 1)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1000)
    (h0035 : Y 8 ≤ 1500)
    (h0037 : X 9 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0054 : X 2 ≤ 901)
    (h0109 : 634252 ≤ 577 * (X 2 - X 1) + 926 * (Y 2 - Y 1))
    (h0113 : 650399 ≤ (-482 : ℝ) * (X 6 - X 1) + 1016 * (Y 6 - Y 1))
    (h0126 : 743546 ≤ 453 * (X 10 - X 2) + 1237 * (Y 10 - Y 2))
    (h0149 : 608434 ≤ 565 * (X 7 - X 6) + 894 * (Y 7 - Y 6))
    (h0156 : 542446 ≤ 947 * (X 10 - X 7) + 253 * (Y 10 - Y 7))
    (h0163 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10))
    (h0174 : X 5 ≤ 25)
    (h0175 : 983 ≤ Y 5)
    (h0181 : 153 ≤ X 8)
    (h0182 : X 8 ≤ 431)
    (h0183 : 1401 ≤ Y 8)
    (h0184 : 770 ≤ X 9)
    (h0185 : 1412 ≤ Y 9)
    (h0186 : 1119 ≤ X 10)
    (h0187 : Y 10 ≤ 1148)
    : 1392 ≤ X 11 ∧ 1441 ≤ Y 11 ∧ 269 ≤ X 8 ∧ X 9 ≤ 901 ∧ X 8 ≤ 327 ∧ 843 ≤ X 9 ∧ 461 < (Y 9 - Y 10) := by
  have h0188 : 1392 ≤ X 11 := by
    linarith only [h0006, h0054, h0024, h0026, h0031, h0047, h0109, h0113, h0126, h0149, h0156, h0163]
  have h0189 : 1392 ≤ Y 11 := by
    linarith only [h0006, h0054, h0024, h0026, h0031, h0045, h0109, h0113, h0126, h0149, h0156, h0163]
  have h0190 : 441 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 381) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0187, h0189]
    · linarith only [h0186, h0041, h0188, h0045]
    · linarith only [h0186, h0041, h0188, h0045]
    · norm_num
  have h0191 : Y 10 ≤ 1059 := by
    linarith only [h0190, h0047]
  have h0192 : 1441 ≤ Y 11 := by
    linarith only [h0190, h0042]
  have h0193 : 269 < (X 8 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 5)) (b := 517) (dp 5 8 (by decide))
    · linarith only [h0174, h0181]
    · linarith only [h0175, h0023, h0183, h0035]
    · linarith only [h0175, h0023, h0183, h0035]
    · norm_num
  have h0194 : 269 ≤ X 8 := by
    linarith only [h0193, h0020]
  have h0195 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0037, h0186]
    · linarith only [h0185, h0039, h0042, h0191]
    · linarith only [h0185, h0039, h0042, h0191]
    · norm_num
  have h0196 : X 9 ≤ 901 := by
    linarith only [h0195, h0041]
  have h0197 : 574 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 99) (dp 8 9 (by decide))
    · linarith only [h0182, h0184]
    · linarith only [h0183, h0035, h0185, h0039]
    · linarith only [h0183, h0035, h0185, h0039]
    · norm_num
  have h0198 : X 8 ≤ 327 := by
    linarith only [h0197, h0196]
  have h0199 : 843 ≤ X 9 := by
    linarith only [h0197, h0194]
  have h0200 : 461 < (Y 9 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 9 - X 10)) (b := 357) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0191, h0185]
    · linarith only [h0186, h0041, h0199, h0196]
    · linarith only [h0186, h0041, h0199, h0196]
    · norm_num
  exact ⟨h0188, h0192, h0194, h0196, h0198, h0199, h0200⟩

private theorem cut_122310112_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0031 : Y 7 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0174 : X 5 ≤ 25)
    (h0175 : 983 ≤ Y 5)
    (h0178 : 585 ≤ X 7)
    (h0179 : X 7 ≤ 625)
    (h0180 : 989 ≤ Y 7)
    (h0183 : 1401 ≤ Y 8)
    (h0186 : 1119 ≤ X 10)
    (h0188 : 1392 ≤ X 11)
    (h0192 : 1441 ≤ Y 11)
    (h0194 : 269 ≤ X 8)
    (h0198 : X 8 ≤ 327)
    (h0199 : 843 ≤ X 9)
    (h0200 : 461 < (Y 9 - Y 10))
    : 1461 ≤ Y 9 ∧ 1465 ≤ Y 8 ∧ X 7 ≤ 620 ∧ 1165 ≤ X 10 ∧ 1464 ≤ X 11 ∧ Y 10 ≤ 1023 ∧ 1477 ≤ Y 11 ∧ 280 < (X 9 - X 7) := by
  have h0201 : Y 10 ≤ 1039 := by
    linarith only [h0200, h0039]
  have h0202 : 1461 ≤ Y 9 := by
    linarith only [h0200, h0042]
  have h0203 : 482 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 327) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0183]
    · linarith only [h0020, h0174, h0194, h0198]
    · linarith only [h0020, h0174, h0194, h0198]
    · norm_num
  have h0204 : 1465 ≤ Y 8 := by
    linarith only [h0203, h0175]
  have h0205 : 580 < (X 10 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 7)) (b := 50) (dp 7 10 (by decide))
    · linarith only [h0179, h0186]
    · linarith only [h0180, h0031, h0042, h0201]
    · linarith only [h0180, h0031, h0042, h0201]
    · norm_num
  have h0206 : X 7 ≤ 620 := by
    linarith only [h0205, h0041]
  have h0207 : 1165 ≤ X 10 := by
    linarith only [h0205, h0178]
  have h0208 : 299 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 500) (dp 10 11 (by decide))
    · linarith only [h0041, h0188]
    · linarith only [h0042, h0201, h0192, h0047]
    · linarith only [h0042, h0201, h0192, h0047]
    · norm_num
  have h0209 : 1464 ≤ X 11 := by
    linarith only [h0208, h0207]
  have h0210 : 477 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 335) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0201, h0192]
    · linarith only [h0207, h0041, h0209, h0045]
    · linarith only [h0207, h0041, h0209, h0045]
    · norm_num
  have h0211 : Y 10 ≤ 1023 := by
    linarith only [h0210, h0047]
  have h0212 : 1477 ≤ Y 11 := by
    linarith only [h0210, h0042]
  have h0213 : 280 < (X 9 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 7)) (b := 511) (dp 7 9 (by decide))
    · linarith only [h0206, h0199]
    · linarith only [h0180, h0031, h0202, h0039]
    · linarith only [h0180, h0031, h0202, h0039]
    · norm_num
  exact ⟨h0202, h0204, h0206, h0207, h0209, h0211, h0212, h0213⟩

private theorem cut_122310112_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1000)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0176 : X 6 ≤ 321)
    (h0177 : Y 6 ≤ 518)
    (h0178 : 585 ≤ X 7)
    (h0180 : 989 ≤ Y 7)
    (h0196 : X 9 ≤ 901)
    (h0202 : 1461 ≤ Y 9)
    (h0206 : X 7 ≤ 620)
    (h0207 : 1165 ≤ X 10)
    (h0209 : 1464 ≤ X 11)
    (h0211 : Y 10 ≤ 1023)
    (h0212 : 1477 ≤ Y 11)
    (h0213 : 280 < (X 9 - X 7))
    : 865 ≤ X 9 ∧ 1479 ≤ Y 9 ∧ 599 ≤ X 7 ∧ X 7 ≤ 618 ∧ 1181 ≤ X 10 ∧ Y 10 ≤ 1012 ∧ 1488 ≤ Y 11 ∧ 1480 ≤ X 11 := by
  have h0214 : 865 ≤ X 9 := by
    linarith only [h0213, h0178]
  have h0215 : 490 < (Y 9 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 9 - X 7)) (b := 316) (by simpa only [add_comm] using dp 7 9 (by decide : (7 : Fin 12) ≠ 9))
    · linarith only [h0031, h0202]
    · linarith only [h0178, h0206, h0214, h0196]
    · linarith only [h0178, h0206, h0214, h0196]
    · norm_num
  have h0216 : 1479 ≤ Y 9 := by
    linarith only [h0215, h0180]
  have h0217 : 299 < (X 7 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 6)) (b := 500) (dp 6 7 (by decide))
    · linarith only [h0176, h0178]
    · linarith only [h0026, h0177, h0180, h0031]
    · linarith only [h0026, h0177, h0180, h0031]
    · norm_num
  have h0218 : 599 ≤ X 7 := by
    linarith only [h0217, h0024]
  have h0219 : 582 < (X 10 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 7)) (b := 34) (dp 7 10 (by decide))
    · linarith only [h0206, h0207]
    · linarith only [h0180, h0031, h0042, h0211]
    · linarith only [h0180, h0031, h0042, h0211]
    · norm_num
  have h0220 : X 7 ≤ 618 := by
    linarith only [h0219, h0041]
  have h0221 : 1181 ≤ X 10 := by
    linarith only [h0219, h0218]
  have h0222 : 488 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 319) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0211, h0212]
    · linarith only [h0221, h0041, h0209, h0045]
    · linarith only [h0221, h0041, h0209, h0045]
    · norm_num
  have h0223 : Y 10 ≤ 1012 := by
    linarith only [h0222, h0047]
  have h0224 : 1488 ≤ Y 11 := by
    linarith only [h0222, h0042]
  have h0225 : 299 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 500) (dp 10 11 (by decide))
    · linarith only [h0041, h0209]
    · linarith only [h0042, h0223, h0224, h0047]
    · linarith only [h0042, h0223, h0224, h0047]
    · norm_num
  have h0226 : 1480 ≤ X 11 := by
    linarith only [h0225, h0221]
  exact ⟨h0214, h0216, h0218, h0220, h0221, h0223, h0224, h0226⟩

private theorem cut_122310112_11 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 500)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1000)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0054 : X 2 ≤ 901)
    (h0089 : X 1 ≤ 602)
    (h0164 : X 0 ≤ 25)
    (h0165 : Y 0 ≤ 36)
    (h0166 : 575 ≤ X 1)
    (h0167 : Y 1 ≤ 9)
    (h0168 : 880 ≤ X 2)
    (h0169 : 488 ≤ Y 2)
    (h0170 : 1173 ≤ X 3)
    (h0171 : Y 3 ≤ 14)
    (h0172 : 1460 ≤ X 4)
    (h0173 : 470 ≤ Y 4)
    (h0176 : X 6 ≤ 321)
    (h0177 : Y 6 ≤ 518)
    (h0180 : 989 ≤ Y 7)
    (h0196 : X 9 ≤ 901)
    (h0198 : X 8 ≤ 327)
    (h0204 : 1465 ≤ Y 8)
    (h0214 : 865 ≤ X 9)
    (h0216 : 1479 ≤ Y 9)
    (h0218 : 599 ≤ X 7)
    (h0220 : X 7 ≤ 618)
    : 879 ≤ X 9 ∧ 482 ≤ Y 4 ∧ 1472 ≤ X 4 ∧ 581 ≤ X 1 ∧ X 8 ≤ 319 ∧ 669911 ≤ 600 * (X 6 - X 0) + 982 * (Y 6 - Y 0) ∧ 668460 ≤ 598 * (X 2 - X 1) + 979 * (Y 2 - Y 1) := by
  have h0227 : 280 < (X 9 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 7)) (b := 511) (dp 7 9 (by decide))
    · linarith only [h0220, h0214]
    · linarith only [h0180, h0031, h0216, h0039]
    · linarith only [h0180, h0031, h0216, h0039]
    · norm_num
  have h0228 : 879 ≤ X 9 := by
    linarith only [h0227, h0218]
  have h0229 : 482 < (Y 4 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 4 - X 3)) (b := 327) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0171, h0173]
    · linarith only [h0170, h0013, h0172, h0017]
    · linarith only [h0170, h0013, h0172, h0017]
    · norm_num
  have h0230 : 482 ≤ Y 4 := by
    linarith only [h0229, h0014]
  have h0231 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0172]
    · linarith only [h0014, h0171, h0230, h0019]
    · linarith only [h0014, h0171, h0230, h0019]
    · norm_num
  have h0232 : 1472 ≤ X 4 := by
    linarith only [h0231, h0170]
  have h0233 : 581 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 36) (dp 0 1 (by decide))
    · linarith only [h0164, h0166]
    · linarith only [h0002, h0165, h0006, h0167]
    · linarith only [h0002, h0165, h0006, h0167]
    · norm_num
  have h0234 : X 0 ≤ 21 := by
    linarith only [h0233, h0089]
  have h0235 : 581 ≤ X 1 := by
    linarith only [h0233, h0000]
  have h0236 : 582 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 35) (dp 8 9 (by decide))
    · linarith only [h0198, h0228]
    · linarith only [h0204, h0035, h0216, h0039]
    · linarith only [h0204, h0035, h0216, h0039]
    · norm_num
  have h0237 : X 8 ≤ 319 := by
    linarith only [h0236, h0196]
  have h0243 : 669911 ≤ 600 * (X 6 - X 0) + 982 * (Y 6 - Y 0) := by
    have step := scaled_secant (a := 279) (b := 321) (c := 464) (d := 518)
      (dp 0 6 (by decide))
      (by linarith only [h0000, h0234, h0002, h0165, h0024, h0176, h0026, h0177])
      (by linarith only [h0000, h0234, h0002, h0165, h0024, h0176, h0026, h0177])
      (by linarith only [h0000, h0234, h0002, h0165, h0024, h0176, h0026, h0177])
      (by linarith only [h0000, h0234, h0002, h0165, h0024, h0176, h0026, h0177])
    linarith only [step]
  have h0249 : 668460 ≤ 598 * (X 2 - X 1) + 979 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 278) (b := 320) (c := 479) (d := 500)
      (dp 1 2 (by decide))
      (by linarith only [h0235, h0089, h0006, h0167, h0168, h0054, h0169, h0011])
      (by linarith only [h0235, h0089, h0006, h0167, h0168, h0054, h0169, h0011])
      (by linarith only [h0235, h0089, h0006, h0167, h0168, h0054, h0169, h0011])
      (by linarith only [h0235, h0089, h0006, h0167, h0168, h0054, h0169, h0011])
    linarith only [step]
  exact ⟨h0228, h0230, h0232, h0235, h0237, h0243, h0249⟩

private theorem cut_122310112_12 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 500)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1000)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0054 : X 2 ≤ 901)
    (h0089 : X 1 ≤ 602)
    (h0167 : Y 1 ≤ 9)
    (h0168 : 880 ≤ X 2)
    (h0169 : 488 ≤ Y 2)
    (h0170 : 1173 ≤ X 3)
    (h0171 : Y 3 ≤ 14)
    (h0174 : X 5 ≤ 25)
    (h0175 : 983 ≤ Y 5)
    (h0176 : X 6 ≤ 321)
    (h0177 : Y 6 ≤ 518)
    (h0180 : 989 ≤ Y 7)
    (h0194 : 269 ≤ X 8)
    (h0196 : X 9 ≤ 901)
    (h0204 : 1465 ≤ Y 8)
    (h0216 : 1479 ≤ Y 9)
    (h0218 : 599 ≤ X 7)
    (h0220 : X 7 ≤ 618)
    (h0221 : 1181 ≤ X 10)
    (h0223 : Y 10 ≤ 1012)
    (h0224 : 1488 ≤ Y 11)
    (h0226 : 1480 ≤ X 11)
    (h0228 : 879 ≤ X 9)
    (h0230 : 482 ≤ Y 4)
    (h0232 : 1472 ≤ X 4)
    (h0235 : 581 ≤ X 1)
    (h0237 : X 8 ≤ 319)
    : 672858 ≤ (-562 : ℝ) * (X 6 - X 1) + 1009 * (Y 6 - Y 1) ∧ 664040 ≤ 592 * (X 3 - X 2) + (-974 : ℝ) * (Y 3 - Y 2) ∧ 669492 ≤ (-564 : ℝ) * (X 7 - X 2) + 1001 * (Y 7 - Y 2) ∧ 691600 ≤ 600 * (X 10 - X 2) + 1024 * (Y 10 - Y 2) ∧ 662944 ≤ 599 * (X 4 - X 3) + 968 * (Y 4 - Y 3) ∧ 691768 ≤ (-591 : ℝ) * (X 10 - X 4) + 1030 * (Y 10 - Y 4) ∧ 660775 ≤ 596 * (X 6 - X 5) + (-965 : ℝ) * (Y 6 - Y 5) ∧ 658241 ≤ 563 * (X 8 - X 5) + 982 * (Y 8 - Y 5) ∧ 663904 ≤ 596 * (X 7 - X 6) + 971 * (Y 7 - Y 6) ∧ 675335 ≤ (-629 : ℝ) * (X 8 - X 7) + 976 * (Y 8 - Y 7) ∧ 663591 ≤ 563 * (X 9 - X 7) + 990 * (Y 9 - Y 7) ∧ 663380 ≤ 601 * (X 10 - X 9) + (-967 : ℝ) * (Y 10 - Y 9) ∧ 667320 ≤ 599 * (X 11 - X 10) + 976 * (Y 11 - Y 10) := by
  have h0253 : 672858 ≤ (-562 : ℝ) * (X 6 - X 1) + 1009 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-260 : ℝ)) (c := 491) (d := 518)
      (dp 1 6 (by decide))
      (by linarith only [h0235, h0089, h0006, h0167, h0024, h0176, h0026, h0177])
      (by linarith only [h0235, h0089, h0006, h0167, h0024, h0176, h0026, h0177])
      (by linarith only [h0235, h0089, h0006, h0167, h0024, h0176, h0026, h0177])
      (by linarith only [h0235, h0089, h0006, h0167, h0024, h0176, h0026, h0177])
    linarith only [step]
  have h0259 : 664040 ≤ 592 * (X 3 - X 2) + (-974 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 272) (b := 320) (c := (-500 : ℝ)) (d := (-474 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0168, h0054, h0169, h0011, h0170, h0013, h0014, h0171])
      (by linarith only [h0168, h0054, h0169, h0011, h0170, h0013, h0014, h0171])
      (by linarith only [h0168, h0054, h0169, h0011, h0170, h0013, h0014, h0171])
      (by linarith only [h0168, h0054, h0169, h0011, h0170, h0013, h0014, h0171])
    linarith only [step]
  have h0263 : 669492 ≤ (-564 : ℝ) * (X 7 - X 2) + 1001 * (Y 7 - Y 2) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-262 : ℝ)) (c := 489) (d := 512)
      (dp 2 7 (by decide))
      (by linarith only [h0168, h0054, h0169, h0011, h0218, h0220, h0180, h0031])
      (by linarith only [h0168, h0054, h0169, h0011, h0218, h0220, h0180, h0031])
      (by linarith only [h0168, h0054, h0169, h0011, h0218, h0220, h0180, h0031])
      (by linarith only [h0168, h0054, h0169, h0011, h0218, h0220, h0180, h0031])
    linarith only [step]
  have h0266 : 691600 ≤ 600 * (X 10 - X 2) + 1024 * (Y 10 - Y 2) := by
    have step := scaled_secant (a := 280) (b := 320) (c := 500) (d := 524)
      (dp 2 10 (by decide))
      (by linarith only [h0168, h0054, h0169, h0011, h0221, h0041, h0042, h0223])
      (by linarith only [h0168, h0054, h0169, h0011, h0221, h0041, h0042, h0223])
      (by linarith only [h0168, h0054, h0169, h0011, h0221, h0041, h0042, h0223])
      (by linarith only [h0168, h0054, h0169, h0011, h0221, h0041, h0042, h0223])
    linarith only [step]
  have h0268 : 662944 ≤ 599 * (X 4 - X 3) + 968 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 272) (b := 327) (c := 468) (d := 500)
      (dp 3 4 (by decide))
      (by linarith only [h0170, h0013, h0014, h0171, h0232, h0017, h0230, h0019])
      (by linarith only [h0170, h0013, h0014, h0171, h0232, h0017, h0230, h0019])
      (by linarith only [h0170, h0013, h0014, h0171, h0232, h0017, h0230, h0019])
      (by linarith only [h0170, h0013, h0014, h0171, h0232, h0017, h0230, h0019])
    linarith only [step]
  have h0281 : 691768 ≤ (-591 : ℝ) * (X 10 - X 4) + 1030 * (Y 10 - Y 4) := by
    have step := scaled_secant (a := (-319 : ℝ)) (b := (-272 : ℝ)) (c := 500) (d := 530)
      (dp 4 10 (by decide))
      (by linarith only [h0232, h0017, h0230, h0019, h0221, h0041, h0042, h0223])
      (by linarith only [h0232, h0017, h0230, h0019, h0221, h0041, h0042, h0223])
      (by linarith only [h0232, h0017, h0230, h0019, h0221, h0041, h0042, h0223])
      (by linarith only [h0232, h0017, h0230, h0019, h0221, h0041, h0042, h0223])
    linarith only [step]
  have h0283 : 660775 ≤ 596 * (X 6 - X 5) + (-965 : ℝ) * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 275) (b := 321) (c := (-500 : ℝ)) (d := (-465 : ℝ))
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0174, h0175, h0023, h0024, h0176, h0026, h0177])
      (by linarith only [h0020, h0174, h0175, h0023, h0024, h0176, h0026, h0177])
      (by linarith only [h0020, h0174, h0175, h0023, h0024, h0176, h0026, h0177])
      (by linarith only [h0020, h0174, h0175, h0023, h0024, h0176, h0026, h0177])
    linarith only [step]
  have h0285 : 658241 ≤ 563 * (X 8 - X 5) + 982 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := 244) (b := 319) (c := 465) (d := 517)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0174, h0175, h0023, h0194, h0237, h0204, h0035])
      (by linarith only [h0020, h0174, h0175, h0023, h0194, h0237, h0204, h0035])
      (by linarith only [h0020, h0174, h0175, h0023, h0194, h0237, h0204, h0035])
      (by linarith only [h0020, h0174, h0175, h0023, h0194, h0237, h0204, h0035])
    linarith only [step]
  have h0289 : 663904 ≤ 596 * (X 7 - X 6) + 971 * (Y 7 - Y 6) := by
    have step := scaled_secant (a := 278) (b := 318) (c := 471) (d := 500)
      (dp 6 7 (by decide))
      (by linarith only [h0024, h0176, h0026, h0177, h0218, h0220, h0180, h0031])
      (by linarith only [h0024, h0176, h0026, h0177, h0218, h0220, h0180, h0031])
      (by linarith only [h0024, h0176, h0026, h0177, h0218, h0220, h0180, h0031])
      (by linarith only [h0024, h0176, h0026, h0177, h0218, h0220, h0180, h0031])
    linarith only [step]
  have h0294 : 675335 ≤ (-629 : ℝ) * (X 8 - X 7) + 976 * (Y 8 - Y 7) := by
    have step := scaled_secant (a := (-349 : ℝ)) (b := (-280 : ℝ)) (c := 465) (d := 511)
      (dp 7 8 (by decide))
      (by linarith only [h0218, h0220, h0180, h0031, h0194, h0237, h0204, h0035])
      (by linarith only [h0218, h0220, h0180, h0031, h0194, h0237, h0204, h0035])
      (by linarith only [h0218, h0220, h0180, h0031, h0194, h0237, h0204, h0035])
      (by linarith only [h0218, h0220, h0180, h0031, h0194, h0237, h0204, h0035])
    linarith only [step]
  have h0295 : 663591 ≤ 563 * (X 9 - X 7) + 990 * (Y 9 - Y 7) := by
    have step := scaled_secant (a := 261) (b := 302) (c := 479) (d := 511)
      (dp 7 9 (by decide))
      (by linarith only [h0218, h0220, h0180, h0031, h0228, h0196, h0216, h0039])
      (by linarith only [h0218, h0220, h0180, h0031, h0228, h0196, h0216, h0039])
      (by linarith only [h0218, h0220, h0180, h0031, h0228, h0196, h0216, h0039])
      (by linarith only [h0218, h0220, h0180, h0031, h0228, h0196, h0216, h0039])
    linarith only [step]
  have h0301 : 663380 ≤ 601 * (X 10 - X 9) + (-967 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 280) (b := 321) (c := (-500 : ℝ)) (d := (-467 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0228, h0196, h0216, h0039, h0221, h0041, h0042, h0223])
      (by linarith only [h0228, h0196, h0216, h0039, h0221, h0041, h0042, h0223])
      (by linarith only [h0228, h0196, h0216, h0039, h0221, h0041, h0042, h0223])
      (by linarith only [h0228, h0196, h0216, h0039, h0221, h0041, h0042, h0223])
    linarith only [step]
  have h0303 : 667320 ≤ 599 * (X 11 - X 10) + 976 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 280) (b := 319) (c := 476) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0221, h0041, h0042, h0223, h0226, h0045, h0224, h0047])
      (by linarith only [h0221, h0041, h0042, h0223, h0226, h0045, h0224, h0047])
      (by linarith only [h0221, h0041, h0042, h0223, h0226, h0045, h0224, h0047])
      (by linarith only [h0221, h0041, h0042, h0223, h0226, h0045, h0224, h0047])
    linarith only [step]
  exact ⟨h0253, h0259, h0263, h0266, h0268, h0281, h0283, h0285, h0289, h0294, h0295, h0301, h0303⟩

private theorem cut_122310112_13 (X Y : Fin 12 → ℝ)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 500)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0243 : 669911 ≤ 600 * (X 6 - X 0) + 982 * (Y 6 - Y 0))
    (h0249 : 668460 ≤ 598 * (X 2 - X 1) + 979 * (Y 2 - Y 1))
    (h0253 : 672858 ≤ (-562 : ℝ) * (X 6 - X 1) + 1009 * (Y 6 - Y 1))
    (h0259 : 664040 ≤ 592 * (X 3 - X 2) + (-974 : ℝ) * (Y 3 - Y 2))
    (h0263 : 669492 ≤ (-564 : ℝ) * (X 7 - X 2) + 1001 * (Y 7 - Y 2))
    (h0266 : 691600 ≤ 600 * (X 10 - X 2) + 1024 * (Y 10 - Y 2))
    (h0268 : 662944 ≤ 599 * (X 4 - X 3) + 968 * (Y 4 - Y 3))
    (h0281 : 691768 ≤ (-591 : ℝ) * (X 10 - X 4) + 1030 * (Y 10 - Y 4))
    (h0283 : 660775 ≤ 596 * (X 6 - X 5) + (-965 : ℝ) * (Y 6 - Y 5))
    (h0289 : 663904 ≤ 596 * (X 7 - X 6) + 971 * (Y 7 - Y 6))
    (h0295 : 663591 ≤ 563 * (X 9 - X 7) + 990 * (Y 9 - Y 7))
    (h0301 : 663380 ≤ 601 * (X 10 - X 9) + (-967 : ℝ) * (Y 10 - Y 9))
    (h0303 : 667320 ≤ 599 * (X 11 - X 10) + 976 * (Y 11 - Y 10))
    : X 0 ≤ 4 ∧ Y 0 ≤ 3 ∧ 598 ≤ X 1 ∧ Y 1 ≤ 1 ∧ 898 ≤ X 2 ∧ 499 ≤ Y 2 ∧ 1198 ≤ X 3 ∧ Y 3 ≤ 1 ∧ 1496 ≤ X 4 ∧ 497 ≤ Y 4 ∧ X 5 ≤ 3 ∧ 998 ≤ Y 5 ∧ X 6 ≤ 302 := by
  have h0304 : X 0 ≤ 4 := by
    linarith only [h0002, h0006, h0013, h0014, h0020, h0023, h0039, h0041, h0042, h0243, h0249, h0253, h0259, h0263, h0283, h0289, h0295, h0301]
  have h0305 : Y 0 ≤ 3 := by
    linarith only [h0000, h0006, h0013, h0014, h0020, h0023, h0039, h0041, h0042, h0243, h0249, h0253, h0259, h0263, h0283, h0289, h0295, h0301]
  have h0306 : 598 ≤ X 1 := by
    linarith only [h0006, h0013, h0014, h0020, h0023, h0039, h0041, h0042, h0249, h0253, h0259, h0263, h0283, h0289, h0295, h0301]
  have h0307 : Y 1 ≤ 1 := by
    linarith only [h0011, h0013, h0014, h0020, h0023, h0039, h0041, h0249, h0253, h0259, h0263, h0266, h0283, h0289, h0295, h0301]
  have h0308 : 898 ≤ X 2 := by
    linarith only [h0006, h0020, h0023, h0024, h0031, h0249, h0253, h0263, h0283, h0289]
  have h0309 : 499 ≤ Y 2 := by
    linarith only [h0006, h0013, h0014, h0020, h0023, h0039, h0041, h0042, h0249, h0253, h0259, h0263, h0283, h0289, h0295, h0301]
  have h0310 : 1198 ≤ X 3 := by
    linarith only [h0006, h0014, h0024, h0026, h0031, h0249, h0253, h0259, h0263, h0289]
  have h0311 : Y 3 ≤ 1 := by
    linarith only [h0006, h0017, h0019, h0024, h0026, h0031, h0249, h0253, h0259, h0263, h0268, h0289]
  have h0312 : 1496 ≤ X 4 := by
    linarith only [h0006, h0014, h0024, h0026, h0031, h0039, h0045, h0047, h0249, h0253, h0259, h0263, h0268, h0281, h0289, h0295, h0301, h0303]
  have h0313 : 497 ≤ Y 4 := by
    linarith only [h0006, h0014, h0017, h0024, h0026, h0031, h0249, h0253, h0259, h0263, h0268, h0289]
  have h0314 : X 5 ≤ 3 := by
    linarith only [h0006, h0013, h0014, h0023, h0026, h0039, h0041, h0249, h0253, h0259, h0263, h0266, h0283, h0289, h0295, h0301]
  have h0315 : 998 ≤ Y 5 := by
    linarith only [h0006, h0013, h0014, h0020, h0026, h0039, h0041, h0249, h0253, h0259, h0263, h0266, h0283, h0289, h0295, h0301]
  have h0316 : X 6 ≤ 302 := by
    linarith only [h0006, h0013, h0014, h0039, h0041, h0042, h0249, h0253, h0259, h0263, h0266, h0289, h0295, h0301]
  exact ⟨h0304, h0305, h0306, h0307, h0308, h0309, h0310, h0311, h0312, h0313, h0314, h0315, h0316⟩

private theorem cut_122310112_14 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0006 : 0 ≤ Y 1)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0249 : 668460 ≤ 598 * (X 2 - X 1) + 979 * (Y 2 - Y 1))
    (h0253 : 672858 ≤ (-562 : ℝ) * (X 6 - X 1) + 1009 * (Y 6 - Y 1))
    (h0259 : 664040 ≤ 592 * (X 3 - X 2) + (-974 : ℝ) * (Y 3 - Y 2))
    (h0263 : 669492 ≤ (-564 : ℝ) * (X 7 - X 2) + 1001 * (Y 7 - Y 2))
    (h0266 : 691600 ≤ 600 * (X 10 - X 2) + 1024 * (Y 10 - Y 2))
    (h0283 : 660775 ≤ 596 * (X 6 - X 5) + (-965 : ℝ) * (Y 6 - Y 5))
    (h0285 : 658241 ≤ 563 * (X 8 - X 5) + 982 * (Y 8 - Y 5))
    (h0289 : 663904 ≤ 596 * (X 7 - X 6) + 971 * (Y 7 - Y 6))
    (h0294 : 675335 ≤ (-629 : ℝ) * (X 8 - X 7) + 976 * (Y 8 - Y 7))
    (h0295 : 663591 ≤ 563 * (X 9 - X 7) + 990 * (Y 9 - Y 7))
    (h0301 : 663380 ≤ 601 * (X 10 - X 9) + (-967 : ℝ) * (Y 10 - Y 9))
    (h0303 : 667320 ≤ 599 * (X 11 - X 10) + 976 * (Y 11 - Y 10))
    (h0314 : X 5 ≤ 3)
    (h0315 : 998 ≤ Y 5)
    : Y 6 ≤ 501 ∧ X 7 ≤ 602 ∧ 999 ≤ Y 7 ∧ X 8 ≤ 304 ∧ 1497 ≤ Y 8 ∧ 898 ≤ X 9 ∧ 1499 ≤ Y 9 ∧ 1198 ≤ X 10 ∧ Y 10 ≤ 1001 ∧ 1497 ≤ X 11 ∧ 1498 ≤ Y 11 ∧ 296 < (X 8 - X 5) := by
  have h0317 : Y 6 ≤ 501 := by
    linarith only [h0006, h0013, h0014, h0020, h0023, h0039, h0041, h0042, h0249, h0253, h0259, h0263, h0283, h0289, h0295, h0301]
  have h0318 : X 7 ≤ 602 := by
    linarith only [h0006, h0013, h0014, h0020, h0023, h0039, h0041, h0042, h0249, h0253, h0259, h0263, h0283, h0289, h0295, h0301]
  have h0319 : 999 ≤ Y 7 := by
    linarith only [h0006, h0013, h0014, h0024, h0026, h0249, h0253, h0259, h0263, h0289]
  have h0320 : 294 ≤ X 8 := by
    linarith only [h0006, h0013, h0014, h0020, h0026, h0035, h0039, h0041, h0249, h0253, h0259, h0263, h0266, h0283, h0285, h0289, h0295, h0301]
  have h0321 : X 8 ≤ 304 := by
    linarith only [h0006, h0013, h0014, h0020, h0023, h0035, h0039, h0041, h0042, h0249, h0253, h0259, h0263, h0283, h0289, h0294, h0295, h0301]
  have h0322 : 1497 ≤ Y 8 := by
    linarith only [h0006, h0013, h0014, h0020, h0026, h0039, h0041, h0249, h0253, h0259, h0263, h0266, h0283, h0285, h0289, h0294, h0295, h0301]
  have h0323 : 898 ≤ X 9 := by
    linarith only [h0006, h0013, h0014, h0024, h0026, h0039, h0249, h0253, h0259, h0263, h0289, h0295]
  have h0324 : 1499 ≤ Y 9 := by
    linarith only [h0006, h0013, h0014, h0024, h0026, h0041, h0042, h0249, h0253, h0259, h0263, h0289, h0295, h0301]
  have h0325 : 1198 ≤ X 10 := by
    linarith only [h0006, h0013, h0014, h0024, h0039, h0042, h0249, h0253, h0259, h0263, h0266, h0289, h0295, h0301]
  have h0326 : Y 10 ≤ 1001 := by
    linarith only [h0006, h0013, h0014, h0024, h0026, h0039, h0045, h0047, h0249, h0253, h0259, h0263, h0289, h0295, h0301, h0303]
  have h0327 : 1497 ≤ X 11 := by
    linarith only [h0006, h0013, h0014, h0024, h0039, h0042, h0047, h0249, h0253, h0259, h0263, h0266, h0289, h0295, h0301, h0303]
  have h0328 : 1498 ≤ Y 11 := by
    linarith only [h0006, h0013, h0014, h0024, h0039, h0042, h0045, h0249, h0253, h0259, h0263, h0266, h0289, h0295, h0301, h0303]
  have h0329 : 296 < (X 8 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 5)) (b := 502) (dp 5 8 (by decide))
    · linarith only [h0314, h0320]
    · linarith only [h0315, h0023, h0322, h0035]
    · linarith only [h0315, h0023, h0322, h0035]
    · norm_num
  exact ⟨h0317, h0318, h0319, h0321, h0322, h0323, h0324, h0325, h0326, h0327, h0328, h0329⟩

private theorem cut_122310112_15 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0310 : 1198 ≤ X 3)
    (h0311 : Y 3 ≤ 1)
    (h0312 : 1496 ≤ X 4)
    (h0313 : 497 ≤ Y 4)
    (h0329 : 296 < (X 8 - X 5))
    : 296 ≤ X 8 ∧ 498 ≤ Y 4 ∧ 1497 ≤ X 4 := by
  have h0330 : 296 ≤ X 8 := by
    linarith only [h0329, h0020]
  have h0331 : 498 < (Y 4 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 4 - X 3)) (b := 302) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0311, h0313]
    · linarith only [h0310, h0013, h0312, h0017]
    · linarith only [h0310, h0013, h0312, h0017]
    · norm_num
  have h0332 : 498 ≤ Y 4 := by
    linarith only [h0331, h0014]
  have h0333 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0312]
    · linarith only [h0014, h0311, h0332, h0019]
    · linarith only [h0014, h0311, h0332, h0019]
    · norm_num
  have h0334 : 1497 ≤ X 4 := by
    linarith only [h0333, h0310]
  exact ⟨h0330, h0332, h0334⟩

private theorem case_122310112 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 1, 0, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
    : HasSixInStrip x ∨ HasSixInStrip y := by
  let X (i : Fin 12) := (100 : ℝ) * x i
  let Y (i : Fin 12) := (100 : ℝ) * y i
  have dp : SeparatedAt 100 X Y := scale_sep 100 sep
  have walls := fits_walls fit
  have p0 : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
    have h := fit 0
    change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p1 : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
    have h := fit 1
    change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (3 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((2 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (3 : ℝ) ≤ x 6 ∧ x 6 ≤ 5 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7 := by
    have h := fit 6
    change ((3 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((7 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (5 : ℝ) ≤ x 7 ∧ x 7 ≤ 10 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((5 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p11 : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (13 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
    have h := fit 11
    change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0000 : 0 ≤ X 0 := by
    dsimp only [X]
    linarith only [p0.1]
  have h0001 : X 0 ≤ 500 := by
    dsimp only [X]
    linarith only [p0.2.1]
  have h0002 : 0 ≤ Y 0 := by
    dsimp only [Y]
    linarith only [p0.2.2.1]
  have h0003 : Y 0 ≤ 500 := by
    dsimp only [Y]
    linarith only [p0.2.2.2]
  have h0004 : 500 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 700 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 0 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 200 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 800 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0009 : X 2 ≤ 1000 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 300 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 500 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 1000 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 1200 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 200 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0016 : 1300 ≤ X 4 := by
    dsimp only [X]
    linarith only [p4.1]
  have h0017 : X 4 ≤ 1500 := by
    dsimp only [X]
    linarith only [p4.2.1]
  have h0018 : 300 ≤ Y 4 := by
    dsimp only [Y]
    linarith only [p4.2.2.1]
  have h0019 : Y 4 ≤ 500 := by
    dsimp only [Y]
    linarith only [p4.2.2.2]
  have h0020 : 0 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 200 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 800 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 1000 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0024 : 300 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 500 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 500 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 700 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0028 : 500 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 1000 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 500 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 1000 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
  have h0032 : 0 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 500 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 1000 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 1500 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0036 : 500 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 1000 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 1000 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 1500 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0040 : 1000 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 1200 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 1000 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 1200 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0044 : 1300 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 1500 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 1300 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 1500 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  obtain ⟨h0049, h0050, h0052, h0054, h0055, h0057, h0059, h0060⟩ :=
    cut_122310112_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0028 h0029 h0030 h0031 h0040 h0041 h0042 h0043
  obtain ⟨h0062, h0063, h0065, h0067, h0068, h0070, h0072, h0073⟩ :=
    cut_122310112_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0011 h0020 h0021 h0022
      h0023 h0024 h0026 h0027 h0032 h0033 h0034 h0050 h0054 h0059 h0060
  obtain ⟨h0075, h0077, h0078, h0080, h0082, h0084, h0085, h0086⟩ :=
    cut_122310112_03 X Y dp
      h0011 h0020 h0021 h0023 h0024 h0026 h0028 h0031 h0032 h0035 h0036 h0037
      h0038 h0039 h0052 h0054 h0057 h0059 h0060 h0062 h0063 h0070 h0073
  obtain ⟨h0087, h0089, h0090, h0093, h0095, h0097, h0098, h0103⟩ :=
    cut_122310112_04 X Y dp
      h0000 h0002 h0005 h0006 h0011 h0013 h0014 h0016 h0017 h0018 h0019 h0020
      h0024 h0026 h0049 h0054 h0055 h0059 h0060 h0065 h0067 h0068 h0072 h0073
      h0077 h0086
  obtain ⟨h0109, h0113, h0119, h0122, h0123, h0126, h0128, h0143, h0145, h0149, h0154, h0155, h0156⟩ :=
    cut_122310112_05 X Y dp
      h0006 h0011 h0013 h0014 h0017 h0019 h0020 h0023 h0024 h0026 h0031 h0033
      h0035 h0037 h0039 h0040 h0041 h0042 h0043 h0049 h0054 h0055 h0059 h0063
      h0070 h0072 h0073 h0075 h0077 h0078 h0080 h0082 h0084 h0085 h0087 h0089
      h0090 h0093 h0095 h0097
  obtain ⟨h0161, h0163, h0164, h0165, h0166, h0167, h0168, h0169, h0170, h0171, h0172, h0173, h0174⟩ :=
    cut_122310112_06 X Y dp
      h0000 h0006 h0011 h0013 h0014 h0017 h0019 h0020 h0023 h0024 h0031 h0037
      h0039 h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047 h0054 h0080 h0082
      h0089 h0098 h0103 h0109 h0113 h0119 h0122 h0123 h0128 h0143 h0149
  obtain ⟨h0175, h0176, h0177, h0178, h0179, h0180, h0181, h0182, h0183, h0184, h0185, h0186, h0187⟩ :=
    cut_122310112_07 X Y
      h0000 h0006 h0013 h0014 h0020 h0023 h0024 h0026 h0031 h0035 h0039 h0041
      h0042 h0045 h0047 h0054 h0089 h0098 h0103 h0109 h0113 h0119 h0122 h0123
      h0143 h0145 h0149 h0154 h0155 h0156 h0161 h0163
  obtain ⟨h0188, h0192, h0194, h0196, h0198, h0199, h0200⟩ :=
    cut_122310112_08 X Y dp
      h0006 h0020 h0023 h0024 h0026 h0031 h0035 h0037 h0039 h0041 h0042 h0045
      h0047 h0054 h0109 h0113 h0126 h0149 h0156 h0163 h0174 h0175 h0181 h0182
      h0183 h0184 h0185 h0186 h0187
  obtain ⟨h0202, h0204, h0206, h0207, h0209, h0211, h0212, h0213⟩ :=
    cut_122310112_09 X Y dp
      h0020 h0023 h0031 h0039 h0041 h0042 h0045 h0047 h0174 h0175 h0178 h0179
      h0180 h0183 h0186 h0188 h0192 h0194 h0198 h0199 h0200
  obtain ⟨h0214, h0216, h0218, h0220, h0221, h0223, h0224, h0226⟩ :=
    cut_122310112_10 X Y dp
      h0024 h0026 h0031 h0041 h0042 h0045 h0047 h0176 h0177 h0178 h0180 h0196
      h0202 h0206 h0207 h0209 h0211 h0212 h0213
  obtain ⟨h0228, h0230, h0232, h0235, h0237, h0243, h0249⟩ :=
    cut_122310112_11 X Y dp
      h0000 h0002 h0006 h0011 h0013 h0014 h0017 h0019 h0024 h0026 h0031 h0035
      h0039 h0054 h0089 h0164 h0165 h0166 h0167 h0168 h0169 h0170 h0171 h0172
      h0173 h0176 h0177 h0180 h0196 h0198 h0204 h0214 h0216 h0218 h0220
  obtain ⟨h0253, h0259, h0263, h0266, h0268, h0281, h0283, h0285, h0289, h0294, h0295, h0301, h0303⟩ :=
    cut_122310112_12 X Y dp
      h0006 h0011 h0013 h0014 h0017 h0019 h0020 h0023 h0024 h0026 h0031 h0035
      h0039 h0041 h0042 h0045 h0047 h0054 h0089 h0167 h0168 h0169 h0170 h0171
      h0174 h0175 h0176 h0177 h0180 h0194 h0196 h0204 h0216 h0218 h0220 h0221
      h0223 h0224 h0226 h0228 h0230 h0232 h0235 h0237
  obtain ⟨h0304, h0305, h0306, h0307, h0308, h0309, h0310, h0311, h0312, h0313, h0314, h0315, h0316⟩ :=
    cut_122310112_13 X Y
      h0000 h0002 h0006 h0011 h0013 h0014 h0017 h0019 h0020 h0023 h0024 h0026
      h0031 h0039 h0041 h0042 h0045 h0047 h0243 h0249 h0253 h0259 h0263 h0266
      h0268 h0281 h0283 h0289 h0295 h0301 h0303
  obtain ⟨h0317, h0318, h0319, h0321, h0322, h0323, h0324, h0325, h0326, h0327, h0328, h0329⟩ :=
    cut_122310112_14 X Y dp
      h0006 h0013 h0014 h0020 h0023 h0024 h0026 h0035 h0039 h0041 h0042 h0045
      h0047 h0249 h0253 h0259 h0263 h0266 h0283 h0285 h0289 h0294 h0295 h0301
      h0303 h0314 h0315
  obtain ⟨h0330, h0332, h0334⟩ :=
    cut_122310112_15 X Y dp
      h0013 h0014 h0017 h0019 h0020 h0310 h0311 h0312 h0313 h0329
  let order : Fin 12 → Fin 12 := ![0, 5, 6, 8, 1, 7, 2, 9, 3, 10, 4, 11]
  have order_inj : Function.Injective order := by decide
  let u (i : Fin 12) : ℝ := y (order i)
  let v (i : Fin 12) : ℝ := x (order i)
  have hw : ∀ i, 0 ≤ u i ∧ u i ≤ 15 ∧ 0 ≤ v i ∧ v i ≤ 15 := by
    intro i
    rcases walls (order i) with ⟨hx, hx', hy, hy'⟩
    dsimp only [u, v]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hx, hx', hy, hy']
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i) ^ 2 + (v j - v i) ^ 2 := by
    intro i j hij
    dsimp only [u, v]
    simpa only [one_pow, mul_one] using (show 34 * (1 : ℝ)^2 ≤ (u j - u i)^2 + (v j - v i)^2 by
      dsimp only [u, v]
      convert sep (order i) (order j) (order_inj.ne hij) using 1
      ring)
  have hnear : ∀ i, |u i - (node i).1| < 1 / 20 ∧ |v i - (node i).2| < 1 / 20 := by
    intro i
    fin_cases i
    · change |y 0 - (node 0).1| < 1 / 20 ∧ |x 0 - (node 0).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0000 h0304 h0002 h0305
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0000, h0304, h0002, h0305]
    · change |y 5 - (node 1).1| < 1 / 20 ∧ |x 5 - (node 1).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0020 h0314 h0315 h0023
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0020, h0314, h0315, h0023]
    · change |y 6 - (node 2).1| < 1 / 20 ∧ |x 6 - (node 2).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0024 h0316 h0026 h0317
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0024, h0316, h0026, h0317]
    · change |y 8 - (node 3).1| < 1 / 20 ∧ |x 8 - (node 3).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0330 h0321 h0322 h0035
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0330, h0321, h0322, h0035]
    · change |y 1 - (node 4).1| < 1 / 20 ∧ |x 1 - (node 4).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0306 h0089 h0006 h0307
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0306, h0089, h0006, h0307]
    · change |y 7 - (node 5).1| < 1 / 20 ∧ |x 7 - (node 5).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0218 h0318 h0319 h0031
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0218, h0318, h0319, h0031]
    · change |y 2 - (node 6).1| < 1 / 20 ∧ |x 2 - (node 6).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0308 h0054 h0309 h0011
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0308, h0054, h0309, h0011]
    · change |y 9 - (node 7).1| < 1 / 20 ∧ |x 9 - (node 7).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0323 h0196 h0324 h0039
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0323, h0196, h0324, h0039]
    · change |y 3 - (node 8).1| < 1 / 20 ∧ |x 3 - (node 8).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0310 h0013 h0014 h0311
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0310, h0013, h0014, h0311]
    · change |y 10 - (node 9).1| < 1 / 20 ∧ |x 10 - (node 9).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0325 h0041 h0042 h0326
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0325, h0041, h0042, h0326]
    · change |y 4 - (node 10).1| < 1 / 20 ∧ |x 4 - (node 10).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0334 h0017 h0332 h0019
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0334, h0017, h0332, h0019]
    · change |y 11 - (node 11).1| < 1 / 20 ∧ |x 11 - (node 11).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0327 h0045 h0328 h0047
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0327, h0045, h0328, h0047]
  have hpin := local_unique u v hw hsep hnear
  refine Or.inr ⟨{0, 6, 1, 2, 3, 4}, 0, by decide, ?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · have hc : y 0 = (node 0).1 := (hpin 0).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : y 6 = (node 2).1 := (hpin 2).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : y 1 = (node 4).1 := (hpin 4).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : y 2 = (node 6).1 := (hpin 6).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : y 3 = (node 8).1 := (hpin 8).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : y 4 = (node 10).1 := (hpin 10).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]

/-- Closed corner boxes for `122 / 310 / 112` force a six-point strip. -/
theorem grid_pattern_122310112 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 1, 0, 1, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact case_122310112 x y fit sep

private theorem cut_133111303_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 40)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    : False := by
  have h0048 : 84 < (Y 3 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 3 - X 2)) (b := 80) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0011, h0014]
    · linarith only [h0008, h0009, h0012, h0013]
    · linarith only [h0008, h0009, h0012, h0013]
    · norm_num
  have h0050 : 84 ≤ Y 3 := by
    linarith only [h0048, h0010]
  have h0051 : 59 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0030]
    · linarith only [h0012, h0013, h0028, h0029]
    · linarith only [h0012, h0013, h0028, h0029]
    · norm_num
  have h0052 : 143 ≤ Y 7 := by
    linarith only [h0051, h0050]
  have h0053 : 64 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 97) (dp 7 11 (by decide))
    · linarith only [h0029, h0044]
    · linarith only [h0052, h0031, h0046, h0047]
    · linarith only [h0052, h0031, h0046, h0047]
    · norm_num
  have h0054 : X 7 ≤ 236 := by
    linarith only [h0053, h0045]
  have h0056 : 109 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 40) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0052]
    · linarith only [h0012, h0013, h0028, h0054]
    · linarith only [h0012, h0013, h0028, h0054]
    · norm_num
  have h0058 : 193 ≤ Y 7 := by
    linarith only [h0056, h0050]
  have h0059 : False := by
    apply box_conflict (a := 40) (b := 107) (dp 7 10 (by decide))
    · linarith only [h0028, h0054, h0058, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0028, h0054, h0058, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0028, h0054, h0058, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0028, h0054, h0058, h0031, h0040, h0041, h0042, h0043]
    · norm_num
  exact h0059

private theorem case_133111303 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 1, 3, 0, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p2 : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 2 := by
    have h := fit 2
    change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p11 : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
    have h := fit 11
    change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0008 : 160 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 40 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 60 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 100 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0028 : 200 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 300 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 100 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 200 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
  have h0040 : 200 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 240 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 260 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 300 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0044 : 260 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 300 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 200 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 240 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  have h0059 :=
    cut_133111303_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0028 h0029 h0030 h0031
      h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047
  exact h0059

/-- Closed corner boxes for `133 / 111 / 303` force a six-point strip. -/
theorem grid_pattern_133111303 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 1, 3, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133111303 x y fit sep).elim

private theorem cut_133210113_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 500 ≤ X 1)
    (h0005 : X 1 ≤ 700)
    (h0006 : 300 ≤ Y 1)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 800 ≤ X 2)
    (h0009 : X 2 ≤ 1000)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 200)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 200)
    (h0025 : X 6 ≤ 500)
    (h0026 : 800 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 500 ≤ X 7)
    (h0029 : X 7 ≤ 1000)
    (h0030 : 500 ≤ Y 7)
    (h0031 : Y 7 ≤ 1000)
    : Y 2 ≤ 76 ∧ 424 ≤ Y 3 ∧ X 2 ≤ 901 ∧ 1099 ≤ X 3 ∧ Y 4 ≤ 77 ∧ 423 ≤ Y 1 ∧ 722 ≤ Y 7 ∧ 512 < (X 7 - X 6) := by
  have h0048 : 424 < (Y 3 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 3 - X 2)) (b := 400) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0011, h0014]
    · linarith only [h0008, h0009, h0012, h0013]
    · linarith only [h0008, h0009, h0012, h0013]
    · norm_num
  have h0049 : Y 2 ≤ 76 := by
    linarith only [h0048, h0015]
  have h0050 : 424 ≤ Y 3 := by
    linarith only [h0048, h0010]
  have h0051 : 299 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 500) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0049, h0050, h0015]
    · linarith only [h0010, h0049, h0050, h0015]
    · norm_num
  have h0052 : X 2 ≤ 901 := by
    linarith only [h0051, h0013]
  have h0053 : 1099 ≤ X 3 := by
    linarith only [h0051, h0008]
  have h0054 : 423 < (Y 3 - Y 4) := by
    apply directed_gap (s := 100) (v := (X 3 - X 4)) (b := 401) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0019, h0050]
    · linarith only [h0016, h0017, h0053, h0013]
    · linarith only [h0016, h0017, h0053, h0013]
    · norm_num
  have h0055 : Y 4 ≤ 77 := by
    linarith only [h0054, h0015]
  have h0056 : 423 < (Y 1 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 1 - X 2)) (b := 401) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0049, h0006]
    · linarith only [h0008, h0052, h0004, h0005]
    · linarith only [h0008, h0052, h0004, h0005]
    · norm_num
  have h0057 : 423 ≤ Y 1 := by
    linarith only [h0056, h0010]
  have h0058 : 299 < (Y 7 - Y 1) := by
    apply directed_gap (s := 100) (v := (X 7 - X 1)) (b := 500) (by simpa only [add_comm] using dp 1 7 (by decide : (1 : Fin 12) ≠ 7))
    · linarith only [h0007, h0030]
    · linarith only [h0004, h0005, h0028, h0029]
    · linarith only [h0004, h0005, h0028, h0029]
    · norm_num
  have h0059 : 722 ≤ Y 7 := by
    linarith only [h0058, h0057]
  have h0060 : 512 < (X 7 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 6)) (b := 278) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0059, h0031]
    · linarith only [h0026, h0027, h0059, h0031]
    · norm_num
  exact ⟨h0049, h0050, h0052, h0053, h0055, h0057, h0059, h0060⟩

private theorem cut_133210113_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 500)
    (h0003 : Y 0 ≤ 500)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0026 : 800 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1000)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0037 : X 9 ≤ 1000)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    (h0050 : 424 ≤ Y 3)
    (h0053 : 1099 ≤ X 3)
    (h0059 : 722 ≤ Y 7)
    (h0060 : 512 < (X 7 - X 6))
    : X 6 ≤ 488 ∧ 812 ≤ X 7 ∧ 859 ≤ Y 7 ∧ 1158 ≤ Y 9 ∧ X 9 ≤ 728 ∧ 1119 ≤ Y 8 ∧ X 8 ≤ 287 ∧ 299 < (Y 5 - Y 0) := by
  have h0061 : X 6 ≤ 488 := by
    linarith only [h0060, h0029]
  have h0062 : 812 ≤ X 7 := by
    linarith only [h0060, h0024]
  have h0063 : 435 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 388) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0059]
    · linarith only [h0053, h0013, h0062, h0029]
    · linarith only [h0053, h0013, h0062, h0029]
    · norm_num
  have h0064 : 859 ≤ Y 7 := by
    linarith only [h0063, h0050]
  have h0065 : 299 < (Y 9 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 9 - X 7)) (b := 500) (by simpa only [add_comm] using dp 7 9 (by decide : (7 : Fin 12) ≠ 9))
    · linarith only [h0031, h0038]
    · linarith only [h0062, h0029, h0036, h0037]
    · linarith only [h0062, h0029, h0036, h0037]
    · norm_num
  have h0066 : 1158 ≤ Y 9 := by
    linarith only [h0065, h0064]
  have h0067 : 472 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 342) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0066, h0039, h0042, h0043]
    · linarith only [h0066, h0039, h0042, h0043]
    · norm_num
  have h0068 : X 9 ≤ 728 := by
    linarith only [h0067, h0041]
  have h0069 : 319 < (Y 8 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 8 - X 6)) (b := 488) (by simpa only [add_comm] using dp 6 8 (by decide : (6 : Fin 12) ≠ 8))
    · linarith only [h0027, h0034]
    · linarith only [h0024, h0061, h0032, h0033]
    · linarith only [h0024, h0061, h0032, h0033]
    · norm_num
  have h0070 : 1119 ≤ Y 8 := by
    linarith only [h0069, h0026]
  have h0071 : 441 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 381) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0070, h0035, h0066, h0039]
    · linarith only [h0070, h0035, h0066, h0039]
    · norm_num
  have h0072 : X 8 ≤ 287 := by
    linarith only [h0071, h0068]
  have h0073 : 299 < (Y 5 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 5 - X 0)) (b := 500) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0022]
    · linarith only [h0000, h0001, h0020, h0021]
    · linarith only [h0000, h0001, h0020, h0021]
    · norm_num
  exact ⟨h0061, h0062, h0064, h0066, h0068, h0070, h0072, h0073⟩

private theorem cut_133210113_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 500)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 500 ≤ X 1)
    (h0005 : X 1 ≤ 700)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 800 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 700)
    (h0024 : 300 ≤ X 6)
    (h0026 : 800 ≤ Y 6)
    (h0049 : Y 2 ≤ 76)
    (h0050 : 424 ≤ Y 3)
    (h0052 : X 2 ≤ 901)
    (h0053 : 1099 ≤ X 3)
    (h0055 : Y 4 ≤ 77)
    (h0057 : 423 ≤ Y 1)
    (h0061 : X 6 ≤ 488)
    (h0073 : 299 < (Y 5 - Y 0))
    : X 0 ≤ 401 ∧ Y 0 ≤ 277 ∧ 1398 ≤ X 4 ∧ X 1 ≤ 602 ∧ X 5 ≤ 89 ∧ 513 ≤ X 1 ∧ 498 < (Y 6 - Y 1) := by
  have h0074 : Y 0 ≤ 401 := by
    linarith only [h0073, h0023]
  have h0075 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0074, h0057, h0007]
    · linarith only [h0002, h0074, h0057, h0007]
    · norm_num
  have h0076 : X 0 ≤ 401 := by
    linarith only [h0075, h0005]
  have h0077 : 423 < (Y 5 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 5 - X 0)) (b := 401) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0074, h0022]
    · linarith only [h0000, h0076, h0020, h0021]
    · linarith only [h0000, h0076, h0020, h0021]
    · norm_num
  have h0078 : Y 0 ≤ 277 := by
    linarith only [h0077, h0023]
  have h0079 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0050, h0015, h0018, h0055]
    · linarith only [h0050, h0015, h0018, h0055]
    · norm_num
  have h0080 : 1398 ≤ X 4 := by
    linarith only [h0079, h0053]
  have h0081 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0057, h0007, h0010, h0049]
    · linarith only [h0057, h0007, h0010, h0049]
    · norm_num
  have h0082 : X 1 ≤ 602 := by
    linarith only [h0081, h0052]
  have h0083 : 513 < (X 1 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 5)) (b := 277) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0022, h0023, h0057, h0007]
    · linarith only [h0022, h0023, h0057, h0007]
    · norm_num
  have h0084 : X 5 ≤ 89 := by
    linarith only [h0083, h0082]
  have h0085 : 513 ≤ X 1 := by
    linarith only [h0083, h0020]
  have h0086 : 498 < (Y 6 - Y 1) := by
    apply directed_gap (s := 100) (v := (X 6 - X 1)) (b := 302) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0026]
    · linarith only [h0085, h0082, h0024, h0061]
    · linarith only [h0085, h0082, h0024, h0061]
    · norm_num
  exact ⟨h0076, h0078, h0080, h0082, h0084, h0085, h0086⟩

private theorem cut_133210113_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 800 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 700)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1000)
    (h0031 : Y 7 ≤ 1000)
    (h0036 : 500 ≤ X 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    (h0049 : Y 2 ≤ 76)
    (h0052 : X 2 ≤ 901)
    (h0057 : 423 ≤ Y 1)
    (h0061 : X 6 ≤ 488)
    (h0062 : 812 ≤ X 7)
    (h0064 : 859 ≤ Y 7)
    (h0066 : 1158 ≤ Y 9)
    (h0068 : X 9 ≤ 728)
    (h0076 : X 0 ≤ 401)
    (h0078 : Y 0 ≤ 277)
    (h0082 : X 1 ≤ 602)
    (h0084 : X 5 ≤ 89)
    (h0085 : 513 ≤ X 1)
    (h0086 : 498 < (Y 6 - Y 1))
    : 921 ≤ Y 6 ∧ 1316 ≤ Y 9 ∧ X 9 ≤ 653 ∧ 1047 ≤ X 10 ∧ 480424 ≤ 714 * (X 1 - X 0) + 646 * (Y 1 - Y 0) ∧ 678447 ≤ 1300 * (X 2 - X 0) + (-201 : ℝ) * (Y 2 - Y 0) ∧ 460411 ≤ (-312 : ℝ) * (X 5 - X 0) + 923 * (Y 5 - Y 0) ∧ 590324 ≤ 586 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1) ∧ 595248 ≤ (-1026 : ℝ) * (X 5 - X 1) + 277 * (Y 5 - Y 1) ∧ 590467 ≤ (-327 : ℝ) * (X 6 - X 1) + 998 * (Y 6 - Y 1) ∧ 649413 ≤ 697 * (X 7 - X 1) + 936 * (Y 7 - Y 1) := by
  have h0087 : 921 ≤ Y 6 := by
    linarith only [h0086, h0057]
  have h0088 : 395 < (Y 9 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 9 - X 6)) (b := 428) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0066]
    · linarith only [h0024, h0061, h0036, h0068]
    · linarith only [h0024, h0061, h0036, h0068]
    · norm_num
  have h0089 : 1316 ≤ Y 9 := by
    linarith only [h0088, h0087]
  have h0090 : 547 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 200) (dp 9 10 (by decide))
    · linarith only [h0068, h0040]
    · linarith only [h0089, h0039, h0042, h0043]
    · linarith only [h0089, h0039, h0042, h0043]
    · norm_num
  have h0091 : X 9 ≤ 653 := by
    linarith only [h0090, h0041]
  have h0092 : 1047 ≤ X 10 := by
    linarith only [h0090, h0036]
  have h0093 : 480424 ≤ 714 * (X 1 - X 0) + 646 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 112) (b := 602) (c := 146) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0076, h0002, h0078, h0085, h0082, h0057, h0007])
      (by linarith only [h0000, h0076, h0002, h0078, h0085, h0082, h0057, h0007])
      (by linarith only [h0000, h0076, h0002, h0078, h0085, h0082, h0057, h0007])
      (by linarith only [h0000, h0076, h0002, h0078, h0085, h0082, h0057, h0007])
    linarith only [step]
  have h0094 : 678447 ≤ 1300 * (X 2 - X 0) + (-201 : ℝ) * (Y 2 - Y 0) := by
    have step := scaled_secant (a := 399) (b := 901) (c := (-277 : ℝ)) (d := 76)
      (dp 0 2 (by decide))
      (by linarith only [h0000, h0076, h0002, h0078, h0008, h0052, h0010, h0049])
      (by linarith only [h0000, h0076, h0002, h0078, h0008, h0052, h0010, h0049])
      (by linarith only [h0000, h0076, h0002, h0078, h0008, h0052, h0010, h0049])
      (by linarith only [h0000, h0076, h0002, h0078, h0008, h0052, h0010, h0049])
    linarith only [step]
  have h0097 : 460411 ≤ (-312 : ℝ) * (X 5 - X 0) + 923 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-401 : ℝ)) (b := 89) (c := 223) (d := 700)
      (dp 0 5 (by decide))
      (by linarith only [h0000, h0076, h0002, h0078, h0020, h0084, h0022, h0023])
      (by linarith only [h0000, h0076, h0002, h0078, h0020, h0084, h0022, h0023])
      (by linarith only [h0000, h0076, h0002, h0078, h0020, h0084, h0022, h0023])
      (by linarith only [h0000, h0076, h0002, h0078, h0020, h0084, h0022, h0023])
    linarith only [step]
  have h0104 : 590324 ≤ 586 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 198) (b := 388) (c := (-500 : ℝ)) (d := (-347 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0085, h0082, h0057, h0007, h0008, h0052, h0010, h0049])
      (by linarith only [h0085, h0082, h0057, h0007, h0008, h0052, h0010, h0049])
      (by linarith only [h0085, h0082, h0057, h0007, h0008, h0052, h0010, h0049])
      (by linarith only [h0085, h0082, h0057, h0007, h0008, h0052, h0010, h0049])
    linarith only [step]
  have h0107 : 595248 ≤ (-1026 : ℝ) * (X 5 - X 1) + 277 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-602 : ℝ)) (b := (-424 : ℝ)) (c := 0) (d := 277)
      (dp 1 5 (by decide))
      (by linarith only [h0085, h0082, h0057, h0007, h0020, h0084, h0022, h0023])
      (by linarith only [h0085, h0082, h0057, h0007, h0020, h0084, h0022, h0023])
      (by linarith only [h0085, h0082, h0057, h0007, h0020, h0084, h0022, h0023])
      (by linarith only [h0085, h0082, h0057, h0007, h0020, h0084, h0022, h0023])
    linarith only [step]
  have h0108 : 590467 ≤ (-327 : ℝ) * (X 6 - X 1) + 998 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-25 : ℝ)) (c := 421) (d := 577)
      (dp 1 6 (by decide))
      (by linarith only [h0085, h0082, h0057, h0007, h0024, h0061, h0087, h0027])
      (by linarith only [h0085, h0082, h0057, h0007, h0024, h0061, h0087, h0027])
      (by linarith only [h0085, h0082, h0057, h0007, h0024, h0061, h0087, h0027])
      (by linarith only [h0085, h0082, h0057, h0007, h0024, h0061, h0087, h0027])
    linarith only [step]
  have h0109 : 649413 ≤ 697 * (X 7 - X 1) + 936 * (Y 7 - Y 1) := by
    have step := scaled_secant (a := 210) (b := 487) (c := 359) (d := 577)
      (dp 1 7 (by decide))
      (by linarith only [h0085, h0082, h0057, h0007, h0062, h0029, h0064, h0031])
      (by linarith only [h0085, h0082, h0057, h0007, h0062, h0029, h0064, h0031])
      (by linarith only [h0085, h0082, h0057, h0007, h0062, h0029, h0064, h0031])
      (by linarith only [h0085, h0082, h0057, h0007, h0062, h0029, h0064, h0031])
    linarith only [step]
  exact ⟨h0087, h0089, h0091, h0092, h0093, h0094, h0097, h0104, h0107, h0108, h0109⟩

private theorem cut_133210113_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0008 : 800 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 700)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1000)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0047 : Y 11 ≤ 1200)
    (h0049 : Y 2 ≤ 76)
    (h0050 : 424 ≤ Y 3)
    (h0052 : X 2 ≤ 901)
    (h0053 : 1099 ≤ X 3)
    (h0055 : Y 4 ≤ 77)
    (h0061 : X 6 ≤ 488)
    (h0062 : 812 ≤ X 7)
    (h0064 : 859 ≤ Y 7)
    (h0070 : 1119 ≤ Y 8)
    (h0072 : X 8 ≤ 287)
    (h0080 : 1398 ≤ X 4)
    (h0084 : X 5 ≤ 89)
    (h0087 : 921 ≤ Y 6)
    (h0089 : 1316 ≤ Y 9)
    (h0091 : X 9 ≤ 653)
    (h0092 : 1047 ≤ X 10)
    : 593200 ≤ 598 * (X 3 - X 2) + 848 * (Y 3 - Y 2) ∧ 682048 ≤ 1197 * (X 4 - X 2) + 1 * (Y 4 - Y 2) ∧ 592898 ≤ 599 * (X 4 - X 3) + (-847 : ℝ) * (Y 4 - Y 3) ∧ 585196 ≤ (-487 : ℝ) * (X 7 - X 3) + 935 * (Y 7 - Y 3) ∧ 553468 ≤ 699 * (X 6 - X 5) + 721 * (Y 6 - Y 5) ∧ 555661 ≤ 1024 * (X 7 - X 6) + (-62 : ℝ) * (Y 7 - Y 6) ∧ 415245 ≤ (-501 : ℝ) * (X 8 - X 6) + 698 * (Y 8 - Y 6) ∧ 527200 ≤ 365 * (X 9 - X 6) + 895 * (Y 9 - Y 6) ∧ 622056 ≤ (-659 : ℝ) * (X 9 - X 7) + 957 * (Y 9 - Y 7) ∧ 550536 ≤ 435 * (X 10 - X 7) + 941 * (Y 10 - Y 7) ∧ 546400 ≤ 988 * (X 11 - X 7) + 341 * (Y 11 - Y 7) ∧ 408985 ≤ 866 * (X 9 - X 8) + 197 * (Y 9 - Y 8) ∧ 579000 ≤ 1094 * (X 10 - X 9) + (-16 : ℝ) * (Y 10 - Y 9) := by
  have h0114 : 593200 ≤ 598 * (X 3 - X 2) + 848 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 198) (b := 400) (c := 348) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0008, h0052, h0010, h0049, h0053, h0013, h0050, h0015])
      (by linarith only [h0008, h0052, h0010, h0049, h0053, h0013, h0050, h0015])
      (by linarith only [h0008, h0052, h0010, h0049, h0053, h0013, h0050, h0015])
      (by linarith only [h0008, h0052, h0010, h0049, h0053, h0013, h0050, h0015])
    linarith only [step]
  have h0115 : 682048 ≤ 1197 * (X 4 - X 2) + 1 * (Y 4 - Y 2) := by
    have step := scaled_secant (a := 497) (b := 700) (c := (-76 : ℝ)) (d := 77)
      (dp 2 4 (by decide))
      (by linarith only [h0008, h0052, h0010, h0049, h0080, h0017, h0018, h0055])
      (by linarith only [h0008, h0052, h0010, h0049, h0080, h0017, h0018, h0055])
      (by linarith only [h0008, h0052, h0010, h0049, h0080, h0017, h0018, h0055])
      (by linarith only [h0008, h0052, h0010, h0049, h0080, h0017, h0018, h0055])
    linarith only [step]
  have h0123 : 592898 ≤ 599 * (X 4 - X 3) + (-847 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 198) (b := 401) (c := (-500 : ℝ)) (d := (-347 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0053, h0013, h0050, h0015, h0080, h0017, h0018, h0055])
      (by linarith only [h0053, h0013, h0050, h0015, h0080, h0017, h0018, h0055])
      (by linarith only [h0053, h0013, h0050, h0015, h0080, h0017, h0018, h0055])
      (by linarith only [h0053, h0013, h0050, h0015, h0080, h0017, h0018, h0055])
    linarith only [step]
  have h0126 : 585196 ≤ (-487 : ℝ) * (X 7 - X 3) + 935 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := (-388 : ℝ)) (b := (-99 : ℝ)) (c := 359) (d := 576)
      (dp 3 7 (by decide))
      (by linarith only [h0053, h0013, h0050, h0015, h0062, h0029, h0064, h0031])
      (by linarith only [h0053, h0013, h0050, h0015, h0062, h0029, h0064, h0031])
      (by linarith only [h0053, h0013, h0050, h0015, h0062, h0029, h0064, h0031])
      (by linarith only [h0053, h0013, h0050, h0015, h0062, h0029, h0064, h0031])
    linarith only [step]
  have h0138 : 553468 ≤ 699 * (X 6 - X 5) + 721 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 211) (b := 488) (c := 221) (d := 500)
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0084, h0022, h0023, h0024, h0061, h0087, h0027])
      (by linarith only [h0020, h0084, h0022, h0023, h0024, h0061, h0087, h0027])
      (by linarith only [h0020, h0084, h0022, h0023, h0024, h0061, h0087, h0027])
      (by linarith only [h0020, h0084, h0022, h0023, h0024, h0061, h0087, h0027])
    linarith only [step]
  have h0144 : 555661 ≤ 1024 * (X 7 - X 6) + (-62 : ℝ) * (Y 7 - Y 6) := by
    have step := scaled_secant (a := 324) (b := 700) (c := (-141 : ℝ)) (d := 79)
      (dp 6 7 (by decide))
      (by linarith only [h0024, h0061, h0087, h0027, h0062, h0029, h0064, h0031])
      (by linarith only [h0024, h0061, h0087, h0027, h0062, h0029, h0064, h0031])
      (by linarith only [h0024, h0061, h0087, h0027, h0062, h0029, h0064, h0031])
      (by linarith only [h0024, h0061, h0087, h0027, h0062, h0029, h0064, h0031])
    linarith only [step]
  have h0145 : 415245 ≤ (-501 : ℝ) * (X 8 - X 6) + 698 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := (-488 : ℝ)) (b := (-13 : ℝ)) (c := 119) (d := 579)
      (dp 6 8 (by decide))
      (by linarith only [h0024, h0061, h0087, h0027, h0032, h0072, h0070, h0035])
      (by linarith only [h0024, h0061, h0087, h0027, h0032, h0072, h0070, h0035])
      (by linarith only [h0024, h0061, h0087, h0027, h0032, h0072, h0070, h0035])
      (by linarith only [h0024, h0061, h0087, h0027, h0032, h0072, h0070, h0035])
    linarith only [step]
  have h0146 : 527200 ≤ 365 * (X 9 - X 6) + 895 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := 12) (b := 353) (c := 316) (d := 579)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0061, h0087, h0027, h0036, h0091, h0089, h0039])
      (by linarith only [h0024, h0061, h0087, h0027, h0036, h0091, h0089, h0039])
      (by linarith only [h0024, h0061, h0087, h0027, h0036, h0091, h0089, h0039])
      (by linarith only [h0024, h0061, h0087, h0027, h0036, h0091, h0089, h0039])
    linarith only [step]
  have h0150 : 622056 ≤ (-659 : ℝ) * (X 9 - X 7) + 957 * (Y 9 - Y 7) := by
    have step := scaled_secant (a := (-500 : ℝ)) (b := (-159 : ℝ)) (c := 316) (d := 641)
      (dp 7 9 (by decide))
      (by linarith only [h0062, h0029, h0064, h0031, h0036, h0091, h0089, h0039])
      (by linarith only [h0062, h0029, h0064, h0031, h0036, h0091, h0089, h0039])
      (by linarith only [h0062, h0029, h0064, h0031, h0036, h0091, h0089, h0039])
      (by linarith only [h0062, h0029, h0064, h0031, h0036, h0091, h0089, h0039])
    linarith only [step]
  have h0151 : 550536 ≤ 435 * (X 10 - X 7) + 941 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := 47) (b := 388) (c := 300) (d := 641)
      (dp 7 10 (by decide))
      (by linarith only [h0062, h0029, h0064, h0031, h0092, h0041, h0042, h0043])
      (by linarith only [h0062, h0029, h0064, h0031, h0092, h0041, h0042, h0043])
      (by linarith only [h0062, h0029, h0064, h0031, h0092, h0041, h0042, h0043])
      (by linarith only [h0062, h0029, h0064, h0031, h0092, h0041, h0042, h0043])
    linarith only [step]
  have h0152 : 546400 ≤ 988 * (X 11 - X 7) + 341 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := 300) (b := 688) (c := 0) (d := 341)
      (dp 7 11 (by decide))
      (by linarith only [h0062, h0029, h0064, h0031, h0044, h0045, h0046, h0047])
      (by linarith only [h0062, h0029, h0064, h0031, h0044, h0045, h0046, h0047])
      (by linarith only [h0062, h0029, h0064, h0031, h0044, h0045, h0046, h0047])
      (by linarith only [h0062, h0029, h0064, h0031, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0153 : 408985 ≤ 866 * (X 9 - X 8) + 197 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 213) (b := 653) (c := (-184 : ℝ)) (d := 381)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0072, h0070, h0035, h0036, h0091, h0089, h0039])
      (by linarith only [h0032, h0072, h0070, h0035, h0036, h0091, h0089, h0039])
      (by linarith only [h0032, h0072, h0070, h0035, h0036, h0091, h0089, h0039])
      (by linarith only [h0032, h0072, h0070, h0035, h0036, h0091, h0089, h0039])
    linarith only [step]
  have h0156 : 579000 ≤ 1094 * (X 10 - X 9) + (-16 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 394) (b := 700) (c := (-200 : ℝ)) (d := 184)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0091, h0089, h0039, h0092, h0041, h0042, h0043])
      (by linarith only [h0036, h0091, h0089, h0039, h0092, h0041, h0042, h0043])
      (by linarith only [h0036, h0091, h0089, h0039, h0092, h0041, h0042, h0043])
      (by linarith only [h0036, h0091, h0089, h0039, h0092, h0041, h0042, h0043])
    linarith only [step]
  exact ⟨h0114, h0115, h0123, h0126, h0138, h0144, h0145, h0146, h0150, h0151, h0152, h0153, h0156⟩

private theorem cut_133210113_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0047 : Y 11 ≤ 1200)
    (h0052 : X 2 ≤ 901)
    (h0082 : X 1 ≤ 602)
    (h0092 : 1047 ≤ X 10)
    (h0093 : 480424 ≤ 714 * (X 1 - X 0) + 646 * (Y 1 - Y 0))
    (h0094 : 678447 ≤ 1300 * (X 2 - X 0) + (-201 : ℝ) * (Y 2 - Y 0))
    (h0097 : 460411 ≤ (-312 : ℝ) * (X 5 - X 0) + 923 * (Y 5 - Y 0))
    (h0104 : 590324 ≤ 586 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1))
    (h0107 : 595248 ≤ (-1026 : ℝ) * (X 5 - X 1) + 277 * (Y 5 - Y 1))
    (h0108 : 590467 ≤ (-327 : ℝ) * (X 6 - X 1) + 998 * (Y 6 - Y 1))
    (h0114 : 593200 ≤ 598 * (X 3 - X 2) + 848 * (Y 3 - Y 2))
    (h0115 : 682048 ≤ 1197 * (X 4 - X 2) + 1 * (Y 4 - Y 2))
    (h0123 : 592898 ≤ 599 * (X 4 - X 3) + (-847 : ℝ) * (Y 4 - Y 3))
    (h0126 : 585196 ≤ (-487 : ℝ) * (X 7 - X 3) + 935 * (Y 7 - Y 3))
    (h0138 : 553468 ≤ 699 * (X 6 - X 5) + 721 * (Y 6 - Y 5))
    (h0144 : 555661 ≤ 1024 * (X 7 - X 6) + (-62 : ℝ) * (Y 7 - Y 6))
    (h0146 : 527200 ≤ 365 * (X 9 - X 6) + 895 * (Y 9 - Y 6))
    (h0152 : 546400 ≤ 988 * (X 11 - X 7) + 341 * (Y 11 - Y 7))
    (h0156 : 579000 ≤ 1094 * (X 10 - X 9) + (-16 : ℝ) * (Y 10 - Y 9))
    : 435300 ≤ 553 * (X 11 - X 10) + (-600 : ℝ) * (Y 11 - Y 10) ∧ X 0 ≤ 380 ∧ Y 0 ≤ 183 ∧ 522 ≤ X 1 ∧ 434 ≤ Y 1 ∧ 861 ≤ X 2 ∧ Y 2 ≤ 20 ∧ 1143 ≤ X 3 ∧ 474 ≤ Y 3 ∧ 1430 ≤ X 4 ∧ Y 4 ≤ 52 ∧ X 5 ≤ 36 ∧ Y 5 ≤ 650 := by
  have h0158 : 435300 ≤ 553 * (X 11 - X 10) + (-600 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 453) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0092, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0092, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0092, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0092, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0159 : X 0 ≤ 380 := by
    linarith only [h0082, h0007, h0052, h0010, h0093, h0094]
  have h0160 : Y 0 ≤ 183 := by
    linarith only [h0052, h0010, h0013, h0020, h0027, h0039, h0043, h0045, h0093, h0097, h0104, h0108, h0114, h0126, h0138, h0144, h0146, h0152, h0156, h0158]
  have h0161 : 522 ≤ X 1 := by
    linarith only [h0052, h0010, h0013, h0020, h0027, h0039, h0043, h0045, h0104, h0107, h0114, h0126, h0138, h0144, h0146, h0152, h0156, h0158]
  have h0162 : 434 ≤ Y 1 := by
    linarith only [h0052, h0010, h0013, h0020, h0027, h0039, h0043, h0045, h0104, h0107, h0114, h0126, h0138, h0144, h0146, h0152, h0156, h0158]
  have h0163 : 861 ≤ X 2 := by
    linarith only [h0010, h0020, h0024, h0027, h0104, h0107, h0108, h0138]
  have h0164 : Y 2 ≤ 20 := by
    linarith only [h0013, h0015, h0020, h0024, h0027, h0104, h0107, h0108, h0114, h0138]
  have h0165 : 1143 ≤ X 3 := by
    linarith only [h0010, h0015, h0020, h0024, h0027, h0104, h0107, h0108, h0114, h0138]
  have h0166 : 474 ≤ Y 3 := by
    linarith only [h0010, h0017, h0018, h0020, h0024, h0027, h0104, h0107, h0108, h0114, h0123, h0138]
  have h0167 : 1430 ≤ X 4 := by
    linarith only [h0010, h0015, h0020, h0024, h0027, h0104, h0107, h0108, h0114, h0115, h0123, h0138]
  have h0168 : Y 4 ≤ 52 := by
    linarith only [h0010, h0015, h0017, h0020, h0024, h0027, h0104, h0107, h0108, h0114, h0123, h0138]
  have h0169 : X 5 ≤ 36 := by
    linarith only [h0082, h0052, h0010, h0027, h0104, h0107, h0108, h0138]
  have h0170 : Y 5 ≤ 650 := by
    linarith only [h0010, h0017, h0018, h0020, h0027, h0039, h0043, h0045, h0104, h0107, h0108, h0114, h0123, h0126, h0138, h0144, h0146, h0152, h0156, h0158]
  exact ⟨h0158, h0159, h0160, h0161, h0162, h0163, h0164, h0165, h0166, h0167, h0168, h0169, h0170⟩

private theorem cut_133210113_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0039 : Y 9 ≤ 1500)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0052 : X 2 ≤ 901)
    (h0091 : X 9 ≤ 653)
    (h0092 : 1047 ≤ X 10)
    (h0104 : 590324 ≤ 586 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1))
    (h0107 : 595248 ≤ (-1026 : ℝ) * (X 5 - X 1) + 277 * (Y 5 - Y 1))
    (h0108 : 590467 ≤ (-327 : ℝ) * (X 6 - X 1) + 998 * (Y 6 - Y 1))
    (h0109 : 649413 ≤ 697 * (X 7 - X 1) + 936 * (Y 7 - Y 1))
    (h0114 : 593200 ≤ 598 * (X 3 - X 2) + 848 * (Y 3 - Y 2))
    (h0123 : 592898 ≤ 599 * (X 4 - X 3) + (-847 : ℝ) * (Y 4 - Y 3))
    (h0126 : 585196 ≤ (-487 : ℝ) * (X 7 - X 3) + 935 * (Y 7 - Y 3))
    (h0138 : 553468 ≤ 699 * (X 6 - X 5) + 721 * (Y 6 - Y 5))
    (h0144 : 555661 ≤ 1024 * (X 7 - X 6) + (-62 : ℝ) * (Y 7 - Y 6))
    (h0145 : 415245 ≤ (-501 : ℝ) * (X 8 - X 6) + 698 * (Y 8 - Y 6))
    (h0146 : 527200 ≤ 365 * (X 9 - X 6) + 895 * (Y 9 - Y 6))
    (h0150 : 622056 ≤ (-659 : ℝ) * (X 9 - X 7) + 957 * (Y 9 - Y 7))
    (h0151 : 550536 ≤ 435 * (X 10 - X 7) + 941 * (Y 10 - Y 7))
    (h0152 : 546400 ≤ 988 * (X 11 - X 7) + 341 * (Y 11 - Y 7))
    (h0153 : 408985 ≤ 866 * (X 9 - X 8) + 197 * (Y 9 - Y 8))
    (h0156 : 579000 ≤ 1094 * (X 10 - X 9) + (-16 : ℝ) * (Y 10 - Y 9))
    (h0158 : 435300 ≤ 553 * (X 11 - X 10) + (-600 : ℝ) * (Y 11 - Y 10))
    : X 6 ≤ 432 ∧ 973 ≤ Y 6 ∧ 839 ≤ X 7 ∧ X 7 ≤ 981 ∧ 934 ≤ Y 7 ∧ 1282 ≤ Y 8 ∧ 1421 ≤ Y 9 ∧ 1389 ≤ Y 10 ∧ 1355 ≤ X 11 ∧ Y 11 ≤ 1193 ∧ 540 < (X 9 - X 8) ∧ X 8 ≤ 113 := by
  have h0171 : X 6 ≤ 432 := by
    linarith only [h0052, h0010, h0013, h0020, h0039, h0043, h0045, h0104, h0107, h0108, h0114, h0126, h0138, h0144, h0146, h0152, h0156, h0158]
  have h0172 : 973 ≤ Y 6 := by
    linarith only [h0052, h0010, h0020, h0022, h0104, h0107, h0108, h0138]
  have h0173 : 839 ≤ X 7 := by
    linarith only [h0052, h0010, h0020, h0024, h0027, h0104, h0107, h0109, h0138, h0144]
  have h0174 : X 7 ≤ 981 := by
    linarith only [h0010, h0017, h0018, h0020, h0024, h0027, h0043, h0045, h0104, h0107, h0108, h0114, h0123, h0126, h0138, h0151, h0152, h0158]
  have h0175 : 934 ≤ Y 7 := by
    linarith only [h0010, h0013, h0017, h0018, h0020, h0027, h0104, h0107, h0109, h0114, h0123, h0126, h0138, h0144]
  have h0176 : X 8 ≤ 198 := by
    linarith only [h0052, h0010, h0013, h0020, h0091, h0039, h0043, h0045, h0104, h0107, h0108, h0114, h0126, h0138, h0144, h0145, h0152, h0153, h0156, h0158]
  have h0177 : 1282 ≤ Y 8 := by
    linarith only [h0052, h0010, h0013, h0020, h0032, h0039, h0043, h0045, h0104, h0107, h0108, h0114, h0126, h0138, h0144, h0145, h0146, h0152, h0156, h0158]
  have h0178 : 1421 ≤ Y 9 := by
    linarith only [h0010, h0013, h0017, h0018, h0020, h0022, h0043, h0045, h0104, h0107, h0108, h0114, h0123, h0126, h0138, h0146, h0150, h0152, h0156, h0158]
  have h0179 : 1389 ≤ Y 10 := by
    linarith only [h0052, h0010, h0013, h0020, h0027, h0045, h0046, h0104, h0107, h0109, h0114, h0126, h0138, h0144, h0151, h0158]
  have h0180 : 1355 ≤ X 11 := by
    linarith only [h0052, h0010, h0020, h0024, h0039, h0092, h0043, h0104, h0107, h0109, h0138, h0144, h0146, h0152, h0156, h0158]
  have h0181 : Y 11 ≤ 1193 := by
    linarith only [h0092, h0043, h0045, h0158]
  have h0182 : 540 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 218) (dp 8 9 (by decide))
    · linarith only [h0176, h0036]
    · linarith only [h0177, h0035, h0178, h0039]
    · linarith only [h0177, h0035, h0178, h0039]
    · norm_num
  have h0183 : X 8 ≤ 113 := by
    linarith only [h0182, h0091]
  exact ⟨h0171, h0172, h0173, h0174, h0175, h0177, h0178, h0179, h0180, h0181, h0182, h0183⟩

private theorem cut_133210113_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0091 : X 9 ≤ 653)
    (h0092 : 1047 ≤ X 10)
    (h0171 : X 6 ≤ 432)
    (h0172 : 973 ≤ Y 6)
    (h0173 : 839 ≤ X 7)
    (h0174 : X 7 ≤ 981)
    (h0175 : 934 ≤ Y 7)
    (h0178 : 1421 ≤ Y 9)
    (h0179 : 1389 ≤ Y 10)
    (h0180 : 1355 ≤ X 11)
    (h0181 : Y 11 ≤ 1193)
    (h0182 : 540 < (X 9 - X 8))
    : 540 ≤ X 9 ∧ X 9 ≤ 628 ∧ 1112 ≤ X 10 ∧ Y 11 ≤ 1065 ∧ 1435 ≤ Y 10 ∧ X 7 ≤ 932 ∧ 1407 ≤ X 11 ∧ X 6 ≤ 353 ∧ 879 ≤ X 7 := by
  have h0184 : 540 ≤ X 9 := by
    linarith only [h0182, h0032]
  have h0185 : 572 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 111) (dp 9 10 (by decide))
    · linarith only [h0091, h0092]
    · linarith only [h0178, h0039, h0179, h0043]
    · linarith only [h0178, h0039, h0179, h0043]
    · norm_num
  have h0186 : X 9 ≤ 628 := by
    linarith only [h0185, h0041]
  have h0187 : 1112 ≤ X 10 := by
    linarith only [h0185, h0184]
  have h0188 : 435 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 388) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0181, h0179]
    · linarith only [h0180, h0045, h0187, h0041]
    · linarith only [h0180, h0045, h0187, h0041]
    · norm_num
  have h0189 : Y 11 ≤ 1065 := by
    linarith only [h0188, h0043]
  have h0190 : 1435 ≤ Y 10 := by
    linarith only [h0188, h0046]
  have h0191 : 568 < (X 11 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 7)) (b := 131) (dp 7 11 (by decide))
    · linarith only [h0174, h0180]
    · linarith only [h0175, h0031, h0046, h0189]
    · linarith only [h0175, h0031, h0046, h0189]
    · norm_num
  have h0192 : X 7 ≤ 932 := by
    linarith only [h0191, h0045]
  have h0193 : 1407 ≤ X 11 := by
    linarith only [h0191, h0173]
  have h0194 : 579 < (X 7 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 6)) (b := 66) (dp 6 7 (by decide))
    · linarith only [h0171, h0173]
    · linarith only [h0172, h0027, h0175, h0031]
    · linarith only [h0172, h0027, h0175, h0031]
    · norm_num
  have h0195 : X 6 ≤ 353 := by
    linarith only [h0194, h0192]
  have h0196 : 879 ≤ X 7 := by
    linarith only [h0194, h0024]
  exact ⟨h0184, h0186, h0187, h0189, h0190, h0192, h0193, h0195, h0196⟩

private theorem cut_133210113_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0082 : X 1 ≤ 602)
    (h0159 : X 0 ≤ 380)
    (h0160 : Y 0 ≤ 183)
    (h0161 : 522 ≤ X 1)
    (h0162 : 434 ≤ Y 1)
    (h0169 : X 5 ≤ 36)
    (h0170 : Y 5 ≤ 650)
    (h0172 : 973 ≤ Y 6)
    (h0177 : 1282 ≤ Y 8)
    (h0178 : 1421 ≤ Y 9)
    (h0183 : X 8 ≤ 113)
    (h0184 : 540 ≤ X 9)
    (h0186 : X 9 ≤ 628)
    (h0195 : X 6 ≤ 353)
    : 1437 ≤ Y 8 ∧ Y 5 ≤ 536 ∧ 229 ≤ X 0 ∧ Y 0 ≤ 52 ∧ 448 ≤ Y 1 ∧ X 8 ≤ 51 ∧ 577 ≤ X 9 ∧ 299 < (X 1 - X 0) := by
  have h0197 : 464 < (Y 8 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 8 - X 6)) (b := 353) (by simpa only [add_comm] using dp 6 8 (by decide : (6 : Fin 12) ≠ 8))
    · linarith only [h0027, h0177]
    · linarith only [h0024, h0195, h0032, h0183]
    · linarith only [h0024, h0195, h0032, h0183]
    · norm_num
  have h0198 : 1437 ≤ Y 8 := by
    linarith only [h0197, h0172]
  have h0199 : 464 < (Y 6 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 6 - X 5)) (b := 353) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0170, h0172]
    · linarith only [h0020, h0169, h0024, h0195]
    · linarith only [h0020, h0169, h0024, h0195]
    · norm_num
  have h0200 : Y 5 ≤ 536 := by
    linarith only [h0199, h0027]
  have h0201 : 229 < (X 0 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 0 - Y 5)) (b := 536) (dp 5 0 (by decide))
    · linarith only [h0169, h0000]
    · linarith only [h0022, h0200, h0002, h0160]
    · linarith only [h0022, h0200, h0002, h0160]
    · norm_num
  have h0202 : 229 ≤ X 0 := by
    linarith only [h0201, h0020]
  have h0203 : 448 < (Y 1 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 1 - X 0)) (b := 373) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0160, h0162]
    · linarith only [h0202, h0159, h0161, h0082]
    · linarith only [h0202, h0159, h0161, h0082]
    · norm_num
  have h0204 : Y 0 ≤ 52 := by
    linarith only [h0203, h0007]
  have h0205 : 448 ≤ Y 1 := by
    linarith only [h0203, h0002]
  have h0206 : 577 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 79) (dp 8 9 (by decide))
    · linarith only [h0183, h0184]
    · linarith only [h0198, h0035, h0178, h0039]
    · linarith only [h0198, h0035, h0178, h0039]
    · norm_num
  have h0207 : X 8 ≤ 51 := by
    linarith only [h0206, h0186]
  have h0208 : 577 ≤ X 9 := by
    linarith only [h0206, h0032]
  have h0209 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0159, h0161]
    · linarith only [h0002, h0204, h0205, h0007]
    · linarith only [h0002, h0204, h0205, h0007]
    · norm_num
  exact ⟨h0198, h0200, h0202, h0204, h0205, h0207, h0208, h0209⟩

private theorem cut_133210113_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0007 : Y 1 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0031 : Y 7 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0082 : X 1 ≤ 602)
    (h0169 : X 5 ≤ 36)
    (h0175 : 934 ≤ Y 7)
    (h0178 : 1421 ≤ Y 9)
    (h0186 : X 9 ≤ 628)
    (h0187 : 1112 ≤ X 10)
    (h0189 : Y 11 ≤ 1065)
    (h0190 : 1435 ≤ Y 10)
    (h0192 : X 7 ≤ 932)
    (h0193 : 1407 ≤ X 11)
    (h0200 : Y 5 ≤ 536)
    (h0202 : 229 ≤ X 0)
    (h0205 : 448 ≤ Y 1)
    (h0208 : 577 ≤ X 9)
    (h0209 : 299 < (X 1 - X 0))
    : X 0 ≤ 303 ∧ X 5 ≤ 26 ∧ 576 ≤ X 1 ∧ X 9 ≤ 623 ∧ 1154 ≤ X 10 ∧ Y 11 ≤ 1031 ∧ 1469 ≤ Y 10 ∧ 574 < (X 11 - X 7) ∧ X 7 ≤ 926 := by
  have h0210 : X 0 ≤ 303 := by
    linarith only [h0209, h0082]
  have h0211 : 528 ≤ X 1 := by
    linarith only [h0209, h0202]
  have h0212 : 576 < (X 1 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 5)) (b := 88) (dp 5 1 (by decide))
    · linarith only [h0169, h0211]
    · linarith only [h0022, h0200, h0205, h0007]
    · linarith only [h0022, h0200, h0205, h0007]
    · norm_num
  have h0213 : X 5 ≤ 26 := by
    linarith only [h0212, h0082]
  have h0214 : 576 ≤ X 1 := by
    linarith only [h0212, h0020]
  have h0215 : 577 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 79) (dp 9 10 (by decide))
    · linarith only [h0186, h0187]
    · linarith only [h0178, h0039, h0190, h0043]
    · linarith only [h0178, h0039, h0190, h0043]
    · norm_num
  have h0216 : X 9 ≤ 623 := by
    linarith only [h0215, h0041]
  have h0217 : 1154 ≤ X 10 := by
    linarith only [h0215, h0208]
  have h0218 : 469 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 346) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0189, h0190]
    · linarith only [h0193, h0045, h0217, h0041]
    · linarith only [h0193, h0045, h0217, h0041]
    · norm_num
  have h0219 : Y 11 ≤ 1031 := by
    linarith only [h0218, h0043]
  have h0220 : 1469 ≤ Y 10 := by
    linarith only [h0218, h0046]
  have h0221 : 574 < (X 11 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 7)) (b := 97) (dp 7 11 (by decide))
    · linarith only [h0192, h0193]
    · linarith only [h0175, h0031, h0046, h0219]
    · linarith only [h0175, h0031, h0046, h0219]
    · norm_num
  have h0222 : X 7 ≤ 926 := by
    linarith only [h0221, h0045]
  exact ⟨h0210, h0213, h0214, h0216, h0217, h0219, h0220, h0221, h0222⟩

private theorem cut_133210113_11 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0052 : X 2 ≤ 901)
    (h0082 : X 1 ≤ 602)
    (h0163 : 861 ≤ X 2)
    (h0164 : Y 2 ≤ 20)
    (h0165 : 1143 ≤ X 3)
    (h0166 : 474 ≤ Y 3)
    (h0172 : 973 ≤ Y 6)
    (h0175 : 934 ≤ Y 7)
    (h0178 : 1421 ≤ Y 9)
    (h0195 : X 6 ≤ 353)
    (h0196 : 879 ≤ X 7)
    (h0200 : Y 5 ≤ 536)
    (h0205 : 448 ≤ Y 1)
    (h0208 : 577 ≤ X 9)
    (h0213 : X 5 ≤ 26)
    (h0214 : 576 ≤ X 1)
    (h0216 : X 9 ≤ 623)
    (h0221 : 574 < (X 11 - X 7))
    (h0222 : X 7 ≤ 926)
    : 1453 ≤ X 11 ∧ Y 2 ≤ 16 ∧ 484 ≤ Y 1 ∧ 1458 ≤ Y 9 ∧ 960 ≤ Y 7 ∧ X 6 ≤ 331 ∧ Y 5 ≤ 520 ∧ 980 ≤ Y 6 := by
  have h0223 : 1453 ≤ X 11 := by
    linarith only [h0221, h0196]
  have h0224 : 484 < (Y 1 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 1 - X 2)) (b := 325) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0164, h0205]
    · linarith only [h0163, h0052, h0214, h0082]
    · linarith only [h0163, h0052, h0214, h0082]
    · norm_num
  have h0225 : Y 2 ≤ 16 := by
    linarith only [h0224, h0007]
  have h0226 : 484 ≤ Y 1 := by
    linarith only [h0224, h0010]
  have h0227 : 485 < (Y 9 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 9 - X 6)) (b := 323) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0178]
    · linarith only [h0024, h0195, h0208, h0216]
    · linarith only [h0024, h0195, h0208, h0216]
    · norm_num
  have h0228 : 1458 ≤ Y 9 := by
    linarith only [h0227, h0172]
  have h0229 : 486 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 321) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0175]
    · linarith only [h0165, h0013, h0196, h0222]
    · linarith only [h0165, h0013, h0196, h0222]
    · norm_num
  have h0230 : 960 ≤ Y 7 := by
    linarith only [h0229, h0166]
  have h0231 : 271 < (X 1 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 6)) (b := 516) (dp 6 1 (by decide))
    · linarith only [h0195, h0214]
    · linarith only [h0172, h0027, h0226, h0007]
    · linarith only [h0172, h0027, h0226, h0007]
    · norm_num
  have h0232 : X 6 ≤ 331 := by
    linarith only [h0231, h0082]
  have h0233 : 480 < (Y 6 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 6 - X 5)) (b := 331) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0200, h0172]
    · linarith only [h0020, h0213, h0024, h0232]
    · linarith only [h0020, h0213, h0024, h0232]
    · norm_num
  have h0234 : Y 5 ≤ 520 := by
    linarith only [h0233, h0027]
  have h0235 : 980 ≤ Y 6 := by
    linarith only [h0233, h0022]
  exact ⟨h0223, h0225, h0226, h0228, h0230, h0232, h0234, h0235⟩

private theorem cut_133210113_12 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0052 : X 2 ≤ 901)
    (h0082 : X 1 ≤ 602)
    (h0163 : 861 ≤ X 2)
    (h0165 : 1143 ≤ X 3)
    (h0166 : 474 ≤ Y 3)
    (h0167 : 1430 ≤ X 4)
    (h0168 : Y 4 ≤ 52)
    (h0196 : 879 ≤ X 7)
    (h0198 : 1437 ≤ Y 8)
    (h0202 : 229 ≤ X 0)
    (h0204 : Y 0 ≤ 52)
    (h0207 : X 8 ≤ 51)
    (h0208 : 577 ≤ X 9)
    (h0210 : X 0 ≤ 303)
    (h0213 : X 5 ≤ 26)
    (h0214 : 576 ≤ X 1)
    (h0216 : X 9 ≤ 623)
    (h0219 : Y 11 ≤ 1031)
    (h0222 : X 7 ≤ 926)
    (h0223 : 1453 ≤ X 11)
    (h0225 : Y 2 ≤ 16)
    (h0226 : 484 ≤ Y 1)
    (h0228 : 1458 ≤ Y 9)
    (h0230 : 960 ≤ Y 7)
    (h0232 : X 6 ≤ 331)
    (h0234 : Y 5 ≤ 520)
    (h0235 : 980 ≤ Y 6)
    : 657829 ≤ 646 * (X 1 - X 0) + 932 * (Y 1 - Y 0) ∧ 634469 ≤ (-506 : ℝ) * (X 5 - X 0) + 968 * (Y 5 - Y 0) ∧ 658175 ≤ 584 * (X 2 - X 1) + (-968 : ℝ) * (Y 2 - Y 1) ∧ 661670 ≤ (-547 : ℝ) * (X 6 - X 1) + 996 * (Y 6 - Y 1) ∧ 674310 ≤ 627 * (X 7 - X 1) + 976 * (Y 7 - Y 1) ∧ 651038 ≤ 581 * (X 3 - X 2) + 958 * (Y 3 - Y 2) ∧ 633110 ≤ 587 * (X 4 - X 3) + (-922 : ℝ) * (Y 4 - Y 3) ∧ 651617 ≤ (-538 : ℝ) * (X 7 - X 3) + 986 * (Y 7 - Y 3) ∧ 708821 ≤ 610 * (X 11 - X 3) + 1057 * (Y 11 - Y 3) ∧ 660694 ≤ 605 * (X 6 - X 5) + 960 * (Y 6 - Y 5) ∧ 649659 ≤ (-580 : ℝ) * (X 8 - X 6) + 957 * (Y 8 - Y 6) ∧ 657618 ≤ 569 * (X 9 - X 6) + 978 * (Y 9 - Y 6) ∧ 676664 ≤ (-605 : ℝ) * (X 9 - X 7) + 998 * (Y 9 - Y 7) := by
  have h0236 : 657829 ≤ 646 * (X 1 - X 0) + 932 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 273) (b := 373) (c := 432) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0202, h0210, h0002, h0204, h0214, h0082, h0226, h0007])
      (by linarith only [h0202, h0210, h0002, h0204, h0214, h0082, h0226, h0007])
      (by linarith only [h0202, h0210, h0002, h0204, h0214, h0082, h0226, h0007])
      (by linarith only [h0202, h0210, h0002, h0204, h0214, h0082, h0226, h0007])
    linarith only [step]
  have h0240 : 634469 ≤ (-506 : ℝ) * (X 5 - X 0) + 968 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-303 : ℝ)) (b := (-203 : ℝ)) (c := 448) (d := 520)
      (dp 0 5 (by decide))
      (by linarith only [h0202, h0210, h0002, h0204, h0020, h0213, h0022, h0234])
      (by linarith only [h0202, h0210, h0002, h0204, h0020, h0213, h0022, h0234])
      (by linarith only [h0202, h0210, h0002, h0204, h0020, h0213, h0022, h0234])
      (by linarith only [h0202, h0210, h0002, h0204, h0020, h0213, h0022, h0234])
    linarith only [step]
  have h0247 : 658175 ≤ 584 * (X 2 - X 1) + (-968 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 259) (b := 325) (c := (-500 : ℝ)) (d := (-468 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0214, h0082, h0226, h0007, h0163, h0052, h0010, h0225])
      (by linarith only [h0214, h0082, h0226, h0007, h0163, h0052, h0010, h0225])
      (by linarith only [h0214, h0082, h0226, h0007, h0163, h0052, h0010, h0225])
      (by linarith only [h0214, h0082, h0226, h0007, h0163, h0052, h0010, h0225])
    linarith only [step]
  have h0251 : 661670 ≤ (-547 : ℝ) * (X 6 - X 1) + 996 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-245 : ℝ)) (c := 480) (d := 516)
      (dp 1 6 (by decide))
      (by linarith only [h0214, h0082, h0226, h0007, h0024, h0232, h0235, h0027])
      (by linarith only [h0214, h0082, h0226, h0007, h0024, h0232, h0235, h0027])
      (by linarith only [h0214, h0082, h0226, h0007, h0024, h0232, h0235, h0027])
      (by linarith only [h0214, h0082, h0226, h0007, h0024, h0232, h0235, h0027])
    linarith only [step]
  have h0252 : 674310 ≤ 627 * (X 7 - X 1) + 976 * (Y 7 - Y 1) := by
    have step := scaled_secant (a := 277) (b := 350) (c := 460) (d := 516)
      (dp 1 7 (by decide))
      (by linarith only [h0214, h0082, h0226, h0007, h0196, h0222, h0230, h0031])
      (by linarith only [h0214, h0082, h0226, h0007, h0196, h0222, h0230, h0031])
      (by linarith only [h0214, h0082, h0226, h0007, h0196, h0222, h0230, h0031])
      (by linarith only [h0214, h0082, h0226, h0007, h0196, h0222, h0230, h0031])
    linarith only [step]
  have h0257 : 651038 ≤ 581 * (X 3 - X 2) + 958 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 242) (b := 339) (c := 458) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0163, h0052, h0010, h0225, h0165, h0013, h0166, h0015])
      (by linarith only [h0163, h0052, h0010, h0225, h0165, h0013, h0166, h0015])
      (by linarith only [h0163, h0052, h0010, h0225, h0165, h0013, h0166, h0015])
      (by linarith only [h0163, h0052, h0010, h0225, h0165, h0013, h0166, h0015])
    linarith only [step]
  have h0266 : 633110 ≤ 587 * (X 4 - X 3) + (-922 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 230) (b := 357) (c := (-500 : ℝ)) (d := (-422 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0165, h0013, h0166, h0015, h0167, h0017, h0018, h0168])
      (by linarith only [h0165, h0013, h0166, h0015, h0167, h0017, h0018, h0168])
      (by linarith only [h0165, h0013, h0166, h0015, h0167, h0017, h0018, h0168])
      (by linarith only [h0165, h0013, h0166, h0015, h0167, h0017, h0018, h0168])
    linarith only [step]
  have h0269 : 651617 ≤ (-538 : ℝ) * (X 7 - X 3) + 986 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := (-321 : ℝ)) (b := (-217 : ℝ)) (c := 460) (d := 526)
      (dp 3 7 (by decide))
      (by linarith only [h0165, h0013, h0166, h0015, h0196, h0222, h0230, h0031])
      (by linarith only [h0165, h0013, h0166, h0015, h0196, h0222, h0230, h0031])
      (by linarith only [h0165, h0013, h0166, h0015, h0196, h0222, h0230, h0031])
      (by linarith only [h0165, h0013, h0166, h0015, h0196, h0222, h0230, h0031])
    linarith only [step]
  have h0273 : 708821 ≤ 610 * (X 11 - X 3) + 1057 * (Y 11 - Y 3) := by
    have step := scaled_secant (a := 253) (b := 357) (c := 500) (d := 557)
      (dp 3 11 (by decide))
      (by linarith only [h0165, h0013, h0166, h0015, h0223, h0045, h0046, h0219])
      (by linarith only [h0165, h0013, h0166, h0015, h0223, h0045, h0046, h0219])
      (by linarith only [h0165, h0013, h0166, h0015, h0223, h0045, h0046, h0219])
      (by linarith only [h0165, h0013, h0166, h0015, h0223, h0045, h0046, h0219])
    linarith only [step]
  have h0281 : 660694 ≤ 605 * (X 6 - X 5) + 960 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 274) (b := 331) (c := 460) (d := 500)
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0213, h0022, h0234, h0024, h0232, h0235, h0027])
      (by linarith only [h0020, h0213, h0022, h0234, h0024, h0232, h0235, h0027])
      (by linarith only [h0020, h0213, h0022, h0234, h0024, h0232, h0235, h0027])
      (by linarith only [h0020, h0213, h0022, h0234, h0024, h0232, h0235, h0027])
    linarith only [step]
  have h0288 : 649659 ≤ (-580 : ℝ) * (X 8 - X 6) + 957 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := (-331 : ℝ)) (b := (-249 : ℝ)) (c := 437) (d := 520)
      (dp 6 8 (by decide))
      (by linarith only [h0024, h0232, h0235, h0027, h0032, h0207, h0198, h0035])
      (by linarith only [h0024, h0232, h0235, h0027, h0032, h0207, h0198, h0035])
      (by linarith only [h0024, h0232, h0235, h0027, h0032, h0207, h0198, h0035])
      (by linarith only [h0024, h0232, h0235, h0027, h0032, h0207, h0198, h0035])
    linarith only [step]
  have h0289 : 657618 ≤ 569 * (X 9 - X 6) + 978 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := 246) (b := 323) (c := 458) (d := 520)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0232, h0235, h0027, h0208, h0216, h0228, h0039])
      (by linarith only [h0024, h0232, h0235, h0027, h0208, h0216, h0228, h0039])
      (by linarith only [h0024, h0232, h0235, h0027, h0208, h0216, h0228, h0039])
      (by linarith only [h0024, h0232, h0235, h0027, h0208, h0216, h0228, h0039])
    linarith only [step]
  have h0293 : 676664 ≤ (-605 : ℝ) * (X 9 - X 7) + 998 * (Y 9 - Y 7) := by
    have step := scaled_secant (a := (-349 : ℝ)) (b := (-256 : ℝ)) (c := 458) (d := 540)
      (dp 7 9 (by decide))
      (by linarith only [h0196, h0222, h0230, h0031, h0208, h0216, h0228, h0039])
      (by linarith only [h0196, h0222, h0230, h0031, h0208, h0216, h0228, h0039])
      (by linarith only [h0196, h0222, h0230, h0031, h0208, h0216, h0228, h0039])
      (by linarith only [h0196, h0222, h0230, h0031, h0208, h0216, h0228, h0039])
    linarith only [step]
  exact ⟨h0236, h0240, h0247, h0251, h0252, h0257, h0266, h0269, h0273, h0281, h0288, h0289, h0293⟩

private theorem cut_133210113_13 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0031 : Y 7 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0052 : X 2 ≤ 901)
    (h0082 : X 1 ≤ 602)
    (h0196 : 879 ≤ X 7)
    (h0208 : 577 ≤ X 9)
    (h0216 : X 9 ≤ 623)
    (h0217 : 1154 ≤ X 10)
    (h0219 : Y 11 ≤ 1031)
    (h0220 : 1469 ≤ Y 10)
    (h0222 : X 7 ≤ 926)
    (h0223 : 1453 ≤ X 11)
    (h0228 : 1458 ≤ Y 9)
    (h0230 : 960 ≤ Y 7)
    (h0236 : 657829 ≤ 646 * (X 1 - X 0) + 932 * (Y 1 - Y 0))
    (h0240 : 634469 ≤ (-506 : ℝ) * (X 5 - X 0) + 968 * (Y 5 - Y 0))
    (h0247 : 658175 ≤ 584 * (X 2 - X 1) + (-968 : ℝ) * (Y 2 - Y 1))
    (h0251 : 661670 ≤ (-547 : ℝ) * (X 6 - X 1) + 996 * (Y 6 - Y 1))
    (h0257 : 651038 ≤ 581 * (X 3 - X 2) + 958 * (Y 3 - Y 2))
    (h0266 : 633110 ≤ 587 * (X 4 - X 3) + (-922 : ℝ) * (Y 4 - Y 3))
    (h0281 : 660694 ≤ 605 * (X 6 - X 5) + 960 * (Y 6 - Y 5))
    : 666448 ≤ 549 * (X 10 - X 7) + 1009 * (Y 10 - Y 7) ∧ 669511 ≤ 1154 * (X 10 - X 9) + 11 * (Y 10 - Y 9) ∧ 646538 ≤ 599 * (X 11 - X 10) + (-938 : ℝ) * (Y 11 - Y 10) ∧ 290 ≤ X 0 ∧ Y 0 ≤ 4 ∧ 594 ≤ X 1 ∧ 495 ≤ Y 1 ∧ 897 ≤ X 2 ∧ Y 2 ≤ 3 ∧ 1193 ≤ X 3 ∧ 495 ≤ Y 3 ∧ 1486 ≤ X 4 ∧ Y 4 ≤ 9 := by
  have h0294 : 666448 ≤ 549 * (X 10 - X 7) + 1009 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := 228) (b := 321) (c := 469) (d := 540)
      (dp 7 10 (by decide))
      (by linarith only [h0196, h0222, h0230, h0031, h0217, h0041, h0220, h0043])
      (by linarith only [h0196, h0222, h0230, h0031, h0217, h0041, h0220, h0043])
      (by linarith only [h0196, h0222, h0230, h0031, h0217, h0041, h0220, h0043])
      (by linarith only [h0196, h0222, h0230, h0031, h0217, h0041, h0220, h0043])
    linarith only [step]
  have h0299 : 669511 ≤ 1154 * (X 10 - X 9) + 11 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 531) (b := 623) (c := (-31 : ℝ)) (d := 42)
      (dp 9 10 (by decide))
      (by linarith only [h0208, h0216, h0228, h0039, h0217, h0041, h0220, h0043])
      (by linarith only [h0208, h0216, h0228, h0039, h0217, h0041, h0220, h0043])
      (by linarith only [h0208, h0216, h0228, h0039, h0217, h0041, h0220, h0043])
      (by linarith only [h0208, h0216, h0228, h0039, h0217, h0041, h0220, h0043])
    linarith only [step]
  have h0301 : 646538 ≤ 599 * (X 11 - X 10) + (-938 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 253) (b := 346) (c := (-500 : ℝ)) (d := (-438 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0217, h0041, h0220, h0043, h0223, h0045, h0046, h0219])
      (by linarith only [h0217, h0041, h0220, h0043, h0223, h0045, h0046, h0219])
      (by linarith only [h0217, h0041, h0220, h0043, h0223, h0045, h0046, h0219])
      (by linarith only [h0217, h0041, h0220, h0043, h0223, h0045, h0046, h0219])
    linarith only [step]
  have h0302 : 290 ≤ X 0 := by
    linarith only [h0002, h0052, h0010, h0020, h0027, h0236, h0240, h0247, h0251, h0281]
  have h0303 : Y 0 ≤ 4 := by
    linarith only [h0082, h0052, h0010, h0020, h0027, h0236, h0240, h0247, h0251, h0281]
  have h0304 : 594 ≤ X 1 := by
    linarith only [h0002, h0052, h0010, h0020, h0027, h0236, h0240, h0247, h0251, h0281]
  have h0305 : 495 ≤ Y 1 := by
    linarith only [h0002, h0052, h0010, h0020, h0027, h0236, h0240, h0247, h0251, h0281]
  have h0306 : 897 ≤ X 2 := by
    linarith only [h0002, h0010, h0020, h0024, h0027, h0236, h0240, h0247, h0251, h0281]
  have h0307 : Y 2 ≤ 3 := by
    linarith only [h0002, h0013, h0015, h0020, h0024, h0027, h0236, h0240, h0247, h0251, h0257, h0281]
  have h0308 : 1193 ≤ X 3 := by
    linarith only [h0002, h0010, h0015, h0020, h0024, h0027, h0236, h0240, h0247, h0251, h0257, h0281]
  have h0309 : 495 ≤ Y 3 := by
    linarith only [h0002, h0010, h0013, h0020, h0024, h0027, h0236, h0240, h0247, h0251, h0257, h0281]
  have h0310 : 1486 ≤ X 4 := by
    linarith only [h0002, h0010, h0015, h0018, h0020, h0024, h0027, h0236, h0240, h0247, h0251, h0257, h0266, h0281]
  have h0311 : Y 4 ≤ 9 := by
    linarith only [h0002, h0010, h0015, h0017, h0020, h0024, h0027, h0236, h0240, h0247, h0251, h0257, h0266, h0281]
  exact ⟨h0294, h0299, h0301, h0302, h0303, h0304, h0305, h0306, h0307, h0308, h0309, h0310, h0311⟩

private theorem cut_133210113_14 (X Y : Fin 12 → ℝ)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0052 : X 2 ≤ 901)
    (h0236 : 657829 ≤ 646 * (X 1 - X 0) + 932 * (Y 1 - Y 0))
    (h0240 : 634469 ≤ (-506 : ℝ) * (X 5 - X 0) + 968 * (Y 5 - Y 0))
    (h0247 : 658175 ≤ 584 * (X 2 - X 1) + (-968 : ℝ) * (Y 2 - Y 1))
    (h0251 : 661670 ≤ (-547 : ℝ) * (X 6 - X 1) + 996 * (Y 6 - Y 1))
    (h0252 : 674310 ≤ 627 * (X 7 - X 1) + 976 * (Y 7 - Y 1))
    (h0257 : 651038 ≤ 581 * (X 3 - X 2) + 958 * (Y 3 - Y 2))
    (h0269 : 651617 ≤ (-538 : ℝ) * (X 7 - X 3) + 986 * (Y 7 - Y 3))
    (h0281 : 660694 ≤ 605 * (X 6 - X 5) + 960 * (Y 6 - Y 5))
    (h0288 : 649659 ≤ (-580 : ℝ) * (X 8 - X 6) + 957 * (Y 8 - Y 6))
    (h0289 : 657618 ≤ 569 * (X 9 - X 6) + 978 * (Y 9 - Y 6))
    (h0293 : 676664 ≤ (-605 : ℝ) * (X 9 - X 7) + 998 * (Y 9 - Y 7))
    (h0294 : 666448 ≤ 549 * (X 10 - X 7) + 1009 * (Y 10 - Y 7))
    (h0299 : 669511 ≤ 1154 * (X 10 - X 9) + 11 * (Y 10 - Y 9))
    : X 5 ≤ 6 ∧ Y 5 ≤ 504 ∧ X 6 ≤ 305 ∧ 998 ≤ Y 6 ∧ 889 ≤ X 7 ∧ X 7 ≤ 909 ∧ 992 ≤ Y 7 ∧ X 8 ≤ 10 ∧ 1494 ≤ Y 8 ∧ 594 ≤ X 9 ∧ X 9 ≤ 619 ∧ 1493 ≤ Y 9 ∧ 1179 ≤ X 10 := by
  have h0312 : X 5 ≤ 6 := by
    linarith only [h0002, h0052, h0010, h0022, h0027, h0236, h0240, h0247, h0251, h0281]
  have h0313 : Y 5 ≤ 504 := by
    linarith only [h0002, h0052, h0010, h0020, h0027, h0236, h0240, h0247, h0251, h0281]
  have h0314 : X 6 ≤ 305 := by
    linarith only [h0002, h0052, h0010, h0020, h0027, h0236, h0240, h0247, h0251, h0281]
  have h0315 : 998 ≤ Y 6 := by
    linarith only [h0002, h0052, h0010, h0020, h0022, h0236, h0240, h0247, h0251, h0281]
  have h0316 : 889 ≤ X 7 := by
    linarith only [h0002, h0052, h0010, h0020, h0027, h0039, h0236, h0240, h0247, h0251, h0252, h0281, h0289, h0293]
  have h0317 : X 7 ≤ 909 := by
    linarith only [h0002, h0010, h0013, h0020, h0024, h0027, h0041, h0043, h0236, h0240, h0247, h0251, h0257, h0269, h0281, h0294]
  have h0318 : 992 ≤ Y 7 := by
    linarith only [h0002, h0052, h0010, h0013, h0020, h0027, h0236, h0240, h0247, h0251, h0252, h0257, h0269, h0281]
  have h0319 : X 8 ≤ 10 := by
    linarith only [h0002, h0052, h0010, h0020, h0027, h0035, h0236, h0240, h0247, h0251, h0281, h0288]
  have h0320 : 1494 ≤ Y 8 := by
    linarith only [h0002, h0052, h0010, h0020, h0027, h0032, h0236, h0240, h0247, h0251, h0281, h0288]
  have h0321 : 594 ≤ X 9 := by
    linarith only [h0002, h0052, h0010, h0020, h0022, h0039, h0236, h0240, h0247, h0251, h0281, h0289]
  have h0322 : X 9 ≤ 619 := by
    linarith only [h0002, h0010, h0013, h0020, h0024, h0027, h0039, h0041, h0043, h0236, h0240, h0247, h0251, h0257, h0269, h0281, h0293, h0294]
  have h0323 : 1493 ≤ Y 9 := by
    linarith only [h0002, h0010, h0013, h0020, h0024, h0027, h0041, h0043, h0236, h0240, h0247, h0251, h0257, h0269, h0281, h0289, h0293, h0294]
  have h0324 : 1179 ≤ X 10 := by
    linarith only [h0002, h0052, h0010, h0013, h0020, h0039, h0043, h0236, h0240, h0247, h0251, h0252, h0257, h0269, h0281, h0289, h0294, h0299]
  exact ⟨h0312, h0313, h0314, h0315, h0316, h0317, h0318, h0319, h0320, h0321, h0322, h0323, h0324⟩

private theorem cut_133210113_15 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0027 : Y 6 ≤ 1000)
    (h0031 : Y 7 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0052 : X 2 ≤ 901)
    (h0236 : 657829 ≤ 646 * (X 1 - X 0) + 932 * (Y 1 - Y 0))
    (h0240 : 634469 ≤ (-506 : ℝ) * (X 5 - X 0) + 968 * (Y 5 - Y 0))
    (h0247 : 658175 ≤ 584 * (X 2 - X 1) + (-968 : ℝ) * (Y 2 - Y 1))
    (h0251 : 661670 ≤ (-547 : ℝ) * (X 6 - X 1) + 996 * (Y 6 - Y 1))
    (h0252 : 674310 ≤ 627 * (X 7 - X 1) + 976 * (Y 7 - Y 1))
    (h0257 : 651038 ≤ 581 * (X 3 - X 2) + 958 * (Y 3 - Y 2))
    (h0269 : 651617 ≤ (-538 : ℝ) * (X 7 - X 3) + 986 * (Y 7 - Y 3))
    (h0273 : 708821 ≤ 610 * (X 11 - X 3) + 1057 * (Y 11 - Y 3))
    (h0281 : 660694 ≤ 605 * (X 6 - X 5) + 960 * (Y 6 - Y 5))
    (h0289 : 657618 ≤ 569 * (X 9 - X 6) + 978 * (Y 9 - Y 6))
    (h0294 : 666448 ≤ 549 * (X 10 - X 7) + 1009 * (Y 10 - Y 7))
    (h0299 : 669511 ≤ 1154 * (X 10 - X 9) + 11 * (Y 10 - Y 9))
    (h0301 : 646538 ≤ 599 * (X 11 - X 10) + (-938 : ℝ) * (Y 11 - Y 10))
    (h0302 : 290 ≤ X 0)
    (h0303 : Y 0 ≤ 4)
    (h0306 : 897 ≤ X 2)
    (h0307 : Y 2 ≤ 3)
    (h0308 : 1193 ≤ X 3)
    (h0309 : 495 ≤ Y 3)
    (h0310 : 1486 ≤ X 4)
    (h0311 : Y 4 ≤ 9)
    (h0312 : X 5 ≤ 6)
    (h0313 : Y 5 ≤ 504)
    (h0317 : X 7 ≤ 909)
    (h0318 : 992 ≤ Y 7)
    : 1492 ≤ Y 10 ∧ 1482 ≤ X 11 ∧ Y 11 ≤ 1016 ∧ 1492 ≤ X 4 ∧ Y 4 ≤ 5 ∧ Y 2 ≤ 2 ∧ 498 ≤ Y 3 ∧ X 7 ≤ 904 ∧ 293 < (X 0 - X 5) := by
  have h0325 : 1492 ≤ Y 10 := by
    linarith only [h0002, h0052, h0010, h0013, h0020, h0027, h0045, h0046, h0236, h0240, h0247, h0251, h0252, h0257, h0269, h0281, h0294, h0301]
  have h0326 : 1482 ≤ X 11 := by
    linarith only [h0002, h0010, h0013, h0020, h0027, h0039, h0043, h0236, h0240, h0247, h0251, h0252, h0257, h0269, h0273, h0281, h0289, h0294, h0299, h0301]
  have h0327 : Y 11 ≤ 1016 := by
    linarith only [h0002, h0052, h0010, h0013, h0020, h0039, h0043, h0045, h0236, h0240, h0247, h0251, h0252, h0257, h0269, h0281, h0289, h0294, h0299, h0301]
  have h0328 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0310]
    · linarith only [h0309, h0015, h0018, h0311]
    · linarith only [h0309, h0015, h0018, h0311]
    · norm_num
  have h0329 : 1492 ≤ X 4 := by
    linarith only [h0328, h0308]
  have h0330 : 495 < (Y 3 - Y 4) := by
    apply directed_gap (s := 100) (v := (X 3 - X 4)) (b := 307) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0311, h0309]
    · linarith only [h0329, h0017, h0308, h0013]
    · linarith only [h0329, h0017, h0308, h0013]
    · norm_num
  have h0331 : Y 4 ≤ 5 := by
    linarith only [h0330, h0015]
  have h0332 : 498 < (Y 3 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 3 - X 2)) (b := 303) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0307, h0309]
    · linarith only [h0306, h0052, h0308, h0013]
    · linarith only [h0306, h0052, h0308, h0013]
    · norm_num
  have h0333 : Y 2 ≤ 2 := by
    linarith only [h0332, h0015]
  have h0334 : 498 ≤ Y 3 := by
    linarith only [h0332, h0010]
  have h0335 : 296 < (X 3 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 7)) (b := 502) (dp 7 3 (by decide))
    · linarith only [h0317, h0308]
    · linarith only [h0318, h0031, h0334, h0015]
    · linarith only [h0318, h0031, h0334, h0015]
    · norm_num
  have h0336 : X 7 ≤ 904 := by
    linarith only [h0335, h0013]
  have h0337 : 293 < (X 0 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 0 - Y 5)) (b := 504) (dp 5 0 (by decide))
    · linarith only [h0312, h0302]
    · linarith only [h0022, h0313, h0002, h0303]
    · linarith only [h0022, h0313, h0002, h0303]
    · norm_num
  exact ⟨h0325, h0326, h0327, h0329, h0331, h0333, h0334, h0336, h0337⟩

private theorem cut_133210113_16 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0052 : X 2 ≤ 901)
    (h0306 : 897 ≤ X 2)
    (h0308 : 1193 ≤ X 3)
    (h0314 : X 6 ≤ 305)
    (h0315 : 998 ≤ Y 6)
    (h0321 : 594 ≤ X 9)
    (h0322 : X 9 ≤ 619)
    (h0323 : 1493 ≤ Y 9)
    (h0324 : 1179 ≤ X 10)
    (h0325 : 1492 ≤ Y 10)
    (h0326 : 1482 ≤ X 11)
    (h0327 : Y 11 ≤ 1016)
    (h0329 : 1492 ≤ X 4)
    (h0331 : Y 4 ≤ 5)
    (h0333 : Y 2 ≤ 2)
    (h0334 : 498 ≤ Y 3)
    (h0337 : 293 < (X 0 - X 5))
    : 293 ≤ X 0 ∧ 1196 ≤ X 3 ∧ 1495 ≤ X 4 ∧ Y 11 ≤ 1014 ∧ X 9 ≤ 617 ∧ 596 ≤ X 9 ∧ Y 4 ≤ 3 := by
  have h0338 : 293 ≤ X 0 := by
    linarith only [h0337, h0020]
  have h0339 : 299 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 500) (dp 2 3 (by decide))
    · linarith only [h0052, h0308]
    · linarith only [h0010, h0333, h0334, h0015]
    · linarith only [h0010, h0333, h0334, h0015]
    · norm_num
  have h0340 : 1196 ≤ X 3 := by
    linarith only [h0339, h0306]
  have h0341 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0329]
    · linarith only [h0334, h0015, h0018, h0331]
    · linarith only [h0334, h0015, h0018, h0331]
    · norm_num
  have h0342 : 1495 ≤ X 4 := by
    linarith only [h0341, h0340]
  have h0343 : 486 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 321) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0327, h0325]
    · linarith only [h0326, h0045, h0324, h0041]
    · linarith only [h0326, h0045, h0324, h0041]
    · norm_num
  have h0344 : Y 11 ≤ 1014 := by
    linarith only [h0343, h0043]
  have h0345 : 583 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 8) (dp 9 10 (by decide))
    · linarith only [h0322, h0324]
    · linarith only [h0323, h0039, h0325, h0043]
    · linarith only [h0323, h0039, h0325, h0043]
    · norm_num
  have h0346 : X 9 ≤ 617 := by
    linarith only [h0345, h0041]
  have h0347 : 296 < (X 9 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 6)) (b := 502) (dp 6 9 (by decide))
    · linarith only [h0314, h0321]
    · linarith only [h0315, h0027, h0323, h0039]
    · linarith only [h0315, h0027, h0323, h0039]
    · norm_num
  have h0348 : 596 ≤ X 9 := by
    linarith only [h0347, h0024]
  have h0349 : 497 < (Y 3 - Y 4) := by
    apply directed_gap (s := 100) (v := (X 3 - X 4)) (b := 304) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0331, h0334]
    · linarith only [h0342, h0017, h0340, h0013]
    · linarith only [h0342, h0017, h0340, h0013]
    · norm_num
  have h0350 : Y 4 ≤ 3 := by
    linarith only [h0349, h0015]
  exact ⟨h0338, h0340, h0342, h0344, h0346, h0348, h0350⟩

private theorem cut_133210113_17 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0052 : X 2 ≤ 901)
    (h0082 : X 1 ≤ 602)
    (h0210 : X 0 ≤ 303)
    (h0303 : Y 0 ≤ 4)
    (h0304 : 594 ≤ X 1)
    (h0305 : 495 ≤ Y 1)
    (h0306 : 897 ≤ X 2)
    (h0312 : X 5 ≤ 6)
    (h0313 : Y 5 ≤ 504)
    (h0314 : X 6 ≤ 305)
    (h0315 : 998 ≤ Y 6)
    (h0316 : 889 ≤ X 7)
    (h0318 : 992 ≤ Y 7)
    (h0319 : X 8 ≤ 10)
    (h0320 : 1494 ≤ Y 8)
    (h0326 : 1482 ≤ X 11)
    (h0333 : Y 2 ≤ 2)
    (h0334 : 498 ≤ Y 3)
    (h0336 : X 7 ≤ 904)
    (h0338 : 293 ≤ X 0)
    (h0340 : 1196 ≤ X 3)
    (h0342 : 1495 ≤ X 4)
    (h0344 : Y 11 ≤ 1014)
    (h0350 : Y 4 ≤ 3)
    : 675419 ≤ 600 * (X 1 - X 0) + 991 * (Y 1 - Y 0) ∧ 676945 ≤ (-590 : ℝ) * (X 5 - X 0) + 1000 * (Y 5 - Y 0) ∧ 677065 ≤ 602 * (X 2 - X 1) + (-993 : ℝ) * (Y 2 - Y 1) ∧ 678768 ≤ (-591 : ℝ) * (X 6 - X 1) + 1003 * (Y 6 - Y 1) ∧ 677430 ≤ 597 * (X 7 - X 1) + 997 * (Y 7 - Y 1) ∧ 677385 ≤ 598 * (X 3 - X 2) + 996 * (Y 3 - Y 2) ∧ 677180 ≤ 599 * (X 4 - X 3) + (-995 : ℝ) * (Y 4 - Y 3) ∧ 677796 ≤ (-603 : ℝ) * (X 7 - X 3) + 994 * (Y 7 - Y 3) ∧ 683728 ≤ 586 * (X 11 - X 3) + 1016 * (Y 11 - Y 3) ∧ 676670 ≤ 599 * (X 6 - X 5) + 994 * (Y 6 - Y 5) ∧ 676743 ≤ (-596 : ℝ) * (X 8 - X 6) + 996 * (Y 8 - Y 6) := by
  have h0351 : 296 < (X 6 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 8)) (b := 502) (dp 8 6 (by decide))
    · linarith only [h0319, h0024]
    · linarith only [h0320, h0035, h0315, h0027]
    · linarith only [h0320, h0035, h0315, h0027]
    · norm_num
  have h0352 : X 8 ≤ 9 := by
    linarith only [h0351, h0314]
  have h0353 : 675419 ≤ 600 * (X 1 - X 0) + 991 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 291) (b := 309) (c := 491) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0338, h0210, h0002, h0303, h0304, h0082, h0305, h0007])
      (by linarith only [h0338, h0210, h0002, h0303, h0304, h0082, h0305, h0007])
      (by linarith only [h0338, h0210, h0002, h0303, h0304, h0082, h0305, h0007])
      (by linarith only [h0338, h0210, h0002, h0303, h0304, h0082, h0305, h0007])
    linarith only [step]
  have h0357 : 676945 ≤ (-590 : ℝ) * (X 5 - X 0) + 1000 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-303 : ℝ)) (b := (-287 : ℝ)) (c := 496) (d := 504)
      (dp 0 5 (by decide))
      (by linarith only [h0338, h0210, h0002, h0303, h0020, h0312, h0022, h0313])
      (by linarith only [h0338, h0210, h0002, h0303, h0020, h0312, h0022, h0313])
      (by linarith only [h0338, h0210, h0002, h0303, h0020, h0312, h0022, h0313])
      (by linarith only [h0338, h0210, h0002, h0303, h0020, h0312, h0022, h0313])
    linarith only [step]
  have h0364 : 677065 ≤ 602 * (X 2 - X 1) + (-993 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 295) (b := 307) (c := (-500 : ℝ)) (d := (-493 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0304, h0082, h0305, h0007, h0306, h0052, h0010, h0333])
      (by linarith only [h0304, h0082, h0305, h0007, h0306, h0052, h0010, h0333])
      (by linarith only [h0304, h0082, h0305, h0007, h0306, h0052, h0010, h0333])
      (by linarith only [h0304, h0082, h0305, h0007, h0306, h0052, h0010, h0333])
    linarith only [step]
  have h0368 : 678768 ≤ (-591 : ℝ) * (X 6 - X 1) + 1003 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-289 : ℝ)) (c := 498) (d := 505)
      (dp 1 6 (by decide))
      (by linarith only [h0304, h0082, h0305, h0007, h0024, h0314, h0315, h0027])
      (by linarith only [h0304, h0082, h0305, h0007, h0024, h0314, h0315, h0027])
      (by linarith only [h0304, h0082, h0305, h0007, h0024, h0314, h0315, h0027])
      (by linarith only [h0304, h0082, h0305, h0007, h0024, h0314, h0315, h0027])
    linarith only [step]
  have h0369 : 677430 ≤ 597 * (X 7 - X 1) + 997 * (Y 7 - Y 1) := by
    have step := scaled_secant (a := 287) (b := 310) (c := 492) (d := 505)
      (dp 1 7 (by decide))
      (by linarith only [h0304, h0082, h0305, h0007, h0316, h0336, h0318, h0031])
      (by linarith only [h0304, h0082, h0305, h0007, h0316, h0336, h0318, h0031])
      (by linarith only [h0304, h0082, h0305, h0007, h0316, h0336, h0318, h0031])
      (by linarith only [h0304, h0082, h0305, h0007, h0316, h0336, h0318, h0031])
    linarith only [step]
  have h0374 : 677385 ≤ 598 * (X 3 - X 2) + 996 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 295) (b := 303) (c := 496) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0306, h0052, h0010, h0333, h0340, h0013, h0334, h0015])
      (by linarith only [h0306, h0052, h0010, h0333, h0340, h0013, h0334, h0015])
      (by linarith only [h0306, h0052, h0010, h0333, h0340, h0013, h0334, h0015])
      (by linarith only [h0306, h0052, h0010, h0333, h0340, h0013, h0334, h0015])
    linarith only [step]
  have h0383 : 677180 ≤ 599 * (X 4 - X 3) + (-995 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 295) (b := 304) (c := (-500 : ℝ)) (d := (-495 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0340, h0013, h0334, h0015, h0342, h0017, h0018, h0350])
      (by linarith only [h0340, h0013, h0334, h0015, h0342, h0017, h0018, h0350])
      (by linarith only [h0340, h0013, h0334, h0015, h0342, h0017, h0018, h0350])
      (by linarith only [h0340, h0013, h0334, h0015, h0342, h0017, h0018, h0350])
    linarith only [step]
  have h0386 : 677796 ≤ (-603 : ℝ) * (X 7 - X 3) + 994 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := (-311 : ℝ)) (b := (-292 : ℝ)) (c := 492) (d := 502)
      (dp 3 7 (by decide))
      (by linarith only [h0340, h0013, h0334, h0015, h0316, h0336, h0318, h0031])
      (by linarith only [h0340, h0013, h0334, h0015, h0316, h0336, h0318, h0031])
      (by linarith only [h0340, h0013, h0334, h0015, h0316, h0336, h0318, h0031])
      (by linarith only [h0340, h0013, h0334, h0015, h0316, h0336, h0318, h0031])
    linarith only [step]
  have h0390 : 683728 ≤ 586 * (X 11 - X 3) + 1016 * (Y 11 - Y 3) := by
    have step := scaled_secant (a := 282) (b := 304) (c := 500) (d := 516)
      (dp 3 11 (by decide))
      (by linarith only [h0340, h0013, h0334, h0015, h0326, h0045, h0046, h0344])
      (by linarith only [h0340, h0013, h0334, h0015, h0326, h0045, h0046, h0344])
      (by linarith only [h0340, h0013, h0334, h0015, h0326, h0045, h0046, h0344])
      (by linarith only [h0340, h0013, h0334, h0015, h0326, h0045, h0046, h0344])
    linarith only [step]
  have h0398 : 676670 ≤ 599 * (X 6 - X 5) + 994 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 294) (b := 305) (c := 494) (d := 500)
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0312, h0022, h0313, h0024, h0314, h0315, h0027])
      (by linarith only [h0020, h0312, h0022, h0313, h0024, h0314, h0315, h0027])
      (by linarith only [h0020, h0312, h0022, h0313, h0024, h0314, h0315, h0027])
      (by linarith only [h0020, h0312, h0022, h0313, h0024, h0314, h0315, h0027])
    linarith only [step]
  have h0405 : 676743 ≤ (-596 : ℝ) * (X 8 - X 6) + 996 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := (-305 : ℝ)) (b := (-291 : ℝ)) (c := 494) (d := 502)
      (dp 6 8 (by decide))
      (by linarith only [h0024, h0314, h0315, h0027, h0032, h0352, h0320, h0035])
      (by linarith only [h0024, h0314, h0315, h0027, h0032, h0352, h0320, h0035])
      (by linarith only [h0024, h0314, h0315, h0027, h0032, h0352, h0320, h0035])
      (by linarith only [h0024, h0314, h0315, h0027, h0032, h0352, h0320, h0035])
    linarith only [step]
  exact ⟨h0353, h0357, h0364, h0368, h0369, h0374, h0383, h0386, h0390, h0398, h0405⟩

private theorem cut_133210113_18 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0031 : Y 7 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0314 : X 6 ≤ 305)
    (h0315 : 998 ≤ Y 6)
    (h0316 : 889 ≤ X 7)
    (h0318 : 992 ≤ Y 7)
    (h0323 : 1493 ≤ Y 9)
    (h0324 : 1179 ≤ X 10)
    (h0325 : 1492 ≤ Y 10)
    (h0326 : 1482 ≤ X 11)
    (h0336 : X 7 ≤ 904)
    (h0344 : Y 11 ≤ 1014)
    (h0346 : X 9 ≤ 617)
    (h0348 : 596 ≤ X 9)
    (h0353 : 675419 ≤ 600 * (X 1 - X 0) + 991 * (Y 1 - Y 0))
    (h0357 : 676945 ≤ (-590 : ℝ) * (X 5 - X 0) + 1000 * (Y 5 - Y 0))
    (h0364 : 677065 ≤ 602 * (X 2 - X 1) + (-993 : ℝ) * (Y 2 - Y 1))
    (h0368 : 678768 ≤ (-591 : ℝ) * (X 6 - X 1) + 1003 * (Y 6 - Y 1))
    (h0374 : 677385 ≤ 598 * (X 3 - X 2) + 996 * (Y 3 - Y 2))
    (h0398 : 676670 ≤ 599 * (X 6 - X 5) + 994 * (Y 6 - Y 5))
    : 679733 ≤ 608 * (X 9 - X 6) + 995 * (Y 9 - Y 6) ∧ 674220 ≤ (-580 : ℝ) * (X 9 - X 7) + 1001 * (Y 9 - Y 7) ∧ 675461 ≤ 586 * (X 10 - X 7) + 1000 * (Y 10 - Y 7) ∧ 669522 ≤ 603 * (X 11 - X 10) + (-978 : ℝ) * (Y 11 - Y 10) ∧ 299 ≤ X 0 ∧ X 0 ≤ 301 ∧ Y 0 ≤ 1 ∧ 599 ≤ X 1 ∧ X 1 ≤ 601 ∧ 499 ≤ Y 1 ∧ 899 ≤ X 2 ∧ Y 2 ≤ 1 ∧ 1199 ≤ X 3 := by
  have h0406 : 679733 ≤ 608 * (X 9 - X 6) + 995 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := 291) (b := 317) (c := 493) (d := 502)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0314, h0315, h0027, h0348, h0346, h0323, h0039])
      (by linarith only [h0024, h0314, h0315, h0027, h0348, h0346, h0323, h0039])
      (by linarith only [h0024, h0314, h0315, h0027, h0348, h0346, h0323, h0039])
      (by linarith only [h0024, h0314, h0315, h0027, h0348, h0346, h0323, h0039])
    linarith only [step]
  have h0410 : 674220 ≤ (-580 : ℝ) * (X 9 - X 7) + 1001 * (Y 9 - Y 7) := by
    have step := scaled_secant (a := (-308 : ℝ)) (b := (-272 : ℝ)) (c := 493) (d := 508)
      (dp 7 9 (by decide))
      (by linarith only [h0316, h0336, h0318, h0031, h0348, h0346, h0323, h0039])
      (by linarith only [h0316, h0336, h0318, h0031, h0348, h0346, h0323, h0039])
      (by linarith only [h0316, h0336, h0318, h0031, h0348, h0346, h0323, h0039])
      (by linarith only [h0316, h0336, h0318, h0031, h0348, h0346, h0323, h0039])
    linarith only [step]
  have h0411 : 675461 ≤ 586 * (X 10 - X 7) + 1000 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := 275) (b := 311) (c := 492) (d := 508)
      (dp 7 10 (by decide))
      (by linarith only [h0316, h0336, h0318, h0031, h0324, h0041, h0325, h0043])
      (by linarith only [h0316, h0336, h0318, h0031, h0324, h0041, h0325, h0043])
      (by linarith only [h0316, h0336, h0318, h0031, h0324, h0041, h0325, h0043])
      (by linarith only [h0316, h0336, h0318, h0031, h0324, h0041, h0325, h0043])
    linarith only [step]
  have h0418 : 669522 ≤ 603 * (X 11 - X 10) + (-978 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 282) (b := 321) (c := (-500 : ℝ)) (d := (-478 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0324, h0041, h0325, h0043, h0326, h0045, h0046, h0344])
      (by linarith only [h0324, h0041, h0325, h0043, h0326, h0045, h0046, h0344])
      (by linarith only [h0324, h0041, h0325, h0043, h0326, h0045, h0046, h0344])
      (by linarith only [h0324, h0041, h0325, h0043, h0326, h0045, h0046, h0344])
    linarith only [step]
  have h0419 : 299 ≤ X 0 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0353, h0357, h0364, h0368, h0374, h0398]
  have h0420 : X 0 ≤ 301 := by
    linarith only [h0002, h0007, h0010, h0013, h0015, h0353, h0364, h0374]
  have h0421 : Y 0 ≤ 1 := by
    linarith only [h0007, h0010, h0013, h0015, h0020, h0027, h0353, h0357, h0364, h0368, h0374, h0398]
  have h0422 : 599 ≤ X 1 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0353, h0357, h0364, h0368, h0374, h0398]
  have h0423 : X 1 ≤ 601 := by
    linarith only [h0007, h0010, h0013, h0015, h0364, h0374]
  have h0424 : 499 ≤ Y 1 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0353, h0357, h0364, h0368, h0374, h0398]
  have h0425 : 899 ≤ X 2 := by
    linarith only [h0002, h0010, h0020, h0024, h0027, h0353, h0357, h0364, h0368, h0398]
  have h0426 : Y 2 ≤ 1 := by
    linarith only [h0002, h0013, h0015, h0020, h0024, h0027, h0353, h0357, h0364, h0368, h0374, h0398]
  have h0427 : 1199 ≤ X 3 := by
    linarith only [h0002, h0010, h0015, h0020, h0024, h0027, h0353, h0357, h0364, h0368, h0374, h0398]
  exact ⟨h0406, h0410, h0411, h0418, h0419, h0420, h0421, h0422, h0423, h0424, h0425, h0426, h0427⟩

private theorem cut_133210113_19 (X Y : Fin 12 → ℝ)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0353 : 675419 ≤ 600 * (X 1 - X 0) + 991 * (Y 1 - Y 0))
    (h0357 : 676945 ≤ (-590 : ℝ) * (X 5 - X 0) + 1000 * (Y 5 - Y 0))
    (h0364 : 677065 ≤ 602 * (X 2 - X 1) + (-993 : ℝ) * (Y 2 - Y 1))
    (h0368 : 678768 ≤ (-591 : ℝ) * (X 6 - X 1) + 1003 * (Y 6 - Y 1))
    (h0369 : 677430 ≤ 597 * (X 7 - X 1) + 997 * (Y 7 - Y 1))
    (h0374 : 677385 ≤ 598 * (X 3 - X 2) + 996 * (Y 3 - Y 2))
    (h0383 : 677180 ≤ 599 * (X 4 - X 3) + (-995 : ℝ) * (Y 4 - Y 3))
    (h0386 : 677796 ≤ (-603 : ℝ) * (X 7 - X 3) + 994 * (Y 7 - Y 3))
    (h0398 : 676670 ≤ 599 * (X 6 - X 5) + 994 * (Y 6 - Y 5))
    (h0405 : 676743 ≤ (-596 : ℝ) * (X 8 - X 6) + 996 * (Y 8 - Y 6))
    (h0406 : 679733 ≤ 608 * (X 9 - X 6) + 995 * (Y 9 - Y 6))
    (h0410 : 674220 ≤ (-580 : ℝ) * (X 9 - X 7) + 1001 * (Y 9 - Y 7))
    : 499 ≤ Y 3 ∧ 1499 ≤ X 4 ∧ Y 4 ≤ 1 ∧ X 5 ≤ 1 ∧ Y 5 ≤ 501 ∧ X 6 ≤ 301 ∧ 999 ≤ Y 6 ∧ 899 ≤ X 7 ∧ X 7 ≤ 901 ∧ 999 ≤ Y 7 ∧ X 8 ≤ 1 ∧ 1499 ≤ Y 8 ∧ 599 ≤ X 9 := by
  have h0428 : 499 ≤ Y 3 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0024, h0027, h0353, h0357, h0364, h0368, h0374, h0383, h0398]
  have h0429 : 1499 ≤ X 4 := by
    linarith only [h0002, h0010, h0015, h0018, h0020, h0024, h0027, h0353, h0357, h0364, h0368, h0374, h0383, h0398]
  have h0430 : Y 4 ≤ 1 := by
    linarith only [h0002, h0010, h0015, h0017, h0020, h0024, h0027, h0353, h0357, h0364, h0368, h0374, h0383, h0398]
  have h0431 : X 5 ≤ 1 := by
    linarith only [h0002, h0010, h0013, h0015, h0022, h0027, h0353, h0357, h0364, h0368, h0374, h0398]
  have h0432 : Y 5 ≤ 501 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0353, h0357, h0364, h0368, h0374, h0398]
  have h0433 : X 6 ≤ 301 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0353, h0357, h0364, h0368, h0374, h0398]
  have h0434 : 999 ≤ Y 6 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0022, h0353, h0357, h0364, h0368, h0374, h0398]
  have h0435 : 899 ≤ X 7 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0039, h0353, h0357, h0364, h0368, h0369, h0374, h0398, h0406, h0410]
  have h0436 : X 7 ≤ 901 := by
    linarith only [h0013, h0017, h0018, h0031, h0383, h0386]
  have h0437 : 999 ≤ Y 7 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0353, h0357, h0364, h0368, h0369, h0374, h0386, h0398]
  have h0438 : X 8 ≤ 1 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0035, h0353, h0357, h0364, h0368, h0374, h0398, h0405]
  have h0439 : 1499 ≤ Y 8 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0032, h0353, h0357, h0364, h0368, h0374, h0398, h0405]
  have h0440 : 599 ≤ X 9 := by
    linarith only [h0020, h0022, h0024, h0039, h0398, h0406]
  exact ⟨h0428, h0429, h0430, h0431, h0432, h0433, h0434, h0435, h0436, h0437, h0438, h0439, h0440⟩

private theorem cut_133210113_20 (X Y : Fin 12 → ℝ)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0353 : 675419 ≤ 600 * (X 1 - X 0) + 991 * (Y 1 - Y 0))
    (h0357 : 676945 ≤ (-590 : ℝ) * (X 5 - X 0) + 1000 * (Y 5 - Y 0))
    (h0364 : 677065 ≤ 602 * (X 2 - X 1) + (-993 : ℝ) * (Y 2 - Y 1))
    (h0368 : 678768 ≤ (-591 : ℝ) * (X 6 - X 1) + 1003 * (Y 6 - Y 1))
    (h0369 : 677430 ≤ 597 * (X 7 - X 1) + 997 * (Y 7 - Y 1))
    (h0374 : 677385 ≤ 598 * (X 3 - X 2) + 996 * (Y 3 - Y 2))
    (h0383 : 677180 ≤ 599 * (X 4 - X 3) + (-995 : ℝ) * (Y 4 - Y 3))
    (h0386 : 677796 ≤ (-603 : ℝ) * (X 7 - X 3) + 994 * (Y 7 - Y 3))
    (h0390 : 683728 ≤ 586 * (X 11 - X 3) + 1016 * (Y 11 - Y 3))
    (h0398 : 676670 ≤ 599 * (X 6 - X 5) + 994 * (Y 6 - Y 5))
    (h0406 : 679733 ≤ 608 * (X 9 - X 6) + 995 * (Y 9 - Y 6))
    (h0410 : 674220 ≤ (-580 : ℝ) * (X 9 - X 7) + 1001 * (Y 9 - Y 7))
    (h0411 : 675461 ≤ 586 * (X 10 - X 7) + 1000 * (Y 10 - Y 7))
    (h0418 : 669522 ≤ 603 * (X 11 - X 10) + (-978 : ℝ) * (Y 11 - Y 10))
    : X 9 ≤ 601 ∧ 1499 ≤ Y 9 ∧ 1198 ≤ X 10 ∧ 1499 ≤ Y 10 ∧ 1498 ≤ X 11 ∧ Y 11 ≤ 1002 := by
  have h0441 : X 9 ≤ 601 := by
    linarith only [h0002, h0010, h0013, h0017, h0018, h0020, h0027, h0039, h0353, h0357, h0364, h0368, h0369, h0374, h0383, h0386, h0398, h0410]
  have h0442 : 1499 ≤ Y 9 := by
    linarith only [h0002, h0010, h0013, h0017, h0018, h0020, h0022, h0024, h0353, h0357, h0364, h0369, h0374, h0383, h0386, h0398, h0406, h0410]
  have h0443 : 1198 ≤ X 10 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0043, h0353, h0357, h0364, h0368, h0369, h0374, h0386, h0398, h0411]
  have h0444 : 1499 ≤ Y 10 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0045, h0046, h0353, h0357, h0364, h0368, h0369, h0374, h0386, h0398, h0411, h0418]
  have h0445 : 1498 ≤ X 11 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0043, h0353, h0357, h0364, h0368, h0369, h0374, h0386, h0390, h0398, h0411, h0418]
  have h0446 : Y 11 ≤ 1002 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0043, h0045, h0353, h0357, h0364, h0368, h0369, h0374, h0386, h0398, h0411, h0418]
  exact ⟨h0441, h0442, h0443, h0444, h0445, h0446⟩

private theorem case_133210113 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 1, 0, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
    : HasSixInStrip x ∨ HasSixInStrip y := by
  let X (i : Fin 12) := (100 : ℝ) * x i
  let Y (i : Fin 12) := (100 : ℝ) * y i
  have dp : SeparatedAt 100 X Y := scale_sep 100 sep
  have walls := fits_walls fit
  have p0 : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
    have h := fit 0
    change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p1 : (5 : ℝ) ≤ x 1 ∧ x 1 ≤ 7 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((5 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((7 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (8 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 2 := by
    have h := fit 2
    change ((8 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 7 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((2 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((7 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (3 : ℝ) ≤ x 6 ∧ x 6 ≤ 5 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((3 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((5 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (5 : ℝ) ≤ x 7 ∧ x 7 ≤ 10 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((5 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p11 : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
    have h := fit 11
    change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0000 : 0 ≤ X 0 := by
    dsimp only [X]
    linarith only [p0.1]
  have h0001 : X 0 ≤ 500 := by
    dsimp only [X]
    linarith only [p0.2.1]
  have h0002 : 0 ≤ Y 0 := by
    dsimp only [Y]
    linarith only [p0.2.2.1]
  have h0003 : Y 0 ≤ 500 := by
    dsimp only [Y]
    linarith only [p0.2.2.2]
  have h0004 : 500 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 700 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 300 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 500 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 800 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0009 : X 2 ≤ 1000 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 200 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 1000 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 1200 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 300 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 500 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0016 : 1300 ≤ X 4 := by
    dsimp only [X]
    linarith only [p4.1]
  have h0017 : X 4 ≤ 1500 := by
    dsimp only [X]
    linarith only [p4.2.1]
  have h0018 : 0 ≤ Y 4 := by
    dsimp only [Y]
    linarith only [p4.2.2.1]
  have h0019 : Y 4 ≤ 200 := by
    dsimp only [Y]
    linarith only [p4.2.2.2]
  have h0020 : 0 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 200 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 500 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 700 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0024 : 300 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 500 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 800 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 1000 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0028 : 500 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 1000 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 500 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 1000 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
  have h0032 : 0 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 500 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 1000 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 1500 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0036 : 500 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 1000 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 1000 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 1500 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0040 : 1000 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 1200 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 1300 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 1500 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0044 : 1300 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 1500 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 1000 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 1200 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  obtain ⟨h0049, h0050, h0052, h0053, h0055, h0057, h0059, h0060⟩ :=
    cut_133210113_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0019 h0025 h0026 h0027 h0028 h0029 h0030 h0031
  obtain ⟨h0061, h0062, h0064, h0066, h0068, h0070, h0072, h0073⟩ :=
    cut_133210113_02 X Y dp
      h0000 h0001 h0003 h0013 h0015 h0020 h0021 h0022 h0024 h0026 h0027 h0029
      h0031 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042
      h0043 h0050 h0053 h0059 h0060
  obtain ⟨h0076, h0078, h0080, h0082, h0084, h0085, h0086⟩ :=
    cut_133210113_03 X Y dp
      h0000 h0001 h0002 h0004 h0005 h0007 h0008 h0010 h0013 h0015 h0016 h0018
      h0020 h0021 h0022 h0023 h0024 h0026 h0049 h0050 h0052 h0053 h0055 h0057
      h0061 h0073
  obtain ⟨h0087, h0089, h0091, h0092, h0093, h0094, h0097, h0104, h0107, h0108, h0109⟩ :=
    cut_133210113_04 X Y dp
      h0000 h0002 h0007 h0008 h0010 h0020 h0022 h0023 h0024 h0027 h0029 h0031
      h0036 h0039 h0040 h0041 h0042 h0043 h0049 h0052 h0057 h0061 h0062 h0064
      h0066 h0068 h0076 h0078 h0082 h0084 h0085 h0086
  obtain ⟨h0114, h0115, h0123, h0126, h0138, h0144, h0145, h0146, h0150, h0151, h0152, h0153, h0156⟩ :=
    cut_133210113_05 X Y dp
      h0008 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0023 h0024 h0027 h0029
      h0031 h0032 h0035 h0036 h0039 h0041 h0042 h0043 h0044 h0045 h0046 h0047
      h0049 h0050 h0052 h0053 h0055 h0061 h0062 h0064 h0070 h0072 h0080 h0084
      h0087 h0089 h0091 h0092
  obtain ⟨h0158, h0159, h0160, h0161, h0162, h0163, h0164, h0165, h0166, h0167, h0168, h0169, h0170⟩ :=
    cut_133210113_06 X Y dp
      h0007 h0010 h0013 h0015 h0017 h0018 h0020 h0024 h0027 h0039 h0041 h0042
      h0043 h0044 h0045 h0046 h0047 h0052 h0082 h0092 h0093 h0094 h0097 h0104
      h0107 h0108 h0114 h0115 h0123 h0126 h0138 h0144 h0146 h0152 h0156
  obtain ⟨h0171, h0172, h0173, h0174, h0175, h0177, h0178, h0179, h0180, h0181, h0182, h0183⟩ :=
    cut_133210113_07 X Y dp
      h0010 h0013 h0017 h0018 h0020 h0022 h0024 h0027 h0032 h0035 h0036 h0039
      h0043 h0045 h0046 h0052 h0091 h0092 h0104 h0107 h0108 h0109 h0114 h0123
      h0126 h0138 h0144 h0145 h0146 h0150 h0151 h0152 h0153 h0156 h0158
  obtain ⟨h0184, h0186, h0187, h0189, h0190, h0192, h0193, h0195, h0196⟩ :=
    cut_133210113_08 X Y dp
      h0024 h0027 h0031 h0032 h0039 h0041 h0043 h0045 h0046 h0091 h0092 h0171
      h0172 h0173 h0174 h0175 h0178 h0179 h0180 h0181 h0182
  obtain ⟨h0198, h0200, h0202, h0204, h0205, h0207, h0208, h0209⟩ :=
    cut_133210113_09 X Y dp
      h0000 h0002 h0007 h0020 h0022 h0024 h0027 h0032 h0035 h0039 h0082 h0159
      h0160 h0161 h0162 h0169 h0170 h0172 h0177 h0178 h0183 h0184 h0186 h0195
  obtain ⟨h0210, h0213, h0214, h0216, h0217, h0219, h0220, h0221, h0222⟩ :=
    cut_133210113_10 X Y dp
      h0007 h0020 h0022 h0031 h0039 h0041 h0043 h0045 h0046 h0082 h0169 h0175
      h0178 h0186 h0187 h0189 h0190 h0192 h0193 h0200 h0202 h0205 h0208 h0209
  obtain ⟨h0223, h0225, h0226, h0228, h0230, h0232, h0234, h0235⟩ :=
    cut_133210113_11 X Y dp
      h0007 h0010 h0013 h0015 h0020 h0022 h0024 h0027 h0052 h0082 h0163 h0164
      h0165 h0166 h0172 h0175 h0178 h0195 h0196 h0200 h0205 h0208 h0213 h0214
      h0216 h0221 h0222
  obtain ⟨h0236, h0240, h0247, h0251, h0252, h0257, h0266, h0269, h0273, h0281, h0288, h0289, h0293⟩ :=
    cut_133210113_12 X Y dp
      h0002 h0007 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0027 h0031
      h0032 h0035 h0039 h0045 h0046 h0052 h0082 h0163 h0165 h0166 h0167 h0168
      h0196 h0198 h0202 h0204 h0207 h0208 h0210 h0213 h0214 h0216 h0219 h0222
      h0223 h0225 h0226 h0228 h0230 h0232 h0234 h0235
  obtain ⟨h0294, h0299, h0301, h0302, h0303, h0304, h0305, h0306, h0307, h0308, h0309, h0310, h0311⟩ :=
    cut_133210113_13 X Y dp
      h0002 h0010 h0013 h0015 h0017 h0018 h0020 h0024 h0027 h0031 h0039 h0041
      h0043 h0045 h0046 h0052 h0082 h0196 h0208 h0216 h0217 h0219 h0220 h0222
      h0223 h0228 h0230 h0236 h0240 h0247 h0251 h0257 h0266 h0281
  obtain ⟨h0312, h0313, h0314, h0315, h0316, h0317, h0318, h0319, h0320, h0321, h0322, h0323, h0324⟩ :=
    cut_133210113_14 X Y
      h0002 h0010 h0013 h0020 h0022 h0024 h0027 h0032 h0035 h0039 h0041 h0043
      h0052 h0236 h0240 h0247 h0251 h0252 h0257 h0269 h0281 h0288 h0289 h0293
      h0294 h0299
  obtain ⟨h0325, h0326, h0327, h0329, h0331, h0333, h0334, h0336, h0337⟩ :=
    cut_133210113_15 X Y dp
      h0002 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0027 h0031 h0039 h0043
      h0045 h0046 h0052 h0236 h0240 h0247 h0251 h0252 h0257 h0269 h0273 h0281
      h0289 h0294 h0299 h0301 h0302 h0303 h0306 h0307 h0308 h0309 h0310 h0311
      h0312 h0313 h0317 h0318
  obtain ⟨h0338, h0340, h0342, h0344, h0346, h0348, h0350⟩ :=
    cut_133210113_16 X Y dp
      h0010 h0013 h0015 h0017 h0018 h0020 h0024 h0027 h0039 h0041 h0043 h0045
      h0052 h0306 h0308 h0314 h0315 h0321 h0322 h0323 h0324 h0325 h0326 h0327
      h0329 h0331 h0333 h0334 h0337
  obtain ⟨h0353, h0357, h0364, h0368, h0369, h0374, h0383, h0386, h0390, h0398, h0405⟩ :=
    cut_133210113_17 X Y dp
      h0002 h0007 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0027 h0031
      h0032 h0035 h0045 h0046 h0052 h0082 h0210 h0303 h0304 h0305 h0306 h0312
      h0313 h0314 h0315 h0316 h0318 h0319 h0320 h0326 h0333 h0334 h0336 h0338
      h0340 h0342 h0344 h0350
  obtain ⟨h0406, h0410, h0411, h0418, h0419, h0420, h0421, h0422, h0423, h0424, h0425, h0426, h0427⟩ :=
    cut_133210113_18 X Y dp
      h0002 h0007 h0010 h0013 h0015 h0020 h0024 h0027 h0031 h0039 h0041 h0043
      h0045 h0046 h0314 h0315 h0316 h0318 h0323 h0324 h0325 h0326 h0336 h0344
      h0346 h0348 h0353 h0357 h0364 h0368 h0374 h0398
  obtain ⟨h0428, h0429, h0430, h0431, h0432, h0433, h0434, h0435, h0436, h0437, h0438, h0439, h0440⟩ :=
    cut_133210113_19 X Y
      h0002 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0027 h0031 h0032
      h0035 h0039 h0353 h0357 h0364 h0368 h0369 h0374 h0383 h0386 h0398 h0405
      h0406 h0410
  obtain ⟨h0441, h0442, h0443, h0444, h0445, h0446⟩ :=
    cut_133210113_20 X Y
      h0002 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0027 h0039 h0043
      h0045 h0046 h0353 h0357 h0364 h0368 h0369 h0374 h0383 h0386 h0390 h0398
      h0406 h0410 h0411 h0418
  let order : Fin 12 → Fin 12 := ![8, 5, 6, 0, 9, 1, 7, 2, 10, 3, 11, 4]
  have order_inj : Function.Injective order := by decide
  let u (i : Fin 12) : ℝ := 15 - y (order i)
  let v (i : Fin 12) : ℝ := x (order i)
  have hw : ∀ i, 0 ≤ u i ∧ u i ≤ 15 ∧ 0 ≤ v i ∧ v i ≤ 15 := by
    intro i
    rcases walls (order i) with ⟨hx, hx', hy, hy'⟩
    dsimp only [u, v]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hx, hx', hy, hy']
  have hsep : ∀ i j, i ≠ j → 34 ≤ (u j - u i) ^ 2 + (v j - v i) ^ 2 := by
    intro i j hij
    dsimp only [u, v]
    simpa only [one_pow, mul_one] using (show 34 * (1 : ℝ)^2 ≤ (u j - u i)^2 + (v j - v i)^2 by
      dsimp only [u, v]
      convert sep (order i) (order j) (order_inj.ne hij) using 1
      ring)
  have hnear : ∀ i, |u i - (node i).1| < 1 / 20 ∧ |v i - (node i).2| < 1 / 20 := by
    intro i
    fin_cases i
    · change |15 - y 8 - (node 0).1| < 1 / 20 ∧ |x 8 - (node 0).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0032 h0438 h0439 h0035
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0032, h0438, h0439, h0035]
    · change |15 - y 5 - (node 1).1| < 1 / 20 ∧ |x 5 - (node 1).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0020 h0431 h0022 h0432
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0020, h0431, h0022, h0432]
    · change |15 - y 6 - (node 2).1| < 1 / 20 ∧ |x 6 - (node 2).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0024 h0433 h0434 h0027
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0024, h0433, h0434, h0027]
    · change |15 - y 0 - (node 3).1| < 1 / 20 ∧ |x 0 - (node 3).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0419 h0420 h0002 h0421
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0419, h0420, h0002, h0421]
    · change |15 - y 9 - (node 4).1| < 1 / 20 ∧ |x 9 - (node 4).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0440 h0441 h0442 h0039
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0440, h0441, h0442, h0039]
    · change |15 - y 1 - (node 5).1| < 1 / 20 ∧ |x 1 - (node 5).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0422 h0423 h0424 h0007
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0422, h0423, h0424, h0007]
    · change |15 - y 7 - (node 6).1| < 1 / 20 ∧ |x 7 - (node 6).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0435 h0436 h0437 h0031
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0435, h0436, h0437, h0031]
    · change |15 - y 2 - (node 7).1| < 1 / 20 ∧ |x 2 - (node 7).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0425 h0052 h0010 h0426
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0425, h0052, h0010, h0426]
    · change |15 - y 10 - (node 8).1| < 1 / 20 ∧ |x 10 - (node 8).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0443 h0041 h0444 h0043
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0443, h0041, h0444, h0043]
    · change |15 - y 3 - (node 9).1| < 1 / 20 ∧ |x 3 - (node 9).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0427 h0013 h0428 h0015
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0427, h0013, h0428, h0015]
    · change |15 - y 11 - (node 10).1| < 1 / 20 ∧ |x 11 - (node 10).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0445 h0045 h0046 h0446
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0445, h0045, h0046, h0446]
    · change |15 - y 4 - (node 11).1| < 1 / 20 ∧ |x 4 - (node 11).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0429 h0017 h0018 h0430
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0429, h0017, h0018, h0430]
  have hpin := local_unique u v hw hsep hnear
  refine Or.inr ⟨{8, 6, 9, 7, 10, 11}, 10, by decide, ?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · have hc : 15 - y 8 = (node 0).1 := (hpin 0).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : 15 - y 6 = (node 2).1 := (hpin 2).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : 15 - y 9 = (node 4).1 := (hpin 4).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : 15 - y 7 = (node 6).1 := (hpin 6).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : 15 - y 10 = (node 8).1 := (hpin 8).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : 15 - y 11 = (node 10).1 := (hpin 10).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]

/-- Closed corner boxes for `133 / 210 / 113` force a six-point strip. -/
theorem grid_pattern_133210113 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 1, 0, 1, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact case_133210113 x y fit sep

private theorem cut_212002221_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 200 ≤ X 5)
    (h0021 : X 5 ≤ 240)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 140)
    : Y 2 ≤ 37 ∧ X 2 ≤ 108 := by
  have h0051 : 84 < (X 4 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 5)) (b := 80) (dp 5 4 (by decide))
    · linarith only [h0021, h0016]
    · linarith only [h0022, h0023, h0018, h0019]
    · linarith only [h0022, h0023, h0018, h0019]
    · norm_num
  have h0052 : X 5 ≤ 216 := by
    linarith only [h0051, h0017]
  have h0053 : 284 ≤ X 4 := by
    linarith only [h0051, h0020]
  have h0057 : 59 < (Y 5 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 5 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 5 (by decide : (4 : Fin 12) ≠ 5))
    · linarith only [h0019, h0022]
    · linarith only [h0053, h0017, h0020, h0052]
    · linarith only [h0053, h0017, h0020, h0052]
    · norm_num
  have h0058 : Y 4 ≤ 81 := by
    linarith only [h0057, h0023]
  have h0066 : 83 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 81) (dp 3 4 (by decide))
    · linarith only [h0013, h0053]
    · linarith only [h0014, h0015, h0018, h0058]
    · linarith only [h0014, h0015, h0018, h0058]
    · norm_num
  have h0067 : X 3 ≤ 217 := by
    linarith only [h0066, h0017]
  have h0068 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0069 : X 2 ≤ 158 := by
    linarith only [h0068, h0067]
  have h0070 : 63 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 98) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0069, h0004, h0005]
    · linarith only [h0008, h0069, h0004, h0005]
    · norm_num
  have h0071 : Y 2 ≤ 37 := by
    linarith only [h0070, h0007]
  have h0073 : 109 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 40) (dp 2 3 (by decide))
    · linarith only [h0069, h0012]
    · linarith only [h0010, h0071, h0014, h0015]
    · linarith only [h0010, h0071, h0014, h0015]
    · norm_num
  have h0074 : X 2 ≤ 108 := by
    linarith only [h0073, h0067]
  exact ⟨h0071, h0074⟩

private theorem cut_212002221_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0071 : Y 2 ≤ 37)
    (h0074 : X 2 ≤ 108)
    : False := by
  have h0076 : False := by
    apply box_conflict (a := 108) (b := 40) (dp 0 2 (by decide))
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0074, h0010, h0071]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0074, h0010, h0071]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0074, h0010, h0071]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0074, h0010, h0071]
    · norm_num
  exact h0076

private theorem case_212002221 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 0, 2, 2, 2, 1] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p0 : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 := by
    have h := fit 0
    change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (10 : ℝ) ≤ x 5 ∧ x 5 ≤ 12 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 7 := by
    have h := fit 5
    change ((10 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((12 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((7 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0000 : 0 ≤ X 0 := by
    dsimp only [X]
    linarith only [p0.1]
  have h0001 : X 0 ≤ 40 := by
    dsimp only [X]
    linarith only [p0.2.1]
  have h0002 : 0 ≤ Y 0 := by
    dsimp only [Y]
    linarith only [p0.2.2.1]
  have h0003 : Y 0 ≤ 40 := by
    dsimp only [Y]
    linarith only [p0.2.2.2]
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 60 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 100 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 100 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0016 : 260 ≤ X 4 := by
    dsimp only [X]
    linarith only [p4.1]
  have h0017 : X 4 ≤ 300 := by
    dsimp only [X]
    linarith only [p4.2.1]
  have h0018 : 60 ≤ Y 4 := by
    dsimp only [Y]
    linarith only [p4.2.2.1]
  have h0019 : Y 4 ≤ 100 := by
    dsimp only [Y]
    linarith only [p4.2.2.2]
  have h0020 : 200 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 240 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 140 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  obtain ⟨h0071, h0074⟩ :=
    cut_212002221_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0018 h0019 h0020 h0021 h0022 h0023
  have h0076 :=
    cut_212002221_02 X Y dp
      h0000 h0001 h0002 h0003 h0008 h0010 h0071 h0074
  exact h0076

/-- Closed corner boxes for `212 / 002 / 221` force a six-point strip. -/
theorem grid_pattern_212002221 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 0, 2, 2, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212002221 x y fit sep).elim

private theorem cut_212011313l_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0048 : X 2 ≤ 150)
    : Y 2 ≤ 26 ∧ X 2 ≤ 131 ∧ 209 ≤ X 3 ∧ X 1 ≤ 72 ∧ 119 ≤ X 2 ∧ 91 ≤ Y 1 ∧ 72 < (Y 4 - Y 3) ∧ Y 3 ≤ 28 := by
  have h0049 : 74 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 90) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0048, h0004, h0005]
    · linarith only [h0008, h0048, h0004, h0005]
    · norm_num
  have h0050 : Y 2 ≤ 26 := by
    linarith only [h0049, h0007]
  have h0051 : 74 ≤ Y 1 := by
    linarith only [h0049, h0010]
  have h0052 : 109 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 40) (dp 2 3 (by decide))
    · linarith only [h0048, h0012]
    · linarith only [h0010, h0050, h0014, h0015]
    · linarith only [h0010, h0050, h0014, h0015]
    · norm_num
  have h0053 : X 2 ≤ 131 := by
    linarith only [h0052, h0013]
  have h0054 : 209 ≤ X 3 := by
    linarith only [h0052, h0008]
  have h0055 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0051, h0007, h0010, h0050]
    · linarith only [h0051, h0007, h0010, h0050]
    · norm_num
  have h0056 : X 1 ≤ 72 := by
    linarith only [h0055, h0053]
  have h0057 : 119 ≤ X 2 := by
    linarith only [h0055, h0004]
  have h0058 : 91 < (Y 1 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 1 - X 0)) (b := 72) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0051]
    · linarith only [h0000, h0001, h0004, h0056]
    · linarith only [h0000, h0001, h0004, h0056]
    · norm_num
  have h0060 : 91 ≤ Y 1 := by
    linarith only [h0058, h0002]
  have h0063 : 72 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0015, h0018]
    · linarith only [h0054, h0013, h0016, h0017]
    · linarith only [h0054, h0013, h0016, h0017]
    · norm_num
  have h0064 : Y 3 ≤ 28 := by
    linarith only [h0063, h0019]
  exact ⟨h0050, h0053, h0054, h0056, h0057, h0060, h0063, h0064⟩

private theorem cut_212011313l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0050 : Y 2 ≤ 26)
    (h0053 : X 2 ≤ 131)
    (h0054 : 209 ≤ X 3)
    (h0057 : 119 ≤ X 2)
    (h0063 : 72 < (Y 4 - Y 3))
    (h0064 : Y 3 ≤ 28)
    : 131 ≤ Y 6 ∧ X 6 ≤ 259 ∧ X 2 ≤ 127 ∧ 94 ≤ Y 4 ∧ 291 ≤ X 4 := by
  have h0065 : 72 ≤ Y 4 := by
    linarith only [h0063, h0014]
  have h0066 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0016, h0017, h0024, h0025]
    · linarith only [h0016, h0017, h0024, h0025]
    · norm_num
  have h0067 : 131 ≤ Y 6 := by
    linarith only [h0066, h0065]
  have h0068 : 41 < (X 11 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 6)) (b := 109) (dp 6 11 (by decide))
    · linarith only [h0025, h0044]
    · linarith only [h0067, h0027, h0046, h0047]
    · linarith only [h0067, h0027, h0046, h0047]
    · norm_num
  have h0069 : X 6 ≤ 259 := by
    linarith only [h0068, h0045]
  have h0070 : 113 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 28) (dp 2 3 (by decide))
    · linarith only [h0053, h0054]
    · linarith only [h0010, h0050, h0014, h0064]
    · linarith only [h0010, h0050, h0014, h0064]
    · norm_num
  have h0071 : X 2 ≤ 127 := by
    linarith only [h0070, h0013]
  have h0072 : 232 ≤ X 3 := by
    linarith only [h0070, h0057]
  have h0073 : 94 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 68) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0064, h0065]
    · linarith only [h0072, h0013, h0016, h0017]
    · linarith only [h0072, h0013, h0016, h0017]
    · norm_num
  have h0074 : Y 3 ≤ 6 := by
    linarith only [h0073, h0019]
  have h0075 : 94 ≤ Y 4 := by
    linarith only [h0073, h0014]
  have h0076 : 59 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 100) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0014, h0074, h0075, h0019]
    · linarith only [h0014, h0074, h0075, h0019]
    · norm_num
  have h0077 : 291 ≤ X 4 := by
    linarith only [h0076, h0072]
  exact ⟨h0067, h0069, h0071, h0075, h0077⟩

private theorem cut_212011313l_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0050 : Y 2 ≤ 26)
    (h0056 : X 1 ≤ 72)
    (h0057 : 119 ≤ X 2)
    (h0060 : 91 ≤ Y 1)
    (h0067 : 131 ≤ Y 6)
    (h0069 : X 6 ≤ 259)
    (h0071 : X 2 ≤ 127)
    (h0075 : 94 ≤ Y 4)
    (h0077 : 291 ≤ X 4)
    : False := by
  have h0078 : 95 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 67) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0050, h0060]
    · linarith only [h0057, h0071, h0004, h0056]
    · linarith only [h0057, h0071, h0004, h0056]
    · norm_num
  have h0080 : 95 ≤ Y 1 := by
    linarith only [h0078, h0010]
  have h0081 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0067]
    · linarith only [h0077, h0017, h0024, h0069]
    · linarith only [h0077, h0017, h0024, h0069]
    · norm_num
  have h0082 : 153 ≤ Y 6 := by
    linarith only [h0081, h0075]
  have h0083 : 77 < (X 11 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 6)) (b := 87) (dp 6 11 (by decide))
    · linarith only [h0069, h0044]
    · linarith only [h0082, h0027, h0046, h0047]
    · linarith only [h0082, h0027, h0046, h0047]
    · norm_num
  have h0084 : X 6 ≤ 223 := by
    linarith only [h0083, h0045]
  have h0086 : 59 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 100) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0022, h0023, h0082, h0027]
    · linarith only [h0022, h0023, h0082, h0027]
    · norm_num
  have h0087 : X 5 ≤ 164 := by
    linarith only [h0086, h0084]
  have h0088 : 52 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 104) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0056, h0020, h0087]
    · linarith only [h0004, h0056, h0020, h0087]
    · norm_num
  have h0089 : 147 ≤ Y 5 := by
    linarith only [h0088, h0080]
  have h0090 : 103 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 53) (dp 5 6 (by decide))
    · linarith only [h0087, h0024]
    · linarith only [h0089, h0023, h0082, h0027]
    · linarith only [h0089, h0023, h0082, h0027]
    · norm_num
  have h0091 : X 5 ≤ 120 := by
    linarith only [h0090, h0084]
  have h0093 : False := by
    apply box_conflict (a := 60) (b := 93) (dp 5 8 (by decide))
    · linarith only [h0020, h0091, h0089, h0023, h0032, h0033, h0034, h0035]
    · linarith only [h0020, h0091, h0089, h0023, h0032, h0033, h0034, h0035]
    · linarith only [h0020, h0091, h0089, h0023, h0032, h0033, h0034, h0035]
    · linarith only [h0020, h0091, h0089, h0023, h0032, h0033, h0034, h0035]
    · norm_num
  exact h0093

private theorem case_212011313l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : x 2 ≤ ((15 : ℝ) / 2))
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p0 : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 := by
    have h := fit 0
    change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (5 : ℝ) ≤ x 5 ∧ x 5 ≤ 10 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((5 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p11 : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
    have h := fit 11
    change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0000 : 0 ≤ X 0 := by
    dsimp only [X]
    linarith only [p0.1]
  have h0001 : X 0 ≤ 40 := by
    dsimp only [X]
    linarith only [p0.2.1]
  have h0002 : 0 ≤ Y 0 := by
    dsimp only [Y]
    linarith only [p0.2.2.1]
  have h0003 : Y 0 ≤ 40 := by
    dsimp only [Y]
    linarith only [p0.2.2.2]
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 60 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 100 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 100 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0016 : 260 ≤ X 4 := by
    dsimp only [X]
    linarith only [p4.1]
  have h0017 : X 4 ≤ 300 := by
    dsimp only [X]
    linarith only [p4.2.1]
  have h0018 : 60 ≤ Y 4 := by
    dsimp only [Y]
    linarith only [p4.2.2.1]
  have h0019 : Y 4 ≤ 100 := by
    dsimp only [Y]
    linarith only [p4.2.2.2]
  have h0020 : 100 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 200 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0024 : 200 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 300 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 100 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0032 : 60 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 100 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 200 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 240 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0044 : 260 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 300 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 200 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 240 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0050, h0053, h0054, h0056, h0057, h0060, h0063, h0064⟩ :=
    cut_212011313l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012
      h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0048
  obtain ⟨h0067, h0069, h0071, h0075, h0077⟩ :=
    cut_212011313l_02 X Y dp
      h0010 h0013 h0014 h0016 h0017 h0019 h0024 h0025 h0026 h0027 h0044 h0045
      h0046 h0047 h0050 h0053 h0054 h0057 h0063 h0064
  have h0093 :=
    cut_212011313l_03 X Y dp
      h0004 h0007 h0010 h0017 h0019 h0020 h0021 h0022 h0023 h0024 h0027 h0032
      h0033 h0034 h0035 h0044 h0045 h0046 h0047 h0050 h0056 h0057 h0060 h0067
      h0069 h0071 h0075 h0077
  exact h0093

private theorem cut_212011313r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0048 : 150 ≤ X 2)
    : Y 3 ≤ 26 ∧ 74 ≤ Y 2 ∧ 133 ≤ Y 5 ∧ X 2 ≤ 181 ∧ 209 ≤ X 3 ∧ X 1 ≤ 72 ∧ 169 ≤ X 2 ∧ 91 ≤ Y 1 := by
  have h0049 : 74 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 90) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0048, h0009]
    · linarith only [h0012, h0013, h0048, h0009]
    · norm_num
  have h0050 : Y 3 ≤ 26 := by
    linarith only [h0049, h0011]
  have h0051 : 74 ≤ Y 2 := by
    linarith only [h0049, h0014]
  have h0052 : 59 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0022]
    · linarith only [h0048, h0009, h0020, h0021]
    · linarith only [h0048, h0009, h0020, h0021]
    · norm_num
  have h0053 : 133 ≤ Y 5 := by
    linarith only [h0052, h0051]
  have h0054 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0051, h0011, h0014, h0050]
    · linarith only [h0051, h0011, h0014, h0050]
    · norm_num
  have h0055 : X 2 ≤ 181 := by
    linarith only [h0054, h0013]
  have h0056 : 209 ≤ X 3 := by
    linarith only [h0054, h0048]
  have h0057 : 109 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 40) (dp 1 2 (by decide))
    · linarith only [h0005, h0048]
    · linarith only [h0006, h0007, h0051, h0011]
    · linarith only [h0006, h0007, h0051, h0011]
    · norm_num
  have h0058 : X 1 ≤ 72 := by
    linarith only [h0057, h0055]
  have h0059 : 169 ≤ X 2 := by
    linarith only [h0057, h0004]
  have h0060 : 91 < (Y 1 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 1 - X 0)) (b := 72) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0006]
    · linarith only [h0000, h0001, h0004, h0058]
    · linarith only [h0000, h0001, h0004, h0058]
    · norm_num
  have h0062 : 91 ≤ Y 1 := by
    linarith only [h0060, h0002]
  exact ⟨h0050, h0051, h0053, h0055, h0056, h0058, h0059, h0062⟩

private theorem cut_212011313r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0011 : Y 2 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0050 : Y 3 ≤ 26)
    (h0051 : 74 ≤ Y 2)
    (h0053 : 133 ≤ Y 5)
    (h0055 : X 2 ≤ 181)
    (h0056 : 209 ≤ X 3)
    (h0058 : X 1 ≤ 72)
    (h0059 : 169 ≤ X 2)
    (h0062 : 91 ≤ Y 1)
    : False := by
  have h0063 : 92 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 71) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0050, h0051]
    · linarith only [h0056, h0013, h0059, h0055]
    · linarith only [h0056, h0013, h0059, h0055]
    · norm_num
  have h0065 : 92 ≤ Y 2 := by
    linarith only [h0063, h0014]
  have h0066 : 43 < (X 2 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 5)) (b := 108) (dp 5 2 (by decide))
    · linarith only [h0021, h0059]
    · linarith only [h0053, h0023, h0065, h0011]
    · linarith only [h0053, h0023, h0065, h0011]
    · norm_num
  have h0067 : X 5 ≤ 138 := by
    linarith only [h0066, h0055]
  have h0068 : 86 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 78) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0067, h0032, h0033]
    · linarith only [h0020, h0067, h0032, h0033]
    · norm_num
  have h0069 : Y 5 ≤ 154 := by
    linarith only [h0068, h0035]
  have h0071 : False := by
    apply box_conflict (a := 78) (b := 63) (dp 1 5 (by decide))
    · linarith only [h0004, h0058, h0062, h0007, h0020, h0067, h0053, h0069]
    · linarith only [h0004, h0058, h0062, h0007, h0020, h0067, h0053, h0069]
    · linarith only [h0004, h0058, h0062, h0007, h0020, h0067, h0053, h0069]
    · linarith only [h0004, h0058, h0062, h0007, h0020, h0067, h0053, h0069]
    · norm_num
  exact h0071

private theorem case_212011313r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : ((15 : ℝ) / 2) ≤ x 2)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p0 : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 := by
    have h := fit 0
    change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (5 : ℝ) ≤ x 5 ∧ x 5 ≤ 10 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((5 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0000 : 0 ≤ X 0 := by
    dsimp only [X]
    linarith only [p0.1]
  have h0001 : X 0 ≤ 40 := by
    dsimp only [X]
    linarith only [p0.2.1]
  have h0002 : 0 ≤ Y 0 := by
    dsimp only [Y]
    linarith only [p0.2.2.1]
  have h0003 : Y 0 ≤ 40 := by
    dsimp only [Y]
    linarith only [p0.2.2.2]
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 60 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 100 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0020 : 100 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 200 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0032 : 60 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 100 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 200 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 240 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0050, h0051, h0053, h0055, h0056, h0058, h0059, h0062⟩ :=
    cut_212011313r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0048
  have h0071 :=
    cut_212011313r_02 X Y dp
      h0004 h0007 h0011 h0013 h0014 h0020 h0021 h0023 h0032 h0033 h0034 h0035
      h0050 h0051 h0053 h0055 h0056 h0058 h0059 h0062
  exact h0071

/-- Closed corner boxes for `212 / 011 / 313` force a six-point strip. -/
theorem grid_pattern_212011313 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212011313l x y fit sep h0).elim
  · exact (case_212011313r x y fit sep h0).elim

private theorem cut_212110313l_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : 133 ≤ Y 5 ∧ X 5 ≤ 54 ∧ X 1 ≤ 72 ∧ 91 ≤ Y 1 := by
  have h0049 : 74 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 90) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0048, h0004, h0005]
    · linarith only [h0008, h0048, h0004, h0005]
    · norm_num
  have h0050 : Y 2 ≤ 26 := by
    linarith only [h0049, h0007]
  have h0051 : 74 ≤ Y 1 := by
    linarith only [h0049, h0010]
  have h0052 : 59 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 100) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0005, h0020, h0021]
    · linarith only [h0004, h0005, h0020, h0021]
    · norm_num
  have h0053 : 133 ≤ Y 5 := by
    linarith only [h0052, h0051]
  have h0054 : 46 < (X 8 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 8 - Y 5)) (b := 107) (dp 5 8 (by decide))
    · linarith only [h0021, h0032]
    · linarith only [h0053, h0023, h0034, h0035]
    · linarith only [h0053, h0023, h0034, h0035]
    · norm_num
  have h0055 : X 5 ≤ 54 := by
    linarith only [h0054, h0033]
  have h0056 : 109 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 40) (dp 2 3 (by decide))
    · linarith only [h0048, h0012]
    · linarith only [h0010, h0050, h0014, h0015]
    · linarith only [h0010, h0050, h0014, h0015]
    · norm_num
  have h0057 : X 2 ≤ 131 := by
    linarith only [h0056, h0013]
  have h0059 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0051, h0007, h0010, h0050]
    · linarith only [h0051, h0007, h0010, h0050]
    · norm_num
  have h0060 : X 1 ≤ 72 := by
    linarith only [h0059, h0057]
  have h0062 : 91 < (Y 1 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 1 - X 0)) (b := 72) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0051]
    · linarith only [h0000, h0001, h0004, h0060]
    · linarith only [h0000, h0001, h0004, h0060]
    · norm_num
  have h0064 : 91 ≤ Y 1 := by
    linarith only [h0062, h0002]
  exact ⟨h0053, h0055, h0060, h0064⟩

private theorem cut_212110313l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0053 : 133 ≤ Y 5)
    (h0055 : X 5 ≤ 54)
    (h0060 : X 1 ≤ 72)
    (h0064 : 91 ≤ Y 1)
    : False := by
  have h0065 : 91 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 72) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0053]
    · linarith only [h0004, h0060, h0020, h0055]
    · linarith only [h0004, h0060, h0020, h0055]
    · norm_num
  have h0066 : 182 ≤ Y 5 := by
    linarith only [h0065, h0064]
  have h0067 : False := by
    apply box_conflict (a := 100) (b := 58) (dp 5 8 (by decide))
    · linarith only [h0020, h0055, h0066, h0023, h0032, h0033, h0034, h0035]
    · linarith only [h0020, h0055, h0066, h0023, h0032, h0033, h0034, h0035]
    · linarith only [h0020, h0055, h0066, h0023, h0032, h0033, h0034, h0035]
    · linarith only [h0020, h0055, h0066, h0023, h0032, h0033, h0034, h0035]
    · norm_num
  exact h0067

private theorem case_212110313l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : x 2 ≤ ((15 : ℝ) / 2))
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p0 : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 := by
    have h := fit 0
    change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0000 : 0 ≤ X 0 := by
    dsimp only [X]
    linarith only [p0.1]
  have h0001 : X 0 ≤ 40 := by
    dsimp only [X]
    linarith only [p0.2.1]
  have h0002 : 0 ≤ Y 0 := by
    dsimp only [Y]
    linarith only [p0.2.2.1]
  have h0003 : Y 0 ≤ 40 := by
    dsimp only [Y]
    linarith only [p0.2.2.2]
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 60 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 100 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 100 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0020 : 0 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 100 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0032 : 60 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 100 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 200 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 240 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0053, h0055, h0060, h0064⟩ :=
    cut_212110313l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0048
  have h0067 :=
    cut_212110313l_02 X Y dp
      h0004 h0007 h0020 h0023 h0032 h0033 h0034 h0035 h0053 h0055 h0060 h0064
  exact h0067

private theorem cut_212110313r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : False := by
  have h0049 : 74 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 90) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0048, h0009]
    · linarith only [h0012, h0013, h0048, h0009]
    · norm_num
  have h0050 : Y 3 ≤ 26 := by
    linarith only [h0049, h0011]
  have h0051 : 74 ≤ Y 2 := by
    linarith only [h0049, h0014]
  have h0054 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0051, h0011, h0014, h0050]
    · linarith only [h0051, h0011, h0014, h0050]
    · norm_num
  have h0055 : X 2 ≤ 181 := by
    linarith only [h0054, h0013]
  have h0057 : 109 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 40) (dp 1 2 (by decide))
    · linarith only [h0005, h0048]
    · linarith only [h0006, h0007, h0051, h0011]
    · linarith only [h0006, h0007, h0051, h0011]
    · norm_num
  have h0058 : X 1 ≤ 72 := by
    linarith only [h0057, h0055]
  have h0060 : 91 < (Y 1 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 1 - X 0)) (b := 72) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0006]
    · linarith only [h0000, h0001, h0004, h0058]
    · linarith only [h0000, h0001, h0004, h0058]
    · norm_num
  have h0062 : 91 ≤ Y 1 := by
    linarith only [h0060, h0002]
  have h0063 : 91 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 72) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0058, h0020, h0021]
    · linarith only [h0004, h0058, h0020, h0021]
    · norm_num
  have h0064 : 182 ≤ Y 5 := by
    linarith only [h0063, h0062]
  have h0065 : False := by
    apply box_conflict (a := 100) (b := 58) (dp 5 8 (by decide))
    · linarith only [h0020, h0021, h0064, h0023, h0032, h0033, h0034, h0035]
    · linarith only [h0020, h0021, h0064, h0023, h0032, h0033, h0034, h0035]
    · linarith only [h0020, h0021, h0064, h0023, h0032, h0033, h0034, h0035]
    · linarith only [h0020, h0021, h0064, h0023, h0032, h0033, h0034, h0035]
    · norm_num
  exact h0065

private theorem case_212110313r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : ((15 : ℝ) / 2) ≤ x 2)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p0 : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (0 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 := by
    have h := fit 0
    change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0000 : 0 ≤ X 0 := by
    dsimp only [X]
    linarith only [p0.1]
  have h0001 : X 0 ≤ 40 := by
    dsimp only [X]
    linarith only [p0.2.1]
  have h0002 : 0 ≤ Y 0 := by
    dsimp only [Y]
    linarith only [p0.2.2.1]
  have h0003 : Y 0 ≤ 40 := by
    dsimp only [Y]
    linarith only [p0.2.2.2]
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 60 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 100 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0020 : 0 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 100 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0032 : 60 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 100 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 200 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 240 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  have h0065 :=
    cut_212110313r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0048
  exact h0065

/-- Closed corner boxes for `212 / 110 / 313` force a six-point strip. -/
theorem grid_pattern_212110313 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 3, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212110313l x y fit sep h0).elim
  · exact (case_212110313r x y fit sep h0).elim

private theorem cut_212130202_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 140)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    : 92 ≤ X 1 := by
  have h0048 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0033]
    · linarith only [h0020, h0021, h0032, h0033]
    · norm_num
  have h0049 : Y 5 ≤ 181 := by
    linarith only [h0048, h0035]
  have h0050 : 59 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 100) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0022, h0049, h0026, h0027]
    · linarith only [h0022, h0049, h0026, h0027]
    · norm_num
  have h0051 : X 5 ≤ 81 := by
    linarith only [h0050, h0025]
  have h0052 : 83 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0049, h0034]
    · linarith only [h0020, h0051, h0032, h0033]
    · linarith only [h0020, h0051, h0032, h0033]
    · norm_num
  have h0053 : Y 5 ≤ 157 := by
    linarith only [h0052, h0035]
  have h0054 : 64 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 97) (dp 5 1 (by decide))
    · linarith only [h0051, h0004]
    · linarith only [h0022, h0053, h0006, h0007]
    · linarith only [h0022, h0053, h0006, h0007]
    · norm_num
  have h0055 : X 5 ≤ 36 := by
    linarith only [h0054, h0005]
  have h0056 : 64 ≤ X 1 := by
    linarith only [h0054, h0020]
  have h0057 : 109 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 40) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0053, h0034]
    · linarith only [h0020, h0055, h0032, h0033]
    · linarith only [h0020, h0055, h0032, h0033]
    · norm_num
  have h0058 : Y 5 ≤ 131 := by
    linarith only [h0057, h0035]
  have h0060 : 92 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 71) (dp 5 1 (by decide))
    · linarith only [h0055, h0056]
    · linarith only [h0022, h0058, h0006, h0007]
    · linarith only [h0022, h0058, h0006, h0007]
    · norm_num
  have h0062 : 92 ≤ X 1 := by
    linarith only [h0060, h0020]
  exact h0062

private theorem cut_212130202_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0062 : 92 ≤ X 1)
    : False := by
  have h0063 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0007, h0010, h0011]
    · linarith only [h0006, h0007, h0010, h0011]
    · norm_num
  have h0064 : 151 ≤ X 2 := by
    linarith only [h0063, h0062]
  have h0065 : 75 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 89) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0064, h0009]
    · linarith only [h0012, h0013, h0064, h0009]
    · norm_num
  have h0067 : 75 ≤ Y 2 := by
    linarith only [h0065, h0014]
  have h0068 : False := by
    apply box_conflict (a := 108) (b := 40) (dp 1 2 (by decide))
    · linarith only [h0062, h0005, h0006, h0007, h0064, h0009, h0067, h0011]
    · linarith only [h0062, h0005, h0006, h0007, h0064, h0009, h0067, h0011]
    · linarith only [h0062, h0005, h0006, h0007, h0064, h0009, h0067, h0011]
    · linarith only [h0062, h0005, h0006, h0007, h0064, h0009, h0067, h0011]
    · norm_num
  exact h0068

private theorem case_212130202 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 3, 0, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 7 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((7 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 60 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 100 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 100 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0020 : 0 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 100 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0024 : 100 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 140 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 160 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0032 : 0 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 40 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 200 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 240 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0062 :=
    cut_212130202_01 X Y dp
      h0004 h0005 h0006 h0007 h0020 h0021 h0022 h0023 h0024 h0025 h0026 h0027
      h0032 h0033 h0034 h0035
  have h0068 :=
    cut_212130202_02 X Y dp
      h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0062
  exact h0068

/-- Closed corner boxes for `212 / 130 / 202` force a six-point strip. -/
theorem grid_pattern_212130202 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 3, 0, 2, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212130202 x y fit sep).elim

private theorem cut_212210113_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 40)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 140)
    : False := by
  have h0048 : 84 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 80) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0022, h0023, h0006, h0007]
    · linarith only [h0022, h0023, h0006, h0007]
    · norm_num
  have h0050 : 84 ≤ X 1 := by
    linarith only [h0048, h0020]
  have h0051 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0007, h0010, h0011]
    · linarith only [h0006, h0007, h0010, h0011]
    · norm_num
  have h0052 : 143 ≤ X 2 := by
    linarith only [h0051, h0050]
  have h0053 : 64 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 97) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0052, h0009]
    · linarith only [h0012, h0013, h0052, h0009]
    · norm_num
  have h0054 : Y 3 ≤ 36 := by
    linarith only [h0053, h0011]
  have h0055 : 64 ≤ Y 2 := by
    linarith only [h0053, h0014]
  have h0056 : 109 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 40) (dp 1 2 (by decide))
    · linarith only [h0005, h0052]
    · linarith only [h0006, h0007, h0055, h0011]
    · linarith only [h0006, h0007, h0055, h0011]
    · norm_num
  have h0058 : 193 ≤ X 2 := by
    linarith only [h0056, h0050]
  have h0059 : False := by
    apply box_conflict (a := 47) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0058, h0009, h0055, h0011, h0012, h0013, h0014, h0054]
    · linarith only [h0058, h0009, h0055, h0011, h0012, h0013, h0014, h0054]
    · linarith only [h0058, h0009, h0055, h0011, h0012, h0013, h0014, h0054]
    · linarith only [h0058, h0009, h0055, h0011, h0012, h0013, h0014, h0054]
    · norm_num
  exact h0059

private theorem case_212210113 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 1, 0, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 7 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((2 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((7 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 60 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 100 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 100 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0020 : 0 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 40 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 140 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0059 :=
    cut_212210113_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0020 h0021 h0022 h0023
  exact h0059

/-- Closed corner boxes for `212 / 210 / 113` force a six-point strip. -/
theorem grid_pattern_212210113 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 1, 0, 1, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212210113 x y fit sep).elim

private theorem cut_213101213l_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0030 : 200 ≤ Y 7)
    (h0031 : Y 7 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : 74 ≤ Y 1 ∧ Y 1 ≤ 97 ∧ 177 ≤ Y 5 ∧ 98 ≤ X 5 ∧ 59 < (Y 7 - Y 5) := by
  have h0049 : 74 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 90) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0048, h0004, h0005]
    · linarith only [h0008, h0048, h0004, h0005]
    · norm_num
  have h0051 : 74 ≤ Y 1 := by
    linarith only [h0049, h0010]
  have h0052 : 59 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 100) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0005, h0020, h0021]
    · linarith only [h0004, h0005, h0020, h0021]
    · norm_num
  have h0053 : 133 ≤ Y 5 := by
    linarith only [h0052, h0051]
  have h0054 : 46 < (X 5 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 7)) (b := 107) (dp 7 5 (by decide))
    · linarith only [h0029, h0020]
    · linarith only [h0030, h0031, h0053, h0023]
    · linarith only [h0030, h0031, h0053, h0023]
    · norm_num
  have h0055 : 46 ≤ X 5 := by
    linarith only [h0054, h0028]
  have h0056 : 103 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 54) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0053]
    · linarith only [h0004, h0005, h0055, h0021]
    · linarith only [h0004, h0005, h0055, h0021]
    · norm_num
  have h0057 : Y 1 ≤ 97 := by
    linarith only [h0056, h0023]
  have h0058 : 177 ≤ Y 5 := by
    linarith only [h0056, h0051]
  have h0059 : 98 < (X 5 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 7)) (b := 63) (dp 7 5 (by decide))
    · linarith only [h0029, h0055]
    · linarith only [h0030, h0031, h0058, h0023]
    · linarith only [h0030, h0031, h0058, h0023]
    · norm_num
  have h0060 : X 7 ≤ 2 := by
    linarith only [h0059, h0021]
  have h0061 : 98 ≤ X 5 := by
    linarith only [h0059, h0028]
  have h0062 : 59 < (Y 7 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 7 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0030]
    · linarith only [h0061, h0021, h0028, h0060]
    · linarith only [h0061, h0021, h0028, h0060]
    · norm_num
  exact ⟨h0051, h0057, h0058, h0061, h0062⟩

private theorem cut_213101213l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0021 : X 5 ≤ 100)
    (h0031 : Y 7 ≤ 240)
    (h0051 : 74 ≤ Y 1)
    (h0057 : Y 1 ≤ 97)
    (h0058 : 177 ≤ Y 5)
    (h0061 : 98 ≤ X 5)
    (h0062 : 59 < (Y 7 - Y 5))
    : False := by
  have h0063 : Y 5 ≤ 181 := by
    linarith only [h0062, h0031]
  have h0065 : False := by
    apply box_conflict (a := 40) (b := 107) (dp 1 5 (by decide))
    · linarith only [h0004, h0005, h0051, h0057, h0061, h0021, h0058, h0063]
    · linarith only [h0004, h0005, h0051, h0057, h0061, h0021, h0058, h0063]
    · linarith only [h0004, h0005, h0051, h0057, h0061, h0021, h0058, h0063]
    · linarith only [h0004, h0005, h0051, h0057, h0061, h0021, h0058, h0063]
    · norm_num
  exact h0065

private theorem case_213101213l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : x 2 ≤ ((15 : ℝ) / 2))
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12 := by
    have h := fit 7
    change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 60 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 100 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 100 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0020 : 0 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 100 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0028 : 0 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 40 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 200 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 240 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0051, h0057, h0058, h0061, h0062⟩ :=
    cut_213101213l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0028
      h0029 h0030 h0031 h0048
  have h0065 :=
    cut_213101213l_02 X Y dp
      h0004 h0005 h0021 h0031 h0051 h0057 h0058 h0061 h0062
  exact h0065

private theorem cut_213101213r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : 74 ≤ Y 3 ∧ Y 3 ≤ 97 ∧ 177 ≤ Y 6 ∧ X 6 ≤ 202 ∧ 59 < (Y 11 - Y 6) := by
  have h0049 : 74 < (Y 3 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 3 - X 2)) (b := 90) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0011, h0014]
    · linarith only [h0048, h0009, h0012, h0013]
    · linarith only [h0048, h0009, h0012, h0013]
    · norm_num
  have h0051 : 74 ≤ Y 3 := by
    linarith only [h0049, h0010]
  have h0052 : 59 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0013, h0024, h0025]
    · linarith only [h0012, h0013, h0024, h0025]
    · norm_num
  have h0053 : 133 ≤ Y 6 := by
    linarith only [h0052, h0051]
  have h0054 : 46 < (X 11 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 6)) (b := 107) (dp 6 11 (by decide))
    · linarith only [h0025, h0044]
    · linarith only [h0053, h0027, h0046, h0047]
    · linarith only [h0053, h0027, h0046, h0047]
    · norm_num
  have h0055 : X 6 ≤ 254 := by
    linarith only [h0054, h0045]
  have h0056 : 103 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 54) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0053]
    · linarith only [h0012, h0013, h0024, h0055]
    · linarith only [h0012, h0013, h0024, h0055]
    · norm_num
  have h0057 : Y 3 ≤ 97 := by
    linarith only [h0056, h0027]
  have h0058 : 177 ≤ Y 6 := by
    linarith only [h0056, h0051]
  have h0059 : 98 < (X 11 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 6)) (b := 63) (dp 6 11 (by decide))
    · linarith only [h0055, h0044]
    · linarith only [h0058, h0027, h0046, h0047]
    · linarith only [h0058, h0027, h0046, h0047]
    · norm_num
  have h0060 : X 6 ≤ 202 := by
    linarith only [h0059, h0045]
  have h0061 : 298 ≤ X 11 := by
    linarith only [h0059, h0024]
  have h0062 : 59 < (Y 11 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 11 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0027, h0046]
    · linarith only [h0024, h0060, h0061, h0045]
    · linarith only [h0024, h0060, h0061, h0045]
    · norm_num
  exact ⟨h0051, h0057, h0058, h0060, h0062⟩

private theorem cut_213101213r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0024 : 200 ≤ X 6)
    (h0047 : Y 11 ≤ 240)
    (h0051 : 74 ≤ Y 3)
    (h0057 : Y 3 ≤ 97)
    (h0058 : 177 ≤ Y 6)
    (h0060 : X 6 ≤ 202)
    (h0062 : 59 < (Y 11 - Y 6))
    : False := by
  have h0063 : Y 6 ≤ 181 := by
    linarith only [h0062, h0047]
  have h0065 : False := by
    apply box_conflict (a := 40) (b := 107) (dp 3 6 (by decide))
    · linarith only [h0012, h0013, h0051, h0057, h0024, h0060, h0058, h0063]
    · linarith only [h0012, h0013, h0051, h0057, h0024, h0060, h0058, h0063]
    · linarith only [h0012, h0013, h0051, h0057, h0024, h0060, h0058, h0063]
    · linarith only [h0012, h0013, h0051, h0057, h0024, h0060, h0058, h0063]
    · norm_num
  exact h0065

private theorem case_213101213r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : ((15 : ℝ) / 2) ≤ x 2)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p11 : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
    have h := fit 11
    change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 60 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 100 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0024 : 200 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 300 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 100 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0044 : 260 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 300 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 200 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 240 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0051, h0057, h0058, h0060, h0062⟩ :=
    cut_213101213r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027 h0044
      h0045 h0046 h0047 h0048
  have h0065 :=
    cut_213101213r_02 X Y dp
      h0012 h0013 h0024 h0047 h0051 h0057 h0058 h0060 h0062
  exact h0065

/-- Closed corner boxes for `213 / 101 / 213` force a six-point strip. -/
theorem grid_pattern_213101213 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_213101213l x y fit sep h0).elim
  · exact (case_213101213r x y fit sep h0).elim

private theorem cut_312002221_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 200 ≤ X 5)
    (h0021 : X 5 ≤ 240)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 140)
    : X 5 ≤ 216 ∧ 119 ≤ Y 5 ∧ X 2 ≤ 158 ∧ Y 1 ≤ 37 ∧ 63 ≤ Y 2 := by
  have h0051 : 84 < (X 4 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 5)) (b := 80) (dp 5 4 (by decide))
    · linarith only [h0021, h0016]
    · linarith only [h0022, h0023, h0018, h0019]
    · linarith only [h0022, h0023, h0018, h0019]
    · norm_num
  have h0052 : X 5 ≤ 216 := by
    linarith only [h0051, h0017]
  have h0053 : 284 ≤ X 4 := by
    linarith only [h0051, h0020]
  have h0057 : 59 < (Y 5 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 5 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 5 (by decide : (4 : Fin 12) ≠ 5))
    · linarith only [h0019, h0022]
    · linarith only [h0053, h0017, h0020, h0052]
    · linarith only [h0053, h0017, h0020, h0052]
    · norm_num
  have h0058 : Y 4 ≤ 81 := by
    linarith only [h0057, h0023]
  have h0059 : 119 ≤ Y 5 := by
    linarith only [h0057, h0018]
  have h0066 : 83 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 81) (dp 3 4 (by decide))
    · linarith only [h0013, h0053]
    · linarith only [h0014, h0015, h0018, h0058]
    · linarith only [h0014, h0015, h0018, h0058]
    · norm_num
  have h0067 : X 3 ≤ 217 := by
    linarith only [h0066, h0017]
  have h0068 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0069 : X 2 ≤ 158 := by
    linarith only [h0068, h0067]
  have h0070 : 63 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 98) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0008, h0069]
    · linarith only [h0004, h0005, h0008, h0069]
    · norm_num
  have h0071 : Y 1 ≤ 37 := by
    linarith only [h0070, h0011]
  have h0072 : 63 ≤ Y 2 := by
    linarith only [h0070, h0006]
  exact ⟨h0052, h0059, h0069, h0071, h0072⟩

private theorem cut_312002221_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0008 : 100 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0020 : 200 ≤ X 5)
    (h0023 : Y 5 ≤ 140)
    (h0052 : X 5 ≤ 216)
    (h0059 : 119 ≤ Y 5)
    (h0069 : X 2 ≤ 158)
    (h0071 : Y 1 ≤ 37)
    (h0072 : 63 ≤ Y 2)
    : False := by
  have h0073 : 87 < (X 5 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 2)) (b := 77) (dp 2 5 (by decide))
    · linarith only [h0069, h0020]
    · linarith only [h0072, h0011, h0059, h0023]
    · linarith only [h0072, h0011, h0059, h0023]
    · norm_num
  have h0074 : X 2 ≤ 129 := by
    linarith only [h0073, h0052]
  have h0075 : 94 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 69) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0071, h0072]
    · linarith only [h0004, h0005, h0008, h0074]
    · linarith only [h0004, h0005, h0008, h0074]
    · norm_num
  have h0076 : Y 1 ≤ 6 := by
    linarith only [h0075, h0011]
  have h0077 : 94 ≤ Y 2 := by
    linarith only [h0075, h0006]
  have h0078 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0076, h0077, h0011]
    · linarith only [h0006, h0076, h0077, h0011]
    · norm_num
  have h0080 : 119 ≤ X 2 := by
    linarith only [h0078, h0004]
  have h0081 : False := by
    apply box_conflict (a := 97) (b := 46) (dp 2 5 (by decide))
    · linarith only [h0080, h0074, h0077, h0011, h0020, h0052, h0059, h0023]
    · linarith only [h0080, h0074, h0077, h0011, h0020, h0052, h0059, h0023]
    · linarith only [h0080, h0074, h0077, h0011, h0020, h0052, h0059, h0023]
    · linarith only [h0080, h0074, h0077, h0011, h0020, h0052, h0059, h0023]
    · norm_num
  exact h0081

private theorem case_312002221 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 0, 2, 2, 2, 1] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (10 : ℝ) ≤ x 5 ∧ x 5 ≤ 12 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 7 := by
    have h := fit 5
    change ((10 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((12 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((7 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 0 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 40 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 100 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0016 : 260 ≤ X 4 := by
    dsimp only [X]
    linarith only [p4.1]
  have h0017 : X 4 ≤ 300 := by
    dsimp only [X]
    linarith only [p4.2.1]
  have h0018 : 60 ≤ Y 4 := by
    dsimp only [Y]
    linarith only [p4.2.2.1]
  have h0019 : Y 4 ≤ 100 := by
    dsimp only [Y]
    linarith only [p4.2.2.2]
  have h0020 : 200 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 240 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 140 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  obtain ⟨h0052, h0059, h0069, h0071, h0072⟩ :=
    cut_312002221_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0018 h0019 h0020 h0021 h0022 h0023
  have h0081 :=
    cut_312002221_02 X Y dp
      h0004 h0005 h0006 h0008 h0011 h0020 h0023 h0052 h0059 h0069 h0071 h0072
  exact h0081

/-- Closed corner boxes for `312 / 002 / 221` force a six-point strip. -/
theorem grid_pattern_312002221 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 0, 2, 2, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312002221 x y fit sep).elim

private theorem cut_312011221_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 100 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    : Y 2 ≤ 74 ∧ X 2 ≤ 150 := by
  have h0048 : 84 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 80) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0034]
    · linarith only [h0036, h0037, h0032, h0033]
    · linarith only [h0036, h0037, h0032, h0033]
    · norm_num
  have h0049 : Y 9 ≤ 216 := by
    linarith only [h0048, h0035]
  have h0050 : 284 ≤ Y 8 := by
    linarith only [h0048, h0038]
  have h0051 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0021, h0036, h0037]
    · linarith only [h0020, h0021, h0036, h0037]
    · norm_num
  have h0052 : Y 5 ≤ 157 := by
    linarith only [h0051, h0049]
  have h0053 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0050, h0035, h0038, h0049]
    · linarith only [h0050, h0035, h0038, h0049]
    · norm_num
  have h0055 : 119 ≤ X 9 := by
    linarith only [h0053, h0032]
  have h0056 : 83 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0052, h0038]
    · linarith only [h0020, h0021, h0055, h0037]
    · linarith only [h0020, h0021, h0055, h0037]
    · norm_num
  have h0057 : Y 5 ≤ 133 := by
    linarith only [h0056, h0049]
  have h0058 : 59 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0022]
    · linarith only [h0008, h0009, h0020, h0021]
    · linarith only [h0008, h0009, h0020, h0021]
    · norm_num
  have h0059 : Y 2 ≤ 74 := by
    linarith only [h0058, h0057]
  have h0060 : 90 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 74) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0059, h0014, h0015]
    · linarith only [h0010, h0059, h0014, h0015]
    · norm_num
  have h0061 : X 2 ≤ 150 := by
    linarith only [h0060, h0013]
  exact ⟨h0059, h0061⟩

private theorem cut_312011221_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0059 : Y 2 ≤ 74)
    (h0061 : X 2 ≤ 150)
    : False := by
  have h0062 : False := by
    apply box_conflict (a := 90) (b := 74) (dp 1 2 (by decide))
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0061, h0010, h0059]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0061, h0010, h0059]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0061, h0010, h0059]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0061, h0010, h0059]
    · norm_num
  exact h0062

private theorem case_312011221 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 2, 2, 1] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (5 : ℝ) ≤ x 5 ∧ x 5 ≤ 10 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((5 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
    have h := fit 8
    change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
    have h := fit 9
    change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((7 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 0 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 40 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 100 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0020 : 100 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 200 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0032 : 60 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 100 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 260 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 300 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0036 : 100 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 140 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 200 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 240 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  obtain ⟨h0059, h0061⟩ :=
    cut_312011221_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023
      h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039
  have h0062 :=
    cut_312011221_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0059 h0061
  exact h0062

/-- Closed corner boxes for `312 / 011 / 221` force a six-point strip. -/
theorem grid_pattern_312011221 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 2, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312011221 x y fit sep).elim

private theorem cut_312011313l_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0048 : X 2 ≤ 150)
    : 74 ≤ Y 2 ∧ 119 ≤ X 2 ∧ 157 ≤ Y 5 ∧ 141 ≤ X 5 ∧ X 9 ≤ 181 := by
  have h0049 : 74 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 90) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0008, h0048]
    · linarith only [h0004, h0005, h0008, h0048]
    · norm_num
  have h0050 : Y 1 ≤ 26 := by
    linarith only [h0049, h0011]
  have h0051 : 74 ≤ Y 2 := by
    linarith only [h0049, h0006]
  have h0052 : 59 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0022]
    · linarith only [h0008, h0048, h0020, h0021]
    · linarith only [h0008, h0048, h0020, h0021]
    · norm_num
  have h0053 : 133 ≤ Y 5 := by
    linarith only [h0052, h0051]
  have h0054 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0050, h0051, h0011]
    · linarith only [h0006, h0050, h0051, h0011]
    · norm_num
  have h0056 : 119 ≤ X 2 := by
    linarith only [h0054, h0004]
  have h0057 : 83 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0053]
    · linarith only [h0056, h0048, h0020, h0021]
    · linarith only [h0056, h0048, h0020, h0021]
    · norm_num
  have h0058 : 157 ≤ Y 5 := by
    linarith only [h0057, h0051]
  have h0059 : 81 < (X 5 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 8)) (b := 83) (dp 8 5 (by decide))
    · linarith only [h0033, h0020]
    · linarith only [h0034, h0035, h0058, h0023]
    · linarith only [h0034, h0035, h0058, h0023]
    · norm_num
  have h0060 : 141 ≤ X 5 := by
    linarith only [h0059, h0032]
  have h0061 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0062 : X 9 ≤ 181 := by
    linarith only [h0061, h0041]
  exact ⟨h0051, h0056, h0058, h0060, h0062⟩

private theorem cut_312011313l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0021 : X 5 ≤ 200)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0036 : 100 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0058 : 157 ≤ Y 5)
    (h0060 : 141 ≤ X 5)
    (h0062 : X 9 ≤ 181)
    : Y 6 ≤ 159 ∧ X 6 ≤ 239 ∧ 261 ≤ X 4 := by
  have h0063 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0064 : 119 ≤ X 9 := by
    linarith only [h0063, h0032]
  have h0065 : 83 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0060, h0021, h0064, h0062]
    · linarith only [h0060, h0021, h0064, h0062]
    · norm_num
  have h0066 : 240 ≤ Y 9 := by
    linarith only [h0065, h0058]
  have h0067 : 99 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 60) (dp 9 10 (by decide))
    · linarith only [h0062, h0040]
    · linarith only [h0066, h0039, h0042, h0043]
    · linarith only [h0066, h0039, h0042, h0043]
    · norm_num
  have h0069 : 218 ≤ X 10 := by
    linarith only [h0067, h0064]
  have h0073 : 82 < (Y 10 - Y 11) := by
    apply directed_gap (s := 20) (v := (X 10 - X 11)) (b := 82) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0042]
    · linarith only [h0044, h0045, h0069, h0041]
    · linarith only [h0044, h0045, h0069, h0041]
    · norm_num
  have h0074 : Y 11 ≤ 218 := by
    linarith only [h0073, h0043]
  have h0076 : 59 < (Y 11 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 11 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0027, h0046]
    · linarith only [h0024, h0025, h0044, h0045]
    · linarith only [h0024, h0025, h0044, h0045]
    · norm_num
  have h0077 : Y 6 ≤ 159 := by
    linarith only [h0076, h0074]
  have h0078 : 61 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 99) (dp 6 4 (by decide))
    · linarith only [h0025, h0016]
    · linarith only [h0026, h0077, h0018, h0019]
    · linarith only [h0026, h0077, h0018, h0019]
    · norm_num
  have h0079 : X 6 ≤ 239 := by
    linarith only [h0078, h0017]
  have h0080 : 261 ≤ X 4 := by
    linarith only [h0078, h0024]
  exact ⟨h0077, h0079, h0080⟩

private theorem cut_312011313l_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0021 : X 5 ≤ 200)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0026 : 100 ≤ Y 6)
    (h0048 : X 2 ≤ 150)
    (h0051 : 74 ≤ Y 2)
    (h0056 : 119 ≤ X 2)
    (h0058 : 157 ≤ Y 5)
    (h0060 : 141 ≤ X 5)
    (h0077 : Y 6 ≤ 159)
    (h0079 : X 6 ≤ 239)
    (h0080 : 261 ≤ X 4)
    : False := by
  have h0096 : 63 < (Y 5 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 5 - X 6)) (b := 98) (by simpa only [add_comm] using dp 6 5 (by decide : (6 : Fin 12) ≠ 5))
    · linarith only [h0077, h0058]
    · linarith only [h0024, h0079, h0060, h0021]
    · linarith only [h0024, h0079, h0060, h0021]
    · norm_num
  have h0097 : Y 6 ≤ 137 := by
    linarith only [h0096, h0023]
  have h0099 : 87 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 77) (dp 6 4 (by decide))
    · linarith only [h0079, h0080]
    · linarith only [h0026, h0097, h0018, h0019]
    · linarith only [h0026, h0097, h0018, h0019]
    · norm_num
  have h0100 : X 6 ≤ 213 := by
    linarith only [h0099, h0017]
  have h0102 : False := by
    apply box_conflict (a := 94) (b := 63) (dp 2 6 (by decide))
    · linarith only [h0056, h0048, h0051, h0011, h0024, h0100, h0026, h0097]
    · linarith only [h0056, h0048, h0051, h0011, h0024, h0100, h0026, h0097]
    · linarith only [h0056, h0048, h0051, h0011, h0024, h0100, h0026, h0097]
    · linarith only [h0056, h0048, h0051, h0011, h0024, h0100, h0026, h0097]
    · norm_num
  exact h0102

private theorem case_312011313l (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : x 2 ≤ ((15 : ℝ) / 2))
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (5 : ℝ) ≤ x 5 ∧ x 5 ≤ 10 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((5 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p11 : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
    have h := fit 11
    change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 0 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 40 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 100 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0016 : 260 ≤ X 4 := by
    dsimp only [X]
    linarith only [p4.1]
  have h0017 : X 4 ≤ 300 := by
    dsimp only [X]
    linarith only [p4.2.1]
  have h0018 : 60 ≤ Y 4 := by
    dsimp only [Y]
    linarith only [p4.2.2.1]
  have h0019 : Y 4 ≤ 100 := by
    dsimp only [Y]
    linarith only [p4.2.2.2]
  have h0020 : 100 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 200 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0024 : 200 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 300 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 100 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0032 : 60 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 100 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 200 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 240 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0036 : 100 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 200 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 200 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 300 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0040 : 200 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 240 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 260 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 300 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0044 : 260 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 300 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 200 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 240 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0051, h0056, h0058, h0060, h0062⟩ :=
    cut_312011313l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0032
      h0033 h0034 h0035 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0048
  obtain ⟨h0077, h0079, h0080⟩ :=
    cut_312011313l_02 X Y dp
      h0016 h0017 h0018 h0019 h0021 h0023 h0024 h0025 h0026 h0027 h0032 h0033
      h0034 h0035 h0036 h0038 h0039 h0040 h0041 h0042 h0043 h0044 h0045 h0046
      h0047 h0058 h0060 h0062
  have h0102 :=
    cut_312011313l_03 X Y dp
      h0011 h0017 h0018 h0019 h0021 h0023 h0024 h0026 h0048 h0051 h0056 h0058
      h0060 h0077 h0079 h0080
  exact h0102

private theorem cut_312011313r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : 141 ≤ X 5 ∧ 179 ≤ Y 5 := by
  have h0049 : 74 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 90) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0048, h0009]
    · linarith only [h0012, h0013, h0048, h0009]
    · norm_num
  have h0050 : Y 3 ≤ 26 := by
    linarith only [h0049, h0011]
  have h0051 : 74 ≤ Y 2 := by
    linarith only [h0049, h0014]
  have h0052 : 59 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0022]
    · linarith only [h0048, h0009, h0020, h0021]
    · linarith only [h0048, h0009, h0020, h0021]
    · norm_num
  have h0053 : 133 ≤ Y 5 := by
    linarith only [h0052, h0051]
  have h0054 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0051, h0011, h0014, h0050]
    · linarith only [h0051, h0011, h0014, h0050]
    · norm_num
  have h0055 : X 2 ≤ 181 := by
    linarith only [h0054, h0013]
  have h0057 : 83 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0053]
    · linarith only [h0048, h0055, h0020, h0021]
    · linarith only [h0048, h0055, h0020, h0021]
    · norm_num
  have h0058 : 157 ≤ Y 5 := by
    linarith only [h0057, h0051]
  have h0059 : 81 < (X 5 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 8)) (b := 83) (dp 8 5 (by decide))
    · linarith only [h0033, h0020]
    · linarith only [h0034, h0035, h0058, h0023]
    · linarith only [h0034, h0035, h0058, h0023]
    · norm_num
  have h0060 : 141 ≤ X 5 := by
    linarith only [h0059, h0032]
  have h0061 : 105 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 50) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0058]
    · linarith only [h0048, h0055, h0060, h0021]
    · linarith only [h0048, h0055, h0060, h0021]
    · norm_num
  have h0063 : 179 ≤ Y 5 := by
    linarith only [h0061, h0051]
  exact ⟨h0060, h0063⟩

private theorem cut_312011313r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0021 : X 5 ≤ 200)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0060 : 141 ≤ X 5)
    (h0063 : 179 ≤ Y 5)
    : False := by
  have h0064 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0060, h0021, h0036, h0037]
    · linarith only [h0060, h0021, h0036, h0037]
    · norm_num
  have h0065 : 238 ≤ Y 9 := by
    linarith only [h0064, h0063]
  have h0066 : 98 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 62) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0065, h0039, h0042, h0043]
    · linarith only [h0065, h0039, h0042, h0043]
    · norm_num
  have h0067 : X 9 ≤ 142 := by
    linarith only [h0066, h0041]
  have h0068 : 82 < (Y 9 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 9 - X 8)) (b := 82) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0035, h0065]
    · linarith only [h0032, h0033, h0036, h0067]
    · linarith only [h0032, h0033, h0036, h0067]
    · norm_num
  have h0069 : Y 8 ≤ 218 := by
    linarith only [h0068, h0039]
  have h0071 : 109 < (X 5 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 8)) (b := 39) (dp 8 5 (by decide))
    · linarith only [h0033, h0060]
    · linarith only [h0034, h0069, h0063, h0023]
    · linarith only [h0034, h0069, h0063, h0023]
    · norm_num
  have h0073 : 169 ≤ X 5 := by
    linarith only [h0071, h0032]
  have h0074 : 59 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 100) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0063, h0023, h0026, h0027]
    · linarith only [h0063, h0023, h0026, h0027]
    · norm_num
  have h0075 : 228 ≤ X 6 := by
    linarith only [h0074, h0073]
  have h0076 : 91 < (Y 11 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 11 - X 6)) (b := 72) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0027, h0046]
    · linarith only [h0075, h0025, h0044, h0045]
    · linarith only [h0075, h0025, h0044, h0045]
    · norm_num
  have h0077 : Y 6 ≤ 149 := by
    linarith only [h0076, h0047]
  have h0078 : False := by
    apply box_conflict (a := 72) (b := 89) (dp 4 6 (by decide))
    · linarith only [h0016, h0017, h0018, h0019, h0075, h0025, h0026, h0077]
    · linarith only [h0016, h0017, h0018, h0019, h0075, h0025, h0026, h0077]
    · linarith only [h0016, h0017, h0018, h0019, h0075, h0025, h0026, h0077]
    · linarith only [h0016, h0017, h0018, h0019, h0075, h0025, h0026, h0077]
    · norm_num
  exact h0078

private theorem case_312011313r (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : ((15 : ℝ) / 2) ≤ x 2)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (5 : ℝ) ≤ x 5 ∧ x 5 ≤ 10 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((5 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p11 : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
    have h := fit 11
    change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0016 : 260 ≤ X 4 := by
    dsimp only [X]
    linarith only [p4.1]
  have h0017 : X 4 ≤ 300 := by
    dsimp only [X]
    linarith only [p4.2.1]
  have h0018 : 60 ≤ Y 4 := by
    dsimp only [Y]
    linarith only [p4.2.2.1]
  have h0019 : Y 4 ≤ 100 := by
    dsimp only [Y]
    linarith only [p4.2.2.2]
  have h0020 : 100 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 200 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0024 : 200 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 300 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 100 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0032 : 60 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 100 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 200 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 240 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0036 : 100 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 200 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 200 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 300 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0040 : 200 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 240 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 260 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 300 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0044 : 260 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 300 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 200 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 240 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0060, h0063⟩ :=
    cut_312011313r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032
      h0033 h0034 h0035 h0048
  have h0078 :=
    cut_312011313r_02 X Y dp
      h0016 h0017 h0018 h0019 h0021 h0023 h0024 h0025 h0026 h0027 h0032 h0033
      h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0044 h0045
      h0046 h0047 h0060 h0063
  exact h0078

/-- Closed corner boxes for `312 / 011 / 313` force a six-point strip. -/
theorem grid_pattern_312011313 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_312011313l x y fit sep h0).elim
  · exact (case_312011313r x y fit sep h0).elim

private theorem cut_312012211_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 240)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    : X 6 ≤ 216 ∧ 119 ≤ Y 6 ∧ X 5 ≤ 133 ∧ X 3 ≤ 217 ∧ 59 < (X 3 - X 2) := by
  have h0048 : 84 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 80) (dp 6 4 (by decide))
    · linarith only [h0025, h0016]
    · linarith only [h0026, h0027, h0018, h0019]
    · linarith only [h0026, h0027, h0018, h0019]
    · norm_num
  have h0049 : X 6 ≤ 216 := by
    linarith only [h0048, h0017]
  have h0050 : 284 ≤ X 4 := by
    linarith only [h0048, h0024]
  have h0051 : 59 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 100) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0022, h0023, h0026, h0027]
    · linarith only [h0022, h0023, h0026, h0027]
    · norm_num
  have h0052 : X 5 ≤ 157 := by
    linarith only [h0051, h0049]
  have h0053 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0050, h0017, h0024, h0049]
    · linarith only [h0050, h0017, h0024, h0049]
    · norm_num
  have h0054 : Y 4 ≤ 81 := by
    linarith only [h0053, h0027]
  have h0055 : 119 ≤ Y 6 := by
    linarith only [h0053, h0018]
  have h0056 : 83 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 81) (dp 5 6 (by decide))
    · linarith only [h0052, h0024]
    · linarith only [h0022, h0023, h0055, h0027]
    · linarith only [h0022, h0023, h0055, h0027]
    · norm_num
  have h0057 : X 5 ≤ 133 := by
    linarith only [h0056, h0049]
  have h0060 : 83 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 81) (dp 3 4 (by decide))
    · linarith only [h0013, h0050]
    · linarith only [h0014, h0015, h0018, h0054]
    · linarith only [h0014, h0015, h0018, h0054]
    · norm_num
  have h0061 : X 3 ≤ 217 := by
    linarith only [h0060, h0017]
  have h0062 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  exact ⟨h0049, h0055, h0057, h0061, h0062⟩

private theorem cut_312012211_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0020 : 100 ≤ X 5)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0027 : Y 6 ≤ 140)
    (h0049 : X 6 ≤ 216)
    (h0055 : 119 ≤ Y 6)
    (h0057 : X 5 ≤ 133)
    (h0061 : X 3 ≤ 217)
    (h0062 : 59 < (X 3 - X 2))
    : False := by
  have h0063 : X 2 ≤ 158 := by
    linarith only [h0062, h0061]
  have h0064 : 63 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 98) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0008, h0063]
    · linarith only [h0004, h0005, h0008, h0063]
    · norm_num
  have h0065 : Y 1 ≤ 37 := by
    linarith only [h0064, h0011]
  have h0066 : 63 ≤ Y 2 := by
    linarith only [h0064, h0006]
  have h0067 : 101 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 58) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0022]
    · linarith only [h0008, h0063, h0020, h0057]
    · linarith only [h0008, h0063, h0020, h0057]
    · norm_num
  have h0068 : Y 2 ≤ 99 := by
    linarith only [h0067, h0023]
  have h0069 : 164 ≤ Y 5 := by
    linarith only [h0067, h0066]
  have h0070 : 87 < (X 6 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 2)) (b := 77) (dp 2 6 (by decide))
    · linarith only [h0063, h0024]
    · linarith only [h0066, h0068, h0055, h0027]
    · linarith only [h0066, h0068, h0055, h0027]
    · norm_num
  have h0071 : X 2 ≤ 129 := by
    linarith only [h0070, h0049]
  have h0072 : 94 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 69) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0065, h0066]
    · linarith only [h0004, h0005, h0008, h0071]
    · linarith only [h0004, h0005, h0008, h0071]
    · norm_num
  have h0074 : 94 ≤ Y 2 := by
    linarith only [h0072, h0006]
  have h0075 : False := by
    apply box_conflict (a := 33) (b := 106) (dp 2 5 (by decide))
    · linarith only [h0008, h0071, h0074, h0068, h0020, h0057, h0069, h0023]
    · linarith only [h0008, h0071, h0074, h0068, h0020, h0057, h0069, h0023]
    · linarith only [h0008, h0071, h0074, h0068, h0020, h0057, h0069, h0023]
    · linarith only [h0008, h0071, h0074, h0068, h0020, h0057, h0069, h0023]
    · norm_num
  exact h0075

private theorem case_312012211 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 2, 2, 1, 1] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (5 : ℝ) ≤ x 5 ∧ x 5 ≤ 10 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((5 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 12 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7 := by
    have h := fit 6
    change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((12 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((7 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 0 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 40 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 100 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0016 : 260 ≤ X 4 := by
    dsimp only [X]
    linarith only [p4.1]
  have h0017 : X 4 ≤ 300 := by
    dsimp only [X]
    linarith only [p4.2.1]
  have h0018 : 60 ≤ Y 4 := by
    dsimp only [Y]
    linarith only [p4.2.2.1]
  have h0019 : Y 4 ≤ 100 := by
    dsimp only [Y]
    linarith only [p4.2.2.2]
  have h0020 : 100 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 200 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0024 : 200 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 240 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 100 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 140 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  obtain ⟨h0049, h0055, h0057, h0061, h0062⟩ :=
    cut_312012211_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0021
      h0022 h0023 h0024 h0025 h0026 h0027
  have h0075 :=
    cut_312012211_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0022 h0023 h0024 h0027
      h0049 h0055 h0057 h0061 h0062
  exact h0075

/-- Closed corner boxes for `312 / 012 / 211` force a six-point strip. -/
theorem grid_pattern_312012211 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 2, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312012211 x y fit sep).elim

private theorem cut_312020313_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0024 : 160 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 240)
    : 119 ≤ X 9 ∧ X 9 ≤ 139 ∧ 220 ≤ X 10 ∧ Y 8 ≤ 215 ∧ 285 ≤ Y 9 ∧ 84 < (Y 10 - Y 11) := by
  have h0048 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0049 : X 9 ≤ 181 := by
    linarith only [h0048, h0041]
  have h0050 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0051 : 119 ≤ X 9 := by
    linarith only [h0050, h0032]
  have h0052 : 83 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 81) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0025, h0051, h0049]
    · linarith only [h0024, h0025, h0051, h0049]
    · norm_num
  have h0053 : 243 ≤ Y 9 := by
    linarith only [h0052, h0026]
  have h0054 : 101 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 57) (dp 9 10 (by decide))
    · linarith only [h0049, h0040]
    · linarith only [h0053, h0039, h0042, h0043]
    · linarith only [h0053, h0039, h0042, h0043]
    · norm_num
  have h0055 : X 9 ≤ 139 := by
    linarith only [h0054, h0041]
  have h0056 : 220 ≤ X 10 := by
    linarith only [h0054, h0051]
  have h0057 : 85 < (Y 9 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 9 - X 8)) (b := 79) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0035, h0053]
    · linarith only [h0032, h0033, h0051, h0055]
    · linarith only [h0032, h0033, h0051, h0055]
    · norm_num
  have h0058 : Y 8 ≤ 215 := by
    linarith only [h0057, h0039]
  have h0059 : 285 ≤ Y 9 := by
    linarith only [h0057, h0034]
  have h0060 : 84 < (Y 10 - Y 11) := by
    apply directed_gap (s := 20) (v := (X 10 - X 11)) (b := 80) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0042]
    · linarith only [h0044, h0045, h0056, h0041]
    · linarith only [h0044, h0045, h0056, h0041]
    · norm_num
  exact ⟨h0051, h0055, h0056, h0058, h0059, h0060⟩

private theorem cut_312020313_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 100 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 140)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 140)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0030 : 260 ≤ Y 7)
    (h0031 : Y 7 ≤ 300)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0043 : Y 10 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0051 : 119 ≤ X 9)
    (h0055 : X 9 ≤ 139)
    (h0056 : 220 ≤ X 10)
    (h0058 : Y 8 ≤ 215)
    (h0059 : 285 ≤ Y 9)
    (h0060 : 84 < (Y 10 - Y 11))
    : Y 2 ≤ 61 ∧ X 2 ≤ 141 := by
  have h0062 : 284 ≤ Y 10 := by
    linarith only [h0060, h0046]
  have h0063 : 115 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 16) (dp 9 10 (by decide))
    · linarith only [h0055, h0056]
    · linarith only [h0059, h0039, h0062, h0043]
    · linarith only [h0059, h0039, h0062, h0043]
    · norm_num
  have h0064 : X 9 ≤ 125 := by
    linarith only [h0063, h0041]
  have h0066 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0051]
    · linarith only [h0034, h0058, h0059, h0039]
    · linarith only [h0034, h0058, h0059, h0039]
    · norm_num
  have h0067 : X 8 ≤ 66 := by
    linarith only [h0066, h0064]
  have h0068 : 96 < (Y 7 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 7 - X 8)) (b := 66) (by simpa only [add_comm] using dp 8 7 (by decide : (8 : Fin 12) ≠ 7))
    · linarith only [h0058, h0030]
    · linarith only [h0032, h0067, h0028, h0029]
    · linarith only [h0032, h0067, h0028, h0029]
    · norm_num
  have h0069 : Y 8 ≤ 204 := by
    linarith only [h0068, h0031]
  have h0078 : 84 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 80) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0067]
    · linarith only [h0020, h0021, h0032, h0067]
    · norm_num
  have h0079 : Y 5 ≤ 120 := by
    linarith only [h0078, h0069]
  have h0080 : 59 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0022]
    · linarith only [h0008, h0009, h0020, h0021]
    · linarith only [h0008, h0009, h0020, h0021]
    · norm_num
  have h0081 : Y 2 ≤ 61 := by
    linarith only [h0080, h0079]
  have h0082 : 99 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 61) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0081, h0014, h0015]
    · linarith only [h0010, h0081, h0014, h0015]
    · norm_num
  have h0083 : X 2 ≤ 141 := by
    linarith only [h0082, h0013]
  exact ⟨h0081, h0083⟩

private theorem cut_312020313_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0081 : Y 2 ≤ 61)
    (h0083 : X 2 ≤ 141)
    : False := by
  have h0084 : False := by
    apply box_conflict (a := 81) (b := 61) (dp 1 2 (by decide))
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0083, h0010, h0081]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0083, h0010, h0081]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0083, h0010, h0081]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0083, h0010, h0081]
    · norm_num
  exact h0084

private theorem case_312020313 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 2, 0, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (5 : ℝ) ≤ x 5 ∧ x 5 ≤ 7 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 7 := by
    have h := fit 5
    change ((5 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((7 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((7 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (8 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((8 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (13 : ℝ) ≤ y 7 ∧ y 7 ≤ 15 := by
    have h := fit 7
    change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p11 : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
    have h := fit 11
    change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 0 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 40 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 100 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0020 : 100 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 140 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 140 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0024 : 160 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 200 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 160 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0028 : 0 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 40 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 260 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 300 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
  have h0032 : 60 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 100 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 200 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 240 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0036 : 100 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 200 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 200 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 300 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0040 : 200 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 240 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 260 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 300 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0044 : 260 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 300 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 200 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 240 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  obtain ⟨h0051, h0055, h0056, h0058, h0059, h0060⟩ :=
    cut_312020313_01 X Y dp
      h0024 h0025 h0026 h0027 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043 h0044 h0045 h0047
  obtain ⟨h0081, h0083⟩ :=
    cut_312020313_02 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023
      h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0039 h0041 h0043 h0046 h0051
      h0055 h0056 h0058 h0059 h0060
  have h0084 :=
    cut_312020313_03 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0081 h0083
  exact h0084

/-- Closed corner boxes for `312 / 020 / 313` force a six-point strip. -/
theorem grid_pattern_312020313 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 2, 0, 3, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312020313 x y fit sep).elim

private theorem cut_312021303_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 160 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    : False := by
  have h0048 : 59 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0046]
    · linarith only [h0028, h0029, h0044, h0045]
    · linarith only [h0028, h0029, h0044, h0045]
    · norm_num
  have h0049 : Y 7 ≤ 181 := by
    linarith only [h0048, h0047]
  have h0050 : 59 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 100) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0030, h0049]
    · linarith only [h0026, h0027, h0030, h0049]
    · norm_num
  have h0051 : 219 ≤ X 7 := by
    linarith only [h0050, h0024]
  have h0052 : 83 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 81) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0051, h0029]
    · linarith only [h0016, h0017, h0051, h0029]
    · norm_num
  have h0054 : 143 ≤ Y 7 := by
    linarith only [h0052, h0018]
  have h0055 : 64 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 97) (dp 7 11 (by decide))
    · linarith only [h0029, h0044]
    · linarith only [h0054, h0049, h0046, h0047]
    · linarith only [h0054, h0049, h0046, h0047]
    · norm_num
  have h0056 : X 7 ≤ 236 := by
    linarith only [h0055, h0045]
  have h0058 : False := by
    apply box_conflict (a := 76) (b := 57) (dp 6 7 (by decide))
    · linarith only [h0024, h0025, h0026, h0027, h0051, h0056, h0054, h0049]
    · linarith only [h0024, h0025, h0026, h0027, h0051, h0056, h0054, h0049]
    · linarith only [h0024, h0025, h0026, h0027, h0051, h0056, h0054, h0049]
    · linarith only [h0024, h0025, h0026, h0027, h0051, h0056, h0054, h0049]
    · norm_num
  exact h0058

private theorem case_312021303 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 2, 1, 3, 0, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (8 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((8 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p11 : (13 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 12 := by
    have h := fit 11
    change ((13 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0016 : 260 ≤ X 4 := by
    dsimp only [X]
    linarith only [p4.1]
  have h0017 : X 4 ≤ 300 := by
    dsimp only [X]
    linarith only [p4.2.1]
  have h0018 : 60 ≤ Y 4 := by
    dsimp only [Y]
    linarith only [p4.2.2.1]
  have h0019 : Y 4 ≤ 100 := by
    dsimp only [Y]
    linarith only [p4.2.2.2]
  have h0024 : 160 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 200 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 160 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0028 : 200 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 300 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 100 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 200 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
  have h0044 : 260 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 300 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 200 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 240 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  have h0058 :=
    cut_312021303_01 X Y dp
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031
      h0044 h0045 h0046 h0047
  exact h0058

/-- Closed corner boxes for `312 / 021 / 303` force a six-point strip. -/
theorem grid_pattern_312021303 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 2, 1, 3, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312021303 x y fit sep).elim

private theorem cut_312101312l_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : 74 ≤ Y 2 ∧ 119 ≤ X 2 ∧ Y 5 ≤ 181 ∧ 119 ≤ Y 5 ∧ 72 ≤ Y 0 ∧ 41 < (X 5 - X 0) := by
  have h0049 : 74 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 90) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0008, h0048]
    · linarith only [h0004, h0005, h0008, h0048]
    · norm_num
  have h0050 : Y 1 ≤ 26 := by
    linarith only [h0049, h0011]
  have h0051 : 74 ≤ Y 2 := by
    linarith only [h0049, h0006]
  have h0052 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0050, h0051, h0011]
    · linarith only [h0006, h0050, h0051, h0011]
    · norm_num
  have h0053 : X 1 ≤ 91 := by
    linarith only [h0052, h0048]
  have h0054 : 119 ≤ X 2 := by
    linarith only [h0052, h0004]
  have h0061 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0033]
    · linarith only [h0020, h0021, h0032, h0033]
    · norm_num
  have h0062 : Y 5 ≤ 181 := by
    linarith only [h0061, h0035]
  have h0065 : 59 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 100) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0022]
    · linarith only [h0000, h0001, h0020, h0021]
    · linarith only [h0000, h0001, h0020, h0021]
    · norm_num
  have h0066 : 119 ≤ Y 5 := by
    linarith only [h0065, h0002]
  have h0067 : 72 < (Y 0 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 0 - X 1)) (b := 91) (by simpa only [add_comm] using dp 1 0 (by decide : (1 : Fin 12) ≠ 0))
    · linarith only [h0050, h0002]
    · linarith only [h0004, h0053, h0000, h0001]
    · linarith only [h0004, h0053, h0000, h0001]
    · norm_num
  have h0068 : 72 ≤ Y 0 := by
    linarith only [h0067, h0006]
  have h0069 : 41 < (X 5 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 0)) (b := 109) (dp 0 5 (by decide))
    · linarith only [h0001, h0020]
    · linarith only [h0068, h0003, h0066, h0062]
    · linarith only [h0068, h0003, h0066, h0062]
    · norm_num
  exact ⟨h0051, h0054, h0062, h0066, h0068, h0069⟩

private theorem cut_312101312l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0003 : Y 0 ≤ 100)
    (h0011 : Y 2 ≤ 100)
    (h0021 : X 5 ≤ 100)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0051 : 74 ≤ Y 2)
    (h0054 : 119 ≤ X 2)
    (h0062 : Y 5 ≤ 181)
    (h0066 : 119 ≤ Y 5)
    (h0068 : 72 ≤ Y 0)
    (h0069 : 41 < (X 5 - X 0))
    : False := by
  have h0070 : 41 ≤ X 5 := by
    linarith only [h0069, h0000]
  have h0071 : 100 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 59) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0062, h0034]
    · linarith only [h0070, h0021, h0032, h0033]
    · linarith only [h0070, h0021, h0032, h0033]
    · norm_num
  have h0072 : Y 5 ≤ 140 := by
    linarith only [h0071, h0035]
  have h0074 : 94 < (X 5 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 0)) (b := 68) (dp 0 5 (by decide))
    · linarith only [h0001, h0070]
    · linarith only [h0068, h0003, h0066, h0072]
    · linarith only [h0068, h0003, h0066, h0072]
    · norm_num
  have h0076 : 94 ≤ X 5 := by
    linarith only [h0074, h0000]
  have h0077 : False := by
    apply box_conflict (a := 56) (b := 66) (dp 2 5 (by decide))
    · linarith only [h0054, h0048, h0051, h0011, h0076, h0021, h0066, h0072]
    · linarith only [h0054, h0048, h0051, h0011, h0076, h0021, h0066, h0072]
    · linarith only [h0054, h0048, h0051, h0011, h0076, h0021, h0066, h0072]
    · linarith only [h0054, h0048, h0051, h0011, h0076, h0021, h0066, h0072]
    · norm_num
  exact h0077

private theorem case_312101312l (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
    (outside0 : x 2 ≤ ((15 : ℝ) / 2))
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p0 : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (3 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
    have h := fit 0
    change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ 2 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0000 : 0 ≤ X 0 := by
    dsimp only [X]
    linarith only [p0.1]
  have h0001 : X 0 ≤ 40 := by
    dsimp only [X]
    linarith only [p0.2.1]
  have h0002 : 60 ≤ Y 0 := by
    dsimp only [Y]
    linarith only [p0.2.2.1]
  have h0003 : Y 0 ≤ 100 := by
    dsimp only [Y]
    linarith only [p0.2.2.2]
  have h0004 : 60 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 100 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 0 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 40 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 100 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0020 : 0 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 100 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 100 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0032 : 60 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 100 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 200 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 240 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0051, h0054, h0062, h0066, h0068, h0069⟩ :=
    cut_312101312l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020
      h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0048
  have h0077 :=
    cut_312101312l_02 X Y dp
      h0000 h0001 h0003 h0011 h0021 h0032 h0033 h0034 h0035 h0048 h0051 h0054
      h0062 h0066 h0068 h0069
  exact h0077

private theorem cut_312101312r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : 74 ≤ Y 2 ∧ X 2 ≤ 181 ∧ Y 6 ≤ 181 ∧ 119 ≤ Y 6 ∧ 72 ≤ Y 4 ∧ 41 < (X 4 - X 6) := by
  have h0049 : 74 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 90) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0048, h0009]
    · linarith only [h0012, h0013, h0048, h0009]
    · norm_num
  have h0050 : Y 3 ≤ 26 := by
    linarith only [h0049, h0011]
  have h0051 : 74 ≤ Y 2 := by
    linarith only [h0049, h0014]
  have h0052 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0051, h0011, h0014, h0050]
    · linarith only [h0051, h0011, h0014, h0050]
    · norm_num
  have h0053 : X 2 ≤ 181 := by
    linarith only [h0052, h0013]
  have h0054 : 209 ≤ X 3 := by
    linarith only [h0052, h0048]
  have h0059 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0024, h0025, h0040, h0041]
    · linarith only [h0024, h0025, h0040, h0041]
    · norm_num
  have h0060 : Y 6 ≤ 181 := by
    linarith only [h0059, h0043]
  have h0063 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0016, h0017, h0024, h0025]
    · linarith only [h0016, h0017, h0024, h0025]
    · norm_num
  have h0064 : 119 ≤ Y 6 := by
    linarith only [h0063, h0018]
  have h0067 : 72 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0050, h0018]
    · linarith only [h0054, h0013, h0016, h0017]
    · linarith only [h0054, h0013, h0016, h0017]
    · norm_num
  have h0068 : 72 ≤ Y 4 := by
    linarith only [h0067, h0014]
  have h0069 : 41 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 109) (dp 6 4 (by decide))
    · linarith only [h0025, h0016]
    · linarith only [h0064, h0060, h0068, h0019]
    · linarith only [h0064, h0060, h0068, h0019]
    · norm_num
  exact ⟨h0051, h0053, h0060, h0064, h0068, h0069⟩

private theorem cut_312101312r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    (h0051 : 74 ≤ Y 2)
    (h0053 : X 2 ≤ 181)
    (h0060 : Y 6 ≤ 181)
    (h0064 : 119 ≤ Y 6)
    (h0068 : 72 ≤ Y 4)
    (h0069 : 41 < (X 4 - X 6))
    : False := by
  have h0070 : X 6 ≤ 259 := by
    linarith only [h0069, h0017]
  have h0071 : 100 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 59) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0060, h0042]
    · linarith only [h0024, h0070, h0040, h0041]
    · linarith only [h0024, h0070, h0040, h0041]
    · norm_num
  have h0072 : Y 6 ≤ 140 := by
    linarith only [h0071, h0043]
  have h0074 : 94 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 68) (dp 6 4 (by decide))
    · linarith only [h0070, h0016]
    · linarith only [h0064, h0072, h0068, h0019]
    · linarith only [h0064, h0072, h0068, h0019]
    · norm_num
  have h0075 : X 6 ≤ 206 := by
    linarith only [h0074, h0017]
  have h0077 : False := by
    apply box_conflict (a := 56) (b := 66) (dp 2 6 (by decide))
    · linarith only [h0048, h0053, h0051, h0011, h0024, h0075, h0064, h0072]
    · linarith only [h0048, h0053, h0051, h0011, h0024, h0075, h0064, h0072]
    · linarith only [h0048, h0053, h0051, h0011, h0024, h0075, h0064, h0072]
    · linarith only [h0048, h0053, h0051, h0011, h0024, h0075, h0064, h0072]
    · norm_num
  exact h0077

private theorem case_312101312r (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
    (outside0 : ((15 : ℝ) / 2) ≤ x 2)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p2 : (5 : ℝ) ≤ x 2 ∧ x 2 ≤ 10 ∧ (0 : ℝ) ≤ y 2 ∧ y 2 ≤ 5 := by
    have h := fit 2
    change ((5 : ℕ) : ℝ) ≤ x 2 ∧ x 2 ≤ ((10 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 2 ∧ y 2 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (0 : ℝ) ≤ y 3 ∧ y 3 ≤ 2 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((2 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0009 : X 2 ≤ 200 := by
    dsimp only [X]
    linarith only [p2.2.1]
  have h0010 : 0 ≤ Y 2 := by
    dsimp only [Y]
    linarith only [p2.2.2.1]
  have h0011 : Y 2 ≤ 100 := by
    dsimp only [Y]
    linarith only [p2.2.2.2]
  have h0012 : 200 ≤ X 3 := by
    dsimp only [X]
    linarith only [p3.1]
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 0 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 40 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0016 : 260 ≤ X 4 := by
    dsimp only [X]
    linarith only [p4.1]
  have h0017 : X 4 ≤ 300 := by
    dsimp only [X]
    linarith only [p4.2.1]
  have h0018 : 60 ≤ Y 4 := by
    dsimp only [Y]
    linarith only [p4.2.2.1]
  have h0019 : Y 4 ≤ 100 := by
    dsimp only [Y]
    linarith only [p4.2.2.2]
  have h0024 : 200 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 300 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 100 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0040 : 200 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 240 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 240 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0051, h0053, h0060, h0064, h0068, h0069⟩ :=
    cut_312101312r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0024
      h0025 h0026 h0027 h0040 h0041 h0042 h0043 h0048
  have h0077 :=
    cut_312101312r_02 X Y dp
      h0011 h0016 h0017 h0019 h0024 h0040 h0041 h0042 h0043 h0048 h0051 h0053
      h0060 h0064 h0068 h0069
  exact h0077

/-- Closed corner boxes for `312 / 101 / 312` force a six-point strip. -/
theorem grid_pattern_312101312 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_312101312l x y fit sep h0).elim
  · exact (case_312101312r x y fit sep h0).elim

def gridPatterns08 : List Pattern := [
  ![1, 2, 2, 1, 1, 1, 3, 0, 2],
  ![1, 2, 2, 3, 0, 1, 3, 0, 3],
  ![1, 2, 2, 3, 1, 0, 1, 1, 2],
  ![1, 3, 3, 1, 1, 1, 3, 0, 3],
  ![1, 3, 3, 2, 1, 0, 1, 1, 3],
  ![2, 1, 2, 0, 0, 2, 2, 2, 1],
  ![2, 1, 2, 0, 1, 1, 3, 1, 3],
  ![2, 1, 2, 1, 1, 0, 3, 1, 3],
  ![2, 1, 2, 1, 3, 0, 2, 0, 2],
  ![2, 1, 2, 2, 1, 0, 1, 1, 3],
  ![2, 1, 3, 1, 0, 1, 2, 1, 3],
  ![3, 1, 2, 0, 0, 2, 2, 2, 1],
  ![3, 1, 2, 0, 1, 1, 2, 2, 1],
  ![3, 1, 2, 0, 1, 1, 3, 1, 3],
  ![3, 1, 2, 0, 1, 2, 2, 1, 1],
  ![3, 1, 2, 0, 2, 0, 3, 1, 3],
  ![3, 1, 2, 0, 2, 1, 3, 0, 3],
  ![3, 1, 2, 1, 0, 1, 3, 1, 2]
]

theorem gridPatterns08_forces_strip {p : Pattern} (hp : p ∈ gridPatterns08)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  simp only [gridPatterns08, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_pattern_122111302 x y fit sep
  · exact grid_pattern_122301303 x y fit sep
  · exact grid_pattern_122310112 x y fit sep
  · exact grid_pattern_133111303 x y fit sep
  · exact grid_pattern_133210113 x y fit sep
  · exact grid_pattern_212002221 x y fit sep
  · exact grid_pattern_212011313 x y fit sep
  · exact grid_pattern_212110313 x y fit sep
  · exact grid_pattern_212130202 x y fit sep
  · exact grid_pattern_212210113 x y fit sep
  · exact grid_pattern_213101213 x y fit sep
  · exact grid_pattern_312002221 x y fit sep
  · exact grid_pattern_312011221 x y fit sep
  · exact grid_pattern_312011313 x y fit sep
  · exact grid_pattern_312012211 x y fit sep
  · exact grid_pattern_312020313 x y fit sep
  · exact grid_pattern_312021303 x y fit sep
  · exact grid_pattern_312101312 x y fit sep

end PackingResearch.Twelve.BottomGrid

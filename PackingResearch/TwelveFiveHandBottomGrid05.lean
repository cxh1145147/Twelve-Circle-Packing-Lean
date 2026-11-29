import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

private theorem cut_122201112_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 60 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : 83 ≤ Y 4 ∧ X 10 ≤ 237 ∧ 263 ≤ X 7 ∧ 109 < (Y 7 - Y 4) := by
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
  have h0051 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0050, h0011, h0014, h0049]
    · linarith only [h0050, h0011, h0014, h0049]
    · norm_num
  have h0053 : 219 ≤ X 3 := by
    linarith only [h0051, h0008]
  have h0054 : 83 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0049, h0018]
    · linarith only [h0053, h0013, h0016, h0017]
    · linarith only [h0053, h0013, h0016, h0017]
    · norm_num
  have h0055 : 83 ≤ Y 4 := by
    linarith only [h0054, h0014]
  have h0056 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0057 : 142 ≤ Y 7 := by
    linarith only [h0056, h0055]
  have h0058 : 63 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 98) (dp 10 7 (by decide))
    · linarith only [h0041, h0028]
    · linarith only [h0042, h0043, h0057, h0031]
    · linarith only [h0042, h0043, h0057, h0031]
    · norm_num
  have h0059 : X 10 ≤ 237 := by
    linarith only [h0058, h0029]
  have h0060 : 263 ≤ X 7 := by
    linarith only [h0058, h0040]
  have h0061 : 109 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 40) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0057]
    · linarith only [h0016, h0017, h0060, h0029]
    · linarith only [h0016, h0017, h0060, h0029]
    · norm_num
  exact ⟨h0055, h0059, h0060, h0061⟩

private theorem cut_122201112_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0055 : 83 ≤ Y 4)
    (h0059 : X 10 ≤ 237)
    (h0060 : 263 ≤ X 7)
    (h0061 : 109 < (Y 7 - Y 4))
    : False := by
  have h0063 : 192 ≤ Y 7 := by
    linarith only [h0061, h0055]
  have h0064 : False := by
    apply box_conflict (a := 100) (b := 48) (dp 7 10 (by decide))
    · linarith only [h0060, h0029, h0063, h0031, h0040, h0059, h0042, h0043]
    · linarith only [h0060, h0029, h0063, h0031, h0040, h0059, h0042, h0043]
    · linarith only [h0060, h0029, h0063, h0031, h0040, h0059, h0042, h0043]
    · linarith only [h0060, h0029, h0063, h0031, h0040, h0059, h0042, h0043]
    · norm_num
  exact h0064

private theorem case_122201112 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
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
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 240 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  obtain ⟨h0055, h0059, h0060, h0061⟩ :=
    cut_122201112_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0028 h0029 h0030 h0031 h0040 h0041 h0042 h0043
  have h0064 :=
    cut_122201112_02 X Y dp
      h0029 h0031 h0040 h0042 h0043 h0055 h0059 h0060 h0061
  exact h0064

/-- Closed corner boxes for `122 / 201 / 112` force a six-point strip. -/
theorem grid_pattern_122201112 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122201112 x y fit sep).elim

private theorem cut_122201211_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 60 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0024 : 60 ≤ X 6)
    (h0025 : X 6 ≤ 100)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0036 : 60 ≤ X 9)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    : X 8 ≤ 16 ∧ 84 ≤ X 6 ∧ Y 3 ≤ 16 ∧ 84 ≤ Y 2 ∧ Y 6 ≤ 181 ∧ 219 ≤ Y 8 ∧ X 2 ≤ 181 ∧ 219 ≤ X 3 ∧ 83 < (X 9 - X 8) := by
  have h0048 : 84 < (X 6 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 8)) (b := 80) (dp 8 6 (by decide))
    · linarith only [h0033, h0024]
    · linarith only [h0034, h0035, h0026, h0027]
    · linarith only [h0034, h0035, h0026, h0027]
    · norm_num
  have h0049 : X 8 ≤ 16 := by
    linarith only [h0048, h0025]
  have h0050 : 84 ≤ X 6 := by
    linarith only [h0048, h0032]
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
  have h0054 : 59 < (Y 8 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 8 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 8 (by decide : (6 : Fin 12) ≠ 8))
    · linarith only [h0027, h0034]
    · linarith only [h0050, h0025, h0032, h0049]
    · linarith only [h0050, h0025, h0032, h0049]
    · norm_num
  have h0055 : Y 6 ≤ 181 := by
    linarith only [h0054, h0035]
  have h0056 : 219 ≤ Y 8 := by
    linarith only [h0054, h0026]
  have h0057 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0053, h0011, h0014, h0052]
    · linarith only [h0053, h0011, h0014, h0052]
    · norm_num
  have h0058 : X 2 ≤ 181 := by
    linarith only [h0057, h0013]
  have h0059 : 219 ≤ X 3 := by
    linarith only [h0057, h0008]
  have h0060 : 83 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 81) (dp 8 9 (by decide))
    · linarith only [h0049, h0036]
    · linarith only [h0056, h0035, h0038, h0039]
    · linarith only [h0056, h0035, h0038, h0039]
    · norm_num
  exact ⟨h0049, h0050, h0052, h0053, h0055, h0056, h0058, h0059, h0060⟩

private theorem cut_122201211_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 100)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 160 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 40)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 140)
    (h0025 : X 6 ≤ 100)
    (h0026 : 160 ≤ Y 6)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0032 : 0 ≤ X 8)
    (h0037 : X 9 ≤ 100)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 100 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0050 : 84 ≤ X 6)
    (h0052 : Y 3 ≤ 16)
    (h0053 : 84 ≤ Y 2)
    (h0055 : Y 6 ≤ 181)
    (h0058 : X 2 ≤ 181)
    (h0059 : 219 ≤ X 3)
    (h0060 : 83 < (X 9 - X 8))
    : 83 ≤ X 9 ∧ 142 ≤ X 10 ∧ X 5 ≤ 17 ∧ 83 ≤ Y 4 ∧ 142 ≤ Y 7 ∧ Y 1 ≤ 17 ∧ Y 0 ≤ 81 := by
  have h0061 : 83 ≤ X 9 := by
    linarith only [h0060, h0032]
  have h0062 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0063 : 142 ≤ X 10 := by
    linarith only [h0062, h0061]
  have h0064 : 83 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 81) (dp 5 6 (by decide))
    · linarith only [h0021, h0050]
    · linarith only [h0022, h0023, h0026, h0055]
    · linarith only [h0022, h0023, h0026, h0055]
    · norm_num
  have h0065 : X 5 ≤ 17 := by
    linarith only [h0064, h0025]
  have h0066 : 83 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0052, h0018]
    · linarith only [h0059, h0013, h0016, h0017]
    · linarith only [h0059, h0013, h0016, h0017]
    · norm_num
  have h0067 : 83 ≤ Y 4 := by
    linarith only [h0066, h0014]
  have h0068 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0069 : 142 ≤ Y 7 := by
    linarith only [h0068, h0067]
  have h0070 : 83 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 81) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0053]
    · linarith only [h0004, h0005, h0008, h0058]
    · linarith only [h0004, h0005, h0008, h0058]
    · norm_num
  have h0071 : Y 1 ≤ 17 := by
    linarith only [h0070, h0011]
  have h0072 : 59 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 100) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0022]
    · linarith only [h0000, h0001, h0020, h0065]
    · linarith only [h0000, h0001, h0020, h0065]
    · norm_num
  have h0073 : Y 0 ≤ 81 := by
    linarith only [h0072, h0023]
  exact ⟨h0061, h0063, h0065, h0067, h0069, h0071, h0073⟩

private theorem cut_122201211_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 100)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0006 : 0 ≤ Y 1)
    (h0008 : 160 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 140)
    (h0053 : 84 ≤ Y 2)
    (h0058 : X 2 ≤ 181)
    (h0065 : X 5 ≤ 17)
    (h0067 : 83 ≤ Y 4)
    (h0071 : Y 1 ≤ 17)
    (h0073 : Y 0 ≤ 81)
    : 168 ≤ X 2 ∧ 283 ≤ X 4 ∧ 112 < (Y 5 - Y 0) := by
  have h0074 : 83 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 81) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0073, h0006, h0071]
    · linarith only [h0002, h0073, h0006, h0071]
    · norm_num
  have h0075 : X 0 ≤ 57 := by
    linarith only [h0074, h0005]
  have h0076 : 101 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 57) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0073, h0022]
    · linarith only [h0000, h0075, h0020, h0065]
    · linarith only [h0000, h0075, h0020, h0065]
    · norm_num
  have h0077 : Y 0 ≤ 39 := by
    linarith only [h0076, h0023]
  have h0078 : 101 ≤ Y 5 := by
    linarith only [h0076, h0002]
  have h0079 : 109 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 39) (dp 0 1 (by decide))
    · linarith only [h0075, h0004]
    · linarith only [h0002, h0077, h0006, h0071]
    · linarith only [h0002, h0077, h0006, h0071]
    · norm_num
  have h0080 : X 0 ≤ 31 := by
    linarith only [h0079, h0005]
  have h0081 : 109 ≤ X 1 := by
    linarith only [h0079, h0000]
  have h0082 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0071, h0053, h0011]
    · linarith only [h0006, h0071, h0053, h0011]
    · norm_num
  have h0084 : 168 ≤ X 2 := by
    linarith only [h0082, h0081]
  have h0085 : 115 < (X 4 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 2)) (b := 17) (dp 2 4 (by decide))
    · linarith only [h0058, h0016]
    · linarith only [h0053, h0011, h0067, h0019]
    · linarith only [h0053, h0011, h0067, h0019]
    · norm_num
  have h0086 : 283 ≤ X 4 := by
    linarith only [h0085, h0084]
  have h0087 : 112 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 31) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0077, h0078]
    · linarith only [h0000, h0080, h0020, h0065]
    · linarith only [h0000, h0080, h0020, h0065]
    · norm_num
  exact ⟨h0084, h0086, h0087⟩

private theorem cut_122201211_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0011 : Y 2 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 140)
    (h0025 : X 6 ≤ 100)
    (h0026 : 160 ≤ Y 6)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 240)
    (h0037 : X 9 ≤ 100)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0049 : X 8 ≤ 16)
    (h0050 : 84 ≤ X 6)
    (h0052 : Y 3 ≤ 16)
    (h0053 : 84 ≤ Y 2)
    (h0055 : Y 6 ≤ 181)
    (h0056 : 219 ≤ Y 8)
    (h0058 : X 2 ≤ 181)
    (h0059 : 219 ≤ X 3)
    (h0061 : 83 ≤ X 9)
    (h0063 : 142 ≤ X 10)
    (h0065 : X 5 ≤ 17)
    (h0067 : 83 ≤ Y 4)
    (h0069 : 142 ≤ Y 7)
    (h0084 : 168 ≤ X 2)
    (h0086 : 283 ≤ X 4)
    (h0087 : 112 < (Y 5 - Y 0))
    : 286 ≤ Y 9 ∧ 23136 ≤ 110 * (X 3 - X 2) + (-168 : ℝ) * (Y 3 - Y 2) ∧ 27083 ≤ (-165 : ℝ) * (X 6 - X 2) + 168 * (Y 6 - Y 2) ∧ 20980 ≤ 151 * (X 7 - X 2) + 158 * (Y 7 - Y 2) ∧ 23783 ≤ 124 * (X 4 - X 3) + 167 * (Y 4 - Y 3) ∧ 16814 ≤ (-83 : ℝ) * (X 7 - X 4) + 159 * (Y 7 - Y 4) ∧ 23022 ≤ (-168 : ℝ) * (X 8 - X 6) + 107 * (Y 8 - Y 6) ∧ 20923 ≤ 158 * (X 10 - X 6) + 148 * (Y 10 - Y 6) ∧ 24026 ≤ 167 * (X 9 - X 8) + 127 * (Y 9 - Y 8) := by
  have h0089 : 112 ≤ Y 5 := by
    linarith only [h0087, h0002]
  have h0090 : 59 < (Y 6 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 6 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0023, h0026]
    · linarith only [h0020, h0065, h0050, h0025]
    · linarith only [h0020, h0065, h0050, h0025]
    · norm_num
  have h0092 : 171 ≤ Y 6 := by
    linarith only [h0090, h0089]
  have h0093 : 115 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 17) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0055, h0038]
    · linarith only [h0050, h0025, h0061, h0037]
    · linarith only [h0050, h0025, h0061, h0037]
    · norm_num
  have h0094 : 286 ≤ Y 9 := by
    linarith only [h0093, h0092]
  have h0119 : 23136 ≤ 110 * (X 3 - X 2) + (-168 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 38) (b := 72) (c := (-100 : ℝ)) (d := (-68 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0084, h0058, h0053, h0011, h0059, h0013, h0014, h0052])
      (by linarith only [h0084, h0058, h0053, h0011, h0059, h0013, h0014, h0052])
      (by linarith only [h0084, h0058, h0053, h0011, h0059, h0013, h0014, h0052])
      (by linarith only [h0084, h0058, h0053, h0011, h0059, h0013, h0014, h0052])
    linarith only [step]
  have h0122 : 27083 ≤ (-165 : ℝ) * (X 6 - X 2) + 168 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := (-97 : ℝ)) (b := (-68 : ℝ)) (c := 71) (d := 97)
      (dp 2 6 (by decide))
      (by linarith only [h0084, h0058, h0053, h0011, h0050, h0025, h0092, h0055])
      (by linarith only [h0084, h0058, h0053, h0011, h0050, h0025, h0092, h0055])
      (by linarith only [h0084, h0058, h0053, h0011, h0050, h0025, h0092, h0055])
      (by linarith only [h0084, h0058, h0053, h0011, h0050, h0025, h0092, h0055])
    linarith only [step]
  have h0123 : 20980 ≤ 151 * (X 7 - X 2) + 158 * (Y 7 - Y 2) := by
    have step := scaled_secant (a := 19) (b := 132) (c := 42) (d := 116)
      (dp 2 7 (by decide))
      (by linarith only [h0084, h0058, h0053, h0011, h0028, h0029, h0069, h0031])
      (by linarith only [h0084, h0058, h0053, h0011, h0028, h0029, h0069, h0031])
      (by linarith only [h0084, h0058, h0053, h0011, h0028, h0029, h0069, h0031])
      (by linarith only [h0084, h0058, h0053, h0011, h0028, h0029, h0069, h0031])
    linarith only [step]
  have h0128 : 23783 ≤ 124 * (X 4 - X 3) + 167 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 43) (b := 81) (c := 67) (d := 100)
      (dp 3 4 (by decide))
      (by linarith only [h0059, h0013, h0014, h0052, h0086, h0017, h0067, h0019])
      (by linarith only [h0059, h0013, h0014, h0052, h0086, h0017, h0067, h0019])
      (by linarith only [h0059, h0013, h0014, h0052, h0086, h0017, h0067, h0019])
      (by linarith only [h0059, h0013, h0014, h0052, h0086, h0017, h0067, h0019])
    linarith only [step]
  have h0138 : 16814 ≤ (-83 : ℝ) * (X 7 - X 4) + 159 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 17) (c := 42) (d := 117)
      (dp 4 7 (by decide))
      (by linarith only [h0086, h0017, h0067, h0019, h0028, h0029, h0069, h0031])
      (by linarith only [h0086, h0017, h0067, h0019, h0028, h0029, h0069, h0031])
      (by linarith only [h0086, h0017, h0067, h0019, h0028, h0029, h0069, h0031])
      (by linarith only [h0086, h0017, h0067, h0019, h0028, h0029, h0069, h0031])
    linarith only [step]
  have h0150 : 23022 ≤ (-168 : ℝ) * (X 8 - X 6) + 107 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-68 : ℝ)) (c := 38) (d := 69)
      (dp 6 8 (by decide))
      (by linarith only [h0050, h0025, h0092, h0055, h0032, h0049, h0056, h0035])
      (by linarith only [h0050, h0025, h0092, h0055, h0032, h0049, h0056, h0035])
      (by linarith only [h0050, h0025, h0092, h0055, h0032, h0049, h0056, h0035])
      (by linarith only [h0050, h0025, h0092, h0055, h0032, h0049, h0056, h0035])
    linarith only [step]
  have h0152 : 20923 ≤ 158 * (X 10 - X 6) + 148 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 42) (b := 116) (c := 19) (d := 129)
      (dp 6 10 (by decide))
      (by linarith only [h0050, h0025, h0092, h0055, h0063, h0041, h0042, h0043])
      (by linarith only [h0050, h0025, h0092, h0055, h0063, h0041, h0042, h0043])
      (by linarith only [h0050, h0025, h0092, h0055, h0063, h0041, h0042, h0043])
      (by linarith only [h0050, h0025, h0092, h0055, h0063, h0041, h0042, h0043])
    linarith only [step]
  have h0158 : 24026 ≤ 167 * (X 9 - X 8) + 127 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 67) (b := 100) (c := 46) (d := 81)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0049, h0056, h0035, h0061, h0037, h0094, h0039])
      (by linarith only [h0032, h0049, h0056, h0035, h0061, h0037, h0094, h0039])
      (by linarith only [h0032, h0049, h0056, h0035, h0061, h0037, h0094, h0039])
      (by linarith only [h0032, h0049, h0056, h0035, h0061, h0037, h0094, h0039])
    linarith only [step]
  exact ⟨h0094, h0119, h0122, h0123, h0128, h0138, h0150, h0152, h0158⟩

private theorem cut_122201211_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0025 : X 6 ≤ 100)
    (h0031 : Y 7 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 240)
    (h0037 : X 9 ≤ 100)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0055 : Y 6 ≤ 181)
    (h0058 : X 2 ≤ 181)
    (h0061 : 83 ≤ X 9)
    (h0063 : 142 ≤ X 10)
    (h0094 : 286 ≤ Y 9)
    (h0119 : 23136 ≤ 110 * (X 3 - X 2) + (-168 : ℝ) * (Y 3 - Y 2))
    (h0122 : 27083 ≤ (-165 : ℝ) * (X 6 - X 2) + 168 * (Y 6 - Y 2))
    (h0123 : 20980 ≤ 151 * (X 7 - X 2) + 158 * (Y 7 - Y 2))
    (h0128 : 23783 ≤ 124 * (X 4 - X 3) + 167 * (Y 4 - Y 3))
    (h0138 : 16814 ≤ (-83 : ℝ) * (X 7 - X 4) + 159 * (Y 7 - Y 4))
    (h0150 : 23022 ≤ (-168 : ℝ) * (X 8 - X 6) + 107 * (Y 8 - Y 6))
    (h0152 : 20923 ≤ 158 * (X 10 - X 6) + 148 * (Y 10 - Y 6))
    (h0158 : 24026 ≤ 167 * (X 9 - X 8) + 127 * (Y 9 - Y 8))
    : 210 ≤ X 7 ∧ 172 ≤ Y 7 ∧ 97 ≤ X 9 ∧ 296 ≤ Y 9 ∧ 173 ≤ X 10 ∧ 211 ≤ Y 10 ∧ Y 10 ≤ 291 ∧ X 7 ≤ 248 := by
  have h0161 : 17114 ≤ 159 * (X 10 - X 9) + (-86 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 42) (b := 117) (c := (-100 : ℝ)) (d := 14)
      (dp 9 10 (by decide))
      (by linarith only [h0061, h0037, h0094, h0039, h0063, h0041, h0042, h0043])
      (by linarith only [h0061, h0037, h0094, h0039, h0063, h0041, h0042, h0043])
      (by linarith only [h0061, h0037, h0094, h0039, h0063, h0041, h0042, h0043])
      (by linarith only [h0061, h0037, h0094, h0039, h0063, h0041, h0042, h0043])
    linarith only [step]
  have h0171 : 295 ≤ X 4 := by
    linarith only [h0058, h0014, h0019, h0055, h0032, h0035, h0119, h0122, h0128, h0150]
  have h0172 : 96 ≤ Y 4 := by
    linarith only [h0058, h0014, h0017, h0055, h0032, h0035, h0119, h0122, h0128, h0150]
  have h0177 : 210 ≤ X 7 := by
    linarith only [h0013, h0014, h0055, h0031, h0032, h0035, h0119, h0122, h0123, h0150]
  have h0178 : X 7 ≤ 295 := by
    linarith only [h0058, h0014, h0017, h0055, h0031, h0032, h0035, h0119, h0122, h0128, h0138, h0150]
  have h0179 : 172 ≤ Y 7 := by
    linarith only [h0013, h0014, h0017, h0055, h0032, h0035, h0119, h0122, h0123, h0128, h0138, h0150]
  have h0182 : 97 ≤ X 9 := by
    linarith only [h0058, h0013, h0014, h0025, h0032, h0039, h0119, h0122, h0150, h0158]
  have h0183 : 296 ≤ Y 9 := by
    linarith only [h0058, h0013, h0014, h0025, h0032, h0037, h0119, h0122, h0150, h0158]
  have h0184 : 173 ≤ X 10 := by
    linarith only [h0058, h0013, h0014, h0032, h0035, h0039, h0119, h0122, h0150, h0152, h0158, h0161]
  have h0185 : 211 ≤ Y 10 := by
    linarith only [h0058, h0013, h0014, h0032, h0035, h0041, h0119, h0122, h0150, h0152]
  have h0186 : Y 10 ≤ 291 := by
    linarith only [h0058, h0013, h0014, h0025, h0032, h0039, h0041, h0119, h0122, h0150, h0158, h0161]
  have h0187 : 52 < (X 4 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 7)) (b := 104) (dp 7 4 (by decide))
    · linarith only [h0178, h0171]
    · linarith only [h0179, h0031, h0172, h0019]
    · linarith only [h0179, h0031, h0172, h0019]
    · norm_num
  have h0188 : X 7 ≤ 248 := by
    linarith only [h0187, h0017]
  exact ⟨h0177, h0179, h0182, h0183, h0184, h0185, h0186, h0188⟩

private theorem cut_122201211_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0031 : Y 7 ≤ 200)
    (h0037 : X 9 ≤ 100)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 200)
    (h0177 : 210 ≤ X 7)
    (h0179 : 172 ≤ Y 7)
    (h0182 : 97 ≤ X 9)
    (h0183 : 296 ≤ Y 9)
    (h0184 : 173 ≤ X 10)
    (h0185 : 211 ≤ Y 10)
    (h0186 : Y 10 ≤ 291)
    (h0188 : X 7 ≤ 248)
    : False := by
  have h0189 : 89 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 75) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0185]
    · linarith only [h0177, h0188, h0184, h0041]
    · linarith only [h0177, h0188, h0184, h0041]
    · norm_num
  have h0190 : 261 ≤ Y 10 := by
    linarith only [h0189, h0179]
  have h0191 : False := by
    apply box_conflict (a := 103) (b := 39) (dp 9 10 (by decide))
    · linarith only [h0182, h0037, h0183, h0039, h0184, h0041, h0190, h0186]
    · linarith only [h0182, h0037, h0183, h0039, h0184, h0041, h0190, h0186]
    · linarith only [h0182, h0037, h0183, h0039, h0184, h0041, h0190, h0186]
    · linarith only [h0182, h0037, h0183, h0039, h0184, h0041, h0190, h0186]
    · norm_num
  exact h0191

private theorem case_122201211 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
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
  have p7 : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((5 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0000 : 0 ≤ X 0 := by
    dsimp only [X]
    linarith only [p0.1]
  have h0001 : X 0 ≤ 100 := by
    dsimp only [X]
    linarith only [p0.2.1]
  have h0002 : 0 ≤ Y 0 := by
    dsimp only [Y]
    linarith only [p0.2.2.1]
  have h0003 : Y 0 ≤ 100 := by
    dsimp only [Y]
    linarith only [p0.2.2.2]
  have h0004 : 100 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 140 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 0 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 40 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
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
  have h0024 : 60 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 100 := by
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
  have h0036 : 60 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 100 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 260 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 300 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0040 : 100 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 200 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 300 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  obtain ⟨h0049, h0050, h0052, h0053, h0055, h0056, h0058, h0059, h0060⟩ :=
    cut_122201211_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0032 h0033 h0034 h0035 h0036 h0038 h0039
  obtain ⟨h0061, h0063, h0065, h0067, h0069, h0071, h0073⟩ :=
    cut_122201211_02 X Y dp
      h0000 h0001 h0003 h0004 h0005 h0007 h0008 h0011 h0013 h0014 h0016 h0017
      h0018 h0019 h0020 h0021 h0022 h0023 h0025 h0026 h0028 h0029 h0030 h0032
      h0037 h0038 h0039 h0040 h0042 h0043 h0050 h0052 h0053 h0055 h0058 h0059
      h0060
  obtain ⟨h0084, h0086, h0087⟩ :=
    cut_122201211_03 X Y dp
      h0000 h0001 h0002 h0004 h0005 h0006 h0008 h0011 h0016 h0019 h0020 h0022
      h0023 h0053 h0058 h0065 h0067 h0071 h0073
  obtain ⟨h0094, h0119, h0122, h0123, h0128, h0138, h0150, h0152, h0158⟩ :=
    cut_122201211_04 X Y dp
      h0002 h0011 h0013 h0014 h0017 h0019 h0020 h0023 h0025 h0026 h0028 h0029
      h0031 h0032 h0035 h0037 h0038 h0039 h0041 h0042 h0043 h0049 h0050 h0052
      h0053 h0055 h0056 h0058 h0059 h0061 h0063 h0065 h0067 h0069 h0084 h0086
      h0087
  obtain ⟨h0177, h0179, h0182, h0183, h0184, h0185, h0186, h0188⟩ :=
    cut_122201211_05 X Y dp
      h0013 h0014 h0017 h0019 h0025 h0031 h0032 h0035 h0037 h0039 h0041 h0042
      h0043 h0055 h0058 h0061 h0063 h0094 h0119 h0122 h0123 h0128 h0138 h0150
      h0152 h0158
  have h0191 :=
    cut_122201211_06 X Y dp
      h0031 h0037 h0039 h0041 h0177 h0179 h0182 h0183 h0184 h0185 h0186 h0188
  exact h0191

/-- Closed corner boxes for `122 / 201 / 211` force a six-point strip. -/
theorem grid_pattern_122201211 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122201211 x y fit sep).elim

private theorem cut_122210113_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 160 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 60 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0024 : 60 ≤ X 6)
    (h0025 : X 6 ≤ 100)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 100 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    : False := by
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
  have h0051 : 59 < (Y 7 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 7 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 7 (by decide : (2 : Fin 12) ≠ 7))
    · linarith only [h0011, h0030]
    · linarith only [h0008, h0009, h0028, h0029]
    · linarith only [h0008, h0009, h0028, h0029]
    · norm_num
  have h0052 : 143 ≤ Y 7 := by
    linarith only [h0051, h0050]
  have h0053 : 101 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 57) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0052, h0031]
    · linarith only [h0026, h0027, h0052, h0031]
    · norm_num
  have h0055 : 161 ≤ X 7 := by
    linarith only [h0053, h0024]
  have h0056 : 109 < (Y 7 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 7 - X 2)) (b := 40) (by simpa only [add_comm] using dp 2 7 (by decide : (2 : Fin 12) ≠ 7))
    · linarith only [h0011, h0052]
    · linarith only [h0008, h0009, h0055, h0029]
    · linarith only [h0008, h0009, h0055, h0029]
    · norm_num
  have h0057 : Y 2 ≤ 91 := by
    linarith only [h0056, h0031]
  have h0059 : 72 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 91) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0050, h0057, h0014, h0049]
    · linarith only [h0050, h0057, h0014, h0049]
    · norm_num
  have h0060 : X 2 ≤ 168 := by
    linarith only [h0059, h0013]
  have h0062 : False := by
    apply box_conflict (a := 68) (b := 91) (dp 1 2 (by decide))
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0060, h0050, h0057]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0060, h0050, h0057]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0060, h0050, h0057]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0060, h0050, h0057]
    · norm_num
  exact h0062

private theorem case_122210113 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 1, 0, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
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
  have h0004 : 100 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 140 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 0 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 40 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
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
  have h0024 : 60 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 100 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 160 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0028 : 100 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 200 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 100 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 200 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
  have h0062 :=
    cut_122210113_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031
  exact h0062

/-- Closed corner boxes for `122 / 210 / 113` force a six-point strip. -/
theorem grid_pattern_122210113 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 1, 0, 1, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122210113 x y fit sep).elim

private theorem cut_133111202_01 (X Y : Fin 12 → ℝ)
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
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : Y 2 ≤ 16 ∧ X 10 ≤ 236 ∧ 264 ≤ X 7 ∧ X 2 ≤ 181 ∧ 167 ≤ Y 7 := by
  have h0048 : 84 < (Y 3 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 3 - X 2)) (b := 80) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0011, h0014]
    · linarith only [h0008, h0009, h0012, h0013]
    · linarith only [h0008, h0009, h0012, h0013]
    · norm_num
  have h0049 : Y 2 ≤ 16 := by
    linarith only [h0048, h0015]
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
  have h0053 : 64 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 97) (dp 10 7 (by decide))
    · linarith only [h0041, h0028]
    · linarith only [h0042, h0043, h0052, h0031]
    · linarith only [h0042, h0043, h0052, h0031]
    · norm_num
  have h0054 : X 10 ≤ 236 := by
    linarith only [h0053, h0029]
  have h0055 : 264 ≤ X 7 := by
    linarith only [h0053, h0040]
  have h0056 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0049, h0050, h0015]
    · linarith only [h0010, h0049, h0050, h0015]
    · norm_num
  have h0057 : X 2 ≤ 181 := by
    linarith only [h0056, h0013]
  have h0058 : 219 ≤ X 3 := by
    linarith only [h0056, h0008]
  have h0059 : 83 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0052]
    · linarith only [h0058, h0013, h0055, h0029]
    · linarith only [h0058, h0013, h0055, h0029]
    · norm_num
  have h0060 : 167 ≤ Y 7 := by
    linarith only [h0059, h0050]
  exact ⟨h0049, h0054, h0055, h0057, h0060⟩

private theorem cut_133111202_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 160 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0049 : Y 2 ≤ 16)
    (h0054 : X 10 ≤ 236)
    (h0055 : 264 ≤ X 7)
    (h0057 : X 2 ≤ 181)
    (h0060 : 167 ≤ Y 7)
    : X 10 ≤ 210 ∧ 226 ≤ Y 10 ∧ 83 ≤ Y 1 ∧ X 6 ≤ 147 ∧ 106 < (Y 6 - Y 1) ∧ Y 1 ≤ 94 := by
  have h0061 : 90 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 73) (dp 10 7 (by decide))
    · linarith only [h0054, h0055]
    · linarith only [h0042, h0043, h0060, h0031]
    · linarith only [h0042, h0043, h0060, h0031]
    · norm_num
  have h0062 : X 10 ≤ 210 := by
    linarith only [h0061, h0029]
  have h0063 : 290 ≤ X 7 := by
    linarith only [h0061, h0040]
  have h0064 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0063, h0029, h0040, h0062]
    · linarith only [h0063, h0029, h0040, h0062]
    · norm_num
  have h0066 : 226 ≤ Y 10 := by
    linarith only [h0064, h0060]
  have h0073 : 83 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0049, h0006]
    · linarith only [h0008, h0057, h0004, h0005]
    · linarith only [h0008, h0057, h0004, h0005]
    · norm_num
  have h0074 : 83 ≤ Y 1 := by
    linarith only [h0073, h0010]
  have h0075 : 59 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 100) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0026]
    · linarith only [h0004, h0005, h0024, h0025]
    · linarith only [h0004, h0005, h0024, h0025]
    · norm_num
  have h0076 : 142 ≤ Y 6 := by
    linarith only [h0075, h0074]
  have h0077 : 63 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 98) (dp 6 10 (by decide))
    · linarith only [h0025, h0040]
    · linarith only [h0076, h0027, h0066, h0043]
    · linarith only [h0076, h0027, h0066, h0043]
    · norm_num
  have h0078 : X 6 ≤ 147 := by
    linarith only [h0077, h0062]
  have h0079 : 106 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 47) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0076]
    · linarith only [h0004, h0005, h0024, h0078]
    · linarith only [h0004, h0005, h0024, h0078]
    · norm_num
  have h0080 : Y 1 ≤ 94 := by
    linarith only [h0079, h0027]
  exact ⟨h0062, h0066, h0074, h0078, h0079, h0080⟩

private theorem cut_133111202_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0062 : X 10 ≤ 210)
    (h0066 : 226 ≤ Y 10)
    (h0074 : 83 ≤ Y 1)
    (h0078 : X 6 ≤ 147)
    (h0079 : 106 < (Y 6 - Y 1))
    (h0080 : Y 1 ≤ 94)
    : False := by
  have h0081 : 189 ≤ Y 6 := by
    linarith only [h0079, h0074]
  have h0082 : 104 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 51) (dp 6 10 (by decide))
    · linarith only [h0078, h0040]
    · linarith only [h0081, h0027, h0066, h0043]
    · linarith only [h0081, h0027, h0066, h0043]
    · norm_num
  have h0083 : X 6 ≤ 106 := by
    linarith only [h0082, h0062]
  have h0085 : 59 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 100) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0022, h0023, h0081, h0027]
    · linarith only [h0022, h0023, h0081, h0027]
    · norm_num
  have h0086 : X 5 ≤ 47 := by
    linarith only [h0085, h0083]
  have h0087 : 106 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 47) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0086, h0032, h0033]
    · linarith only [h0020, h0086, h0032, h0033]
    · norm_num
  have h0089 : 206 ≤ Y 8 := by
    linarith only [h0087, h0022]
  have h0090 : 107 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 46) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0083, h0036, h0037]
    · linarith only [h0024, h0083, h0036, h0037]
    · norm_num
  have h0091 : Y 6 ≤ 193 := by
    linarith only [h0090, h0039]
  have h0093 : 104 < (X 6 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 8)) (b := 51) (dp 8 6 (by decide))
    · linarith only [h0033, h0024]
    · linarith only [h0089, h0035, h0081, h0091]
    · linarith only [h0089, h0035, h0081, h0091]
    · norm_num
  have h0095 : 104 ≤ X 6 := by
    linarith only [h0093, h0032]
  have h0096 : False := by
    apply box_conflict (a := 36) (b := 110) (dp 1 6 (by decide))
    · linarith only [h0004, h0005, h0074, h0080, h0095, h0083, h0081, h0091]
    · linarith only [h0004, h0005, h0074, h0080, h0095, h0083, h0081, h0091]
    · linarith only [h0004, h0005, h0074, h0080, h0095, h0083, h0081, h0091]
    · linarith only [h0004, h0005, h0074, h0080, h0095, h0083, h0081, h0091]
    · norm_num
  exact h0096

private theorem case_133111202 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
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
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0004 : 100 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 140 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 60 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 100 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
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
  have h0025 : X 6 ≤ 200 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 100 ≤ Y 6 := by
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
  have h0036 : 60 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 100 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 260 ≤ Y 9 := by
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
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 240 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  obtain ⟨h0049, h0054, h0055, h0057, h0060⟩ :=
    cut_133111202_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0028 h0029 h0030 h0031
      h0040 h0041 h0042 h0043
  obtain ⟨h0062, h0066, h0074, h0078, h0079, h0080⟩ :=
    cut_133111202_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0024 h0025 h0026 h0027 h0029 h0031
      h0040 h0042 h0043 h0049 h0054 h0055 h0057 h0060
  have h0096 :=
    cut_133111202_03 X Y dp
      h0004 h0005 h0020 h0021 h0022 h0023 h0024 h0027 h0032 h0033 h0034 h0035
      h0036 h0037 h0038 h0039 h0040 h0043 h0062 h0066 h0074 h0078 h0079 h0080
  exact h0096

/-- Closed corner boxes for `133 / 111 / 202` force a six-point strip. -/
theorem grid_pattern_133111202 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133111202 x y fit sep).elim

private theorem cut_133201131_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0008 : 800 ≤ X 2)
    (h0009 : X 2 ≤ 1000)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 200)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0030 : 500 ≤ Y 7)
    (h0031 : Y 7 ≤ 1000)
    (h0040 : 800 ≤ X 10)
    (h0041 : X 10 ≤ 1000)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0044 : 1000 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    : Y 2 ≤ 76 ∧ 424 ≤ Y 3 ∧ X 2 ≤ 901 ∧ 1099 ≤ X 3 ∧ 1135 ≤ X 7 ∧ 847 ≤ Y 7 ∧ 299 < (Y 11 - Y 7) := by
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
  have h0051 : 299 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0030]
    · linarith only [h0012, h0013, h0028, h0029]
    · linarith only [h0012, h0013, h0028, h0029]
    · norm_num
  have h0052 : 723 ≤ Y 7 := by
    linarith only [h0051, h0050]
  have h0053 : 299 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 500) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0049, h0050, h0015]
    · linarith only [h0010, h0049, h0050, h0015]
    · norm_num
  have h0054 : X 2 ≤ 901 := by
    linarith only [h0053, h0013]
  have h0055 : 1099 ≤ X 3 := by
    linarith only [h0053, h0008]
  have h0056 : 335 < (X 7 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 10)) (b := 477) (dp 10 7 (by decide))
    · linarith only [h0041, h0028]
    · linarith only [h0042, h0043, h0052, h0031]
    · linarith only [h0042, h0043, h0052, h0031]
    · norm_num
  have h0057 : 1135 ≤ X 7 := by
    linarith only [h0056, h0040]
  have h0058 : 423 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 401) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0052]
    · linarith only [h0055, h0013, h0057, h0029]
    · linarith only [h0055, h0013, h0057, h0029]
    · norm_num
  have h0059 : 847 ≤ Y 7 := by
    linarith only [h0058, h0050]
  have h0060 : 299 < (Y 11 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 11 - X 7)) (b := 500) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0046]
    · linarith only [h0057, h0029, h0044, h0045]
    · linarith only [h0057, h0029, h0044, h0045]
    · norm_num
  exact ⟨h0049, h0050, h0054, h0055, h0057, h0059, h0060⟩

private theorem cut_133201131_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 500 ≤ X 1)
    (h0005 : X 1 ≤ 700)
    (h0006 : 300 ≤ Y 1)
    (h0008 : 800 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 200)
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0037 : X 9 ≤ 700)
    (h0038 : 1300 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 800 ≤ X 10)
    (h0041 : X 10 ≤ 1000)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0044 : 1000 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0049 : Y 2 ≤ 76)
    (h0050 : 424 ≤ Y 3)
    (h0054 : X 2 ≤ 901)
    (h0055 : 1099 ≤ X 3)
    (h0057 : 1135 ≤ X 7)
    (h0059 : 847 ≤ Y 7)
    (h0060 : 299 < (Y 11 - Y 7))
    : 1264 ≤ X 7 ∧ Y 4 ≤ 77 ∧ 423 ≤ Y 1 ∧ 1099 ≤ X 11 ∧ 1270 ≤ Y 11 ∧ X 8 ≤ 401 := by
  have h0061 : 1146 ≤ Y 11 := by
    linarith only [h0060, h0059]
  have h0062 : 464 < (X 7 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 10)) (b := 353) (dp 10 7 (by decide))
    · linarith only [h0041, h0057]
    · linarith only [h0042, h0043, h0059, h0031]
    · linarith only [h0042, h0043, h0059, h0031]
    · norm_num
  have h0063 : 1264 ≤ X 7 := by
    linarith only [h0062, h0040]
  have h0064 : 423 < (Y 3 - Y 4) := by
    apply directed_gap (s := 100) (v := (X 3 - X 4)) (b := 401) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0019, h0050]
    · linarith only [h0016, h0017, h0055, h0013]
    · linarith only [h0016, h0017, h0055, h0013]
    · norm_num
  have h0065 : Y 4 ≤ 77 := by
    linarith only [h0064, h0015]
  have h0066 : 423 < (Y 1 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 1 - X 2)) (b := 401) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0049, h0006]
    · linarith only [h0008, h0054, h0004, h0005]
    · linarith only [h0008, h0054, h0004, h0005]
    · norm_num
  have h0067 : 423 ≤ Y 1 := by
    linarith only [h0066, h0010]
  have h0068 : 299 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 500) (dp 10 11 (by decide))
    · linarith only [h0041, h0044]
    · linarith only [h0042, h0043, h0061, h0047]
    · linarith only [h0042, h0043, h0061, h0047]
    · norm_num
  have h0069 : 1099 ≤ X 11 := by
    linarith only [h0068, h0040]
  have h0070 : 423 < (Y 11 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 11 - X 7)) (b := 401) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0061]
    · linarith only [h0063, h0029, h0069, h0045]
    · linarith only [h0063, h0029, h0069, h0045]
    · norm_num
  have h0071 : 1270 ≤ Y 11 := by
    linarith only [h0070, h0059]
  have h0072 : 299 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 500) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0073 : X 8 ≤ 401 := by
    linarith only [h0072, h0037]
  exact ⟨h0063, h0065, h0067, h0069, h0071, h0073⟩

private theorem cut_133201131_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 500)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 500)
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
    (h0025 : X 6 ≤ 500)
    (h0026 : 800 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0037 : X 9 ≤ 700)
    (h0038 : 1300 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0049 : Y 2 ≤ 76)
    (h0050 : 424 ≤ Y 3)
    (h0055 : 1099 ≤ X 3)
    (h0065 : Y 4 ≤ 77)
    (h0067 : 423 ≤ Y 1)
    (h0073 : X 8 ≤ 401)
    : 1099 ≤ Y 8 ∧ X 8 ≤ 277 ∧ X 0 ≤ 401 ∧ Y 0 ≤ 277 ∧ 1398 ≤ X 4 ∧ 299 < (X 2 - X 1) := by
  have h0074 : 299 < (Y 8 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 8 - X 6)) (b := 500) (by simpa only [add_comm] using dp 6 8 (by decide : (6 : Fin 12) ≠ 8))
    · linarith only [h0027, h0034]
    · linarith only [h0024, h0025, h0032, h0073]
    · linarith only [h0024, h0025, h0032, h0073]
    · norm_num
  have h0075 : 1099 ≤ Y 8 := by
    linarith only [h0074, h0026]
  have h0076 : 423 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 401) (dp 8 9 (by decide))
    · linarith only [h0073, h0036]
    · linarith only [h0075, h0035, h0038, h0039]
    · linarith only [h0075, h0035, h0038, h0039]
    · norm_num
  have h0077 : X 8 ≤ 277 := by
    linarith only [h0076, h0037]
  have h0078 : 299 < (Y 5 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 5 - X 0)) (b := 500) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0022]
    · linarith only [h0000, h0001, h0020, h0021]
    · linarith only [h0000, h0001, h0020, h0021]
    · norm_num
  have h0079 : Y 0 ≤ 401 := by
    linarith only [h0078, h0023]
  have h0080 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0079, h0067, h0007]
    · linarith only [h0002, h0079, h0067, h0007]
    · norm_num
  have h0081 : X 0 ≤ 401 := by
    linarith only [h0080, h0005]
  have h0082 : 423 < (Y 5 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 5 - X 0)) (b := 401) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0079, h0022]
    · linarith only [h0000, h0081, h0020, h0021]
    · linarith only [h0000, h0081, h0020, h0021]
    · norm_num
  have h0083 : Y 0 ≤ 277 := by
    linarith only [h0082, h0023]
  have h0084 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0050, h0015, h0018, h0065]
    · linarith only [h0050, h0015, h0018, h0065]
    · norm_num
  have h0085 : 1398 ≤ X 4 := by
    linarith only [h0084, h0055]
  have h0086 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0067, h0007, h0010, h0049]
    · linarith only [h0067, h0007, h0010, h0049]
    · norm_num
  exact ⟨h0075, h0077, h0081, h0083, h0085, h0086⟩

private theorem cut_133201131_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 500 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 800 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 700)
    (h0024 : 300 ≤ X 6)
    (h0025 : X 6 ≤ 500)
    (h0026 : 800 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0049 : Y 2 ≤ 76)
    (h0050 : 424 ≤ Y 3)
    (h0054 : X 2 ≤ 901)
    (h0055 : 1099 ≤ X 3)
    (h0065 : Y 4 ≤ 77)
    (h0067 : 423 ≤ Y 1)
    (h0081 : X 0 ≤ 401)
    (h0083 : Y 0 ≤ 277)
    (h0085 : 1398 ≤ X 4)
    (h0086 : 299 < (X 2 - X 1))
    : X 1 ≤ 602 ∧ X 5 ≤ 89 ∧ 513 ≤ X 1 ∧ 480424 ≤ 714 * (X 1 - X 0) + 646 * (Y 1 - Y 0) ∧ 678447 ≤ 1300 * (X 2 - X 0) + (-201 : ℝ) * (Y 2 - Y 0) ∧ 460411 ≤ (-312 : ℝ) * (X 5 - X 0) + 923 * (Y 5 - Y 0) ∧ 590324 ≤ 586 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1) ∧ 675587 ≤ 1184 * (X 3 - X 1) + 1 * (Y 3 - Y 1) ∧ 595248 ≤ (-1026 : ℝ) * (X 5 - X 1) + 277 * (Y 5 - Y 1) ∧ 517026 ≤ (-315 : ℝ) * (X 6 - X 1) + 877 * (Y 6 - Y 1) ∧ 593200 ≤ 598 * (X 3 - X 2) + 848 * (Y 3 - Y 2) ∧ 682048 ≤ 1197 * (X 4 - X 2) + 1 * (Y 4 - Y 2) := by
  have h0087 : X 1 ≤ 602 := by
    linarith only [h0086, h0054]
  have h0088 : 513 < (X 1 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 5)) (b := 277) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0022, h0023, h0067, h0007]
    · linarith only [h0022, h0023, h0067, h0007]
    · norm_num
  have h0089 : X 5 ≤ 89 := by
    linarith only [h0088, h0087]
  have h0090 : 513 ≤ X 1 := by
    linarith only [h0088, h0020]
  have h0091 : 480424 ≤ 714 * (X 1 - X 0) + 646 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 112) (b := 602) (c := 146) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0081, h0002, h0083, h0090, h0087, h0067, h0007])
      (by linarith only [h0000, h0081, h0002, h0083, h0090, h0087, h0067, h0007])
      (by linarith only [h0000, h0081, h0002, h0083, h0090, h0087, h0067, h0007])
      (by linarith only [h0000, h0081, h0002, h0083, h0090, h0087, h0067, h0007])
    linarith only [step]
  have h0092 : 678447 ≤ 1300 * (X 2 - X 0) + (-201 : ℝ) * (Y 2 - Y 0) := by
    have step := scaled_secant (a := 399) (b := 901) (c := (-277 : ℝ)) (d := 76)
      (dp 0 2 (by decide))
      (by linarith only [h0000, h0081, h0002, h0083, h0008, h0054, h0010, h0049])
      (by linarith only [h0000, h0081, h0002, h0083, h0008, h0054, h0010, h0049])
      (by linarith only [h0000, h0081, h0002, h0083, h0008, h0054, h0010, h0049])
      (by linarith only [h0000, h0081, h0002, h0083, h0008, h0054, h0010, h0049])
    linarith only [step]
  have h0095 : 460411 ≤ (-312 : ℝ) * (X 5 - X 0) + 923 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-401 : ℝ)) (b := 89) (c := 223) (d := 700)
      (dp 0 5 (by decide))
      (by linarith only [h0000, h0081, h0002, h0083, h0020, h0089, h0022, h0023])
      (by linarith only [h0000, h0081, h0002, h0083, h0020, h0089, h0022, h0023])
      (by linarith only [h0000, h0081, h0002, h0083, h0020, h0089, h0022, h0023])
      (by linarith only [h0000, h0081, h0002, h0083, h0020, h0089, h0022, h0023])
    linarith only [step]
  have h0102 : 590324 ≤ 586 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 198) (b := 388) (c := (-500 : ℝ)) (d := (-347 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0090, h0087, h0067, h0007, h0008, h0054, h0010, h0049])
      (by linarith only [h0090, h0087, h0067, h0007, h0008, h0054, h0010, h0049])
      (by linarith only [h0090, h0087, h0067, h0007, h0008, h0054, h0010, h0049])
      (by linarith only [h0090, h0087, h0067, h0007, h0008, h0054, h0010, h0049])
    linarith only [step]
  have h0103 : 675587 ≤ 1184 * (X 3 - X 1) + 1 * (Y 3 - Y 1) := by
    have step := scaled_secant (a := 497) (b := 687) (c := (-76 : ℝ)) (d := 77)
      (dp 1 3 (by decide))
      (by linarith only [h0090, h0087, h0067, h0007, h0055, h0013, h0050, h0015])
      (by linarith only [h0090, h0087, h0067, h0007, h0055, h0013, h0050, h0015])
      (by linarith only [h0090, h0087, h0067, h0007, h0055, h0013, h0050, h0015])
      (by linarith only [h0090, h0087, h0067, h0007, h0055, h0013, h0050, h0015])
    linarith only [step]
  have h0105 : 595248 ≤ (-1026 : ℝ) * (X 5 - X 1) + 277 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-602 : ℝ)) (b := (-424 : ℝ)) (c := 0) (d := 277)
      (dp 1 5 (by decide))
      (by linarith only [h0090, h0087, h0067, h0007, h0020, h0089, h0022, h0023])
      (by linarith only [h0090, h0087, h0067, h0007, h0020, h0089, h0022, h0023])
      (by linarith only [h0090, h0087, h0067, h0007, h0020, h0089, h0022, h0023])
      (by linarith only [h0090, h0087, h0067, h0007, h0020, h0089, h0022, h0023])
    linarith only [step]
  have h0106 : 517026 ≤ (-315 : ℝ) * (X 6 - X 1) + 877 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-13 : ℝ)) (c := 300) (d := 577)
      (dp 1 6 (by decide))
      (by linarith only [h0090, h0087, h0067, h0007, h0024, h0025, h0026, h0027])
      (by linarith only [h0090, h0087, h0067, h0007, h0024, h0025, h0026, h0027])
      (by linarith only [h0090, h0087, h0067, h0007, h0024, h0025, h0026, h0027])
      (by linarith only [h0090, h0087, h0067, h0007, h0024, h0025, h0026, h0027])
    linarith only [step]
  have h0112 : 593200 ≤ 598 * (X 3 - X 2) + 848 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 198) (b := 400) (c := 348) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0008, h0054, h0010, h0049, h0055, h0013, h0050, h0015])
      (by linarith only [h0008, h0054, h0010, h0049, h0055, h0013, h0050, h0015])
      (by linarith only [h0008, h0054, h0010, h0049, h0055, h0013, h0050, h0015])
      (by linarith only [h0008, h0054, h0010, h0049, h0055, h0013, h0050, h0015])
    linarith only [step]
  have h0113 : 682048 ≤ 1197 * (X 4 - X 2) + 1 * (Y 4 - Y 2) := by
    have step := scaled_secant (a := 497) (b := 700) (c := (-76 : ℝ)) (d := 77)
      (dp 2 4 (by decide))
      (by linarith only [h0008, h0054, h0010, h0049, h0085, h0017, h0018, h0065])
      (by linarith only [h0008, h0054, h0010, h0049, h0085, h0017, h0018, h0065])
      (by linarith only [h0008, h0054, h0010, h0049, h0085, h0017, h0018, h0065])
      (by linarith only [h0008, h0054, h0010, h0049, h0085, h0017, h0018, h0065])
    linarith only [step]
  exact ⟨h0087, h0089, h0090, h0091, h0092, h0095, h0102, h0103, h0105, h0106, h0112, h0113⟩

private theorem cut_133201131_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 700)
    (h0024 : 300 ≤ X 6)
    (h0025 : X 6 ≤ 500)
    (h0026 : 800 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0037 : X 9 ≤ 700)
    (h0038 : 1300 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 800 ≤ X 10)
    (h0041 : X 10 ≤ 1000)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0050 : 424 ≤ Y 3)
    (h0054 : X 2 ≤ 901)
    (h0055 : 1099 ≤ X 3)
    (h0059 : 847 ≤ Y 7)
    (h0063 : 1264 ≤ X 7)
    (h0065 : Y 4 ≤ 77)
    (h0069 : 1099 ≤ X 11)
    (h0071 : 1270 ≤ Y 11)
    (h0075 : 1099 ≤ Y 8)
    (h0077 : X 8 ≤ 277)
    (h0085 : 1398 ≤ X 4)
    (h0087 : X 1 ≤ 602)
    (h0089 : X 5 ≤ 89)
    (h0091 : 480424 ≤ 714 * (X 1 - X 0) + 646 * (Y 1 - Y 0))
    (h0092 : 678447 ≤ 1300 * (X 2 - X 0) + (-201 : ℝ) * (Y 2 - Y 0))
    : 592898 ≤ 599 * (X 4 - X 3) + (-847 : ℝ) * (Y 4 - Y 3) ∧ 565536 ≤ 465 * (X 7 - X 3) + 923 * (Y 7 - Y 3) ∧ 767600 ≤ (-499 : ℝ) * (X 10 - X 3) + 1276 * (Y 10 - Y 3) ∧ 495500 ≤ 711 * (X 6 - X 5) + 600 * (Y 6 - Y 5) ∧ 420800 ≤ (-523 : ℝ) * (X 8 - X 6) + 799 * (Y 8 - Y 6) ∧ 550000 ≤ 400 * (X 9 - X 6) + 1000 * (Y 9 - Y 6) ∧ 550000 ≤ 1000 * (X 10 - X 6) + 400 * (Y 10 - Y 6) ∧ 524800 ≤ (-964 : ℝ) * (X 10 - X 7) + 353 * (Y 10 - Y 7) ∧ 421674 ≤ (-165 : ℝ) * (X 11 - X 7) + 923 * (Y 11 - Y 7) ∧ 415900 ≤ 923 * (X 9 - X 8) + 201 * (Y 9 - Y 8) ∧ 440000 ≤ 600 * (X 10 - X 9) + (-600 : ℝ) * (Y 10 - Y 9) ∧ 444300 ≤ 799 * (X 11 - X 10) + 570 * (Y 11 - Y 10) ∧ X 0 ≤ 380 := by
  have h0121 : 592898 ≤ 599 * (X 4 - X 3) + (-847 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 198) (b := 401) (c := (-500 : ℝ)) (d := (-347 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0055, h0013, h0050, h0015, h0085, h0017, h0018, h0065])
      (by linarith only [h0055, h0013, h0050, h0015, h0085, h0017, h0018, h0065])
      (by linarith only [h0055, h0013, h0050, h0015, h0085, h0017, h0018, h0065])
      (by linarith only [h0055, h0013, h0050, h0015, h0085, h0017, h0018, h0065])
    linarith only [step]
  have h0124 : 565536 ≤ 465 * (X 7 - X 3) + 923 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 64) (b := 401) (c := 347) (d := 576)
      (dp 3 7 (by decide))
      (by linarith only [h0055, h0013, h0050, h0015, h0063, h0029, h0059, h0031])
      (by linarith only [h0055, h0013, h0050, h0015, h0063, h0029, h0059, h0031])
      (by linarith only [h0055, h0013, h0050, h0015, h0063, h0029, h0059, h0031])
      (by linarith only [h0055, h0013, h0050, h0015, h0063, h0029, h0059, h0031])
    linarith only [step]
  have h0127 : 767600 ≤ (-499 : ℝ) * (X 10 - X 3) + 1276 * (Y 10 - Y 3) := by
    have step := scaled_secant (a := (-400 : ℝ)) (b := (-99 : ℝ)) (c := 500) (d := 776)
      (dp 3 10 (by decide))
      (by linarith only [h0055, h0013, h0050, h0015, h0040, h0041, h0042, h0043])
      (by linarith only [h0055, h0013, h0050, h0015, h0040, h0041, h0042, h0043])
      (by linarith only [h0055, h0013, h0050, h0015, h0040, h0041, h0042, h0043])
      (by linarith only [h0055, h0013, h0050, h0015, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0136 : 495500 ≤ 711 * (X 6 - X 5) + 600 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 211) (b := 500) (c := 100) (d := 500)
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0089, h0022, h0023, h0024, h0025, h0026, h0027])
      (by linarith only [h0020, h0089, h0022, h0023, h0024, h0025, h0026, h0027])
      (by linarith only [h0020, h0089, h0022, h0023, h0024, h0025, h0026, h0027])
      (by linarith only [h0020, h0089, h0022, h0023, h0024, h0025, h0026, h0027])
    linarith only [step]
  have h0143 : 420800 ≤ (-523 : ℝ) * (X 8 - X 6) + 799 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := (-500 : ℝ)) (b := (-23 : ℝ)) (c := 99) (d := 700)
      (dp 6 8 (by decide))
      (by linarith only [h0024, h0025, h0026, h0027, h0032, h0077, h0075, h0035])
      (by linarith only [h0024, h0025, h0026, h0027, h0032, h0077, h0075, h0035])
      (by linarith only [h0024, h0025, h0026, h0027, h0032, h0077, h0075, h0035])
      (by linarith only [h0024, h0025, h0026, h0027, h0032, h0077, h0075, h0035])
    linarith only [step]
  have h0144 : 550000 ≤ 400 * (X 9 - X 6) + 1000 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := 0) (b := 400) (c := 300) (d := 700)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0025, h0026, h0027, h0036, h0037, h0038, h0039])
      (by linarith only [h0024, h0025, h0026, h0027, h0036, h0037, h0038, h0039])
      (by linarith only [h0024, h0025, h0026, h0027, h0036, h0037, h0038, h0039])
      (by linarith only [h0024, h0025, h0026, h0027, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0145 : 550000 ≤ 1000 * (X 10 - X 6) + 400 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 300) (b := 700) (c := 0) (d := 400)
      (dp 6 10 (by decide))
      (by linarith only [h0024, h0025, h0026, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0024, h0025, h0026, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0024, h0025, h0026, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0024, h0025, h0026, h0027, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0149 : 524800 ≤ (-964 : ℝ) * (X 10 - X 7) + 353 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := (-700 : ℝ)) (b := (-264 : ℝ)) (c := 0) (d := 353)
      (dp 7 10 (by decide))
      (by linarith only [h0063, h0029, h0059, h0031, h0040, h0041, h0042, h0043])
      (by linarith only [h0063, h0029, h0059, h0031, h0040, h0041, h0042, h0043])
      (by linarith only [h0063, h0029, h0059, h0031, h0040, h0041, h0042, h0043])
      (by linarith only [h0063, h0029, h0059, h0031, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0150 : 421674 ≤ (-165 : ℝ) * (X 11 - X 7) + 923 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-401 : ℝ)) (b := 236) (c := 270) (d := 653)
      (dp 7 11 (by decide))
      (by linarith only [h0063, h0029, h0059, h0031, h0069, h0045, h0071, h0047])
      (by linarith only [h0063, h0029, h0059, h0031, h0069, h0045, h0071, h0047])
      (by linarith only [h0063, h0029, h0059, h0031, h0069, h0045, h0071, h0047])
      (by linarith only [h0063, h0029, h0059, h0031, h0069, h0045, h0071, h0047])
    linarith only [step]
  have h0151 : 415900 ≤ 923 * (X 9 - X 8) + 201 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 223) (b := 700) (c := (-200 : ℝ)) (d := 401)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0077, h0075, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0077, h0075, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0077, h0075, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0077, h0075, h0035, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0154 : 440000 ≤ 600 * (X 10 - X 9) + (-600 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0156 : 444300 ≤ 799 * (X 11 - X 10) + 570 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 99) (b := 700) (c := 70) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0069, h0045, h0071, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0069, h0045, h0071, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0069, h0045, h0071, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0069, h0045, h0071, h0047])
    linarith only [step]
  have h0157 : X 0 ≤ 380 := by
    linarith only [h0087, h0007, h0054, h0010, h0091, h0092]
  exact ⟨h0121, h0124, h0127, h0136, h0143, h0144, h0145, h0149, h0150, h0151, h0154, h0156, h0157⟩

private theorem cut_133201131_06 (X Y : Fin 12 → ℝ)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 700)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0054 : X 2 ≤ 901)
    (h0087 : X 1 ≤ 602)
    (h0090 : 513 ≤ X 1)
    (h0091 : 480424 ≤ 714 * (X 1 - X 0) + 646 * (Y 1 - Y 0))
    (h0095 : 460411 ≤ (-312 : ℝ) * (X 5 - X 0) + 923 * (Y 5 - Y 0))
    (h0102 : 590324 ≤ 586 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1))
    (h0103 : 675587 ≤ 1184 * (X 3 - X 1) + 1 * (Y 3 - Y 1))
    (h0105 : 595248 ≤ (-1026 : ℝ) * (X 5 - X 1) + 277 * (Y 5 - Y 1))
    (h0106 : 517026 ≤ (-315 : ℝ) * (X 6 - X 1) + 877 * (Y 6 - Y 1))
    (h0112 : 593200 ≤ 598 * (X 3 - X 2) + 848 * (Y 3 - Y 2))
    (h0113 : 682048 ≤ 1197 * (X 4 - X 2) + 1 * (Y 4 - Y 2))
    (h0121 : 592898 ≤ 599 * (X 4 - X 3) + (-847 : ℝ) * (Y 4 - Y 3))
    (h0124 : 565536 ≤ 465 * (X 7 - X 3) + 923 * (Y 7 - Y 3))
    (h0136 : 495500 ≤ 711 * (X 6 - X 5) + 600 * (Y 6 - Y 5))
    : Y 0 ≤ 222 ∧ 428 ≤ Y 1 ∧ 851 ≤ X 2 ∧ Y 2 ≤ 23 ∧ 1135 ≤ X 3 ∧ 470 ≤ Y 3 ∧ 1421 ≤ X 4 ∧ Y 4 ≤ 58 ∧ X 5 ≤ 45 ∧ X 6 ≤ 463 ∧ 963 ≤ Y 6 ∧ 1341 ≤ X 7 ∧ 920 ≤ Y 7 := by
  have h0158 : Y 0 ≤ 222 := by
    linarith only [h0054, h0010, h0020, h0023, h0027, h0091, h0095, h0102, h0106, h0136]
  have h0159 : 428 ≤ Y 1 := by
    linarith only [h0090, h0054, h0010, h0102]
  have h0160 : 851 ≤ X 2 := by
    linarith only [h0007, h0010, h0020, h0027, h0102, h0105, h0106, h0136]
  have h0161 : Y 2 ≤ 23 := by
    linarith only [h0007, h0013, h0015, h0020, h0027, h0102, h0105, h0106, h0112, h0136]
  have h0162 : 1135 ≤ X 3 := by
    linarith only [h0010, h0015, h0020, h0027, h0102, h0103, h0105, h0106, h0112, h0136]
  have h0163 : 470 ≤ Y 3 := by
    linarith only [h0007, h0010, h0017, h0018, h0020, h0027, h0102, h0105, h0106, h0112, h0121, h0136]
  have h0164 : 1421 ≤ X 4 := by
    linarith only [h0007, h0010, h0015, h0020, h0027, h0102, h0103, h0105, h0106, h0113, h0121, h0136]
  have h0165 : Y 4 ≤ 58 := by
    linarith only [h0010, h0015, h0017, h0020, h0027, h0102, h0103, h0105, h0106, h0112, h0121, h0136]
  have h0166 : X 5 ≤ 45 := by
    linarith only [h0087, h0054, h0010, h0027, h0102, h0105, h0106, h0136]
  have h0167 : X 6 ≤ 463 := by
    linarith only [h0090, h0054, h0010, h0027, h0102, h0106]
  have h0168 : 963 ≤ Y 6 := by
    linarith only [h0054, h0010, h0020, h0022, h0102, h0105, h0106, h0136]
  have h0169 : 1341 ≤ X 7 := by
    linarith only [h0007, h0010, h0017, h0018, h0020, h0027, h0031, h0102, h0105, h0106, h0112, h0121, h0124, h0136]
  have h0170 : 920 ≤ Y 7 := by
    linarith only [h0007, h0010, h0017, h0018, h0020, h0027, h0029, h0102, h0105, h0106, h0112, h0121, h0124, h0136]
  exact ⟨h0158, h0159, h0160, h0161, h0162, h0163, h0164, h0165, h0166, h0167, h0168, h0169, h0170⟩

private theorem cut_133201131_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0037 : X 9 ≤ 700)
    (h0039 : Y 9 ≤ 1500)
    (h0042 : 1000 ≤ Y 10)
    (h0054 : X 2 ≤ 901)
    (h0090 : 513 ≤ X 1)
    (h0102 : 590324 ≤ 586 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1))
    (h0105 : 595248 ≤ (-1026 : ℝ) * (X 5 - X 1) + 277 * (Y 5 - Y 1))
    (h0106 : 517026 ≤ (-315 : ℝ) * (X 6 - X 1) + 877 * (Y 6 - Y 1))
    (h0112 : 593200 ≤ 598 * (X 3 - X 2) + 848 * (Y 3 - Y 2))
    (h0121 : 592898 ≤ 599 * (X 4 - X 3) + (-847 : ℝ) * (Y 4 - Y 3))
    (h0124 : 565536 ≤ 465 * (X 7 - X 3) + 923 * (Y 7 - Y 3))
    (h0127 : 767600 ≤ (-499 : ℝ) * (X 10 - X 3) + 1276 * (Y 10 - Y 3))
    (h0136 : 495500 ≤ 711 * (X 6 - X 5) + 600 * (Y 6 - Y 5))
    (h0143 : 420800 ≤ (-523 : ℝ) * (X 8 - X 6) + 799 * (Y 8 - Y 6))
    (h0144 : 550000 ≤ 400 * (X 9 - X 6) + 1000 * (Y 9 - Y 6))
    (h0145 : 550000 ≤ 1000 * (X 10 - X 6) + 400 * (Y 10 - Y 6))
    (h0149 : 524800 ≤ (-964 : ℝ) * (X 10 - X 7) + 353 * (Y 10 - Y 7))
    (h0150 : 421674 ≤ (-165 : ℝ) * (X 11 - X 7) + 923 * (Y 11 - Y 7))
    (h0151 : 415900 ≤ 923 * (X 9 - X 8) + 201 * (Y 9 - Y 8))
    (h0154 : 440000 ≤ 600 * (X 10 - X 9) + (-600 : ℝ) * (Y 10 - Y 9))
    (h0156 : 444300 ≤ 799 * (X 11 - X 10) + 570 * (Y 11 - Y 10))
    (h0167 : X 6 ≤ 463)
    (h0168 : 963 ≤ Y 6)
    : 1385 ≤ Y 9 ∧ 808 ≤ X 10 ∧ 1322 ≤ Y 11 ∧ 1317 ≤ Y 8 ∧ X 8 ≤ 147 ∧ 553 ≤ X 9 := by
  have h0171 : X 8 ≤ 271 := by
    linarith only [h0090, h0054, h0010, h0027, h0037, h0039, h0102, h0106, h0143, h0151]
  have h0172 : 1223 ≤ Y 8 := by
    linarith only [h0090, h0054, h0010, h0027, h0032, h0102, h0106, h0143]
  have h0173 : 1385 ≤ Y 9 := by
    linarith only [h0054, h0010, h0013, h0020, h0022, h0029, h0102, h0105, h0106, h0112, h0124, h0127, h0136, h0144, h0149, h0154]
  have h0174 : 808 ≤ X 10 := by
    linarith only [h0020, h0022, h0024, h0036, h0039, h0136, h0145, h0154]
  have h0175 : 1322 ≤ Y 11 := by
    linarith only [h0007, h0010, h0017, h0018, h0020, h0027, h0029, h0042, h0102, h0105, h0106, h0112, h0121, h0124, h0136, h0145, h0150, h0156]
  have h0176 : 513 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 277) (dp 8 9 (by decide))
    · linarith only [h0171, h0036]
    · linarith only [h0172, h0035, h0173, h0039]
    · linarith only [h0172, h0035, h0173, h0039]
    · norm_num
  have h0177 : X 8 ≤ 187 := by
    linarith only [h0176, h0037]
  have h0178 : 513 ≤ X 9 := by
    linarith only [h0176, h0032]
  have h0179 : 354 < (Y 8 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 8 - X 6)) (b := 463) (by simpa only [add_comm] using dp 6 8 (by decide : (6 : Fin 12) ≠ 8))
    · linarith only [h0027, h0172]
    · linarith only [h0024, h0167, h0032, h0177]
    · linarith only [h0024, h0167, h0032, h0177]
    · norm_num
  have h0180 : 1317 ≤ Y 8 := by
    linarith only [h0179, h0168]
  have h0181 : 553 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 183) (dp 8 9 (by decide))
    · linarith only [h0177, h0178]
    · linarith only [h0180, h0035, h0173, h0039]
    · linarith only [h0180, h0035, h0173, h0039]
    · norm_num
  have h0182 : X 8 ≤ 147 := by
    linarith only [h0181, h0037]
  have h0183 : 553 ≤ X 9 := by
    linarith only [h0181, h0032]
  exact ⟨h0173, h0174, h0175, h0180, h0182, h0183⟩

private theorem cut_133201131_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 500)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0037 : X 9 ≤ 700)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1000)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0087 : X 1 ≤ 602)
    (h0090 : 513 ≤ X 1)
    (h0157 : X 0 ≤ 380)
    (h0158 : Y 0 ≤ 222)
    (h0159 : 428 ≤ Y 1)
    (h0167 : X 6 ≤ 463)
    (h0168 : 963 ≤ Y 6)
    (h0169 : 1341 ≤ X 7)
    (h0170 : 920 ≤ Y 7)
    (h0173 : 1385 ≤ Y 9)
    (h0174 : 808 ≤ X 10)
    (h0183 : 553 ≤ X 9)
    : X 0 ≤ 303 ∧ X 6 ≤ 441 ∧ 859 ≤ X 10 ∧ X 10 ≤ 955 ∧ 1404 ≤ X 7 ∧ Y 10 ≤ 1078 ∧ 1422 ≤ Y 9 := by
  have h0184 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0157, h0090]
    · linarith only [h0002, h0158, h0159, h0007]
    · linarith only [h0002, h0158, h0159, h0007]
    · norm_num
  have h0185 : X 0 ≤ 303 := by
    linarith only [h0184, h0087]
  have h0186 : 374 < (Y 9 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 9 - X 10)) (b := 447) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0173]
    · linarith only [h0174, h0041, h0183, h0037]
    · linarith only [h0174, h0041, h0183, h0037]
    · norm_num
  have h0187 : Y 10 ≤ 1126 := by
    linarith only [h0186, h0039]
  have h0188 : 559 < (X 10 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 6)) (b := 163) (dp 6 10 (by decide))
    · linarith only [h0167, h0174]
    · linarith only [h0168, h0027, h0042, h0187]
    · linarith only [h0168, h0027, h0042, h0187]
    · norm_num
  have h0189 : X 6 ≤ 441 := by
    linarith only [h0188, h0041]
  have h0190 : 859 ≤ X 10 := by
    linarith only [h0188, h0024]
  have h0191 : 545 < (X 7 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 10)) (b := 206) (dp 10 7 (by decide))
    · linarith only [h0041, h0169]
    · linarith only [h0042, h0187, h0170, h0031]
    · linarith only [h0042, h0187, h0170, h0031]
    · norm_num
  have h0192 : X 10 ≤ 955 := by
    linarith only [h0191, h0029]
  have h0193 : 1404 ≤ X 7 := by
    linarith only [h0191, h0190]
  have h0194 : 422 < (Y 9 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 9 - X 10)) (b := 402) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0187, h0173]
    · linarith only [h0190, h0192, h0183, h0037]
    · linarith only [h0190, h0192, h0183, h0037]
    · norm_num
  have h0195 : Y 10 ≤ 1078 := by
    linarith only [h0194, h0039]
  have h0196 : 1422 ≤ Y 9 := by
    linarith only [h0194, h0042]
  exact ⟨h0185, h0189, h0190, h0192, h0193, h0195, h0196⟩

private theorem cut_133201131_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 700)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0069 : 1099 ≤ X 11)
    (h0158 : Y 0 ≤ 222)
    (h0166 : X 5 ≤ 45)
    (h0168 : 963 ≤ Y 6)
    (h0170 : 920 ≤ Y 7)
    (h0175 : 1322 ≤ Y 11)
    (h0180 : 1317 ≤ Y 8)
    (h0182 : X 8 ≤ 147)
    (h0185 : X 0 ≤ 303)
    (h0189 : X 6 ≤ 441)
    (h0190 : 859 ≤ X 10)
    (h0192 : X 10 ≤ 955)
    (h0193 : 1404 ≤ X 7)
    (h0195 : Y 10 ≤ 1078)
    : Y 5 ≤ 619 ∧ Y 0 ≤ 121 ∧ X 6 ≤ 384 ∧ 871 ≤ X 10 ∧ 1401 ≤ Y 8 ∧ 1170 ≤ X 11 ∧ 1400 ≤ Y 11 := by
  have h0197 : 381 < (Y 6 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 6 - X 5)) (b := 441) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0023, h0168]
    · linarith only [h0020, h0166, h0024, h0189]
    · linarith only [h0020, h0166, h0024, h0189]
    · norm_num
  have h0198 : Y 5 ≤ 619 := by
    linarith only [h0197, h0027]
  have h0199 : 498 < (Y 5 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 5 - X 0)) (b := 303) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0158, h0022]
    · linarith only [h0000, h0185, h0020, h0166]
    · linarith only [h0000, h0185, h0020, h0166]
    · norm_num
  have h0200 : Y 0 ≤ 121 := by
    linarith only [h0199, h0198]
  have h0201 : 571 < (X 10 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 6)) (b := 115) (dp 6 10 (by decide))
    · linarith only [h0189, h0190]
    · linarith only [h0168, h0027, h0042, h0195]
    · linarith only [h0168, h0027, h0042, h0195]
    · norm_num
  have h0202 : X 6 ≤ 384 := by
    linarith only [h0201, h0192]
  have h0203 : 871 ≤ X 10 := by
    linarith only [h0201, h0024]
  have h0204 : 438 < (Y 8 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 8 - X 6)) (b := 384) (by simpa only [add_comm] using dp 6 8 (by decide : (6 : Fin 12) ≠ 8))
    · linarith only [h0027, h0180]
    · linarith only [h0024, h0202, h0032, h0182]
    · linarith only [h0024, h0202, h0032, h0182]
    · norm_num
  have h0205 : 1401 ≤ Y 8 := by
    linarith only [h0204, h0168]
  have h0206 : 299 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 500) (dp 10 11 (by decide))
    · linarith only [h0192, h0069]
    · linarith only [h0042, h0195, h0175, h0047]
    · linarith only [h0042, h0195, h0175, h0047]
    · norm_num
  have h0207 : 1170 ≤ X 11 := by
    linarith only [h0206, h0203]
  have h0208 : 480 < (Y 11 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 11 - X 7)) (b := 330) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0175]
    · linarith only [h0193, h0029, h0207, h0045]
    · linarith only [h0193, h0029, h0207, h0045]
    · norm_num
  have h0209 : 1400 ≤ Y 11 := by
    linarith only [h0208, h0170]
  exact ⟨h0198, h0200, h0202, h0203, h0205, h0207, h0209⟩

private theorem cut_133201131_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0042 : 1000 ≤ Y 10)
    (h0054 : X 2 ≤ 901)
    (h0087 : X 1 ≤ 602)
    (h0090 : 513 ≤ X 1)
    (h0159 : 428 ≤ Y 1)
    (h0160 : 851 ≤ X 2)
    (h0161 : Y 2 ≤ 23)
    (h0166 : X 5 ≤ 45)
    (h0168 : 963 ≤ Y 6)
    (h0170 : 920 ≤ Y 7)
    (h0185 : X 0 ≤ 303)
    (h0192 : X 10 ≤ 955)
    (h0193 : 1404 ≤ X 7)
    (h0195 : Y 10 ≤ 1078)
    (h0198 : Y 5 ≤ 619)
    (h0200 : Y 0 ≤ 121)
    (h0202 : X 6 ≤ 384)
    : Y 5 ≤ 562 ∧ 155 ≤ X 0 ∧ X 5 ≤ 35 ∧ 567 ≤ X 1 ∧ Y 0 ≤ 64 ∧ 477 ≤ Y 1 ∧ 561 < (X 7 - X 10) ∧ X 10 ≤ 939 := by
  have h0210 : 438 < (Y 6 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 6 - X 5)) (b := 384) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0198, h0168]
    · linarith only [h0020, h0166, h0024, h0202]
    · linarith only [h0020, h0166, h0024, h0202]
    · norm_num
  have h0211 : Y 5 ≤ 562 := by
    linarith only [h0210, h0027]
  have h0212 : 155 < (X 0 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 0 - Y 5)) (b := 562) (dp 5 0 (by decide))
    · linarith only [h0166, h0000]
    · linarith only [h0022, h0211, h0002, h0200]
    · linarith only [h0022, h0211, h0002, h0200]
    · norm_num
  have h0213 : 155 ≤ X 0 := by
    linarith only [h0212, h0020]
  have h0214 : 567 < (X 1 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 5)) (b := 134) (dp 5 1 (by decide))
    · linarith only [h0166, h0090]
    · linarith only [h0022, h0211, h0159, h0007]
    · linarith only [h0022, h0211, h0159, h0007]
    · norm_num
  have h0215 : X 5 ≤ 35 := by
    linarith only [h0214, h0087]
  have h0216 : 567 ≤ X 1 := by
    linarith only [h0214, h0020]
  have h0217 : 498 < (Y 5 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 5 - X 0)) (b := 303) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0200, h0022]
    · linarith only [h0213, h0185, h0020, h0215]
    · linarith only [h0213, h0185, h0020, h0215]
    · norm_num
  have h0218 : Y 0 ≤ 64 := by
    linarith only [h0217, h0211]
  have h0219 : 477 < (Y 1 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 1 - X 2)) (b := 334) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0161, h0159]
    · linarith only [h0160, h0054, h0216, h0087]
    · linarith only [h0160, h0054, h0216, h0087]
    · norm_num
  have h0220 : 477 ≤ Y 1 := by
    linarith only [h0219, h0010]
  have h0221 : 561 < (X 7 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 10)) (b := 158) (dp 10 7 (by decide))
    · linarith only [h0192, h0193]
    · linarith only [h0042, h0195, h0170, h0031]
    · linarith only [h0042, h0195, h0170, h0031]
    · norm_num
  have h0222 : X 10 ≤ 939 := by
    linarith only [h0221, h0029]
  exact ⟨h0211, h0213, h0215, h0216, h0218, h0220, h0221, h0222⟩

private theorem cut_133201131_11 (X Y : Fin 12 → ℝ)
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
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0037 : X 9 ≤ 700)
    (h0039 : Y 9 ≤ 1500)
    (h0042 : 1000 ≤ Y 10)
    (h0054 : X 2 ≤ 901)
    (h0087 : X 1 ≤ 602)
    (h0160 : 851 ≤ X 2)
    (h0161 : Y 2 ≤ 23)
    (h0162 : 1135 ≤ X 3)
    (h0163 : 470 ≤ Y 3)
    (h0164 : 1421 ≤ X 4)
    (h0165 : Y 4 ≤ 58)
    (h0168 : 963 ≤ Y 6)
    (h0170 : 920 ≤ Y 7)
    (h0182 : X 8 ≤ 147)
    (h0183 : 553 ≤ X 9)
    (h0185 : X 0 ≤ 303)
    (h0195 : Y 10 ≤ 1078)
    (h0196 : 1422 ≤ Y 9)
    (h0202 : X 6 ≤ 384)
    (h0203 : 871 ≤ X 10)
    (h0205 : 1401 ≤ Y 8)
    (h0211 : Y 5 ≤ 562)
    (h0213 : 155 ≤ X 0)
    (h0215 : X 5 ≤ 35)
    (h0216 : 567 ≤ X 1)
    (h0218 : Y 0 ≤ 64)
    (h0220 : 477 ≤ Y 1)
    (h0221 : 561 < (X 7 - X 10))
    (h0222 : X 10 ≤ 939)
    : 1432 ≤ X 7 ∧ 664508 ≤ 711 * (X 1 - X 0) + 913 * (Y 1 - Y 0) ∧ 621392 ≤ (-423 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0) ∧ 650166 ≤ 583 * (X 2 - X 1) + (-954 : ℝ) * (Y 2 - Y 1) ∧ 660264 ≤ (-1134 : ℝ) * (X 5 - X 1) + 85 * (Y 5 - Y 1) ∧ 637415 ≤ (-485 : ℝ) * (X 6 - X 1) + 986 * (Y 6 - Y 1) ∧ 645166 ≤ 583 * (X 3 - X 2) + 947 * (Y 3 - Y 2) ∧ 626665 ≤ 586 * (X 4 - X 3) + (-912 : ℝ) * (Y 4 - Y 3) ∧ 647280 ≤ 597 * (X 7 - X 3) + 950 * (Y 7 - Y 3) ∧ 708484 ≤ (-525 : ℝ) * (X 10 - X 3) + 1108 * (Y 10 - Y 3) ∧ 642260 ≤ 649 * (X 6 - X 5) + 901 * (Y 6 - Y 5) ∧ 614089 ≤ (-537 : ℝ) * (X 8 - X 6) + 938 * (Y 8 - Y 6) ∧ 634214 ≤ 569 * (X 9 - X 6) + 959 * (Y 9 - Y 6) := by
  have h0223 : 1432 ≤ X 7 := by
    linarith only [h0221, h0203]
  have h0224 : 664508 ≤ 711 * (X 1 - X 0) + 913 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 264) (b := 447) (c := 413) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0213, h0185, h0002, h0218, h0216, h0087, h0220, h0007])
      (by linarith only [h0213, h0185, h0002, h0218, h0216, h0087, h0220, h0007])
      (by linarith only [h0213, h0185, h0002, h0218, h0216, h0087, h0220, h0007])
      (by linarith only [h0213, h0185, h0002, h0218, h0216, h0087, h0220, h0007])
    linarith only [step]
  have h0228 : 621392 ≤ (-423 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-303 : ℝ)) (b := (-120 : ℝ)) (c := 436) (d := 562)
      (dp 0 5 (by decide))
      (by linarith only [h0213, h0185, h0002, h0218, h0020, h0215, h0022, h0211])
      (by linarith only [h0213, h0185, h0002, h0218, h0020, h0215, h0022, h0211])
      (by linarith only [h0213, h0185, h0002, h0218, h0020, h0215, h0022, h0211])
      (by linarith only [h0213, h0185, h0002, h0218, h0020, h0215, h0022, h0211])
    linarith only [step]
  have h0235 : 650166 ≤ 583 * (X 2 - X 1) + (-954 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 249) (b := 334) (c := (-500 : ℝ)) (d := (-454 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0216, h0087, h0220, h0007, h0160, h0054, h0010, h0161])
      (by linarith only [h0216, h0087, h0220, h0007, h0160, h0054, h0010, h0161])
      (by linarith only [h0216, h0087, h0220, h0007, h0160, h0054, h0010, h0161])
      (by linarith only [h0216, h0087, h0220, h0007, h0160, h0054, h0010, h0161])
    linarith only [step]
  have h0238 : 660264 ≤ (-1134 : ℝ) * (X 5 - X 1) + 85 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-602 : ℝ)) (b := (-532 : ℝ)) (c := 0) (d := 85)
      (dp 1 5 (by decide))
      (by linarith only [h0216, h0087, h0220, h0007, h0020, h0215, h0022, h0211])
      (by linarith only [h0216, h0087, h0220, h0007, h0020, h0215, h0022, h0211])
      (by linarith only [h0216, h0087, h0220, h0007, h0020, h0215, h0022, h0211])
      (by linarith only [h0216, h0087, h0220, h0007, h0020, h0215, h0022, h0211])
    linarith only [step]
  have h0239 : 637415 ≤ (-485 : ℝ) * (X 6 - X 1) + 986 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-183 : ℝ)) (c := 463) (d := 523)
      (dp 1 6 (by decide))
      (by linarith only [h0216, h0087, h0220, h0007, h0024, h0202, h0168, h0027])
      (by linarith only [h0216, h0087, h0220, h0007, h0024, h0202, h0168, h0027])
      (by linarith only [h0216, h0087, h0220, h0007, h0024, h0202, h0168, h0027])
      (by linarith only [h0216, h0087, h0220, h0007, h0024, h0202, h0168, h0027])
    linarith only [step]
  have h0245 : 645166 ≤ 583 * (X 3 - X 2) + 947 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 234) (b := 349) (c := 447) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0160, h0054, h0010, h0161, h0162, h0013, h0163, h0015])
      (by linarith only [h0160, h0054, h0010, h0161, h0162, h0013, h0163, h0015])
      (by linarith only [h0160, h0054, h0010, h0161, h0162, h0013, h0163, h0015])
      (by linarith only [h0160, h0054, h0010, h0161, h0162, h0013, h0163, h0015])
    linarith only [step]
  have h0254 : 626665 ≤ 586 * (X 4 - X 3) + (-912 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 221) (b := 365) (c := (-500 : ℝ)) (d := (-412 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0162, h0013, h0163, h0015, h0164, h0017, h0018, h0165])
      (by linarith only [h0162, h0013, h0163, h0015, h0164, h0017, h0018, h0165])
      (by linarith only [h0162, h0013, h0163, h0015, h0164, h0017, h0018, h0165])
      (by linarith only [h0162, h0013, h0163, h0015, h0164, h0017, h0018, h0165])
    linarith only [step]
  have h0257 : 647280 ≤ 597 * (X 7 - X 3) + 950 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 232) (b := 365) (c := 420) (d := 530)
      (dp 3 7 (by decide))
      (by linarith only [h0162, h0013, h0163, h0015, h0223, h0029, h0170, h0031])
      (by linarith only [h0162, h0013, h0163, h0015, h0223, h0029, h0170, h0031])
      (by linarith only [h0162, h0013, h0163, h0015, h0223, h0029, h0170, h0031])
      (by linarith only [h0162, h0013, h0163, h0015, h0223, h0029, h0170, h0031])
    linarith only [step]
  have h0260 : 708484 ≤ (-525 : ℝ) * (X 10 - X 3) + 1108 * (Y 10 - Y 3) := by
    have step := scaled_secant (a := (-329 : ℝ)) (b := (-196 : ℝ)) (c := 500) (d := 608)
      (dp 3 10 (by decide))
      (by linarith only [h0162, h0013, h0163, h0015, h0203, h0222, h0042, h0195])
      (by linarith only [h0162, h0013, h0163, h0015, h0203, h0222, h0042, h0195])
      (by linarith only [h0162, h0013, h0163, h0015, h0203, h0222, h0042, h0195])
      (by linarith only [h0162, h0013, h0163, h0015, h0203, h0222, h0042, h0195])
    linarith only [step]
  have h0269 : 642260 ≤ 649 * (X 6 - X 5) + 901 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 265) (b := 384) (c := 401) (d := 500)
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0215, h0022, h0211, h0024, h0202, h0168, h0027])
      (by linarith only [h0020, h0215, h0022, h0211, h0024, h0202, h0168, h0027])
      (by linarith only [h0020, h0215, h0022, h0211, h0024, h0202, h0168, h0027])
      (by linarith only [h0020, h0215, h0022, h0211, h0024, h0202, h0168, h0027])
    linarith only [step]
  have h0276 : 614089 ≤ (-537 : ℝ) * (X 8 - X 6) + 938 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := (-384 : ℝ)) (b := (-153 : ℝ)) (c := 401) (d := 537)
      (dp 6 8 (by decide))
      (by linarith only [h0024, h0202, h0168, h0027, h0032, h0182, h0205, h0035])
      (by linarith only [h0024, h0202, h0168, h0027, h0032, h0182, h0205, h0035])
      (by linarith only [h0024, h0202, h0168, h0027, h0032, h0182, h0205, h0035])
      (by linarith only [h0024, h0202, h0168, h0027, h0032, h0182, h0205, h0035])
    linarith only [step]
  have h0277 : 634214 ≤ 569 * (X 9 - X 6) + 959 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := 169) (b := 400) (c := 422) (d := 537)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0202, h0168, h0027, h0183, h0037, h0196, h0039])
      (by linarith only [h0024, h0202, h0168, h0027, h0183, h0037, h0196, h0039])
      (by linarith only [h0024, h0202, h0168, h0027, h0183, h0037, h0196, h0039])
      (by linarith only [h0024, h0202, h0168, h0027, h0183, h0037, h0196, h0039])
    linarith only [step]
  exact ⟨h0223, h0224, h0228, h0235, h0238, h0239, h0245, h0254, h0257, h0260, h0269, h0276, h0277⟩

private theorem cut_133201131_12 (X Y : Fin 12 → ℝ)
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
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0037 : X 9 ≤ 700)
    (h0039 : Y 9 ≤ 1500)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0054 : X 2 ≤ 901)
    (h0087 : X 1 ≤ 602)
    (h0168 : 963 ≤ Y 6)
    (h0170 : 920 ≤ Y 7)
    (h0183 : 553 ≤ X 9)
    (h0195 : Y 10 ≤ 1078)
    (h0196 : 1422 ≤ Y 9)
    (h0202 : X 6 ≤ 384)
    (h0203 : 871 ≤ X 10)
    (h0207 : 1170 ≤ X 11)
    (h0209 : 1400 ≤ Y 11)
    (h0222 : X 10 ≤ 939)
    (h0223 : 1432 ≤ X 7)
    (h0224 : 664508 ≤ 711 * (X 1 - X 0) + 913 * (Y 1 - Y 0))
    (h0228 : 621392 ≤ (-423 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0))
    (h0235 : 650166 ≤ 583 * (X 2 - X 1) + (-954 : ℝ) * (Y 2 - Y 1))
    (h0238 : 660264 ≤ (-1134 : ℝ) * (X 5 - X 1) + 85 * (Y 5 - Y 1))
    (h0239 : 637415 ≤ (-485 : ℝ) * (X 6 - X 1) + 986 * (Y 6 - Y 1))
    (h0245 : 645166 ≤ 583 * (X 3 - X 2) + 947 * (Y 3 - Y 2))
    (h0254 : 626665 ≤ 586 * (X 4 - X 3) + (-912 : ℝ) * (Y 4 - Y 3))
    (h0269 : 642260 ≤ 649 * (X 6 - X 5) + 901 * (Y 6 - Y 5))
    : 651193 ≤ 1126 * (X 10 - X 6) + 115 * (Y 10 - Y 6) ∧ 650097 ≤ (-1122 : ℝ) * (X 10 - X 7) + 158 * (Y 10 - Y 7) ∧ 549560 ≤ (-262 : ℝ) * (X 11 - X 7) + 980 * (Y 11 - Y 7) ∧ 578006 ≤ 557 * (X 10 - X 9) + (-844 : ℝ) * (Y 10 - Y 9) ∧ 646299 ≤ 860 * (X 11 - X 10) + 822 * (Y 11 - Y 10) ∧ 261 ≤ X 0 ∧ Y 0 ≤ 11 ∧ 580 ≤ X 1 ∧ 485 ≤ Y 1 ∧ 891 ≤ X 2 ∧ Y 2 ≤ 5 ∧ 1186 ≤ X 3 ∧ 492 ≤ Y 3 := by
  have h0278 : 651193 ≤ 1126 * (X 10 - X 6) + 115 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 487) (b := 639) (c := 0) (d := 115)
      (dp 6 10 (by decide))
      (by linarith only [h0024, h0202, h0168, h0027, h0203, h0222, h0042, h0195])
      (by linarith only [h0024, h0202, h0168, h0027, h0203, h0222, h0042, h0195])
      (by linarith only [h0024, h0202, h0168, h0027, h0203, h0222, h0042, h0195])
      (by linarith only [h0024, h0202, h0168, h0027, h0203, h0222, h0042, h0195])
    linarith only [step]
  have h0282 : 650097 ≤ (-1122 : ℝ) * (X 10 - X 7) + 158 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := (-629 : ℝ)) (b := (-493 : ℝ)) (c := 0) (d := 158)
      (dp 7 10 (by decide))
      (by linarith only [h0223, h0029, h0170, h0031, h0203, h0222, h0042, h0195])
      (by linarith only [h0223, h0029, h0170, h0031, h0203, h0222, h0042, h0195])
      (by linarith only [h0223, h0029, h0170, h0031, h0203, h0222, h0042, h0195])
      (by linarith only [h0223, h0029, h0170, h0031, h0203, h0222, h0042, h0195])
    linarith only [step]
  have h0283 : 549560 ≤ (-262 : ℝ) * (X 11 - X 7) + 980 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-330 : ℝ)) (b := 68) (c := 400) (d := 580)
      (dp 7 11 (by decide))
      (by linarith only [h0223, h0029, h0170, h0031, h0207, h0045, h0209, h0047])
      (by linarith only [h0223, h0029, h0170, h0031, h0207, h0045, h0209, h0047])
      (by linarith only [h0223, h0029, h0170, h0031, h0207, h0045, h0209, h0047])
      (by linarith only [h0223, h0029, h0170, h0031, h0207, h0045, h0209, h0047])
    linarith only [step]
  have h0287 : 578006 ≤ 557 * (X 10 - X 9) + (-844 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 171) (b := 386) (c := (-500 : ℝ)) (d := (-344 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0183, h0037, h0196, h0039, h0203, h0222, h0042, h0195])
      (by linarith only [h0183, h0037, h0196, h0039, h0203, h0222, h0042, h0195])
      (by linarith only [h0183, h0037, h0196, h0039, h0203, h0222, h0042, h0195])
      (by linarith only [h0183, h0037, h0196, h0039, h0203, h0222, h0042, h0195])
    linarith only [step]
  have h0289 : 646299 ≤ 860 * (X 11 - X 10) + 822 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 231) (b := 629) (c := 322) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0203, h0222, h0042, h0195, h0207, h0045, h0209, h0047])
      (by linarith only [h0203, h0222, h0042, h0195, h0207, h0045, h0209, h0047])
      (by linarith only [h0203, h0222, h0042, h0195, h0207, h0045, h0209, h0047])
      (by linarith only [h0203, h0222, h0042, h0195, h0207, h0045, h0209, h0047])
    linarith only [step]
  have h0290 : 261 ≤ X 0 := by
    linarith only [h0002, h0054, h0010, h0020, h0027, h0228, h0235, h0238, h0239, h0269]
  have h0291 : Y 0 ≤ 11 := by
    linarith only [h0087, h0054, h0010, h0020, h0027, h0224, h0228, h0235, h0239, h0269]
  have h0292 : 580 ≤ X 1 := by
    linarith only [h0054, h0010, h0020, h0027, h0235, h0238, h0239, h0269]
  have h0293 : 485 ≤ Y 1 := by
    linarith only [h0054, h0010, h0020, h0027, h0235, h0238, h0239, h0269]
  have h0294 : 891 ≤ X 2 := by
    linarith only [h0002, h0010, h0020, h0024, h0027, h0224, h0228, h0235, h0239, h0269]
  have h0295 : Y 2 ≤ 5 := by
    linarith only [h0002, h0013, h0015, h0020, h0024, h0027, h0224, h0228, h0235, h0239, h0245, h0269]
  have h0296 : 1186 ≤ X 3 := by
    linarith only [h0002, h0010, h0015, h0020, h0024, h0027, h0224, h0228, h0235, h0239, h0245, h0269]
  have h0297 : 492 ≤ Y 3 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0024, h0027, h0224, h0228, h0235, h0239, h0245, h0254, h0269]
  exact ⟨h0278, h0282, h0283, h0287, h0289, h0290, h0291, h0292, h0293, h0294, h0295, h0296, h0297⟩

private theorem cut_133201131_13 (X Y : Fin 12 → ℝ)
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
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0054 : X 2 ≤ 901)
    (h0224 : 664508 ≤ 711 * (X 1 - X 0) + 913 * (Y 1 - Y 0))
    (h0228 : 621392 ≤ (-423 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0))
    (h0235 : 650166 ≤ 583 * (X 2 - X 1) + (-954 : ℝ) * (Y 2 - Y 1))
    (h0238 : 660264 ≤ (-1134 : ℝ) * (X 5 - X 1) + 85 * (Y 5 - Y 1))
    (h0239 : 637415 ≤ (-485 : ℝ) * (X 6 - X 1) + 986 * (Y 6 - Y 1))
    (h0245 : 645166 ≤ 583 * (X 3 - X 2) + 947 * (Y 3 - Y 2))
    (h0254 : 626665 ≤ 586 * (X 4 - X 3) + (-912 : ℝ) * (Y 4 - Y 3))
    (h0257 : 647280 ≤ 597 * (X 7 - X 3) + 950 * (Y 7 - Y 3))
    (h0260 : 708484 ≤ (-525 : ℝ) * (X 10 - X 3) + 1108 * (Y 10 - Y 3))
    (h0269 : 642260 ≤ 649 * (X 6 - X 5) + 901 * (Y 6 - Y 5))
    (h0276 : 614089 ≤ (-537 : ℝ) * (X 8 - X 6) + 938 * (Y 8 - Y 6))
    (h0277 : 634214 ≤ 569 * (X 9 - X 6) + 959 * (Y 9 - Y 6))
    (h0282 : 650097 ≤ (-1122 : ℝ) * (X 10 - X 7) + 158 * (Y 10 - Y 7))
    (h0287 : 578006 ≤ 557 * (X 10 - X 9) + (-844 : ℝ) * (Y 10 - Y 9))
    : 1477 ≤ X 4 ∧ Y 4 ≤ 15 ∧ X 5 ≤ 13 ∧ Y 5 ≤ 512 ∧ X 6 ≤ 312 ∧ 995 ≤ Y 6 ∧ 1475 ≤ X 7 ∧ 984 ≤ Y 7 ∧ X 8 ≤ 42 ∧ 1476 ≤ Y 8 ∧ 566 ≤ X 9 ∧ X 9 ≤ 640 ∧ 1477 ≤ Y 9 := by
  have h0298 : 1477 ≤ X 4 := by
    linarith only [h0002, h0010, h0015, h0018, h0020, h0024, h0027, h0224, h0228, h0235, h0239, h0245, h0254, h0269]
  have h0299 : Y 4 ≤ 15 := by
    linarith only [h0002, h0010, h0015, h0017, h0020, h0024, h0027, h0224, h0228, h0235, h0239, h0245, h0254, h0269]
  have h0300 : X 5 ≤ 13 := by
    linarith only [h0002, h0054, h0010, h0022, h0027, h0224, h0228, h0235, h0239, h0269]
  have h0301 : Y 5 ≤ 512 := by
    linarith only [h0054, h0010, h0020, h0027, h0235, h0238, h0239, h0269]
  have h0302 : X 6 ≤ 312 := by
    linarith only [h0054, h0010, h0020, h0027, h0235, h0238, h0239, h0269]
  have h0303 : 995 ≤ Y 6 := by
    linarith only [h0002, h0054, h0010, h0020, h0022, h0224, h0228, h0235, h0239, h0269]
  have h0304 : 1475 ≤ X 7 := by
    linarith only [h0002, h0010, h0015, h0020, h0024, h0027, h0031, h0224, h0228, h0235, h0239, h0245, h0257, h0269]
  have h0305 : 984 ≤ Y 7 := by
    linarith only [h0002, h0010, h0015, h0020, h0024, h0027, h0029, h0224, h0228, h0235, h0239, h0245, h0257, h0269]
  have h0306 : X 8 ≤ 42 := by
    linarith only [h0054, h0010, h0020, h0027, h0035, h0235, h0238, h0239, h0269, h0276]
  have h0307 : 1476 ≤ Y 8 := by
    linarith only [h0054, h0010, h0020, h0027, h0032, h0235, h0238, h0239, h0269, h0276]
  have h0308 : 566 ≤ X 9 := by
    linarith only [h0002, h0054, h0010, h0020, h0022, h0039, h0224, h0228, h0235, h0239, h0269, h0277]
  have h0309 : X 9 ≤ 640 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0024, h0027, h0029, h0039, h0224, h0228, h0235, h0239, h0245, h0254, h0257, h0260, h0269, h0282, h0287]
  have h0310 : 1477 ≤ Y 9 := by
    linarith only [h0002, h0010, h0013, h0017, h0018, h0020, h0024, h0029, h0224, h0228, h0235, h0239, h0245, h0254, h0257, h0260, h0269, h0277, h0282, h0287]
  exact ⟨h0298, h0299, h0300, h0301, h0302, h0303, h0304, h0305, h0306, h0307, h0308, h0309, h0310⟩

private theorem cut_133201131_14 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0015 : Y 3 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0042 : 1000 ≤ Y 10)
    (h0047 : Y 11 ≤ 1500)
    (h0054 : X 2 ≤ 901)
    (h0224 : 664508 ≤ 711 * (X 1 - X 0) + 913 * (Y 1 - Y 0))
    (h0228 : 621392 ≤ (-423 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0))
    (h0235 : 650166 ≤ 583 * (X 2 - X 1) + (-954 : ℝ) * (Y 2 - Y 1))
    (h0239 : 637415 ≤ (-485 : ℝ) * (X 6 - X 1) + 986 * (Y 6 - Y 1))
    (h0245 : 645166 ≤ 583 * (X 3 - X 2) + 947 * (Y 3 - Y 2))
    (h0257 : 647280 ≤ 597 * (X 7 - X 3) + 950 * (Y 7 - Y 3))
    (h0269 : 642260 ≤ 649 * (X 6 - X 5) + 901 * (Y 6 - Y 5))
    (h0277 : 634214 ≤ 569 * (X 9 - X 6) + 959 * (Y 9 - Y 6))
    (h0278 : 651193 ≤ 1126 * (X 10 - X 6) + 115 * (Y 10 - Y 6))
    (h0282 : 650097 ≤ (-1122 : ℝ) * (X 10 - X 7) + 158 * (Y 10 - Y 7))
    (h0283 : 549560 ≤ (-262 : ℝ) * (X 11 - X 7) + 980 * (Y 11 - Y 7))
    (h0287 : 578006 ≤ 557 * (X 10 - X 9) + (-844 : ℝ) * (Y 10 - Y 9))
    (h0289 : 646299 ≤ 860 * (X 11 - X 10) + 822 * (Y 11 - Y 10))
    (h0302 : X 6 ≤ 312)
    (h0303 : 995 ≤ Y 6)
    (h0304 : 1475 ≤ X 7)
    (h0305 : 984 ≤ Y 7)
    (h0308 : 566 ≤ X 9)
    (h0309 : X 9 ≤ 640)
    (h0310 : 1477 ≤ Y 9)
    : X 10 ≤ 931 ∧ 1461 ≤ Y 11 ∧ X 11 ≤ 1229 ∧ 591 ≤ X 9 ∧ Y 10 ≤ 1027 ∧ 299 < (X 10 - X 9) ∧ X 9 ≤ 632 := by
  have h0311 : 876 ≤ X 10 := by
    linarith only [h0020, h0022, h0024, h0039, h0269, h0277, h0278, h0287]
  have h0312 : X 10 ≤ 931 := by
    linarith only [h0002, h0010, h0015, h0020, h0024, h0027, h0029, h0039, h0224, h0228, h0235, h0239, h0245, h0257, h0269, h0277, h0282, h0287]
  have h0313 : Y 10 ≤ 1056 := by
    linarith only [h0002, h0054, h0010, h0015, h0020, h0022, h0029, h0039, h0224, h0228, h0235, h0239, h0245, h0257, h0269, h0277, h0282, h0287]
  have h0314 : X 11 ≤ 1332 := by
    linarith only [h0002, h0010, h0015, h0020, h0024, h0027, h0029, h0047, h0224, h0228, h0235, h0239, h0245, h0257, h0269, h0283]
  have h0315 : 1461 ≤ Y 11 := by
    linarith only [h0002, h0010, h0015, h0020, h0024, h0027, h0029, h0042, h0224, h0228, h0235, h0239, h0245, h0257, h0269, h0278, h0283, h0289]
  have h0316 : 271 < (X 7 - X 11) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 11)) (b := 516) (dp 11 7 (by decide))
    · linarith only [h0314, h0304]
    · linarith only [h0315, h0047, h0305, h0031]
    · linarith only [h0315, h0047, h0305, h0031]
    · norm_num
  have h0317 : X 11 ≤ 1229 := by
    linarith only [h0316, h0029]
  have h0318 : 291 < (X 9 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 6)) (b := 505) (dp 6 9 (by decide))
    · linarith only [h0302, h0308]
    · linarith only [h0303, h0027, h0310, h0039]
    · linarith only [h0303, h0027, h0310, h0039]
    · norm_num
  have h0319 : 591 ≤ X 9 := by
    linarith only [h0318, h0024]
  have h0320 : 473 < (Y 9 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 9 - X 10)) (b := 340) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0313, h0310]
    · linarith only [h0311, h0312, h0319, h0309]
    · linarith only [h0311, h0312, h0319, h0309]
    · norm_num
  have h0321 : Y 10 ≤ 1027 := by
    linarith only [h0320, h0039]
  have h0322 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0309, h0311]
    · linarith only [h0310, h0039, h0042, h0321]
    · linarith only [h0310, h0039, h0042, h0321]
    · norm_num
  have h0323 : X 9 ≤ 632 := by
    linarith only [h0322, h0312]
  exact ⟨h0312, h0315, h0317, h0319, h0321, h0322, h0323⟩

private theorem cut_133201131_15 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0035 : Y 8 ≤ 1500)
    (h0042 : 1000 ≤ Y 10)
    (h0047 : Y 11 ≤ 1500)
    (h0207 : 1170 ≤ X 11)
    (h0290 : 261 ≤ X 0)
    (h0291 : Y 0 ≤ 11)
    (h0300 : X 5 ≤ 13)
    (h0301 : Y 5 ≤ 512)
    (h0302 : X 6 ≤ 312)
    (h0303 : 995 ≤ Y 6)
    (h0304 : 1475 ≤ X 7)
    (h0305 : 984 ≤ Y 7)
    (h0306 : X 8 ≤ 42)
    (h0307 : 1476 ≤ Y 8)
    (h0310 : 1477 ≤ Y 9)
    (h0312 : X 10 ≤ 931)
    (h0315 : 1461 ≤ Y 11)
    (h0317 : X 11 ≤ 1229)
    (h0319 : 591 ≤ X 9)
    (h0321 : Y 10 ≤ 1027)
    (h0322 : 299 < (X 10 - X 9))
    (h0323 : X 9 ≤ 632)
    : 890 ≤ X 10 ∧ X 8 ≤ 21 ∧ 1189 ≤ X 11 ∧ 279 ≤ X 0 ∧ 1477 ≤ Y 11 ∧ X 10 ≤ 919 ∧ 482 < (Y 9 - Y 10) := by
  have h0324 : 890 ≤ X 10 := by
    linarith only [h0322, h0319]
  have h0325 : 291 < (X 6 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 8)) (b := 505) (dp 8 6 (by decide))
    · linarith only [h0306, h0024]
    · linarith only [h0307, h0035, h0303, h0027]
    · linarith only [h0307, h0035, h0303, h0027]
    · norm_num
  have h0326 : X 8 ≤ 21 := by
    linarith only [h0325, h0302]
  have h0327 : 299 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 500) (dp 10 11 (by decide))
    · linarith only [h0312, h0207]
    · linarith only [h0042, h0321, h0315, h0047]
    · linarith only [h0042, h0321, h0315, h0047]
    · norm_num
  have h0328 : X 10 ≤ 930 := by
    linarith only [h0327, h0317]
  have h0329 : 1189 ≤ X 11 := by
    linarith only [h0327, h0324]
  have h0330 : 279 < (X 0 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 0 - Y 5)) (b := 512) (dp 5 0 (by decide))
    · linarith only [h0300, h0290]
    · linarith only [h0022, h0301, h0002, h0291]
    · linarith only [h0022, h0301, h0002, h0291]
    · norm_num
  have h0331 : 279 ≤ X 0 := by
    linarith only [h0330, h0020]
  have h0332 : 493 < (Y 11 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 11 - X 7)) (b := 311) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0315]
    · linarith only [h0304, h0029, h0329, h0317]
    · linarith only [h0304, h0029, h0329, h0317]
    · norm_num
  have h0333 : 1477 ≤ Y 11 := by
    linarith only [h0332, h0305]
  have h0334 : 581 < (X 7 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 10)) (b := 43) (dp 10 7 (by decide))
    · linarith only [h0328, h0304]
    · linarith only [h0042, h0321, h0305, h0031]
    · linarith only [h0042, h0321, h0305, h0031]
    · norm_num
  have h0335 : X 10 ≤ 919 := by
    linarith only [h0334, h0029]
  have h0336 : 482 < (Y 9 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 9 - X 10)) (b := 328) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0321, h0310]
    · linarith only [h0324, h0335, h0319, h0323]
    · linarith only [h0324, h0335, h0319, h0323]
    · norm_num
  exact ⟨h0324, h0326, h0329, h0331, h0333, h0335, h0336⟩

private theorem cut_133201131_16 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0039 : Y 9 ≤ 1500)
    (h0042 : 1000 ≤ Y 10)
    (h0291 : Y 0 ≤ 11)
    (h0296 : 1186 ≤ X 3)
    (h0297 : 492 ≤ Y 3)
    (h0298 : 1477 ≤ X 4)
    (h0299 : Y 4 ≤ 15)
    (h0300 : X 5 ≤ 13)
    (h0301 : Y 5 ≤ 512)
    (h0302 : X 6 ≤ 312)
    (h0303 : 995 ≤ Y 6)
    (h0307 : 1476 ≤ Y 8)
    (h0323 : X 9 ≤ 632)
    (h0324 : 890 ≤ X 10)
    (h0326 : X 8 ≤ 21)
    (h0331 : 279 ≤ X 0)
    (h0335 : X 10 ≤ 919)
    (h0336 : 482 < (Y 9 - Y 10))
    : Y 10 ≤ 1018 ∧ 1482 ≤ Y 9 ∧ X 9 ≤ 620 ∧ 1487 ≤ Y 8 ∧ 1485 ≤ X 4 ∧ Y 4 ≤ 9 ∧ Y 5 ≤ 508 ∧ 286 < (X 0 - X 5) := by
  have h0337 : Y 10 ≤ 1018 := by
    linarith only [h0336, h0039]
  have h0338 : 1482 ≤ Y 9 := by
    linarith only [h0336, h0042]
  have h0339 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0323, h0324]
    · linarith only [h0338, h0039, h0042, h0337]
    · linarith only [h0338, h0039, h0042, h0337]
    · norm_num
  have h0340 : X 9 ≤ 620 := by
    linarith only [h0339, h0335]
  have h0341 : 492 < (Y 8 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 8 - X 6)) (b := 312) (by simpa only [add_comm] using dp 6 8 (by decide : (6 : Fin 12) ≠ 8))
    · linarith only [h0027, h0307]
    · linarith only [h0024, h0302, h0032, h0326]
    · linarith only [h0024, h0302, h0032, h0326]
    · norm_num
  have h0342 : 1487 ≤ Y 8 := by
    linarith only [h0341, h0303]
  have h0343 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0298]
    · linarith only [h0297, h0015, h0018, h0299]
    · linarith only [h0297, h0015, h0018, h0299]
    · norm_num
  have h0344 : 1485 ≤ X 4 := by
    linarith only [h0343, h0296]
  have h0345 : 491 < (Y 3 - Y 4) := by
    apply directed_gap (s := 100) (v := (X 3 - X 4)) (b := 314) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0299, h0297]
    · linarith only [h0344, h0017, h0296, h0013]
    · linarith only [h0344, h0017, h0296, h0013]
    · norm_num
  have h0346 : Y 4 ≤ 9 := by
    linarith only [h0345, h0015]
  have h0347 : 492 < (Y 6 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 6 - X 5)) (b := 312) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0301, h0303]
    · linarith only [h0020, h0300, h0024, h0302]
    · linarith only [h0020, h0300, h0024, h0302]
    · norm_num
  have h0348 : Y 5 ≤ 508 := by
    linarith only [h0347, h0027]
  have h0349 : 286 < (X 0 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 0 - Y 5)) (b := 508) (dp 5 0 (by decide))
    · linarith only [h0300, h0331]
    · linarith only [h0022, h0348, h0002, h0291]
    · linarith only [h0022, h0348, h0002, h0291]
    · norm_num
  exact ⟨h0337, h0338, h0340, h0342, h0344, h0346, h0348, h0349⟩

private theorem cut_133201131_17 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0054 : X 2 ≤ 901)
    (h0087 : X 1 ≤ 602)
    (h0185 : X 0 ≤ 303)
    (h0291 : Y 0 ≤ 11)
    (h0292 : 580 ≤ X 1)
    (h0293 : 485 ≤ Y 1)
    (h0294 : 891 ≤ X 2)
    (h0295 : Y 2 ≤ 5)
    (h0296 : 1186 ≤ X 3)
    (h0297 : 492 ≤ Y 3)
    (h0300 : X 5 ≤ 13)
    (h0344 : 1485 ≤ X 4)
    (h0346 : Y 4 ≤ 9)
    (h0348 : Y 5 ≤ 508)
    (h0349 : 286 < (X 0 - X 5))
    : 490 ≤ Y 1 ∧ 585 ≤ X 1 ∧ 1190 ≤ X 3 ∧ 1489 ≤ X 4 ∧ 669112 ≤ 598 * (X 1 - X 0) + 980 * (Y 1 - Y 0) ∧ 671639 ≤ (-576 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0) ∧ 673824 ≤ 605 * (X 2 - X 1) + (-985 : ℝ) * (Y 2 - Y 1) := by
  have h0350 : 286 ≤ X 0 := by
    linarith only [h0349, h0020]
  have h0351 : 490 < (Y 1 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 1 - X 0)) (b := 316) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0291, h0293]
    · linarith only [h0350, h0185, h0292, h0087]
    · linarith only [h0350, h0185, h0292, h0087]
    · norm_num
  have h0352 : Y 0 ≤ 10 := by
    linarith only [h0351, h0007]
  have h0353 : 490 ≤ Y 1 := by
    linarith only [h0351, h0002]
  have h0354 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0185, h0292]
    · linarith only [h0002, h0352, h0353, h0007]
    · linarith only [h0002, h0352, h0353, h0007]
    · norm_num
  have h0355 : 585 ≤ X 1 := by
    linarith only [h0354, h0350]
  have h0356 : 299 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 500) (dp 2 3 (by decide))
    · linarith only [h0054, h0296]
    · linarith only [h0010, h0295, h0297, h0015]
    · linarith only [h0010, h0295, h0297, h0015]
    · norm_num
  have h0357 : 1190 ≤ X 3 := by
    linarith only [h0356, h0294]
  have h0358 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0344]
    · linarith only [h0297, h0015, h0018, h0346]
    · linarith only [h0297, h0015, h0018, h0346]
    · norm_num
  have h0359 : 1489 ≤ X 4 := by
    linarith only [h0358, h0357]
  have h0360 : 669112 ≤ 598 * (X 1 - X 0) + 980 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 282) (b := 316) (c := 480) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0350, h0185, h0002, h0352, h0355, h0087, h0353, h0007])
      (by linarith only [h0350, h0185, h0002, h0352, h0355, h0087, h0353, h0007])
      (by linarith only [h0350, h0185, h0002, h0352, h0355, h0087, h0353, h0007])
      (by linarith only [h0350, h0185, h0002, h0352, h0355, h0087, h0353, h0007])
    linarith only [step]
  have h0364 : 671639 ≤ (-576 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-303 : ℝ)) (b := (-273 : ℝ)) (c := 490) (d := 508)
      (dp 0 5 (by decide))
      (by linarith only [h0350, h0185, h0002, h0352, h0020, h0300, h0022, h0348])
      (by linarith only [h0350, h0185, h0002, h0352, h0020, h0300, h0022, h0348])
      (by linarith only [h0350, h0185, h0002, h0352, h0020, h0300, h0022, h0348])
      (by linarith only [h0350, h0185, h0002, h0352, h0020, h0300, h0022, h0348])
    linarith only [step]
  have h0371 : 673824 ≤ 605 * (X 2 - X 1) + (-985 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 289) (b := 316) (c := (-500 : ℝ)) (d := (-485 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0355, h0087, h0353, h0007, h0294, h0054, h0010, h0295])
      (by linarith only [h0355, h0087, h0353, h0007, h0294, h0054, h0010, h0295])
      (by linarith only [h0355, h0087, h0353, h0007, h0294, h0054, h0010, h0295])
      (by linarith only [h0355, h0087, h0353, h0007, h0294, h0054, h0010, h0295])
    linarith only [step]
  exact ⟨h0353, h0355, h0357, h0359, h0360, h0364, h0371⟩

private theorem cut_133201131_18 (X Y : Fin 12 → ℝ)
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
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0042 : 1000 ≤ Y 10)
    (h0047 : Y 11 ≤ 1500)
    (h0054 : X 2 ≤ 901)
    (h0087 : X 1 ≤ 602)
    (h0294 : 891 ≤ X 2)
    (h0295 : Y 2 ≤ 5)
    (h0297 : 492 ≤ Y 3)
    (h0300 : X 5 ≤ 13)
    (h0302 : X 6 ≤ 312)
    (h0303 : 995 ≤ Y 6)
    (h0304 : 1475 ≤ X 7)
    (h0305 : 984 ≤ Y 7)
    (h0317 : X 11 ≤ 1229)
    (h0319 : 591 ≤ X 9)
    (h0324 : 890 ≤ X 10)
    (h0326 : X 8 ≤ 21)
    (h0329 : 1189 ≤ X 11)
    (h0333 : 1477 ≤ Y 11)
    (h0335 : X 10 ≤ 919)
    (h0337 : Y 10 ≤ 1018)
    (h0338 : 1482 ≤ Y 9)
    (h0340 : X 9 ≤ 620)
    (h0342 : 1487 ≤ Y 8)
    (h0346 : Y 4 ≤ 9)
    (h0348 : Y 5 ≤ 508)
    (h0353 : 490 ≤ Y 1)
    (h0355 : 585 ≤ X 1)
    (h0357 : 1190 ≤ X 3)
    (h0359 : 1489 ≤ X 4)
    (h0360 : 669112 ≤ 598 * (X 1 - X 0) + 980 * (Y 1 - Y 0))
    (h0364 : 671639 ≤ (-576 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0))
    (h0371 : 673824 ≤ 605 * (X 2 - X 1) + (-985 : ℝ) * (Y 2 - Y 1))
    : 674896 ≤ (-575 : ℝ) * (X 6 - X 1) + 1005 * (Y 6 - Y 1) ∧ 700192 ≤ 622 * (X 10 - X 1) + 1028 * (Y 10 - Y 1) ∧ 672801 ≤ 598 * (X 3 - X 2) + 987 * (Y 3 - Y 2) ∧ 671090 ≤ 599 * (X 4 - X 3) + (-983 : ℝ) * (Y 4 - Y 3) ∧ 671122 ≤ 585 * (X 7 - X 3) + 992 * (Y 7 - Y 3) ∧ 687010 ≤ (-581 : ℝ) * (X 10 - X 3) + 1026 * (Y 10 - Y 3) ∧ 673044 ≤ 599 * (X 6 - X 5) + 987 * (Y 6 - Y 5) ∧ 672983 ≤ (-591 : ℝ) * (X 8 - X 6) + 992 * (Y 8 - Y 6) ∧ 672690 ≤ 599 * (X 9 - X 6) + 987 * (Y 9 - Y 6) ∧ 662638 ≤ (-557 : ℝ) * (X 11 - X 7) + 993 * (Y 11 - Y 7) ∧ 660560 ≤ 598 * (X 10 - X 9) + (-964 : ℝ) * (Y 10 - Y 9) ∧ 661030 ≤ 609 * (X 11 - X 10) + 959 * (Y 11 - Y 10) ∧ 298 ≤ X 0 := by
  have h0375 : 674896 ≤ (-575 : ℝ) * (X 6 - X 1) + 1005 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-273 : ℝ)) (c := 495) (d := 510)
      (dp 1 6 (by decide))
      (by linarith only [h0355, h0087, h0353, h0007, h0024, h0302, h0303, h0027])
      (by linarith only [h0355, h0087, h0353, h0007, h0024, h0302, h0303, h0027])
      (by linarith only [h0355, h0087, h0353, h0007, h0024, h0302, h0303, h0027])
      (by linarith only [h0355, h0087, h0353, h0007, h0024, h0302, h0303, h0027])
    linarith only [step]
  have h0379 : 700192 ≤ 622 * (X 10 - X 1) + 1028 * (Y 10 - Y 1) := by
    have step := scaled_secant (a := 288) (b := 334) (c := 500) (d := 528)
      (dp 1 10 (by decide))
      (by linarith only [h0355, h0087, h0353, h0007, h0324, h0335, h0042, h0337])
      (by linarith only [h0355, h0087, h0353, h0007, h0324, h0335, h0042, h0337])
      (by linarith only [h0355, h0087, h0353, h0007, h0324, h0335, h0042, h0337])
      (by linarith only [h0355, h0087, h0353, h0007, h0324, h0335, h0042, h0337])
    linarith only [step]
  have h0381 : 672801 ≤ 598 * (X 3 - X 2) + 987 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 289) (b := 309) (c := 487) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0294, h0054, h0010, h0295, h0357, h0013, h0297, h0015])
      (by linarith only [h0294, h0054, h0010, h0295, h0357, h0013, h0297, h0015])
      (by linarith only [h0294, h0054, h0010, h0295, h0357, h0013, h0297, h0015])
      (by linarith only [h0294, h0054, h0010, h0295, h0357, h0013, h0297, h0015])
    linarith only [step]
  have h0390 : 671090 ≤ 599 * (X 4 - X 3) + (-983 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 289) (b := 310) (c := (-500 : ℝ)) (d := (-483 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0357, h0013, h0297, h0015, h0359, h0017, h0018, h0346])
      (by linarith only [h0357, h0013, h0297, h0015, h0359, h0017, h0018, h0346])
      (by linarith only [h0357, h0013, h0297, h0015, h0359, h0017, h0018, h0346])
      (by linarith only [h0357, h0013, h0297, h0015, h0359, h0017, h0018, h0346])
    linarith only [step]
  have h0393 : 671122 ≤ 585 * (X 7 - X 3) + 992 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 275) (b := 310) (c := 484) (d := 508)
      (dp 3 7 (by decide))
      (by linarith only [h0357, h0013, h0297, h0015, h0304, h0029, h0305, h0031])
      (by linarith only [h0357, h0013, h0297, h0015, h0304, h0029, h0305, h0031])
      (by linarith only [h0357, h0013, h0297, h0015, h0304, h0029, h0305, h0031])
      (by linarith only [h0357, h0013, h0297, h0015, h0304, h0029, h0305, h0031])
    linarith only [step]
  have h0396 : 687010 ≤ (-581 : ℝ) * (X 10 - X 3) + 1026 * (Y 10 - Y 3) := by
    have step := scaled_secant (a := (-310 : ℝ)) (b := (-271 : ℝ)) (c := 500) (d := 526)
      (dp 3 10 (by decide))
      (by linarith only [h0357, h0013, h0297, h0015, h0324, h0335, h0042, h0337])
      (by linarith only [h0357, h0013, h0297, h0015, h0324, h0335, h0042, h0337])
      (by linarith only [h0357, h0013, h0297, h0015, h0324, h0335, h0042, h0337])
      (by linarith only [h0357, h0013, h0297, h0015, h0324, h0335, h0042, h0337])
    linarith only [step]
  have h0405 : 673044 ≤ 599 * (X 6 - X 5) + 987 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 287) (b := 312) (c := 487) (d := 500)
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0300, h0022, h0348, h0024, h0302, h0303, h0027])
      (by linarith only [h0020, h0300, h0022, h0348, h0024, h0302, h0303, h0027])
      (by linarith only [h0020, h0300, h0022, h0348, h0024, h0302, h0303, h0027])
      (by linarith only [h0020, h0300, h0022, h0348, h0024, h0302, h0303, h0027])
    linarith only [step]
  have h0412 : 672983 ≤ (-591 : ℝ) * (X 8 - X 6) + 992 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := (-312 : ℝ)) (b := (-279 : ℝ)) (c := 487) (d := 505)
      (dp 6 8 (by decide))
      (by linarith only [h0024, h0302, h0303, h0027, h0032, h0326, h0342, h0035])
      (by linarith only [h0024, h0302, h0303, h0027, h0032, h0326, h0342, h0035])
      (by linarith only [h0024, h0302, h0303, h0027, h0032, h0326, h0342, h0035])
      (by linarith only [h0024, h0302, h0303, h0027, h0032, h0326, h0342, h0035])
    linarith only [step]
  have h0413 : 672690 ≤ 599 * (X 9 - X 6) + 987 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := 279) (b := 320) (c := 482) (d := 505)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0302, h0303, h0027, h0319, h0340, h0338, h0039])
      (by linarith only [h0024, h0302, h0303, h0027, h0319, h0340, h0338, h0039])
      (by linarith only [h0024, h0302, h0303, h0027, h0319, h0340, h0338, h0039])
      (by linarith only [h0024, h0302, h0303, h0027, h0319, h0340, h0338, h0039])
    linarith only [step]
  have h0419 : 662638 ≤ (-557 : ℝ) * (X 11 - X 7) + 993 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-311 : ℝ)) (b := (-246 : ℝ)) (c := 477) (d := 516)
      (dp 7 11 (by decide))
      (by linarith only [h0304, h0029, h0305, h0031, h0329, h0317, h0333, h0047])
      (by linarith only [h0304, h0029, h0305, h0031, h0329, h0317, h0333, h0047])
      (by linarith only [h0304, h0029, h0305, h0031, h0329, h0317, h0333, h0047])
      (by linarith only [h0304, h0029, h0305, h0031, h0329, h0317, h0333, h0047])
    linarith only [step]
  have h0423 : 660560 ≤ 598 * (X 10 - X 9) + (-964 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 270) (b := 328) (c := (-500 : ℝ)) (d := (-464 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0319, h0340, h0338, h0039, h0324, h0335, h0042, h0337])
      (by linarith only [h0319, h0340, h0338, h0039, h0324, h0335, h0042, h0337])
      (by linarith only [h0319, h0340, h0338, h0039, h0324, h0335, h0042, h0337])
      (by linarith only [h0319, h0340, h0338, h0039, h0324, h0335, h0042, h0337])
    linarith only [step]
  have h0425 : 661030 ≤ 609 * (X 11 - X 10) + 959 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 270) (b := 339) (c := 459) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0324, h0335, h0042, h0337, h0329, h0317, h0333, h0047])
      (by linarith only [h0324, h0335, h0042, h0337, h0329, h0317, h0333, h0047])
      (by linarith only [h0324, h0335, h0042, h0337, h0329, h0317, h0333, h0047])
      (by linarith only [h0324, h0335, h0042, h0337, h0329, h0317, h0333, h0047])
    linarith only [step]
  have h0426 : 298 ≤ X 0 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0360, h0364, h0371, h0375, h0381, h0405]
  exact ⟨h0375, h0379, h0381, h0390, h0393, h0396, h0405, h0412, h0413, h0419, h0423, h0425, h0426⟩

private theorem cut_133201131_19 (X Y : Fin 12 → ℝ)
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
    (h0360 : 669112 ≤ 598 * (X 1 - X 0) + 980 * (Y 1 - Y 0))
    (h0364 : 671639 ≤ (-576 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0))
    (h0371 : 673824 ≤ 605 * (X 2 - X 1) + (-985 : ℝ) * (Y 2 - Y 1))
    (h0375 : 674896 ≤ (-575 : ℝ) * (X 6 - X 1) + 1005 * (Y 6 - Y 1))
    (h0381 : 672801 ≤ 598 * (X 3 - X 2) + 987 * (Y 3 - Y 2))
    (h0390 : 671090 ≤ 599 * (X 4 - X 3) + (-983 : ℝ) * (Y 4 - Y 3))
    (h0405 : 673044 ≤ 599 * (X 6 - X 5) + 987 * (Y 6 - Y 5))
    : X 0 ≤ 301 ∧ Y 0 ≤ 1 ∧ 599 ≤ X 1 ∧ X 1 ≤ 601 ∧ 499 ≤ Y 1 ∧ 899 ≤ X 2 ∧ Y 2 ≤ 1 ∧ 1199 ≤ X 3 ∧ 499 ≤ Y 3 ∧ 1499 ≤ X 4 ∧ Y 4 ≤ 1 ∧ X 5 ≤ 1 ∧ Y 5 ≤ 501 := by
  have h0427 : X 0 ≤ 301 := by
    linarith only [h0002, h0007, h0010, h0013, h0015, h0360, h0371, h0381]
  have h0428 : Y 0 ≤ 1 := by
    linarith only [h0007, h0010, h0013, h0015, h0020, h0027, h0360, h0364, h0371, h0375, h0381, h0405]
  have h0429 : 599 ≤ X 1 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0360, h0364, h0371, h0375, h0381, h0405]
  have h0430 : X 1 ≤ 601 := by
    linarith only [h0007, h0010, h0013, h0015, h0371, h0381]
  have h0431 : 499 ≤ Y 1 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0360, h0364, h0371, h0375, h0381, h0405]
  have h0432 : 899 ≤ X 2 := by
    linarith only [h0002, h0010, h0020, h0024, h0027, h0360, h0364, h0371, h0375, h0405]
  have h0433 : Y 2 ≤ 1 := by
    linarith only [h0002, h0013, h0015, h0020, h0024, h0027, h0360, h0364, h0371, h0375, h0381, h0405]
  have h0434 : 1199 ≤ X 3 := by
    linarith only [h0002, h0010, h0015, h0020, h0024, h0027, h0360, h0364, h0371, h0375, h0381, h0405]
  have h0435 : 499 ≤ Y 3 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0024, h0027, h0360, h0364, h0371, h0375, h0381, h0390, h0405]
  have h0436 : 1499 ≤ X 4 := by
    linarith only [h0002, h0010, h0015, h0018, h0020, h0024, h0027, h0360, h0364, h0371, h0375, h0381, h0390, h0405]
  have h0437 : Y 4 ≤ 1 := by
    linarith only [h0002, h0010, h0015, h0017, h0020, h0024, h0027, h0360, h0364, h0371, h0375, h0381, h0390, h0405]
  have h0438 : X 5 ≤ 1 := by
    linarith only [h0002, h0010, h0013, h0015, h0022, h0027, h0360, h0364, h0371, h0375, h0381, h0405]
  have h0439 : Y 5 ≤ 501 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0360, h0364, h0371, h0375, h0381, h0405]
  exact ⟨h0427, h0428, h0429, h0430, h0431, h0432, h0433, h0434, h0435, h0436, h0437, h0438, h0439⟩

private theorem cut_133201131_20 (X Y : Fin 12 → ℝ)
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
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0042 : 1000 ≤ Y 10)
    (h0047 : Y 11 ≤ 1500)
    (h0360 : 669112 ≤ 598 * (X 1 - X 0) + 980 * (Y 1 - Y 0))
    (h0364 : 671639 ≤ (-576 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0))
    (h0371 : 673824 ≤ 605 * (X 2 - X 1) + (-985 : ℝ) * (Y 2 - Y 1))
    (h0375 : 674896 ≤ (-575 : ℝ) * (X 6 - X 1) + 1005 * (Y 6 - Y 1))
    (h0379 : 700192 ≤ 622 * (X 10 - X 1) + 1028 * (Y 10 - Y 1))
    (h0381 : 672801 ≤ 598 * (X 3 - X 2) + 987 * (Y 3 - Y 2))
    (h0390 : 671090 ≤ 599 * (X 4 - X 3) + (-983 : ℝ) * (Y 4 - Y 3))
    (h0393 : 671122 ≤ 585 * (X 7 - X 3) + 992 * (Y 7 - Y 3))
    (h0396 : 687010 ≤ (-581 : ℝ) * (X 10 - X 3) + 1026 * (Y 10 - Y 3))
    (h0405 : 673044 ≤ 599 * (X 6 - X 5) + 987 * (Y 6 - Y 5))
    (h0412 : 672983 ≤ (-591 : ℝ) * (X 8 - X 6) + 992 * (Y 8 - Y 6))
    (h0413 : 672690 ≤ 599 * (X 9 - X 6) + 987 * (Y 9 - Y 6))
    (h0419 : 662638 ≤ (-557 : ℝ) * (X 11 - X 7) + 993 * (Y 11 - Y 7))
    (h0423 : 660560 ≤ 598 * (X 10 - X 9) + (-964 : ℝ) * (Y 10 - Y 9))
    (h0425 : 661030 ≤ 609 * (X 11 - X 10) + 959 * (Y 11 - Y 10))
    : X 6 ≤ 301 ∧ 999 ≤ Y 6 ∧ 1498 ≤ X 7 ∧ 999 ≤ Y 7 ∧ X 8 ≤ 2 ∧ 1499 ≤ Y 8 ∧ 598 ≤ X 9 ∧ X 9 ≤ 603 ∧ 1498 ≤ Y 9 ∧ 898 ≤ X 10 ∧ X 10 ≤ 904 ∧ Y 10 ≤ 1003 ∧ 1196 ≤ X 11 := by
  have h0440 : X 6 ≤ 301 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0360, h0364, h0371, h0375, h0381, h0405]
  have h0441 : 999 ≤ Y 6 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0022, h0360, h0364, h0371, h0375, h0381, h0405]
  have h0442 : 1498 ≤ X 7 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0024, h0027, h0031, h0360, h0364, h0371, h0375, h0381, h0390, h0393, h0405]
  have h0443 : 999 ≤ Y 7 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0024, h0027, h0029, h0360, h0364, h0371, h0375, h0381, h0390, h0393, h0405]
  have h0444 : X 8 ≤ 2 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0035, h0360, h0364, h0371, h0375, h0381, h0405, h0412]
  have h0445 : 1499 ≤ Y 8 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0027, h0032, h0360, h0364, h0371, h0375, h0381, h0405, h0412]
  have h0446 : 598 ≤ X 9 := by
    linarith only [h0020, h0022, h0039, h0405, h0413]
  have h0447 : X 9 ≤ 603 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0024, h0027, h0029, h0039, h0047, h0360, h0364, h0371, h0375, h0381, h0390, h0393, h0396, h0405, h0419, h0423, h0425]
  have h0448 : 1498 ≤ Y 9 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0022, h0024, h0029, h0047, h0360, h0364, h0371, h0375, h0381, h0390, h0393, h0396, h0405, h0413, h0419, h0423, h0425]
  have h0449 : 898 ≤ X 10 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0039, h0042, h0360, h0364, h0371, h0379, h0381, h0405, h0413, h0423]
  have h0450 : X 10 ≤ 904 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0024, h0027, h0029, h0047, h0360, h0364, h0371, h0375, h0381, h0390, h0393, h0396, h0405, h0419, h0425]
  have h0451 : Y 10 ≤ 1003 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0024, h0027, h0029, h0039, h0047, h0360, h0364, h0371, h0375, h0381, h0390, h0393, h0405, h0413, h0419, h0423, h0425]
  have h0452 : 1196 ≤ X 11 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0039, h0042, h0047, h0360, h0364, h0371, h0379, h0381, h0405, h0413, h0423, h0425]
  exact ⟨h0440, h0441, h0442, h0443, h0444, h0445, h0446, h0447, h0448, h0449, h0450, h0451, h0452⟩

private theorem cut_133201131_21 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0031 : Y 7 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0042 : 1000 ≤ Y 10)
    (h0047 : Y 11 ≤ 1500)
    (h0360 : 669112 ≤ 598 * (X 1 - X 0) + 980 * (Y 1 - Y 0))
    (h0364 : 671639 ≤ (-576 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0))
    (h0371 : 673824 ≤ 605 * (X 2 - X 1) + (-985 : ℝ) * (Y 2 - Y 1))
    (h0375 : 674896 ≤ (-575 : ℝ) * (X 6 - X 1) + 1005 * (Y 6 - Y 1))
    (h0379 : 700192 ≤ 622 * (X 10 - X 1) + 1028 * (Y 10 - Y 1))
    (h0381 : 672801 ≤ 598 * (X 3 - X 2) + 987 * (Y 3 - Y 2))
    (h0390 : 671090 ≤ 599 * (X 4 - X 3) + (-983 : ℝ) * (Y 4 - Y 3))
    (h0393 : 671122 ≤ 585 * (X 7 - X 3) + 992 * (Y 7 - Y 3))
    (h0405 : 673044 ≤ 599 * (X 6 - X 5) + 987 * (Y 6 - Y 5))
    (h0413 : 672690 ≤ 599 * (X 9 - X 6) + 987 * (Y 9 - Y 6))
    (h0419 : 662638 ≤ (-557 : ℝ) * (X 11 - X 7) + 993 * (Y 11 - Y 7))
    (h0423 : 660560 ≤ 598 * (X 10 - X 9) + (-964 : ℝ) * (Y 10 - Y 9))
    (h0425 : 661030 ≤ 609 * (X 11 - X 10) + 959 * (Y 11 - Y 10))
    (h0442 : 1498 ≤ X 7)
    (h0443 : 999 ≤ Y 7)
    (h0449 : 898 ≤ X 10)
    (h0450 : X 10 ≤ 904)
    (h0451 : Y 10 ≤ 1003)
    (h0452 : 1196 ≤ X 11)
    : 1497 ≤ Y 11 ∧ X 11 ≤ 1202 ∧ X 10 ≤ 903 ∧ 1197 ≤ X 11 := by
  have h0453 : X 11 ≤ 1204 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0024, h0027, h0029, h0047, h0360, h0364, h0371, h0375, h0381, h0390, h0393, h0405, h0419]
  have h0454 : 1497 ≤ Y 11 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0027, h0029, h0039, h0042, h0360, h0364, h0371, h0375, h0379, h0381, h0390, h0393, h0405, h0413, h0419, h0423, h0425]
  have h0455 : 298 < (X 7 - X 11) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 11)) (b := 501) (dp 11 7 (by decide))
    · linarith only [h0453, h0442]
    · linarith only [h0454, h0047, h0443, h0031]
    · linarith only [h0454, h0047, h0443, h0031]
    · norm_num
  have h0456 : X 11 ≤ 1202 := by
    linarith only [h0455, h0029]
  have h0457 : 299 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 500) (dp 10 11 (by decide))
    · linarith only [h0450, h0452]
    · linarith only [h0042, h0451, h0454, h0047]
    · linarith only [h0042, h0451, h0454, h0047]
    · norm_num
  have h0458 : X 10 ≤ 903 := by
    linarith only [h0457, h0456]
  have h0459 : 1197 ≤ X 11 := by
    linarith only [h0457, h0449]
  exact ⟨h0454, h0456, h0458, h0459⟩

private theorem case_133201131 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 1, 1, 3, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p7 : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((7 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
    have h := fit 10
    change ((8 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p11 : (10 : ℝ) ≤ x 11 ∧ x 11 ≤ 15 ∧ (10 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
    have h := fit 11
    change ((10 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((15 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0028 : 1000 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 1500 := by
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
  have h0037 : X 9 ≤ 700 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 1300 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 1500 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0040 : 800 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 1000 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 1000 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 1200 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0044 : 1000 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 1500 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 1000 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 1500 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  obtain ⟨h0049, h0050, h0054, h0055, h0057, h0059, h0060⟩ :=
    cut_133201131_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0028 h0029 h0030 h0031
      h0040 h0041 h0042 h0043 h0044 h0045 h0046
  obtain ⟨h0063, h0065, h0067, h0069, h0071, h0073⟩ :=
    cut_133201131_02 X Y dp
      h0004 h0005 h0006 h0008 h0010 h0013 h0015 h0016 h0017 h0019 h0029 h0031
      h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0044
      h0045 h0047 h0049 h0050 h0054 h0055 h0057 h0059 h0060
  obtain ⟨h0075, h0077, h0081, h0083, h0085, h0086⟩ :=
    cut_133201131_03 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0007 h0008 h0010 h0013 h0015 h0016
      h0018 h0020 h0021 h0022 h0023 h0024 h0025 h0026 h0027 h0032 h0034 h0035
      h0036 h0037 h0038 h0039 h0049 h0050 h0055 h0065 h0067 h0073
  obtain ⟨h0087, h0089, h0090, h0091, h0092, h0095, h0102, h0103, h0105, h0106, h0112, h0113⟩ :=
    cut_133201131_04 X Y dp
      h0000 h0002 h0004 h0007 h0008 h0010 h0013 h0015 h0017 h0018 h0020 h0021
      h0022 h0023 h0024 h0025 h0026 h0027 h0049 h0050 h0054 h0055 h0065 h0067
      h0081 h0083 h0085 h0086
  obtain ⟨h0121, h0124, h0127, h0136, h0143, h0144, h0145, h0149, h0150, h0151, h0154, h0156, h0157⟩ :=
    cut_133201131_05 X Y dp
      h0007 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0023 h0024 h0025 h0026
      h0027 h0029 h0031 h0032 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042
      h0043 h0045 h0047 h0050 h0054 h0055 h0059 h0063 h0065 h0069 h0071 h0075
      h0077 h0085 h0087 h0089 h0091 h0092
  obtain ⟨h0158, h0159, h0160, h0161, h0162, h0163, h0164, h0165, h0166, h0167, h0168, h0169, h0170⟩ :=
    cut_133201131_06 X Y
      h0007 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0023 h0027 h0029 h0031
      h0054 h0087 h0090 h0091 h0095 h0102 h0103 h0105 h0106 h0112 h0113 h0121
      h0124 h0136
  obtain ⟨h0173, h0174, h0175, h0180, h0182, h0183⟩ :=
    cut_133201131_07 X Y dp
      h0007 h0010 h0013 h0017 h0018 h0020 h0022 h0024 h0027 h0029 h0032 h0035
      h0036 h0037 h0039 h0042 h0054 h0090 h0102 h0105 h0106 h0112 h0121 h0124
      h0127 h0136 h0143 h0144 h0145 h0149 h0150 h0151 h0154 h0156 h0167 h0168
  obtain ⟨h0185, h0189, h0190, h0192, h0193, h0195, h0196⟩ :=
    cut_133201131_08 X Y dp
      h0002 h0007 h0024 h0027 h0029 h0031 h0037 h0039 h0041 h0042 h0043 h0087
      h0090 h0157 h0158 h0159 h0167 h0168 h0169 h0170 h0173 h0174 h0183
  obtain ⟨h0198, h0200, h0202, h0203, h0205, h0207, h0209⟩ :=
    cut_133201131_09 X Y dp
      h0000 h0020 h0022 h0023 h0024 h0027 h0029 h0031 h0032 h0042 h0045 h0047
      h0069 h0158 h0166 h0168 h0170 h0175 h0180 h0182 h0185 h0189 h0190 h0192
      h0193 h0195
  obtain ⟨h0211, h0213, h0215, h0216, h0218, h0220, h0221, h0222⟩ :=
    cut_133201131_10 X Y dp
      h0000 h0002 h0007 h0010 h0020 h0022 h0024 h0027 h0029 h0031 h0042 h0054
      h0087 h0090 h0159 h0160 h0161 h0166 h0168 h0170 h0185 h0192 h0193 h0195
      h0198 h0200 h0202
  obtain ⟨h0223, h0224, h0228, h0235, h0238, h0239, h0245, h0254, h0257, h0260, h0269, h0276, h0277⟩ :=
    cut_133201131_11 X Y dp
      h0002 h0007 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0027 h0029
      h0031 h0032 h0035 h0037 h0039 h0042 h0054 h0087 h0160 h0161 h0162 h0163
      h0164 h0165 h0168 h0170 h0182 h0183 h0185 h0195 h0196 h0202 h0203 h0205
      h0211 h0213 h0215 h0216 h0218 h0220 h0221 h0222
  obtain ⟨h0278, h0282, h0283, h0287, h0289, h0290, h0291, h0292, h0293, h0294, h0295, h0296, h0297⟩ :=
    cut_133201131_12 X Y dp
      h0002 h0010 h0013 h0015 h0017 h0018 h0020 h0024 h0027 h0029 h0031 h0037
      h0039 h0042 h0045 h0047 h0054 h0087 h0168 h0170 h0183 h0195 h0196 h0202
      h0203 h0207 h0209 h0222 h0223 h0224 h0228 h0235 h0238 h0239 h0245 h0254
      h0269
  obtain ⟨h0298, h0299, h0300, h0301, h0302, h0303, h0304, h0305, h0306, h0307, h0308, h0309, h0310⟩ :=
    cut_133201131_13 X Y
      h0002 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0027 h0029 h0031
      h0032 h0035 h0039 h0054 h0224 h0228 h0235 h0238 h0239 h0245 h0254 h0257
      h0260 h0269 h0276 h0277 h0282 h0287
  obtain ⟨h0312, h0315, h0317, h0319, h0321, h0322, h0323⟩ :=
    cut_133201131_14 X Y dp
      h0002 h0010 h0015 h0020 h0022 h0024 h0027 h0029 h0031 h0039 h0042 h0047
      h0054 h0224 h0228 h0235 h0239 h0245 h0257 h0269 h0277 h0278 h0282 h0283
      h0287 h0289 h0302 h0303 h0304 h0305 h0308 h0309 h0310
  obtain ⟨h0324, h0326, h0329, h0331, h0333, h0335, h0336⟩ :=
    cut_133201131_15 X Y dp
      h0002 h0020 h0022 h0024 h0027 h0029 h0031 h0035 h0042 h0047 h0207 h0290
      h0291 h0300 h0301 h0302 h0303 h0304 h0305 h0306 h0307 h0310 h0312 h0315
      h0317 h0319 h0321 h0322 h0323
  obtain ⟨h0337, h0338, h0340, h0342, h0344, h0346, h0348, h0349⟩ :=
    cut_133201131_16 X Y dp
      h0002 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0027 h0032 h0039 h0042
      h0291 h0296 h0297 h0298 h0299 h0300 h0301 h0302 h0303 h0307 h0323 h0324
      h0326 h0331 h0335 h0336
  obtain ⟨h0353, h0355, h0357, h0359, h0360, h0364, h0371⟩ :=
    cut_133201131_17 X Y dp
      h0002 h0007 h0010 h0013 h0015 h0018 h0020 h0022 h0054 h0087 h0185 h0291
      h0292 h0293 h0294 h0295 h0296 h0297 h0300 h0344 h0346 h0348 h0349
  obtain ⟨h0375, h0379, h0381, h0390, h0393, h0396, h0405, h0412, h0413, h0419, h0423, h0425, h0426⟩ :=
    cut_133201131_18 X Y dp
      h0002 h0007 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0027 h0029
      h0031 h0032 h0035 h0039 h0042 h0047 h0054 h0087 h0294 h0295 h0297 h0300
      h0302 h0303 h0304 h0305 h0317 h0319 h0324 h0326 h0329 h0333 h0335 h0337
      h0338 h0340 h0342 h0346 h0348 h0353 h0355 h0357 h0359 h0360 h0364 h0371
  obtain ⟨h0427, h0428, h0429, h0430, h0431, h0432, h0433, h0434, h0435, h0436, h0437, h0438, h0439⟩ :=
    cut_133201131_19 X Y
      h0002 h0007 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0027 h0360
      h0364 h0371 h0375 h0381 h0390 h0405
  obtain ⟨h0440, h0441, h0442, h0443, h0444, h0445, h0446, h0447, h0448, h0449, h0450, h0451, h0452⟩ :=
    cut_133201131_20 X Y
      h0002 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0027 h0029 h0031
      h0032 h0035 h0039 h0042 h0047 h0360 h0364 h0371 h0375 h0379 h0381 h0390
      h0393 h0396 h0405 h0412 h0413 h0419 h0423 h0425
  obtain ⟨h0454, h0456, h0458, h0459⟩ :=
    cut_133201131_21 X Y dp
      h0002 h0010 h0017 h0018 h0020 h0024 h0027 h0029 h0031 h0039 h0042 h0047
      h0360 h0364 h0371 h0375 h0379 h0381 h0390 h0393 h0405 h0413 h0419 h0423
      h0425 h0442 h0443 h0449 h0450 h0451 h0452
  let order : Fin 12 → Fin 12 := ![8, 5, 6, 0, 9, 1, 10, 2, 11, 3, 7, 4]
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
      dsimp only [X, Y] at h0032 h0444 h0445 h0035
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0032, h0444, h0445, h0035]
    · change |15 - y 5 - (node 1).1| < 1 / 20 ∧ |x 5 - (node 1).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0020 h0438 h0022 h0439
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0020, h0438, h0022, h0439]
    · change |15 - y 6 - (node 2).1| < 1 / 20 ∧ |x 6 - (node 2).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0024 h0440 h0441 h0027
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0024, h0440, h0441, h0027]
    · change |15 - y 0 - (node 3).1| < 1 / 20 ∧ |x 0 - (node 3).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0426 h0427 h0002 h0428
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0426, h0427, h0002, h0428]
    · change |15 - y 9 - (node 4).1| < 1 / 20 ∧ |x 9 - (node 4).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0446 h0447 h0448 h0039
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0446, h0447, h0448, h0039]
    · change |15 - y 1 - (node 5).1| < 1 / 20 ∧ |x 1 - (node 5).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0429 h0430 h0431 h0007
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0429, h0430, h0431, h0007]
    · change |15 - y 10 - (node 6).1| < 1 / 20 ∧ |x 10 - (node 6).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0449 h0458 h0042 h0451
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0449, h0458, h0042, h0451]
    · change |15 - y 2 - (node 7).1| < 1 / 20 ∧ |x 2 - (node 7).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0432 h0054 h0010 h0433
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0432, h0054, h0010, h0433]
    · change |15 - y 11 - (node 8).1| < 1 / 20 ∧ |x 11 - (node 8).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0459 h0456 h0454 h0047
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0459, h0456, h0454, h0047]
    · change |15 - y 3 - (node 9).1| < 1 / 20 ∧ |x 3 - (node 9).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0434 h0013 h0435 h0015
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0434, h0013, h0435, h0015]
    · change |15 - y 7 - (node 10).1| < 1 / 20 ∧ |x 7 - (node 10).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0442 h0029 h0443 h0031
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0442, h0029, h0443, h0031]
    · change |15 - y 4 - (node 11).1| < 1 / 20 ∧ |x 4 - (node 11).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0436 h0017 h0018 h0437
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0436, h0017, h0018, h0437]
  have hpin := local_unique u v hw hsep hnear
  refine Or.inr ⟨{8, 6, 9, 10, 11, 7}, 10, by decide, ?_⟩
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
  · have hc : 15 - y 10 = (node 6).1 := (hpin 6).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : 15 - y 11 = (node 8).1 := (hpin 8).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : 15 - y 7 = (node 10).1 := (hpin 10).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]

/-- Closed corner boxes for `133 / 201 / 131` force a six-point strip. -/
theorem grid_pattern_133201131 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 1, 1, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact case_133201131 x y fit sep

private theorem cut_133210112_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 160 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 40)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0024 : 60 ≤ X 6)
    (h0025 : X 6 ≤ 100)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 100 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    : 84 ≤ Y 3 ∧ 219 ≤ X 3 ∧ 142 ≤ Y 7 ∧ 161 ≤ X 7 ∧ 85 < (Y 10 - Y 7) := by
  have h0048 : 84 < (Y 3 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 3 - X 2)) (b := 80) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0011, h0014]
    · linarith only [h0008, h0009, h0012, h0013]
    · linarith only [h0008, h0009, h0012, h0013]
    · norm_num
  have h0049 : Y 2 ≤ 16 := by
    linarith only [h0048, h0015]
  have h0050 : 84 ≤ Y 3 := by
    linarith only [h0048, h0010]
  have h0051 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0049, h0050, h0015]
    · linarith only [h0010, h0049, h0050, h0015]
    · norm_num
  have h0052 : X 2 ≤ 181 := by
    linarith only [h0051, h0013]
  have h0053 : 219 ≤ X 3 := by
    linarith only [h0051, h0008]
  have h0056 : 83 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0049, h0006]
    · linarith only [h0008, h0052, h0004, h0005]
    · linarith only [h0008, h0052, h0004, h0005]
    · norm_num
  have h0057 : 83 ≤ Y 1 := by
    linarith only [h0056, h0010]
  have h0058 : 59 < (Y 7 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 7 - X 1)) (b := 100) (by simpa only [add_comm] using dp 1 7 (by decide : (1 : Fin 12) ≠ 7))
    · linarith only [h0007, h0030]
    · linarith only [h0004, h0005, h0028, h0029]
    · linarith only [h0004, h0005, h0028, h0029]
    · norm_num
  have h0059 : 142 ≤ Y 7 := by
    linarith only [h0058, h0057]
  have h0060 : 101 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 58) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0059, h0031]
    · linarith only [h0026, h0027, h0059, h0031]
    · norm_num
  have h0062 : 161 ≤ X 7 := by
    linarith only [h0060, h0024]
  have h0063 : 85 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 79) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0062, h0029, h0040, h0041]
    · linarith only [h0062, h0029, h0040, h0041]
    · norm_num
  exact ⟨h0050, h0053, h0059, h0062, h0063⟩

private theorem cut_133210112_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0029 : X 7 ≤ 200)
    (h0043 : Y 10 ≤ 240)
    (h0050 : 84 ≤ Y 3)
    (h0053 : 219 ≤ X 3)
    (h0059 : 142 ≤ Y 7)
    (h0062 : 161 ≤ X 7)
    (h0063 : 85 < (Y 10 - Y 7))
    : False := by
  have h0064 : Y 7 ≤ 155 := by
    linarith only [h0063, h0043]
  have h0066 : False := by
    apply box_conflict (a := 79) (b := 71) (dp 3 7 (by decide))
    · linarith only [h0053, h0013, h0050, h0015, h0062, h0029, h0059, h0064]
    · linarith only [h0053, h0013, h0050, h0015, h0062, h0029, h0059, h0064]
    · linarith only [h0053, h0013, h0050, h0015, h0062, h0029, h0059, h0064]
    · linarith only [h0053, h0013, h0050, h0015, h0062, h0029, h0059, h0064]
    · norm_num
  exact h0066

private theorem case_133210112 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 1, 0, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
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
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have h0004 : 100 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 140 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 60 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 100 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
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
  have h0024 : 60 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 100 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 160 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0028 : 100 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 200 := by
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
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 240 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  obtain ⟨h0050, h0053, h0059, h0062, h0063⟩ :=
    cut_133210112_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031 h0040 h0041 h0042
  have h0066 :=
    cut_133210112_02 X Y dp
      h0013 h0015 h0029 h0043 h0050 h0053 h0059 h0062 h0063
  exact h0066

/-- Closed corner boxes for `133 / 210 / 112` force a six-point strip. -/
theorem grid_pattern_133210112 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 1, 0, 1, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133210112 x y fit sep).elim

private theorem cut_212012220_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 240)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 100 ≤ X 10)
    (h0041 : X 10 ≤ 140)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : False := by
  have h0048 : 84 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 80) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0038]
    · linarith only [h0040, h0041, h0036, h0037]
    · linarith only [h0040, h0041, h0036, h0037]
    · norm_num
  have h0049 : Y 10 ≤ 216 := by
    linarith only [h0048, h0039]
  have h0051 : 84 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 80) (dp 6 4 (by decide))
    · linarith only [h0025, h0016]
    · linarith only [h0026, h0027, h0018, h0019]
    · linarith only [h0026, h0027, h0018, h0019]
    · norm_num
  have h0052 : X 6 ≤ 216 := by
    linarith only [h0051, h0017]
  have h0054 : 59 < (Y 10 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 10 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 10 (by decide : (5 : Fin 12) ≠ 10))
    · linarith only [h0023, h0042]
    · linarith only [h0020, h0021, h0040, h0041]
    · linarith only [h0020, h0021, h0040, h0041]
    · norm_num
  have h0055 : Y 5 ≤ 157 := by
    linarith only [h0054, h0049]
  have h0056 : 101 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 57) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0022, h0055, h0026, h0027]
    · linarith only [h0022, h0055, h0026, h0027]
    · norm_num
  have h0057 : X 5 ≤ 115 := by
    linarith only [h0056, h0052]
  have h0059 : False := by
    apply box_conflict (a := 55) (b := 97) (dp 1 5 (by decide))
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0057, h0022, h0055]
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0057, h0022, h0055]
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0057, h0022, h0055]
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0057, h0022, h0055]
    · norm_num
  exact h0059

private theorem case_212012220 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 2, 2, 2, 0] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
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
  have p9 : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 7 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
    have h := fit 10
    change ((5 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((7 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0036 : 60 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 100 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 260 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 300 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0040 : 100 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 140 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 240 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0059 :=
    cut_212012220_01 X Y dp
      h0004 h0005 h0006 h0007 h0016 h0017 h0018 h0019 h0020 h0021 h0022 h0023
      h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  exact h0059

/-- Closed corner boxes for `212 / 012 / 220` force a six-point strip. -/
theorem grid_pattern_212012220 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 2, 2, 2, 0] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212012220 x y fit sep).elim

private theorem cut_212012330_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 240)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 100 ≤ X 10)
    (h0041 : X 10 ≤ 140)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    : False := by
  have h0048 : 84 < (Y 10 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 10 - X 9)) (b := 80) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0039, h0042]
    · linarith only [h0036, h0037, h0040, h0041]
    · linarith only [h0036, h0037, h0040, h0041]
    · norm_num
  have h0049 : Y 9 ≤ 216 := by
    linarith only [h0048, h0043]
  have h0051 : 84 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 80) (dp 6 4 (by decide))
    · linarith only [h0025, h0016]
    · linarith only [h0026, h0027, h0018, h0019]
    · linarith only [h0026, h0027, h0018, h0019]
    · norm_num
  have h0052 : X 6 ≤ 216 := by
    linarith only [h0051, h0017]
  have h0054 : 59 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 100) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0022, h0023, h0026, h0027]
    · linarith only [h0022, h0023, h0026, h0027]
    · norm_num
  have h0055 : X 5 ≤ 157 := by
    linarith only [h0054, h0052]
  have h0056 : 64 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 97) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0055, h0036, h0037]
    · linarith only [h0020, h0055, h0036, h0037]
    · norm_num
  have h0057 : Y 5 ≤ 152 := by
    linarith only [h0056, h0049]
  have h0058 : 104 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 52) (dp 5 6 (by decide))
    · linarith only [h0055, h0024]
    · linarith only [h0022, h0057, h0026, h0027]
    · linarith only [h0022, h0057, h0026, h0027]
    · norm_num
  have h0059 : X 5 ≤ 112 := by
    linarith only [h0058, h0052]
  have h0061 : False := by
    apply box_conflict (a := 52) (b := 92) (dp 1 5 (by decide))
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0059, h0022, h0057]
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0059, h0022, h0057]
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0059, h0022, h0057]
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0059, h0022, h0057]
    · norm_num
  exact h0061

private theorem case_212012330 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 2, 3, 3, 0] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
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
  have p9 : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
    have h := fit 9
    change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 7 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((5 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((7 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0040 : 100 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 140 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 260 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 300 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0061 :=
    cut_212012330_01 X Y dp
      h0004 h0005 h0006 h0007 h0016 h0017 h0018 h0019 h0020 h0021 h0022 h0023
      h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  exact h0061

/-- Closed corner boxes for `212 / 012 / 330` force a six-point strip. -/
theorem grid_pattern_212012330 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 2, 3, 3, 0] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212012330 x y fit sep).elim

private theorem cut_212031203_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 160 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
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
  have h0050 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0030, h0049]
    · linarith only [h0026, h0027, h0030, h0049]
    · norm_num
  have h0051 : 243 ≤ X 7 := by
    linarith only [h0050, h0024]
  have h0052 : 101 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 57) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0051, h0029]
    · linarith only [h0016, h0017, h0051, h0029]
    · norm_num
  have h0054 : 161 ≤ Y 7 := by
    linarith only [h0052, h0018]
  have h0055 : False := by
    apply box_conflict (a := 57) (b := 79) (dp 7 11 (by decide))
    · linarith only [h0051, h0029, h0054, h0049, h0044, h0045, h0046, h0047]
    · linarith only [h0051, h0029, h0054, h0049, h0044, h0045, h0046, h0047]
    · linarith only [h0051, h0029, h0054, h0049, h0044, h0045, h0046, h0047]
    · linarith only [h0051, h0029, h0054, h0049, h0044, h0045, h0046, h0047]
    · norm_num
  exact h0055

private theorem case_212031203 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 3, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (8 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7 := by
    have h := fit 6
    change ((8 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((7 : ℕ) : ℝ) at h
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
  have h0026 : 100 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 140 := by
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
  have h0055 :=
    cut_212031203_01 X Y dp
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031
      h0044 h0045 h0046 h0047
  exact h0055

/-- Closed corner boxes for `212 / 031 / 203` force a six-point strip. -/
theorem grid_pattern_212031203 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 3, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212031203 x y fit sep).elim

private theorem cut_212111202l_01 (X Y : Fin 12 → ℝ)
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
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : 74 ≤ Y 1 ∧ Y 1 ≤ 97 ∧ 177 ≤ Y 5 ∧ 98 ≤ X 5 ∧ 59 < (Y 8 - Y 5) := by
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
  have h0054 : 46 < (X 5 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 8)) (b := 107) (dp 8 5 (by decide))
    · linarith only [h0033, h0020]
    · linarith only [h0034, h0035, h0053, h0023]
    · linarith only [h0034, h0035, h0053, h0023]
    · norm_num
  have h0055 : 46 ≤ X 5 := by
    linarith only [h0054, h0032]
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
  have h0059 : 98 < (X 5 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 8)) (b := 63) (dp 8 5 (by decide))
    · linarith only [h0033, h0055]
    · linarith only [h0034, h0035, h0058, h0023]
    · linarith only [h0034, h0035, h0058, h0023]
    · norm_num
  have h0060 : X 8 ≤ 2 := by
    linarith only [h0059, h0021]
  have h0061 : 98 ≤ X 5 := by
    linarith only [h0059, h0032]
  have h0066 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0061, h0021, h0032, h0060]
    · linarith only [h0061, h0021, h0032, h0060]
    · norm_num
  exact ⟨h0051, h0057, h0058, h0061, h0066⟩

private theorem cut_212111202l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0021 : X 5 ≤ 100)
    (h0035 : Y 8 ≤ 240)
    (h0051 : 74 ≤ Y 1)
    (h0057 : Y 1 ≤ 97)
    (h0058 : 177 ≤ Y 5)
    (h0061 : 98 ≤ X 5)
    (h0066 : 59 < (Y 8 - Y 5))
    : False := by
  have h0067 : Y 5 ≤ 181 := by
    linarith only [h0066, h0035]
  have h0069 : False := by
    apply box_conflict (a := 40) (b := 107) (dp 1 5 (by decide))
    · linarith only [h0004, h0005, h0051, h0057, h0061, h0021, h0058, h0067]
    · linarith only [h0004, h0005, h0051, h0057, h0061, h0021, h0058, h0067]
    · linarith only [h0004, h0005, h0051, h0057, h0061, h0021, h0058, h0067]
    · linarith only [h0004, h0005, h0051, h0057, h0061, h0021, h0058, h0067]
    · norm_num
  exact h0069

private theorem case_212111202l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0051, h0057, h0058, h0061, h0066⟩ :=
    cut_212111202l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0032
      h0033 h0034 h0035 h0048
  have h0069 :=
    cut_212111202l_02 X Y dp
      h0004 h0005 h0021 h0035 h0051 h0057 h0058 h0061 h0066
  exact h0069

private theorem cut_212111202r_01 (X Y : Fin 12 → ℝ)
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
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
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

private theorem case_212111202r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  have h0065 :=
    cut_212111202r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0048
  exact h0065

/-- Closed corner boxes for `212 / 111 / 202` force a six-point strip. -/
theorem grid_pattern_212111202 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212111202l x y fit sep h0).elim
  · exact (case_212111202r x y fit sep h0).elim

private theorem cut_212201112_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212201112 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 0, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_212201112_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0020 h0021 h0022 h0023
  exact h0059

/-- Closed corner boxes for `212 / 201 / 112` force a six-point strip. -/
theorem grid_pattern_212201112 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 0, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212201112 x y fit sep).elim

private theorem cut_213011313l_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0005 : X 1 ≤ 500)
    (h0006 : 300 ≤ Y 1)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 500 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 500)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0024 : 1000 ≤ X 6)
    (h0025 : X 6 ≤ 1500)
    (h0026 : 500 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0036 : 500 ≤ X 9)
    (h0037 : X 9 ≤ 1000)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0047 : Y 11 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    : Y 2 ≤ 130 ∧ 370 ≤ Y 1 ∧ X 1 ≤ 451 ∧ 599 ≤ X 2 ∧ X 9 ≤ 901 ∧ 599 ≤ X 9 ∧ Y 6 ≤ 901 ∧ 299 < (Y 6 - Y 3) := by
  have h0049 : 370 < (Y 1 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 1 - X 2)) (b := 450) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0048, h0004, h0005]
    · linarith only [h0008, h0048, h0004, h0005]
    · norm_num
  have h0050 : Y 2 ≤ 130 := by
    linarith only [h0049, h0007]
  have h0051 : 370 ≤ Y 1 := by
    linarith only [h0049, h0010]
  have h0052 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0051, h0007, h0010, h0050]
    · linarith only [h0051, h0007, h0010, h0050]
    · norm_num
  have h0053 : X 1 ≤ 451 := by
    linarith only [h0052, h0048]
  have h0054 : 599 ≤ X 2 := by
    linarith only [h0052, h0004]
  have h0055 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0056 : X 9 ≤ 901 := by
    linarith only [h0055, h0041]
  have h0057 : 299 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 500) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0058 : 599 ≤ X 9 := by
    linarith only [h0057, h0032]
  have h0059 : 299 < (Y 11 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 11 - X 6)) (b := 500) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0027, h0046]
    · linarith only [h0024, h0025, h0044, h0045]
    · linarith only [h0024, h0025, h0044, h0045]
    · norm_num
  have h0060 : Y 6 ≤ 901 := by
    linarith only [h0059, h0047]
  have h0061 : 299 < (Y 6 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 6 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0013, h0024, h0025]
    · linarith only [h0012, h0013, h0024, h0025]
    · norm_num
  exact ⟨h0050, h0051, h0053, h0054, h0056, h0058, h0060, h0061⟩

private theorem cut_213011313l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 200)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 200)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0014 : 300 ≤ Y 3)
    (h0020 : 500 ≤ X 5)
    (h0021 : X 5 ≤ 1000)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1300 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0050 : Y 2 ≤ 130)
    (h0051 : 370 ≤ Y 1)
    (h0053 : X 1 ≤ 451)
    (h0054 : 599 ≤ X 2)
    (h0061 : 299 < (Y 6 - Y 3))
    : 599 ≤ Y 6 ∧ Y 0 ≤ 131 ∧ X 0 ≤ 152 ∧ 408 ≤ Y 1 ∧ 520 ≤ X 5 ∧ 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0) := by
  have h0062 : 599 ≤ Y 6 := by
    linarith only [h0061, h0014]
  have h0063 : 369 < (Y 1 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 1 - X 0)) (b := 451) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0051]
    · linarith only [h0000, h0001, h0004, h0053]
    · linarith only [h0000, h0001, h0004, h0053]
    · norm_num
  have h0064 : Y 0 ≤ 131 := by
    linarith only [h0063, h0007]
  have h0065 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0064, h0051, h0007]
    · linarith only [h0002, h0064, h0051, h0007]
    · norm_num
  have h0066 : X 0 ≤ 152 := by
    linarith only [h0065, h0053]
  have h0067 : 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 239) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0051, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0051, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0051, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0051, h0007])
    linarith only [step]
  have h0078 : 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-240 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0053, h0051, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0053, h0051, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0053, h0051, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0053, h0051, h0007, h0054, h0048, h0010, h0050])
    linarith only [step]
  have h0081 : 374300 ≤ 749 * (X 5 - X 1) + 630 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 0) (d := 630)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0053, h0051, h0007, h0020, h0021, h0022, h0023])
      (by linarith only [h0004, h0053, h0051, h0007, h0020, h0021, h0022, h0023])
      (by linarith only [h0004, h0053, h0051, h0007, h0020, h0021, h0022, h0023])
      (by linarith only [h0004, h0053, h0051, h0007, h0020, h0021, h0022, h0023])
    linarith only [step]
  have h0114 : 340000 ≤ (-700 : ℝ) * (X 8 - X 5) + 700 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-700 : ℝ)) (b := 0) (c := 0) (d := 700)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0021, h0022, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0020, h0021, h0022, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0020, h0021, h0022, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0020, h0021, h0022, h0023, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0123 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0133 : 408 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0067, h0078]
  have h0134 : 520 ≤ X 5 := by
    linarith only [h0000, h0002, h0004, h0028, h0031, h0067, h0081, h0114, h0123]
  have h0135 : 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 277) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0133, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0133, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0133, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0133, h0007])
    linarith only [step]
  exact ⟨h0062, h0064, h0066, h0133, h0134, h0135⟩

private theorem cut_213011313l_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 200)
    (h0021 : X 5 ≤ 1000)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1300 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0050 : Y 2 ≤ 130)
    (h0053 : X 1 ≤ 451)
    (h0054 : 599 ≤ X 2)
    (h0064 : Y 0 ≤ 131)
    (h0066 : X 0 ≤ 152)
    (h0133 : 408 ≤ Y 1)
    (h0134 : 520 ≤ X 5)
    (h0135 : 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0))
    : 542 ≤ X 5 ∧ 505 ≤ Y 5 ∧ 547248 ≤ 599 * (X 1 - X 0) + 781 * (Y 1 - Y 0) ∧ 547600 ≤ 598 * (X 2 - X 1) + (-782 : ℝ) * (Y 2 - Y 1) ∧ 406640 ≤ 791 * (X 5 - X 1) + 593 * (Y 5 - Y 1) ∧ 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
  have h0146 : 545600 ≤ 598 * (X 2 - X 1) + (-778 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-278 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0053, h0133, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0053, h0133, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0053, h0133, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0053, h0133, h0007, h0054, h0048, h0010, h0050])
    linarith only [step]
  have h0149 : 388300 ≤ 769 * (X 5 - X 1) + 592 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 69) (b := 700) (c := 0) (d := 592)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0053, h0133, h0007, h0134, h0021, h0022, h0023])
      (by linarith only [h0004, h0053, h0133, h0007, h0134, h0021, h0022, h0023])
      (by linarith only [h0004, h0053, h0133, h0007, h0134, h0021, h0022, h0023])
      (by linarith only [h0004, h0053, h0133, h0007, h0134, h0021, h0022, h0023])
    linarith only [step]
  have h0165 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0166 : 340000 ≤ (-680 : ℝ) * (X 5 - X 3) + 700 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-680 : ℝ)) (b := 0) (c := 0) (d := 700)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0134, h0021, h0022, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0134, h0021, h0022, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0134, h0021, h0022, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0134, h0021, h0022, h0023])
    linarith only [step]
  have h0182 : 354000 ≤ (-720 : ℝ) * (X 8 - X 5) + 700 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-700 : ℝ)) (b := (-20 : ℝ)) (c := 0) (d := 700)
      (dp 5 8 (by decide))
      (by linarith only [h0134, h0021, h0022, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0134, h0021, h0022, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0134, h0021, h0022, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0134, h0021, h0022, h0023, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0191 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0201 : 412 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0135, h0146]
  have h0202 : 542 ≤ X 5 := by
    linarith only [h0000, h0002, h0004, h0028, h0031, h0032, h0135, h0149, h0182, h0191]
  have h0203 : 505 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0135, h0149, h0165, h0166]
  have h0204 : 547248 ≤ 599 * (X 1 - X 0) + 781 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 281) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0201, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0201, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0201, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0201, h0007])
    linarith only [step]
  have h0215 : 547600 ≤ 598 * (X 2 - X 1) + (-782 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-282 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0053, h0201, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0053, h0201, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0053, h0201, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0053, h0201, h0007, h0054, h0048, h0010, h0050])
    linarith only [step]
  have h0218 : 406640 ≤ 791 * (X 5 - X 1) + 593 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 91) (b := 700) (c := 5) (d := 588)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0053, h0201, h0007, h0202, h0021, h0203, h0023])
      (by linarith only [h0004, h0053, h0201, h0007, h0202, h0021, h0203, h0023])
      (by linarith only [h0004, h0053, h0201, h0007, h0202, h0021, h0203, h0023])
      (by linarith only [h0004, h0053, h0201, h0007, h0202, h0021, h0203, h0023])
    linarith only [step]
  have h0234 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  exact ⟨h0202, h0203, h0204, h0215, h0218, h0234⟩

private theorem cut_213011313l_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 200)
    (h0021 : X 5 ≤ 1000)
    (h0023 : Y 5 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1300 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0053 : X 1 ≤ 451)
    (h0064 : Y 0 ≤ 131)
    (h0066 : X 0 ≤ 152)
    (h0202 : 542 ≤ X 5)
    (h0203 : 505 ≤ Y 5)
    (h0204 : 547248 ≤ 599 * (X 1 - X 0) + 781 * (Y 1 - Y 0))
    (h0215 : 547600 ≤ 598 * (X 2 - X 1) + (-782 : ℝ) * (Y 2 - Y 1))
    (h0218 : 406640 ≤ 791 * (X 5 - X 1) + 593 * (Y 5 - Y 1))
    (h0234 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3))
    : 413 ≤ Y 1 ∧ 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 425466 ≤ 807 * (X 5 - X 1) + 605 * (Y 5 - Y 1) ∧ 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) ∧ 352600 ≤ (-642 : ℝ) * (X 5 - X 3) + 718 * (Y 5 - Y 3) ∧ 572 ≤ X 5 := by
  have h0235 : 343500 ≤ (-658 : ℝ) * (X 5 - X 3) + 705 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-658 : ℝ)) (b := 0) (c := 5) (d := 700)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0202, h0021, h0203, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0202, h0021, h0203, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0202, h0021, h0203, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0202, h0021, h0203, h0023])
    linarith only [step]
  have h0251 : 369400 ≤ (-742 : ℝ) * (X 8 - X 5) + 695 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-700 : ℝ)) (b := (-42 : ℝ)) (c := 0) (d := 695)
      (dp 5 8 (by decide))
      (by linarith only [h0202, h0021, h0203, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0202, h0021, h0203, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0202, h0021, h0203, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0202, h0021, h0203, h0023, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0260 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0270 : 413 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0204, h0215]
  have h0271 : 558 ≤ X 5 := by
    linarith only [h0000, h0002, h0004, h0028, h0031, h0032, h0204, h0218, h0251, h0260]
  have h0272 : 518 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0204, h0218, h0234, h0235]
  have h0273 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
    linarith only [step]
  have h0287 : 425466 ≤ 807 * (X 5 - X 1) + 605 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 107) (b := 700) (c := 18) (d := 587)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0053, h0270, h0007, h0271, h0021, h0272, h0023])
      (by linarith only [h0004, h0053, h0270, h0007, h0271, h0021, h0272, h0023])
      (by linarith only [h0004, h0053, h0270, h0007, h0271, h0021, h0272, h0023])
      (by linarith only [h0004, h0053, h0270, h0007, h0271, h0021, h0272, h0023])
    linarith only [step]
  have h0303 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0304 : 352600 ≤ (-642 : ℝ) * (X 5 - X 3) + 718 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-642 : ℝ)) (b := 0) (c := 18) (d := 700)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0271, h0021, h0272, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0271, h0021, h0272, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0271, h0021, h0272, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0271, h0021, h0272, h0023])
    linarith only [step]
  have h0320 : 380600 ≤ (-758 : ℝ) * (X 8 - X 5) + 682 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-700 : ℝ)) (b := (-58 : ℝ)) (c := 0) (d := 682)
      (dp 5 8 (by decide))
      (by linarith only [h0271, h0021, h0272, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0271, h0021, h0272, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0271, h0021, h0272, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0271, h0021, h0272, h0023, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0329 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0339 : 572 ≤ X 5 := by
    linarith only [h0000, h0002, h0004, h0028, h0031, h0032, h0273, h0287, h0320, h0329]
  exact ⟨h0270, h0273, h0287, h0303, h0304, h0339⟩

private theorem cut_213011313l_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 200)
    (h0021 : X 5 ≤ 1000)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 1000 ≤ X 6)
    (h0025 : X 6 ≤ 1500)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1300 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0047 : Y 11 ≤ 1200)
    (h0053 : X 1 ≤ 451)
    (h0060 : Y 6 ≤ 901)
    (h0062 : 599 ≤ Y 6)
    (h0064 : Y 0 ≤ 131)
    (h0066 : X 0 ≤ 152)
    (h0270 : 413 ≤ Y 1)
    (h0273 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0287 : 425466 ≤ 807 * (X 5 - X 1) + 605 * (Y 5 - Y 1))
    (h0303 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3))
    (h0304 : 352600 ≤ (-642 : ℝ) * (X 5 - X 3) + 718 * (Y 5 - Y 3))
    (h0339 : 572 ≤ X 5)
    : 584 ≤ X 5 ∧ 551 ≤ Y 5 ∧ 1007 ≤ X 6 ∧ Y 6 ≤ 889 := by
  have h0340 : 534 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0273, h0287, h0303, h0304]
  have h0341 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
    linarith only [step]
  have h0355 : 444658 ≤ 821 * (X 5 - X 1) + 621 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 121) (b := 700) (c := 34) (d := 587)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0053, h0270, h0007, h0339, h0021, h0340, h0023])
      (by linarith only [h0004, h0053, h0270, h0007, h0339, h0021, h0340, h0023])
      (by linarith only [h0004, h0053, h0270, h0007, h0339, h0021, h0340, h0023])
      (by linarith only [h0004, h0053, h0270, h0007, h0339, h0021, h0340, h0023])
    linarith only [step]
  have h0371 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0372 : 363800 ≤ (-628 : ℝ) * (X 5 - X 3) + 734 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-628 : ℝ)) (b := 0) (c := 34) (d := 700)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0339, h0021, h0340, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0339, h0021, h0340, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0339, h0021, h0340, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0339, h0021, h0340, h0023])
    linarith only [step]
  have h0388 : 390400 ≤ (-772 : ℝ) * (X 8 - X 5) + 666 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-700 : ℝ)) (b := (-72 : ℝ)) (c := 0) (d := 666)
      (dp 5 8 (by decide))
      (by linarith only [h0339, h0021, h0340, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0339, h0021, h0340, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0339, h0021, h0340, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0339, h0021, h0340, h0023, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0397 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0407 : 584 ≤ X 5 := by
    linarith only [h0000, h0002, h0004, h0028, h0031, h0032, h0341, h0355, h0388, h0397]
  have h0408 : 551 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0341, h0355, h0371, h0372]
  have h0409 : 423 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 401) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0408, h0023, h0062, h0060]
    · linarith only [h0408, h0023, h0062, h0060]
    · norm_num
  have h0410 : 1007 ≤ X 6 := by
    linarith only [h0409, h0407]
  have h0411 : 311 < (Y 11 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 11 - X 6)) (b := 493) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0060, h0046]
    · linarith only [h0410, h0025, h0044, h0045]
    · linarith only [h0410, h0025, h0044, h0045]
    · norm_num
  have h0412 : Y 6 ≤ 889 := by
    linarith only [h0411, h0047]
  exact ⟨h0407, h0408, h0410, h0412⟩

private theorem cut_213011313l_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 200)
    (h0021 : X 5 ≤ 1000)
    (h0023 : Y 5 ≤ 1000)
    (h0025 : X 6 ≤ 1500)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1300 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0047 : Y 11 ≤ 1200)
    (h0053 : X 1 ≤ 451)
    (h0062 : 599 ≤ Y 6)
    (h0064 : Y 0 ≤ 131)
    (h0066 : X 0 ≤ 152)
    (h0270 : 413 ≤ Y 1)
    (h0407 : 584 ≤ X 5)
    (h0408 : 551 ≤ Y 5)
    (h0410 : 1007 ≤ X 6)
    (h0412 : Y 6 ≤ 889)
    : 596 ≤ X 5 ∧ 566 ≤ Y 5 ∧ 1019 ≤ X 6 ∧ Y 6 ≤ 871 ∧ 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
  have h0413 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
    linarith only [step]
  have h0427 : 463037 ≤ 833 * (X 5 - X 1) + 638 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 133) (b := 700) (c := 51) (d := 587)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0053, h0270, h0007, h0407, h0021, h0408, h0023])
      (by linarith only [h0004, h0053, h0270, h0007, h0407, h0021, h0408, h0023])
      (by linarith only [h0004, h0053, h0270, h0007, h0407, h0021, h0408, h0023])
      (by linarith only [h0004, h0053, h0270, h0007, h0407, h0021, h0408, h0023])
    linarith only [step]
  have h0443 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0444 : 375700 ≤ (-616 : ℝ) * (X 5 - X 3) + 751 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-616 : ℝ)) (b := 0) (c := 51) (d := 700)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0407, h0021, h0408, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0407, h0021, h0408, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0407, h0021, h0408, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0407, h0021, h0408, h0023])
    linarith only [step]
  have h0460 : 398800 ≤ (-784 : ℝ) * (X 8 - X 5) + 649 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-700 : ℝ)) (b := (-84 : ℝ)) (c := 0) (d := 649)
      (dp 5 8 (by decide))
      (by linarith only [h0407, h0021, h0408, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0407, h0021, h0408, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0407, h0021, h0408, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0407, h0021, h0408, h0023, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0469 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0479 : 596 ≤ X 5 := by
    linarith only [h0000, h0002, h0004, h0028, h0031, h0032, h0413, h0427, h0460, h0469]
  have h0480 : 566 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0413, h0427, h0443, h0444]
  have h0481 : 423 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 401) (dp 5 6 (by decide))
    · linarith only [h0021, h0410]
    · linarith only [h0480, h0023, h0062, h0412]
    · linarith only [h0480, h0023, h0062, h0412]
    · norm_num
  have h0482 : 1019 ≤ X 6 := by
    linarith only [h0481, h0479]
  have h0483 : 329 < (Y 11 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 11 - X 6)) (b := 481) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0412, h0046]
    · linarith only [h0482, h0025, h0044, h0045]
    · linarith only [h0482, h0025, h0044, h0045]
    · norm_num
  have h0484 : Y 6 ≤ 871 := by
    linarith only [h0483, h0047]
  have h0485 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
    linarith only [step]
  exact ⟨h0479, h0480, h0482, h0484, h0485⟩

private theorem cut_213011313l_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 200)
    (h0021 : X 5 ≤ 1000)
    (h0023 : Y 5 ≤ 1000)
    (h0025 : X 6 ≤ 1500)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1300 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0047 : Y 11 ≤ 1200)
    (h0053 : X 1 ≤ 451)
    (h0062 : 599 ≤ Y 6)
    (h0270 : 413 ≤ Y 1)
    (h0479 : 596 ≤ X 5)
    (h0480 : 566 ≤ Y 5)
    (h0482 : 1019 ≤ X 6)
    (h0484 : Y 6 ≤ 871)
    (h0485 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    : Y 6 ≤ 857 ∧ 1172 ≤ X 6 := by
  have h0499 : 480242 ≤ 845 * (X 5 - X 1) + 653 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 145) (b := 700) (c := 66) (d := 587)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0053, h0270, h0007, h0479, h0021, h0480, h0023])
      (by linarith only [h0004, h0053, h0270, h0007, h0479, h0021, h0480, h0023])
      (by linarith only [h0004, h0053, h0270, h0007, h0479, h0021, h0480, h0023])
      (by linarith only [h0004, h0053, h0270, h0007, h0479, h0021, h0480, h0023])
    linarith only [step]
  have h0515 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0516 : 386200 ≤ (-604 : ℝ) * (X 5 - X 3) + 766 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-604 : ℝ)) (b := 0) (c := 66) (d := 700)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0479, h0021, h0480, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0479, h0021, h0480, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0479, h0021, h0480, h0023])
      (by linarith only [h0012, h0013, h0014, h0015, h0479, h0021, h0480, h0023])
    linarith only [step]
  have h0532 : 407200 ≤ (-796 : ℝ) * (X 8 - X 5) + 634 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-700 : ℝ)) (b := (-96 : ℝ)) (c := 0) (d := 634)
      (dp 5 8 (by decide))
      (by linarith only [h0479, h0021, h0480, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0479, h0021, h0480, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0479, h0021, h0480, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0479, h0021, h0480, h0023, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0541 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0551 : 606 ≤ X 5 := by
    linarith only [h0000, h0002, h0004, h0028, h0031, h0032, h0485, h0499, h0532, h0541]
  have h0552 : 580 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0485, h0499, h0515, h0516]
  have h0553 : 423 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 401) (dp 5 6 (by decide))
    · linarith only [h0021, h0482]
    · linarith only [h0552, h0023, h0062, h0484]
    · linarith only [h0552, h0023, h0062, h0484]
    · norm_num
  have h0554 : 1029 ≤ X 6 := by
    linarith only [h0553, h0551]
  have h0555 : 343 < (Y 11 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 11 - X 6)) (b := 471) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0484, h0046]
    · linarith only [h0554, h0025, h0044, h0045]
    · linarith only [h0554, h0025, h0044, h0045]
    · norm_num
  have h0556 : Y 6 ≤ 857 := by
    linarith only [h0555, h0047]
  have h0557 : 172 < (X 6 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 3)) (b := 557) (dp 3 6 (by decide))
    · linarith only [h0013, h0554]
    · linarith only [h0014, h0015, h0062, h0556]
    · linarith only [h0014, h0015, h0062, h0556]
    · norm_num
  have h0558 : 1172 ≤ X 6 := by
    linarith only [h0557, h0012]
  exact ⟨h0556, h0558⟩

private theorem cut_213011313l_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0025 : X 6 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0047 : Y 11 ≤ 1200)
    (h0056 : X 9 ≤ 901)
    (h0058 : 599 ≤ X 9)
    (h0062 : 599 ≤ Y 6)
    (h0556 : Y 6 ≤ 857)
    (h0558 : 1172 ≤ X 6)
    : False := by
  have h0559 : 482 < (Y 11 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 11 - X 6)) (b := 328) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0556, h0046]
    · linarith only [h0558, h0025, h0044, h0045]
    · linarith only [h0558, h0025, h0044, h0045]
    · norm_num
  have h0561 : 1081 ≤ Y 11 := by
    linarith only [h0559, h0062]
  have h0565 : 405 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 419) (dp 10 11 (by decide))
    · linarith only [h0041, h0044]
    · linarith only [h0042, h0043, h0561, h0047]
    · linarith only [h0042, h0043, h0561, h0047]
    · norm_num
  have h0566 : X 10 ≤ 1095 := by
    linarith only [h0565, h0045]
  have h0568 : 306 < (Y 10 - Y 9) := by
    apply directed_gap (s := 100) (v := (X 10 - X 9)) (b := 496) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0039, h0042]
    · linarith only [h0058, h0056, h0040, h0566]
    · linarith only [h0058, h0056, h0040, h0566]
    · norm_num
  have h0569 : Y 9 ≤ 1194 := by
    linarith only [h0568, h0043]
  have h0570 : 1306 ≤ Y 10 := by
    linarith only [h0568, h0038]
  have h0571 : 547 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 200) (dp 8 9 (by decide))
    · linarith only [h0033, h0058]
    · linarith only [h0034, h0035, h0038, h0569]
    · linarith only [h0034, h0035, h0038, h0569]
    · norm_num
  have h0573 : 847 ≤ X 9 := by
    linarith only [h0571, h0032]
  have h0574 : False := by
    apply box_conflict (a := 248) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0573, h0056, h0038, h0569, h0040, h0566, h0570, h0043]
    · linarith only [h0573, h0056, h0038, h0569, h0040, h0566, h0570, h0043]
    · linarith only [h0573, h0056, h0038, h0569, h0040, h0566, h0570, h0043]
    · linarith only [h0573, h0056, h0038, h0569, h0040, h0566, h0570, h0043]
    · norm_num
  exact h0574

private theorem case_213011313l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : x 2 ≤ ((15 : ℝ) / 2))
    : False := by
  let X (i : Fin 12) := (100 : ℝ) * x i
  let Y (i : Fin 12) := (100 : ℝ) * y i
  have dp : SeparatedAt 100 X Y := scale_sep 100 sep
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
  have h0000 : 0 ≤ X 0 := by
    dsimp only [X]
    linarith only [p0.1]
  have h0001 : X 0 ≤ 200 := by
    dsimp only [X]
    linarith only [p0.2.1]
  have h0002 : 0 ≤ Y 0 := by
    dsimp only [Y]
    linarith only [p0.2.2.1]
  have h0003 : Y 0 ≤ 200 := by
    dsimp only [Y]
    linarith only [p0.2.2.2]
  have h0004 : 300 ≤ X 1 := by
    dsimp only [X]
    linarith only [p1.1]
  have h0005 : X 1 ≤ 500 := by
    dsimp only [X]
    linarith only [p1.2.1]
  have h0006 : 300 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 500 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
  have h0008 : 500 ≤ X 2 := by
    dsimp only [X]
    linarith only [p2.1]
  have h0010 : 0 ≤ Y 2 := by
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
  have h0020 : 500 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 1000 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 500 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 1000 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0024 : 1000 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 1500 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 500 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 1000 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0028 : 0 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 200 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 1300 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 1500 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
  have h0032 : 300 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 500 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 1000 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 1200 := by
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
  have h0048 : X 2 ≤ 750 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0050, h0051, h0053, h0054, h0056, h0058, h0060, h0061⟩ :=
    cut_213011313l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012 h0013 h0015 h0024 h0025
      h0026 h0027 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041
      h0042 h0043 h0044 h0045 h0046 h0047 h0048
  obtain ⟨h0062, h0064, h0066, h0133, h0134, h0135⟩ :=
    cut_213011313l_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0007 h0010 h0014 h0020 h0021 h0022 h0023
      h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0048 h0050 h0051 h0053
      h0054 h0061
  obtain ⟨h0202, h0203, h0204, h0215, h0218, h0234⟩ :=
    cut_213011313l_03 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018
      h0019 h0021 h0022 h0023 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035
      h0048 h0050 h0053 h0054 h0064 h0066 h0133 h0134 h0135
  obtain ⟨h0270, h0273, h0287, h0303, h0304, h0339⟩ :=
    cut_213011313l_04 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018
      h0019 h0021 h0023 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0048
      h0053 h0064 h0066 h0202 h0203 h0204 h0215 h0218 h0234
  obtain ⟨h0407, h0408, h0410, h0412⟩ :=
    cut_213011313l_05 X Y dp
      h0000 h0002 h0004 h0007 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0021 h0023 h0024 h0025 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035
      h0044 h0045 h0046 h0047 h0053 h0060 h0062 h0064 h0066 h0270 h0273 h0287
      h0303 h0304 h0339
  obtain ⟨h0479, h0480, h0482, h0484, h0485⟩ :=
    cut_213011313l_06 X Y dp
      h0000 h0002 h0004 h0007 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0021 h0023 h0025 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0044
      h0045 h0046 h0047 h0053 h0062 h0064 h0066 h0270 h0407 h0408 h0410 h0412
  obtain ⟨h0556, h0558⟩ :=
    cut_213011313l_07 X Y dp
      h0000 h0002 h0004 h0007 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0021 h0023 h0025 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0044
      h0045 h0046 h0047 h0053 h0062 h0270 h0479 h0480 h0482 h0484 h0485
  have h0574 :=
    cut_213011313l_08 X Y dp
      h0025 h0032 h0033 h0034 h0035 h0038 h0039 h0040 h0041 h0042 h0043 h0044
      h0045 h0046 h0047 h0056 h0058 h0062 h0556 h0558
  exact h0574

private theorem cut_213011313r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : X 5 ≤ 143 ∧ 56 < (Y 6 - Y 5) := by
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
  have h0062 : 59 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 100) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0022, h0023, h0058, h0027]
    · linarith only [h0022, h0023, h0058, h0027]
    · norm_num
  have h0063 : X 5 ≤ 143 := by
    linarith only [h0062, h0060]
  have h0064 : 56 < (Y 6 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 6 - X 5)) (b := 102) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0023, h0058]
    · linarith only [h0020, h0063, h0024, h0060]
    · linarith only [h0020, h0063, h0024, h0060]
    · norm_num
  exact ⟨h0063, h0064⟩

private theorem cut_213011313r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0020 : 100 ≤ X 5)
    (h0022 : 100 ≤ Y 5)
    (h0027 : Y 6 ≤ 200)
    (h0063 : X 5 ≤ 143)
    (h0064 : 56 < (Y 6 - Y 5))
    : False := by
  have h0065 : Y 5 ≤ 144 := by
    linarith only [h0064, h0027]
  have h0066 : 81 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 83) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0005, h0020, h0063]
    · linarith only [h0004, h0005, h0020, h0063]
    · norm_num
  have h0067 : Y 1 ≤ 63 := by
    linarith only [h0066, h0065]
  have h0068 : 141 ≤ Y 5 := by
    linarith only [h0066, h0006]
  have h0069 : 80 < (X 5 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 1)) (b := 84) (dp 1 5 (by decide))
    · linarith only [h0005, h0020]
    · linarith only [h0006, h0067, h0068, h0065]
    · linarith only [h0006, h0067, h0068, h0065]
    · norm_num
  have h0070 : X 1 ≤ 63 := by
    linarith only [h0069, h0063]
  have h0072 : False := by
    apply box_conflict (a := 63) (b := 63) (dp 0 1 (by decide))
    · linarith only [h0000, h0001, h0002, h0003, h0004, h0070, h0006, h0067]
    · linarith only [h0000, h0001, h0002, h0003, h0004, h0070, h0006, h0067]
    · linarith only [h0000, h0001, h0002, h0003, h0004, h0070, h0006, h0067]
    · linarith only [h0000, h0001, h0002, h0003, h0004, h0070, h0006, h0067]
    · norm_num
  exact h0072

private theorem case_213011313r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((5 : ℕ) : ℝ) at h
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
  obtain ⟨h0063, h0064⟩ :=
    cut_213011313r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0024
      h0025 h0026 h0027 h0044 h0045 h0046 h0047 h0048
  have h0072 :=
    cut_213011313r_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0020 h0022 h0027 h0063
      h0064
  exact h0072

/-- Closed corner boxes for `213 / 011 / 313` force a six-point strip. -/
theorem grid_pattern_213011313 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_213011313l x y fit sep h0).elim
  · exact (case_213011313r x y fit sep h0).elim

private theorem cut_312011312l_01 (X Y : Fin 12 → ℝ)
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
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : 157 ≤ Y 5 ∧ 141 ≤ X 5 ∧ 81 < (X 10 - X 5) ∧ X 5 ≤ 159 := by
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
  have h0061 : 81 < (X 10 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 5)) (b := 83) (dp 5 10 (by decide))
    · linarith only [h0021, h0040]
    · linarith only [h0058, h0023, h0042, h0043]
    · linarith only [h0058, h0023, h0042, h0043]
    · norm_num
  have h0062 : X 5 ≤ 159 := by
    linarith only [h0061, h0041]
  exact ⟨h0058, h0060, h0061, h0062⟩

private theorem cut_312011312l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0023 : Y 5 ≤ 200)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 260 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0058 : 157 ≤ Y 5)
    (h0060 : 141 ≤ X 5)
    (h0061 : 81 < (X 10 - X 5))
    (h0062 : X 5 ≤ 159)
    : False := by
  have h0063 : 222 ≤ X 10 := by
    linarith only [h0061, h0060]
  have h0066 : 86 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 78) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0046]
    · linarith only [h0063, h0041, h0044, h0045]
    · linarith only [h0063, h0041, h0044, h0045]
    · norm_num
  have h0067 : Y 10 ≤ 214 := by
    linarith only [h0066, h0047]
  have h0069 : False := by
    apply box_conflict (a := 99) (b := 57) (dp 5 10 (by decide))
    · linarith only [h0060, h0062, h0058, h0023, h0063, h0041, h0042, h0067]
    · linarith only [h0060, h0062, h0058, h0023, h0063, h0041, h0042, h0067]
    · linarith only [h0060, h0062, h0058, h0023, h0063, h0041, h0042, h0067]
    · linarith only [h0060, h0062, h0058, h0023, h0063, h0041, h0042, h0067]
    · norm_num
  exact h0069

private theorem case_312011312l (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0044 : 260 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 300 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 260 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 300 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0058, h0060, h0061, h0062⟩ :=
    cut_312011312l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0032
      h0033 h0034 h0035 h0040 h0041 h0042 h0043 h0048
  have h0069 :=
    cut_312011312l_02 X Y dp
      h0023 h0041 h0042 h0043 h0044 h0045 h0046 h0047 h0058 h0060 h0061 h0062
  exact h0069

private theorem cut_312011312r_01 (X Y : Fin 12 → ℝ)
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
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : 157 ≤ Y 5 ∧ 141 ≤ X 5 ∧ 81 < (X 10 - X 5) ∧ X 5 ≤ 159 := by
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
  have h0061 : 81 < (X 10 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 5)) (b := 83) (dp 5 10 (by decide))
    · linarith only [h0021, h0040]
    · linarith only [h0058, h0023, h0042, h0043]
    · linarith only [h0058, h0023, h0042, h0043]
    · norm_num
  have h0062 : X 5 ≤ 159 := by
    linarith only [h0061, h0041]
  exact ⟨h0058, h0060, h0061, h0062⟩

private theorem cut_312011312r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0023 : Y 5 ≤ 200)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 260 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0058 : 157 ≤ Y 5)
    (h0060 : 141 ≤ X 5)
    (h0061 : 81 < (X 10 - X 5))
    (h0062 : X 5 ≤ 159)
    : False := by
  have h0063 : 222 ≤ X 10 := by
    linarith only [h0061, h0060]
  have h0066 : 86 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 78) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0046]
    · linarith only [h0063, h0041, h0044, h0045]
    · linarith only [h0063, h0041, h0044, h0045]
    · norm_num
  have h0067 : Y 10 ≤ 214 := by
    linarith only [h0066, h0047]
  have h0069 : False := by
    apply box_conflict (a := 99) (b := 57) (dp 5 10 (by decide))
    · linarith only [h0060, h0062, h0058, h0023, h0063, h0041, h0042, h0067]
    · linarith only [h0060, h0062, h0058, h0023, h0063, h0041, h0042, h0067]
    · linarith only [h0060, h0062, h0058, h0023, h0063, h0041, h0042, h0067]
    · linarith only [h0060, h0062, h0058, h0023, h0063, h0041, h0042, h0067]
    · norm_num
  exact h0069

private theorem case_312011312r (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0044 : 260 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 300 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 260 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 300 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0058, h0060, h0061, h0062⟩ :=
    cut_312011312r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032
      h0033 h0034 h0035 h0040 h0041 h0042 h0043 h0048
  have h0069 :=
    cut_312011312r_02 X Y dp
      h0023 h0041 h0042 h0043 h0044 h0045 h0046 h0047 h0058 h0060 h0061 h0062
  exact h0069

/-- Closed corner boxes for `312 / 011 / 312` force a six-point strip. -/
theorem grid_pattern_312011312 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_312011312l x y fit sep h0).elim
  · exact (case_312011312r x y fit sep h0).elim

private theorem cut_312011331_01 (X Y : Fin 12 → ℝ)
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
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : Y 5 ≤ 158 ∧ X 2 ≤ 181 ∧ 119 ≤ X 2 := by
  have h0048 : 84 < (Y 9 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 9 - X 8)) (b := 80) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0035, h0038]
    · linarith only [h0032, h0033, h0036, h0037]
    · linarith only [h0032, h0033, h0036, h0037]
    · norm_num
  have h0049 : Y 8 ≤ 216 := by
    linarith only [h0048, h0039]
  have h0050 : 284 ≤ Y 9 := by
    linarith only [h0048, h0034]
  have h0051 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0049, h0050, h0039]
    · linarith only [h0034, h0049, h0050, h0039]
    · norm_num
  have h0053 : 119 ≤ X 9 := by
    linarith only [h0051, h0032]
  have h0054 : 83 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 81) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0050]
    · linarith only [h0040, h0041, h0053, h0037]
    · linarith only [h0040, h0041, h0053, h0037]
    · norm_num
  have h0055 : Y 10 ≤ 217 := by
    linarith only [h0054, h0039]
  have h0056 : 59 < (Y 10 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 10 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 10 (by decide : (5 : Fin 12) ≠ 10))
    · linarith only [h0023, h0042]
    · linarith only [h0020, h0021, h0040, h0041]
    · linarith only [h0020, h0021, h0040, h0041]
    · norm_num
  have h0057 : Y 5 ≤ 158 := by
    linarith only [h0056, h0055]
  have h0077 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0078 : X 2 ≤ 181 := by
    linarith only [h0077, h0013]
  have h0079 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0007, h0010, h0011]
    · linarith only [h0006, h0007, h0010, h0011]
    · norm_num
  have h0080 : 119 ≤ X 2 := by
    linarith only [h0079, h0004]
  exact ⟨h0057, h0078, h0080⟩

private theorem cut_312011331_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0057 : Y 5 ≤ 158)
    (h0078 : X 2 ≤ 181)
    (h0080 : 119 ≤ X 2)
    : False := by
  have h0081 : 83 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0022]
    · linarith only [h0080, h0078, h0020, h0021]
    · linarith only [h0080, h0078, h0020, h0021]
    · norm_num
  have h0082 : Y 2 ≤ 75 := by
    linarith only [h0081, h0057]
  have h0083 : 89 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 75) (dp 2 3 (by decide))
    · linarith only [h0078, h0012]
    · linarith only [h0010, h0082, h0014, h0015]
    · linarith only [h0010, h0082, h0014, h0015]
    · norm_num
  have h0084 : X 2 ≤ 151 := by
    linarith only [h0083, h0013]
  have h0086 : 72 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 91) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0080, h0084]
    · linarith only [h0004, h0005, h0080, h0084]
    · norm_num
  have h0087 : Y 1 ≤ 3 := by
    linarith only [h0086, h0082]
  have h0088 : 72 ≤ Y 2 := by
    linarith only [h0086, h0006]
  have h0089 : 78 < (X 5 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 2)) (b := 86) (dp 2 5 (by decide))
    · linarith only [h0084, h0020]
    · linarith only [h0088, h0082, h0022, h0057]
    · linarith only [h0088, h0082, h0022, h0057]
    · norm_num
  have h0090 : X 2 ≤ 122 := by
    linarith only [h0089, h0021]
  have h0092 : False := by
    apply box_conflict (a := 62) (b := 75) (dp 1 2 (by decide))
    · linarith only [h0004, h0005, h0006, h0087, h0080, h0090, h0088, h0082]
    · linarith only [h0004, h0005, h0006, h0087, h0080, h0090, h0088, h0082]
    · linarith only [h0004, h0005, h0006, h0087, h0080, h0090, h0088, h0082]
    · linarith only [h0004, h0005, h0006, h0087, h0080, h0090, h0088, h0082]
    · norm_num
  exact h0092

private theorem case_312011331 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 3, 3, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p8 : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((7 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
    have h := fit 10
    change ((8 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0034 : 200 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 240 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0036 : 100 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 140 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 260 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 300 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0040 : 160 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 200 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 240 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  obtain ⟨h0057, h0078, h0080⟩ :=
    cut_312011331_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0020 h0021 h0023 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040
      h0041 h0042 h0043
  have h0092 :=
    cut_312011331_02 X Y dp
      h0004 h0005 h0006 h0007 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021
      h0022 h0057 h0078 h0080
  exact h0092

/-- Closed corner boxes for `312 / 011 / 331` force a six-point strip. -/
theorem grid_pattern_312011331 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 3, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312011331 x y fit sep).elim

private theorem cut_312021211_01 (X Y : Fin 12 → ℝ)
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
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 100 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    : Y 6 ≤ 191 ∧ 109 < (X 7 - X 6) := by
  have h0048 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0049 : 119 ≤ X 10 := by
    linarith only [h0048, h0036]
  have h0050 : 83 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 81) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0024, h0025, h0049, h0041]
    · linarith only [h0024, h0025, h0049, h0041]
    · norm_num
  have h0051 : 243 ≤ Y 10 := by
    linarith only [h0050, h0026]
  have h0052 : 101 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 57) (dp 9 10 (by decide))
    · linarith only [h0037, h0049]
    · linarith only [h0038, h0039, h0051, h0043]
    · linarith only [h0038, h0039, h0051, h0043]
    · norm_num
  have h0054 : 161 ≤ X 10 := by
    linarith only [h0052, h0036]
  have h0055 : 109 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 40) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0051]
    · linarith only [h0024, h0025, h0054, h0041]
    · linarith only [h0024, h0025, h0054, h0041]
    · norm_num
  have h0056 : Y 6 ≤ 191 := by
    linarith only [h0055, h0043]
  have h0058 : 72 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 91) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0056, h0030, h0031]
    · linarith only [h0026, h0056, h0030, h0031]
    · norm_num
  have h0059 : 232 ≤ X 7 := by
    linarith only [h0058, h0024]
  have h0060 : 94 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 68) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0059, h0029]
    · linarith only [h0016, h0017, h0059, h0029]
    · norm_num
  have h0061 : 154 ≤ Y 7 := by
    linarith only [h0060, h0018]
  have h0062 : 109 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 40) (dp 6 7 (by decide))
    · linarith only [h0025, h0059]
    · linarith only [h0026, h0056, h0061, h0031]
    · linarith only [h0026, h0056, h0061, h0031]
    · norm_num
  exact ⟨h0056, h0062⟩

private theorem cut_312021211_02 (X Y : Fin 12 → ℝ)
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
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 140)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 140)
    (h0024 : 160 ≤ X 6)
    (h0026 : 160 ≤ Y 6)
    (h0029 : X 7 ≤ 300)
    (h0056 : Y 6 ≤ 191)
    (h0062 : 109 < (X 7 - X 6))
    : False := by
  have h0063 : X 6 ≤ 191 := by
    linarith only [h0062, h0029]
  have h0065 : 72 < (Y 6 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 6 - X 5)) (b := 91) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0023, h0026]
    · linarith only [h0020, h0021, h0024, h0063]
    · linarith only [h0020, h0021, h0024, h0063]
    · norm_num
  have h0066 : Y 5 ≤ 119 := by
    linarith only [h0065, h0056]
  have h0068 : 59 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0022]
    · linarith only [h0008, h0009, h0020, h0021]
    · linarith only [h0008, h0009, h0020, h0021]
    · norm_num
  have h0069 : Y 2 ≤ 60 := by
    linarith only [h0068, h0066]
  have h0070 : 99 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 60) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0069, h0014, h0015]
    · linarith only [h0010, h0069, h0014, h0015]
    · norm_num
  have h0071 : X 2 ≤ 141 := by
    linarith only [h0070, h0013]
  have h0072 : False := by
    apply box_conflict (a := 81) (b := 60) (dp 1 2 (by decide))
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0071, h0010, h0069]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0071, h0010, h0069]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0071, h0010, h0069]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0071, h0010, h0069]
    · norm_num
  exact h0072

private theorem case_312021211 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 2, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p7 : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((5 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0036 : 60 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 100 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 260 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 300 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0040 : 100 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 200 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 300 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  obtain ⟨h0056, h0062⟩ :=
    cut_312021211_01 X Y dp
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0072 :=
    cut_312021211_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0020 h0021 h0022 h0023 h0024 h0026 h0029 h0056 h0062
  exact h0072

/-- Closed corner boxes for `312 / 021 / 211` force a six-point strip. -/
theorem grid_pattern_312021211 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 2, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312021211 x y fit sep).elim

private theorem cut_312031202_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 160 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : X 2 ≤ 157 ∧ Y 1 ≤ 36 ∧ 64 ≤ Y 2 := by
  have h0048 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0028, h0029, h0040, h0041]
    · linarith only [h0028, h0029, h0040, h0041]
    · norm_num
  have h0049 : Y 7 ≤ 181 := by
    linarith only [h0048, h0043]
  have h0050 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0030, h0049]
    · linarith only [h0026, h0027, h0030, h0049]
    · norm_num
  have h0051 : 243 ≤ X 7 := by
    linarith only [h0050, h0024]
  have h0052 : 101 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 57) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0051, h0029]
    · linarith only [h0016, h0017, h0051, h0029]
    · norm_num
  have h0053 : Y 4 ≤ 80 := by
    linarith only [h0052, h0049]
  have h0058 : 84 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 80) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0014, h0015, h0018, h0053]
    · linarith only [h0014, h0015, h0018, h0053]
    · norm_num
  have h0059 : X 3 ≤ 216 := by
    linarith only [h0058, h0017]
  have h0061 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0062 : X 2 ≤ 157 := by
    linarith only [h0061, h0059]
  have h0063 : 64 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 97) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0008, h0062]
    · linarith only [h0004, h0005, h0008, h0062]
    · norm_num
  have h0064 : Y 1 ≤ 36 := by
    linarith only [h0063, h0011]
  have h0065 : 64 ≤ Y 2 := by
    linarith only [h0063, h0006]
  exact ⟨h0062, h0064, h0065⟩

private theorem cut_312031202_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0008 : 100 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0024 : 160 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    (h0062 : X 2 ≤ 157)
    (h0064 : Y 1 ≤ 36)
    (h0065 : 64 ≤ Y 2)
    : False := by
  have h0066 : 88 < (X 6 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 2)) (b := 76) (dp 2 6 (by decide))
    · linarith only [h0062, h0024]
    · linarith only [h0065, h0011, h0026, h0027]
    · linarith only [h0065, h0011, h0026, h0027]
    · norm_num
  have h0067 : X 2 ≤ 112 := by
    linarith only [h0066, h0025]
  have h0069 : False := by
    apply box_conflict (a := 52) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0004, h0005, h0006, h0064, h0008, h0067, h0065, h0011]
    · linarith only [h0004, h0005, h0006, h0064, h0008, h0067, h0065, h0011]
    · linarith only [h0004, h0005, h0006, h0064, h0008, h0067, h0065, h0011]
    · linarith only [h0004, h0005, h0006, h0064, h0008, h0067, h0065, h0011]
    · norm_num
  exact h0069

private theorem case_312031202 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 3, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p6 : (8 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7 := by
    have h := fit 6
    change ((8 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((7 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0024 : 160 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 200 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 100 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 140 := by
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
  obtain ⟨h0062, h0064, h0065⟩ :=
    cut_312031202_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031
      h0040 h0041 h0042 h0043
  have h0069 :=
    cut_312031202_02 X Y dp
      h0004 h0005 h0006 h0008 h0011 h0024 h0025 h0026 h0027 h0062 h0064 h0065
  exact h0069

/-- Closed corner boxes for `312 / 031 / 202` force a six-point strip. -/
theorem grid_pattern_312031202 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 3, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312031202 x y fit sep).elim

private theorem cut_312102121_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 240)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    : X 6 ≤ 216 ∧ 119 ≤ Y 6 ∧ X 2 ≤ 158 ∧ Y 1 ≤ 37 ∧ 63 ≤ Y 2 := by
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
  have h0051 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0050, h0017, h0024, h0049]
    · linarith only [h0050, h0017, h0024, h0049]
    · norm_num
  have h0052 : Y 4 ≤ 81 := by
    linarith only [h0051, h0027]
  have h0053 : 119 ≤ Y 6 := by
    linarith only [h0051, h0018]
  have h0056 : 83 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 81) (dp 3 4 (by decide))
    · linarith only [h0013, h0050]
    · linarith only [h0014, h0015, h0018, h0052]
    · linarith only [h0014, h0015, h0018, h0052]
    · norm_num
  have h0057 : X 3 ≤ 217 := by
    linarith only [h0056, h0017]
  have h0058 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0059 : X 2 ≤ 158 := by
    linarith only [h0058, h0057]
  have h0060 : 63 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 98) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0008, h0059]
    · linarith only [h0004, h0005, h0008, h0059]
    · norm_num
  have h0061 : Y 1 ≤ 37 := by
    linarith only [h0060, h0011]
  have h0062 : 63 ≤ Y 2 := by
    linarith only [h0060, h0006]
  exact ⟨h0049, h0053, h0059, h0061, h0062⟩

private theorem cut_312102121_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0008 : 100 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0027 : Y 6 ≤ 140)
    (h0049 : X 6 ≤ 216)
    (h0053 : 119 ≤ Y 6)
    (h0059 : X 2 ≤ 158)
    (h0061 : Y 1 ≤ 37)
    (h0062 : 63 ≤ Y 2)
    : False := by
  have h0063 : 87 < (X 6 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 2)) (b := 77) (dp 2 6 (by decide))
    · linarith only [h0059, h0024]
    · linarith only [h0062, h0011, h0053, h0027]
    · linarith only [h0062, h0011, h0053, h0027]
    · norm_num
  have h0064 : X 2 ≤ 129 := by
    linarith only [h0063, h0049]
  have h0065 : 94 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 69) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0061, h0062]
    · linarith only [h0004, h0005, h0008, h0064]
    · linarith only [h0004, h0005, h0008, h0064]
    · norm_num
  have h0066 : Y 1 ≤ 6 := by
    linarith only [h0065, h0011]
  have h0067 : 94 ≤ Y 2 := by
    linarith only [h0065, h0006]
  have h0068 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0066, h0067, h0011]
    · linarith only [h0006, h0066, h0067, h0011]
    · norm_num
  have h0070 : 119 ≤ X 2 := by
    linarith only [h0068, h0004]
  have h0071 : False := by
    apply box_conflict (a := 97) (b := 46) (dp 2 6 (by decide))
    · linarith only [h0070, h0064, h0067, h0011, h0024, h0049, h0053, h0027]
    · linarith only [h0070, h0064, h0067, h0011, h0024, h0049, h0053, h0027]
    · linarith only [h0070, h0064, h0067, h0011, h0024, h0049, h0053, h0027]
    · linarith only [h0070, h0064, h0067, h0011, h0024, h0049, h0053, h0027]
    · norm_num
  exact h0071

private theorem case_312102121 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 2, 1, 2, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0049, h0053, h0059, h0061, h0062⟩ :=
    cut_312102121_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027
  have h0071 :=
    cut_312102121_02 X Y dp
      h0004 h0005 h0006 h0008 h0011 h0024 h0027 h0049 h0053 h0059 h0061 h0062
  exact h0071

/-- Closed corner boxes for `312 / 102 / 121` force a six-point strip. -/
theorem grid_pattern_312102121 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 2, 1, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312102121 x y fit sep).elim

private theorem cut_312111203l_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : Y 1 ≤ 26 ∧ 74 ≤ Y 2 ∧ X 1 ≤ 91 ∧ 119 ≤ X 2 ∧ 157 ≤ Y 6 ∧ Y 7 ≤ 181 ∧ 59 < (Y 8 - Y 5) := by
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
  have h0052 : 59 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0026]
    · linarith only [h0008, h0048, h0024, h0025]
    · linarith only [h0008, h0048, h0024, h0025]
    · norm_num
  have h0053 : 133 ≤ Y 6 := by
    linarith only [h0052, h0051]
  have h0054 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0050, h0051, h0011]
    · linarith only [h0006, h0050, h0051, h0011]
    · norm_num
  have h0055 : X 1 ≤ 91 := by
    linarith only [h0054, h0048]
  have h0056 : 119 ≤ X 2 := by
    linarith only [h0054, h0004]
  have h0057 : 83 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0053]
    · linarith only [h0056, h0048, h0024, h0025]
    · linarith only [h0056, h0048, h0024, h0025]
    · norm_num
  have h0058 : 157 ≤ Y 6 := by
    linarith only [h0057, h0051]
  have h0059 : 59 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0046]
    · linarith only [h0028, h0029, h0044, h0045]
    · linarith only [h0028, h0029, h0044, h0045]
    · norm_num
  have h0060 : Y 7 ≤ 181 := by
    linarith only [h0059, h0047]
  have h0061 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0033]
    · linarith only [h0020, h0021, h0032, h0033]
    · norm_num
  exact ⟨h0050, h0051, h0055, h0056, h0058, h0060, h0061⟩

private theorem cut_312111203l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 60 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0035 : Y 8 ≤ 240)
    (h0050 : Y 1 ≤ 26)
    (h0055 : X 1 ≤ 91)
    (h0058 : 157 ≤ Y 6)
    (h0061 : 59 < (Y 8 - Y 5))
    : Y 5 ≤ 181 ∧ 119 ≤ Y 7 ∧ 72 ≤ Y 0 ∧ 41 ≤ X 5 ∧ 124 ≤ X 6 ∧ 131 ≤ Y 5 := by
  have h0062 : Y 5 ≤ 181 := by
    linarith only [h0061, h0035]
  have h0063 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0064 : 119 ≤ Y 7 := by
    linarith only [h0063, h0018]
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
    · linarith only [h0004, h0055, h0000, h0001]
    · linarith only [h0004, h0055, h0000, h0001]
    · norm_num
  have h0068 : 72 ≤ Y 0 := by
    linarith only [h0067, h0006]
  have h0069 : 41 < (X 5 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 0)) (b := 109) (dp 0 5 (by decide))
    · linarith only [h0001, h0020]
    · linarith only [h0068, h0003, h0066, h0062]
    · linarith only [h0068, h0003, h0066, h0062]
    · norm_num
  have h0070 : 41 ≤ X 5 := by
    linarith only [h0069, h0000]
  have h0071 : 83 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 81) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0066, h0062, h0058, h0027]
    · linarith only [h0066, h0062, h0058, h0027]
    · norm_num
  have h0072 : 124 ≤ X 6 := by
    linarith only [h0071, h0070]
  have h0073 : 59 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 100) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0066]
    · linarith only [h0000, h0001, h0070, h0021]
    · linarith only [h0000, h0001, h0070, h0021]
    · norm_num
  have h0074 : 131 ≤ Y 5 := by
    linarith only [h0073, h0068]
  exact ⟨h0062, h0064, h0068, h0070, h0072, h0074⟩

private theorem cut_312111203l_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0021 : X 5 ≤ 100)
    (h0025 : X 6 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0058 : 157 ≤ Y 6)
    (h0060 : Y 7 ≤ 181)
    (h0062 : Y 5 ≤ 181)
    (h0064 : 119 ≤ Y 7)
    (h0070 : 41 ≤ X 5)
    (h0072 : 124 ≤ X 6)
    (h0074 : 131 ≤ Y 5)
    : 135 ≤ X 6 ∧ X 6 ≤ 136 := by
  have h0075 : 94 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 69) (dp 5 6 (by decide))
    · linarith only [h0021, h0072]
    · linarith only [h0074, h0062, h0058, h0027]
    · linarith only [h0074, h0062, h0058, h0027]
    · norm_num
  have h0076 : 135 ≤ X 6 := by
    linarith only [h0075, h0070]
  have h0077 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0058, h0027, h0064, h0060]
    · linarith only [h0058, h0027, h0064, h0060]
    · norm_num
  have h0078 : 218 ≤ X 7 := by
    linarith only [h0077, h0076]
  have h0079 : 82 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 82) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0060, h0046]
    · linarith only [h0078, h0029, h0044, h0045]
    · linarith only [h0078, h0029, h0044, h0045]
    · norm_num
  have h0080 : Y 7 ≤ 158 := by
    linarith only [h0079, h0047]
  have h0082 : 63 < (X 4 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 7)) (b := 98) (dp 7 4 (by decide))
    · linarith only [h0029, h0016]
    · linarith only [h0064, h0080, h0018, h0019]
    · linarith only [h0064, h0080, h0018, h0019]
    · norm_num
  have h0083 : X 7 ≤ 237 := by
    linarith only [h0082, h0017]
  have h0084 : 281 ≤ X 4 := by
    linarith only [h0082, h0078]
  have h0085 : 82 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 82) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0064]
    · linarith only [h0084, h0017, h0078, h0083]
    · linarith only [h0084, h0017, h0078, h0083]
    · norm_num
  have h0087 : 142 ≤ Y 7 := by
    linarith only [h0085, h0018]
  have h0088 : 101 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 58) (dp 6 7 (by decide))
    · linarith only [h0025, h0078]
    · linarith only [h0058, h0027, h0087, h0080]
    · linarith only [h0058, h0027, h0087, h0080]
    · norm_num
  have h0089 : X 6 ≤ 136 := by
    linarith only [h0088, h0083]
  exact ⟨h0076, h0089⟩

private theorem cut_312111203l_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0003 : Y 0 ≤ 100)
    (h0011 : Y 2 ≤ 100)
    (h0021 : X 5 ≤ 100)
    (h0027 : Y 6 ≤ 200)
    (h0048 : X 2 ≤ 150)
    (h0051 : 74 ≤ Y 2)
    (h0056 : 119 ≤ X 2)
    (h0058 : 157 ≤ Y 6)
    (h0062 : Y 5 ≤ 181)
    (h0068 : 72 ≤ Y 0)
    (h0070 : 41 ≤ X 5)
    (h0074 : 131 ≤ Y 5)
    (h0076 : 135 ≤ X 6)
    (h0089 : X 6 ≤ 136)
    : False := by
  have h0091 : 67 < (Y 6 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 6 - X 5)) (b := 95) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0062, h0058]
    · linarith only [h0070, h0021, h0076, h0089]
    · linarith only [h0070, h0021, h0076, h0089]
    · norm_num
  have h0092 : Y 5 ≤ 133 := by
    linarith only [h0091, h0027]
  have h0094 : 99 < (X 5 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 0)) (b := 61) (dp 0 5 (by decide))
    · linarith only [h0001, h0070]
    · linarith only [h0068, h0003, h0074, h0092]
    · linarith only [h0068, h0003, h0074, h0092]
    · norm_num
  have h0096 : 99 ≤ X 5 := by
    linarith only [h0094, h0000]
  have h0097 : False := by
    apply box_conflict (a := 51) (b := 59) (dp 2 5 (by decide))
    · linarith only [h0056, h0048, h0051, h0011, h0096, h0021, h0074, h0092]
    · linarith only [h0056, h0048, h0051, h0011, h0096, h0021, h0074, h0092]
    · linarith only [h0056, h0048, h0051, h0011, h0096, h0021, h0074, h0092]
    · linarith only [h0056, h0048, h0051, h0011, h0096, h0021, h0074, h0092]
    · norm_num
  exact h0097

private theorem case_312111203l (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (3 : ℝ) ≤ y 4 ∧ y 4 ≤ 5 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0025 : X 6 ≤ 200 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 100 ≤ Y 6 := by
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
  obtain ⟨h0050, h0051, h0055, h0056, h0058, h0060, h0061⟩ :=
    cut_312111203l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0023 h0024 h0025
      h0026 h0028 h0029 h0031 h0032 h0033 h0034 h0044 h0045 h0046 h0047 h0048
  obtain ⟨h0062, h0064, h0068, h0070, h0072, h0074⟩ :=
    cut_312111203l_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0006 h0016 h0017 h0018 h0019 h0020 h0021
      h0022 h0024 h0027 h0028 h0029 h0030 h0035 h0050 h0055 h0058 h0061
  obtain ⟨h0076, h0089⟩ :=
    cut_312111203l_03 X Y dp
      h0016 h0017 h0018 h0019 h0021 h0025 h0027 h0028 h0029 h0044 h0045 h0046
      h0047 h0058 h0060 h0062 h0064 h0070 h0072 h0074
  have h0097 :=
    cut_312111203l_04 X Y dp
      h0000 h0001 h0003 h0011 h0021 h0027 h0048 h0051 h0056 h0058 h0062 h0068
      h0070 h0074 h0076 h0089
  exact h0097

private theorem cut_312111203r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : Y 3 ≤ 26 ∧ 74 ≤ Y 2 ∧ X 2 ≤ 181 ∧ 209 ≤ X 3 ∧ 157 ≤ Y 6 ∧ Y 7 ≤ 181 ∧ 59 < (Y 8 - Y 5) := by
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
  have h0052 : 59 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0026]
    · linarith only [h0048, h0009, h0024, h0025]
    · linarith only [h0048, h0009, h0024, h0025]
    · norm_num
  have h0053 : 133 ≤ Y 6 := by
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
  have h0057 : 83 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0053]
    · linarith only [h0048, h0055, h0024, h0025]
    · linarith only [h0048, h0055, h0024, h0025]
    · norm_num
  have h0058 : 157 ≤ Y 6 := by
    linarith only [h0057, h0051]
  have h0059 : 59 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0046]
    · linarith only [h0028, h0029, h0044, h0045]
    · linarith only [h0028, h0029, h0044, h0045]
    · norm_num
  have h0060 : Y 7 ≤ 181 := by
    linarith only [h0059, h0047]
  have h0061 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0033]
    · linarith only [h0020, h0021, h0032, h0033]
    · norm_num
  exact ⟨h0050, h0051, h0055, h0056, h0058, h0060, h0061⟩

private theorem cut_312111203r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0025 : X 6 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0035 : Y 8 ≤ 240)
    (h0050 : Y 3 ≤ 26)
    (h0056 : 209 ≤ X 3)
    (h0058 : 157 ≤ Y 6)
    (h0060 : Y 7 ≤ 181)
    (h0061 : 59 < (Y 8 - Y 5))
    : Y 5 ≤ 181 ∧ 119 ≤ Y 5 ∧ 72 ≤ Y 4 ∧ X 7 ≤ 259 ∧ X 6 ≤ 176 ∧ 131 ≤ Y 7 := by
  have h0062 : Y 5 ≤ 181 := by
    linarith only [h0061, h0035]
  have h0063 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0064 : 119 ≤ Y 7 := by
    linarith only [h0063, h0018]
  have h0065 : 59 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 100) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0022]
    · linarith only [h0000, h0001, h0020, h0021]
    · linarith only [h0000, h0001, h0020, h0021]
    · norm_num
  have h0066 : 119 ≤ Y 5 := by
    linarith only [h0065, h0002]
  have h0067 : 72 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0050, h0018]
    · linarith only [h0056, h0013, h0016, h0017]
    · linarith only [h0056, h0013, h0016, h0017]
    · norm_num
  have h0068 : 72 ≤ Y 4 := by
    linarith only [h0067, h0014]
  have h0069 : 41 < (X 4 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 7)) (b := 109) (dp 7 4 (by decide))
    · linarith only [h0029, h0016]
    · linarith only [h0064, h0060, h0068, h0019]
    · linarith only [h0064, h0060, h0068, h0019]
    · norm_num
  have h0070 : X 7 ≤ 259 := by
    linarith only [h0069, h0017]
  have h0071 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0058, h0027, h0064, h0060]
    · linarith only [h0058, h0027, h0064, h0060]
    · norm_num
  have h0072 : X 6 ≤ 176 := by
    linarith only [h0071, h0070]
  have h0073 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0064]
    · linarith only [h0016, h0017, h0028, h0070]
    · linarith only [h0016, h0017, h0028, h0070]
    · norm_num
  have h0074 : 131 ≤ Y 7 := by
    linarith only [h0073, h0068]
  exact ⟨h0062, h0066, h0068, h0070, h0072, h0074⟩

private theorem cut_312111203r_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0058 : 157 ≤ Y 6)
    (h0060 : Y 7 ≤ 181)
    (h0062 : Y 5 ≤ 181)
    (h0066 : 119 ≤ Y 5)
    (h0070 : X 7 ≤ 259)
    (h0072 : X 6 ≤ 176)
    (h0074 : 131 ≤ Y 7)
    : X 6 ≤ 165 ∧ 164 ≤ X 6 := by
  have h0075 : 94 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 69) (dp 6 7 (by decide))
    · linarith only [h0072, h0028]
    · linarith only [h0058, h0027, h0074, h0060]
    · linarith only [h0058, h0027, h0074, h0060]
    · norm_num
  have h0076 : X 6 ≤ 165 := by
    linarith only [h0075, h0070]
  have h0077 : 83 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 81) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0066, h0062, h0058, h0027]
    · linarith only [h0066, h0062, h0058, h0027]
    · norm_num
  have h0078 : X 5 ≤ 82 := by
    linarith only [h0077, h0076]
  have h0079 : 82 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 82) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0062, h0034]
    · linarith only [h0020, h0078, h0032, h0033]
    · linarith only [h0020, h0078, h0032, h0033]
    · norm_num
  have h0080 : Y 5 ≤ 158 := by
    linarith only [h0079, h0035]
  have h0082 : 63 < (X 5 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 0)) (b := 98) (dp 0 5 (by decide))
    · linarith only [h0001, h0020]
    · linarith only [h0002, h0003, h0066, h0080]
    · linarith only [h0002, h0003, h0066, h0080]
    · norm_num
  have h0083 : X 0 ≤ 19 := by
    linarith only [h0082, h0078]
  have h0084 : 63 ≤ X 5 := by
    linarith only [h0082, h0000]
  have h0085 : 82 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 82) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0066]
    · linarith only [h0000, h0083, h0084, h0078]
    · linarith only [h0000, h0083, h0084, h0078]
    · norm_num
  have h0087 : 142 ≤ Y 5 := by
    linarith only [h0085, h0002]
  have h0088 : 101 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 58) (dp 5 6 (by decide))
    · linarith only [h0078, h0024]
    · linarith only [h0087, h0080, h0058, h0027]
    · linarith only [h0087, h0080, h0058, h0027]
    · norm_num
  have h0090 : 164 ≤ X 6 := by
    linarith only [h0088, h0084]
  exact ⟨h0076, h0090⟩

private theorem cut_312111203r_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0048 : 150 ≤ X 2)
    (h0051 : 74 ≤ Y 2)
    (h0055 : X 2 ≤ 181)
    (h0058 : 157 ≤ Y 6)
    (h0060 : Y 7 ≤ 181)
    (h0068 : 72 ≤ Y 4)
    (h0070 : X 7 ≤ 259)
    (h0074 : 131 ≤ Y 7)
    (h0076 : X 6 ≤ 165)
    (h0090 : 164 ≤ X 6)
    : False := by
  have h0091 : 67 < (Y 6 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 6 - X 7)) (b := 95) (by simpa only [add_comm] using dp 7 6 (by decide : (7 : Fin 12) ≠ 6))
    · linarith only [h0060, h0058]
    · linarith only [h0028, h0070, h0090, h0076]
    · linarith only [h0028, h0070, h0090, h0076]
    · norm_num
  have h0092 : Y 7 ≤ 133 := by
    linarith only [h0091, h0027]
  have h0094 : 99 < (X 4 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 7)) (b := 61) (dp 7 4 (by decide))
    · linarith only [h0070, h0016]
    · linarith only [h0074, h0092, h0068, h0019]
    · linarith only [h0074, h0092, h0068, h0019]
    · norm_num
  have h0095 : X 7 ≤ 201 := by
    linarith only [h0094, h0017]
  have h0097 : False := by
    apply box_conflict (a := 51) (b := 59) (dp 2 7 (by decide))
    · linarith only [h0048, h0055, h0051, h0011, h0028, h0095, h0074, h0092]
    · linarith only [h0048, h0055, h0051, h0011, h0028, h0095, h0074, h0092]
    · linarith only [h0048, h0055, h0051, h0011, h0028, h0095, h0074, h0092]
    · linarith only [h0048, h0055, h0051, h0011, h0028, h0095, h0074, h0092]
    · norm_num
  exact h0097

private theorem case_312111203r (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : ((15 : ℝ) / 2) ≤ x 2)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p0 : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (3 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
    have h := fit 0
    change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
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
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0002 : 60 ≤ Y 0 := by
    dsimp only [Y]
    linarith only [p0.2.2.1]
  have h0003 : Y 0 ≤ 100 := by
    dsimp only [Y]
    linarith only [p0.2.2.2]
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
  have h0025 : X 6 ≤ 200 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 100 ≤ Y 6 := by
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
  obtain ⟨h0050, h0051, h0055, h0056, h0058, h0060, h0061⟩ :=
    cut_312111203r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0023 h0024 h0025
      h0026 h0028 h0029 h0031 h0032 h0033 h0034 h0044 h0045 h0046 h0047 h0048
  obtain ⟨h0062, h0066, h0068, h0070, h0072, h0074⟩ :=
    cut_312111203r_02 X Y dp
      h0000 h0001 h0002 h0003 h0013 h0014 h0016 h0017 h0018 h0019 h0020 h0021
      h0022 h0025 h0027 h0028 h0029 h0030 h0035 h0050 h0056 h0058 h0060 h0061
  obtain ⟨h0076, h0090⟩ :=
    cut_312111203r_03 X Y dp
      h0000 h0001 h0002 h0003 h0020 h0021 h0024 h0027 h0028 h0032 h0033 h0034
      h0035 h0058 h0060 h0062 h0066 h0070 h0072 h0074
  have h0097 :=
    cut_312111203r_04 X Y dp
      h0011 h0016 h0017 h0019 h0027 h0028 h0048 h0051 h0055 h0058 h0060 h0068
      h0070 h0074 h0076 h0090
  exact h0097

/-- Closed corner boxes for `312 / 111 / 203` force a six-point strip. -/
theorem grid_pattern_312111203 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_312111203l x y fit sep h0).elim
  · exact (case_312111203r x y fit sep h0).elim

def gridPatterns05 : List Pattern := [
  ![1, 2, 2, 2, 0, 1, 1, 1, 2],
  ![1, 2, 2, 2, 0, 1, 2, 1, 1],
  ![1, 2, 2, 2, 1, 0, 1, 1, 3],
  ![1, 3, 3, 1, 1, 1, 2, 0, 2],
  ![1, 3, 3, 2, 0, 1, 1, 3, 1],
  ![1, 3, 3, 2, 1, 0, 1, 1, 2],
  ![2, 1, 2, 0, 1, 2, 2, 2, 0],
  ![2, 1, 2, 0, 1, 2, 3, 3, 0],
  ![2, 1, 2, 0, 3, 1, 2, 0, 3],
  ![2, 1, 2, 1, 1, 1, 2, 0, 2],
  ![2, 1, 2, 2, 0, 1, 1, 1, 2],
  ![2, 1, 3, 0, 1, 1, 3, 1, 3],
  ![3, 1, 2, 0, 1, 1, 3, 1, 2],
  ![3, 1, 2, 0, 1, 1, 3, 3, 1],
  ![3, 1, 2, 0, 2, 1, 2, 1, 1],
  ![3, 1, 2, 0, 3, 1, 2, 0, 2],
  ![3, 1, 2, 1, 0, 2, 1, 2, 1],
  ![3, 1, 2, 1, 1, 1, 2, 0, 3]
]

theorem gridPatterns05_forces_strip {p : Pattern} (hp : p ∈ gridPatterns05)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  simp only [gridPatterns05, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_pattern_122201112 x y fit sep
  · exact grid_pattern_122201211 x y fit sep
  · exact grid_pattern_122210113 x y fit sep
  · exact grid_pattern_133111202 x y fit sep
  · exact grid_pattern_133201131 x y fit sep
  · exact grid_pattern_133210112 x y fit sep
  · exact grid_pattern_212012220 x y fit sep
  · exact grid_pattern_212012330 x y fit sep
  · exact grid_pattern_212031203 x y fit sep
  · exact grid_pattern_212111202 x y fit sep
  · exact grid_pattern_212201112 x y fit sep
  · exact grid_pattern_213011313 x y fit sep
  · exact grid_pattern_312011312 x y fit sep
  · exact grid_pattern_312011331 x y fit sep
  · exact grid_pattern_312021211 x y fit sep
  · exact grid_pattern_312031202 x y fit sep
  · exact grid_pattern_312102121 x y fit sep
  · exact grid_pattern_312111203 x y fit sep

end PackingResearch.Twelve.BottomGrid

import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

private theorem cut_122110312_01 (X Y : Fin 12 → ℝ)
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
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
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
  have h0056 : 64 < (X 6 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 8)) (b := 97) (dp 8 6 (by decide))
    · linarith only [h0033, h0024]
    · linarith only [h0034, h0035, h0052, h0027]
    · linarith only [h0034, h0035, h0052, h0027]
    · norm_num
  have h0057 : 124 ≤ X 6 := by
    linarith only [h0056, h0032]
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

private theorem cut_122110312_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0057 : 124 ≤ X 6)
    (h0060 : 185 ≤ Y 6)
    (h0062 : X 6 ≤ 138)
    : False := by
  have h0064 : False := by
    apply box_conflict (a := 78) (b := 55) (dp 6 8 (by decide))
    · linarith only [h0057, h0062, h0060, h0027, h0032, h0033, h0034, h0035]
    · linarith only [h0057, h0062, h0060, h0027, h0032, h0033, h0034, h0035]
    · linarith only [h0057, h0062, h0060, h0027, h0032, h0033, h0034, h0035]
    · linarith only [h0057, h0062, h0060, h0027, h0032, h0033, h0034, h0035]
    · norm_num
  exact h0064

private theorem case_122110312 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 0, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0057, h0060, h0062⟩ :=
    cut_122110312_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0032 h0033 h0034 h0035 h0040 h0041 h0042 h0043
  have h0064 :=
    cut_122110312_02 X Y dp
      h0027 h0032 h0033 h0034 h0035 h0057 h0060 h0062
  exact h0064

/-- Closed corner boxes for `122 / 110 / 312` force a six-point strip. -/
theorem grid_pattern_122110312 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 0, 3, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122110312 x y fit sep).elim

private theorem cut_122111303_01 (X Y : Fin 12 → ℝ)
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
    : Y 3 ≤ 16 ∧ 219 ≤ X 3 ∧ 185 ≤ Y 6 ∧ 102 < (X 6 - X 9) := by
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
  have h0055 : 219 ≤ X 3 := by
    linarith only [h0053, h0008]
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
  have h0061 : 102 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 55) (dp 9 6 (by decide))
    · linarith only [h0037, h0057]
    · linarith only [h0038, h0039, h0060, h0027]
    · linarith only [h0038, h0039, h0060, h0027]
    · norm_num
  exact ⟨h0049, h0055, h0060, h0061⟩

private theorem cut_122111303_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0025 : X 6 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0036 : 60 ≤ X 9)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0049 : Y 3 ≤ 16)
    (h0055 : 219 ≤ X 3)
    (h0060 : 185 ≤ Y 6)
    (h0061 : 102 < (X 6 - X 9))
    : False := by
  have h0063 : 162 ≤ X 6 := by
    linarith only [h0061, h0036]
  have h0068 : 83 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0049, h0018]
    · linarith only [h0055, h0013, h0016, h0017]
    · linarith only [h0055, h0013, h0016, h0017]
    · norm_num
  have h0069 : 83 ≤ Y 4 := by
    linarith only [h0068, h0014]
  have h0070 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0071 : 142 ≤ Y 7 := by
    linarith only [h0070, h0069]
  have h0072 : 63 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 98) (dp 7 11 (by decide))
    · linarith only [h0029, h0044]
    · linarith only [h0071, h0031, h0046, h0047]
    · linarith only [h0071, h0031, h0046, h0047]
    · norm_num
  have h0073 : X 7 ≤ 237 := by
    linarith only [h0072, h0045]
  have h0075 : False := by
    apply box_conflict (a := 75) (b := 58) (dp 6 7 (by decide))
    · linarith only [h0063, h0025, h0060, h0027, h0028, h0073, h0071, h0031]
    · linarith only [h0063, h0025, h0060, h0027, h0028, h0073, h0071, h0031]
    · linarith only [h0063, h0025, h0060, h0027, h0028, h0073, h0071, h0031]
    · linarith only [h0063, h0025, h0060, h0027, h0028, h0073, h0071, h0031]
    · norm_num
  exact h0075

private theorem case_122111303 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 1, 3, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
  have p9 : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
    have h := fit 9
    change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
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
  obtain ⟨h0049, h0055, h0060, h0061⟩ :=
    cut_122111303_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0036 h0037 h0038 h0039
  have h0075 :=
    cut_122111303_02 X Y dp
      h0013 h0014 h0016 h0017 h0018 h0019 h0025 h0027 h0028 h0029 h0030 h0031
      h0036 h0044 h0045 h0046 h0047 h0049 h0055 h0060 h0061
  exact h0075

/-- Closed corner boxes for `122 / 111 / 303` force a six-point strip. -/
theorem grid_pattern_122111303 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 1, 3, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122111303 x y fit sep).elim

private theorem cut_122210203_01 (X Y : Fin 12 → ℝ)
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
    (h0028 : 100 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    : 84 ≤ X 6 ∧ X 6 ≤ 91 ∧ Y 6 ≤ 168 := by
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
  have h0053 : 84 ≤ Y 2 := by
    linarith only [h0051, h0014]
  have h0054 : 59 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 100) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0030, h0031]
    · linarith only [h0026, h0027, h0030, h0031]
    · norm_num
  have h0055 : 143 ≤ X 7 := by
    linarith only [h0054, h0050]
  have h0056 : 101 < (Y 7 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 7 - X 2)) (b := 57) (by simpa only [add_comm] using dp 2 7 (by decide : (2 : Fin 12) ≠ 7))
    · linarith only [h0011, h0030]
    · linarith only [h0008, h0009, h0055, h0029]
    · linarith only [h0008, h0009, h0055, h0029]
    · norm_num
  have h0058 : 185 ≤ Y 7 := by
    linarith only [h0056, h0053]
  have h0059 : 109 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 40) (dp 6 7 (by decide))
    · linarith only [h0025, h0055]
    · linarith only [h0026, h0027, h0058, h0031]
    · linarith only [h0026, h0027, h0058, h0031]
    · norm_num
  have h0060 : X 6 ≤ 91 := by
    linarith only [h0059, h0029]
  have h0062 : 72 < (Y 8 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 8 - X 6)) (b := 91) (by simpa only [add_comm] using dp 6 8 (by decide : (6 : Fin 12) ≠ 8))
    · linarith only [h0027, h0034]
    · linarith only [h0050, h0060, h0032, h0049]
    · linarith only [h0050, h0060, h0032, h0049]
    · norm_num
  have h0063 : Y 6 ≤ 168 := by
    linarith only [h0062, h0035]
  exact ⟨h0050, h0060, h0063⟩

private theorem cut_122210203_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 40)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 140)
    (h0026 : 160 ≤ Y 6)
    (h0050 : 84 ≤ X 6)
    (h0060 : X 6 ≤ 91)
    (h0063 : Y 6 ≤ 168)
    : False := by
  have h0065 : False := by
    apply box_conflict (a := 91) (b := 68) (dp 5 6 (by decide))
    · linarith only [h0020, h0021, h0022, h0023, h0050, h0060, h0026, h0063]
    · linarith only [h0020, h0021, h0022, h0023, h0050, h0060, h0026, h0063]
    · linarith only [h0020, h0021, h0022, h0023, h0050, h0060, h0026, h0063]
    · linarith only [h0020, h0021, h0022, h0023, h0050, h0060, h0026, h0063]
    · norm_num
  exact h0065

private theorem case_122210203 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 1, 0, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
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
  obtain ⟨h0050, h0060, h0063⟩ :=
    cut_122210203_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035
  have h0065 :=
    cut_122210203_02 X Y dp
      h0020 h0021 h0022 h0023 h0026 h0050 h0060 h0063
  exact h0065

/-- Closed corner boxes for `122 / 210 / 203` force a six-point strip. -/
theorem grid_pattern_122210203 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 1, 0, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122210203 x y fit sep).elim

private theorem cut_122301302_01 (X Y : Fin 12 → ℝ)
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

private theorem case_122301302 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_122301302_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023
      h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039
  exact h0065

/-- Closed corner boxes for `122 / 301 / 302` force a six-point strip. -/
theorem grid_pattern_122301302 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122301302 x y fit sep).elim

private theorem cut_133110312_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : 83 ≤ Y 1 ∧ 142 ≤ Y 6 ∧ 123 ≤ X 6 ∧ X 6 ≤ 177 := by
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
  have h0056 : 83 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0049, h0006]
    · linarith only [h0008, h0052, h0004, h0005]
    · linarith only [h0008, h0052, h0004, h0005]
    · norm_num
  have h0057 : 83 ≤ Y 1 := by
    linarith only [h0056, h0010]
  have h0058 : 59 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 100) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0026]
    · linarith only [h0004, h0005, h0024, h0025]
    · linarith only [h0004, h0005, h0024, h0025]
    · norm_num
  have h0059 : 142 ≤ Y 6 := by
    linarith only [h0058, h0057]
  have h0060 : 63 < (X 6 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 8)) (b := 98) (dp 8 6 (by decide))
    · linarith only [h0033, h0024]
    · linarith only [h0034, h0035, h0059, h0027]
    · linarith only [h0034, h0035, h0059, h0027]
    · norm_num
  have h0061 : 123 ≤ X 6 := by
    linarith only [h0060, h0032]
  have h0062 : 63 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 98) (dp 6 10 (by decide))
    · linarith only [h0025, h0040]
    · linarith only [h0059, h0027, h0042, h0043]
    · linarith only [h0059, h0027, h0042, h0043]
    · norm_num
  have h0063 : X 6 ≤ 177 := by
    linarith only [h0062, h0041]
  exact ⟨h0057, h0059, h0061, h0063⟩

private theorem cut_133110312_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0007 : Y 1 ≤ 100)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0057 : 83 ≤ Y 1)
    (h0059 : 142 ≤ Y 6)
    (h0061 : 123 ≤ X 6)
    (h0063 : X 6 ≤ 177)
    : False := by
  have h0066 : 87 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 77) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0059]
    · linarith only [h0004, h0005, h0061, h0063]
    · linarith only [h0004, h0005, h0061, h0063]
    · norm_num
  have h0067 : 170 ≤ Y 6 := by
    linarith only [h0066, h0057]
  have h0068 : 93 < (X 6 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 8)) (b := 70) (dp 8 6 (by decide))
    · linarith only [h0033, h0061]
    · linarith only [h0034, h0035, h0067, h0027]
    · linarith only [h0034, h0035, h0067, h0027]
    · norm_num
  have h0070 : 153 ≤ X 6 := by
    linarith only [h0068, h0032]
  have h0071 : False := by
    apply box_conflict (a := 87) (b := 70) (dp 6 10 (by decide))
    · linarith only [h0070, h0063, h0067, h0027, h0040, h0041, h0042, h0043]
    · linarith only [h0070, h0063, h0067, h0027, h0040, h0041, h0042, h0043]
    · linarith only [h0070, h0063, h0067, h0027, h0040, h0041, h0042, h0043]
    · linarith only [h0070, h0063, h0067, h0027, h0040, h0041, h0042, h0043]
    · norm_num
  exact h0071

private theorem case_133110312 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 0, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p6 : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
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
  obtain ⟨h0057, h0059, h0061, h0063⟩ :=
    cut_133110312_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0024 h0025 h0026 h0027 h0032 h0033 h0034 h0035 h0040 h0041 h0042 h0043
  have h0071 :=
    cut_133110312_02 X Y dp
      h0004 h0005 h0007 h0027 h0032 h0033 h0034 h0035 h0040 h0041 h0042 h0043
      h0057 h0059 h0061 h0063
  exact h0071

/-- Closed corner boxes for `133 / 110 / 312` force a six-point strip. -/
theorem grid_pattern_133110312 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 0, 3, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133110312 x y fit sep).elim

private theorem cut_133111203_01 (X Y : Fin 12 → ℝ)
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

private theorem case_133111203 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_133111203_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0028 h0029 h0030 h0031
      h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047
  exact h0059

/-- Closed corner boxes for `133 / 111 / 203` force a six-point strip. -/
theorem grid_pattern_133111203 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133111203 x y fit sep).elim

private theorem cut_133201112_01 (X Y : Fin 12 → ℝ)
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
    : Y 2 ≤ 16 ∧ 84 ≤ Y 3 ∧ X 10 ≤ 236 ∧ 264 ≤ X 7 ∧ X 2 ≤ 181 ∧ 219 ≤ X 3 ∧ 167 ≤ Y 7 := by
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
  exact ⟨h0049, h0050, h0054, h0055, h0057, h0058, h0060⟩

private theorem cut_133201112_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0024 : 60 ≤ X 6)
    (h0025 : X 6 ≤ 100)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0054 : X 10 ≤ 236)
    (h0055 : 264 ≤ X 7)
    (h0060 : 167 ≤ Y 7)
    : X 10 ≤ 210 ∧ 290 ≤ X 7 ∧ Y 7 ≤ 181 ∧ 226 ≤ Y 10 ∧ 264 ≤ Y 9 ∧ 90 < (X 10 - X 9) := by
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
  have h0064 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0065 : X 9 ≤ 151 := by
    linarith only [h0064, h0062]
  have h0066 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0063, h0029, h0040, h0062]
    · linarith only [h0063, h0029, h0040, h0062]
    · norm_num
  have h0067 : Y 7 ≤ 181 := by
    linarith only [h0066, h0043]
  have h0068 : 226 ≤ Y 10 := by
    linarith only [h0066, h0060]
  have h0069 : 72 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 91) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0025, h0036, h0065]
    · linarith only [h0024, h0025, h0036, h0065]
    · norm_num
  have h0070 : 232 ≤ Y 9 := by
    linarith only [h0069, h0026]
  have h0071 : 38 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 110) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0070]
    · linarith only [h0040, h0062, h0036, h0065]
    · linarith only [h0040, h0062, h0036, h0065]
    · norm_num
  have h0072 : 264 ≤ Y 9 := by
    linarith only [h0071, h0068]
  have h0073 : 90 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 74) (dp 9 10 (by decide))
    · linarith only [h0065, h0040]
    · linarith only [h0072, h0039, h0068, h0043]
    · linarith only [h0072, h0039, h0068, h0043]
    · norm_num
  exact ⟨h0062, h0063, h0067, h0068, h0072, h0073⟩

private theorem cut_133201112_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 160 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 40)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 140)
    (h0024 : 60 ≤ X 6)
    (h0025 : X 6 ≤ 100)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0049 : Y 2 ≤ 16)
    (h0050 : 84 ≤ Y 3)
    (h0057 : X 2 ≤ 181)
    (h0058 : 219 ≤ X 3)
    (h0060 : 167 ≤ Y 7)
    (h0062 : X 10 ≤ 210)
    (h0063 : 290 ≤ X 7)
    (h0067 : Y 7 ≤ 181)
    (h0068 : 226 ≤ Y 10)
    (h0072 : 264 ≤ Y 9)
    (h0073 : 90 < (X 10 - X 9))
    : 21920 ≤ 101 * (X 2 - X 1) + (-167 : ℝ) * (Y 2 - Y 1) ∧ 24388 ≤ 219 * (X 3 - X 1) + 1 * (Y 3 - Y 1) ∧ 22000 ≤ (-200 : ℝ) * (X 5 - X 1) + 57 * (Y 5 - Y 1) ∧ 20620 ≤ (-80 : ℝ) * (X 6 - X 1) + 177 * (Y 6 - Y 1) ∧ 23440 ≤ 118 * (X 3 - X 2) + 168 * (Y 3 - Y 2) ∧ 24149 ≤ 131 * (X 7 - X 3) + 164 * (Y 7 - Y 3) ∧ 17600 ≤ 120 * (X 6 - X 5) + 120 * (Y 6 - Y 5) ∧ 22560 ≤ 60 * (X 9 - X 6) + 204 * (Y 9 - Y 6) ∧ 24885 ≤ (-180 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) ∧ 24176 ≤ 190 * (X 10 - X 9) + (-98 : ℝ) * (Y 10 - Y 9) := by
  have h0074 : X 9 ≤ 120 := by
    linarith only [h0073, h0062]
  have h0083 : 83 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0049, h0006]
    · linarith only [h0008, h0057, h0004, h0005]
    · linarith only [h0008, h0057, h0004, h0005]
    · norm_num
  have h0084 : 83 ≤ Y 1 := by
    linarith only [h0083, h0010]
  have h0104 : 21920 ≤ 101 * (X 2 - X 1) + (-167 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 20) (b := 81) (c := (-100 : ℝ)) (d := (-67 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0005, h0084, h0007, h0008, h0057, h0010, h0049])
      (by linarith only [h0004, h0005, h0084, h0007, h0008, h0057, h0010, h0049])
      (by linarith only [h0004, h0005, h0084, h0007, h0008, h0057, h0010, h0049])
      (by linarith only [h0004, h0005, h0084, h0007, h0008, h0057, h0010, h0049])
    linarith only [step]
  have h0105 : 24388 ≤ 219 * (X 3 - X 1) + 1 * (Y 3 - Y 1) := by
    have step := scaled_secant (a := 79) (b := 140) (c := (-16 : ℝ)) (d := 17)
      (dp 1 3 (by decide))
      (by linarith only [h0004, h0005, h0084, h0007, h0058, h0013, h0050, h0015])
      (by linarith only [h0004, h0005, h0084, h0007, h0058, h0013, h0050, h0015])
      (by linarith only [h0004, h0005, h0084, h0007, h0058, h0013, h0050, h0015])
      (by linarith only [h0004, h0005, h0084, h0007, h0058, h0013, h0050, h0015])
    linarith only [step]
  have h0107 : 22000 ≤ (-200 : ℝ) * (X 5 - X 1) + 57 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-140 : ℝ)) (b := (-60 : ℝ)) (c := 0) (d := 57)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0005, h0084, h0007, h0020, h0021, h0022, h0023])
      (by linarith only [h0004, h0005, h0084, h0007, h0020, h0021, h0022, h0023])
      (by linarith only [h0004, h0005, h0084, h0007, h0020, h0021, h0022, h0023])
      (by linarith only [h0004, h0005, h0084, h0007, h0020, h0021, h0022, h0023])
    linarith only [step]
  have h0108 : 20620 ≤ (-80 : ℝ) * (X 6 - X 1) + 177 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-80 : ℝ)) (b := 0) (c := 60) (d := 117)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0005, h0084, h0007, h0024, h0025, h0026, h0027])
      (by linarith only [h0004, h0005, h0084, h0007, h0024, h0025, h0026, h0027])
      (by linarith only [h0004, h0005, h0084, h0007, h0024, h0025, h0026, h0027])
      (by linarith only [h0004, h0005, h0084, h0007, h0024, h0025, h0026, h0027])
    linarith only [step]
  have h0114 : 23440 ≤ 118 * (X 3 - X 2) + 168 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 38) (b := 80) (c := 68) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0008, h0057, h0010, h0049, h0058, h0013, h0050, h0015])
      (by linarith only [h0008, h0057, h0010, h0049, h0058, h0013, h0050, h0015])
      (by linarith only [h0008, h0057, h0010, h0049, h0058, h0013, h0050, h0015])
      (by linarith only [h0008, h0057, h0010, h0049, h0058, h0013, h0050, h0015])
    linarith only [step]
  have h0126 : 24149 ≤ 131 * (X 7 - X 3) + 164 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 50) (b := 81) (c := 67) (d := 97)
      (dp 3 7 (by decide))
      (by linarith only [h0058, h0013, h0050, h0015, h0063, h0029, h0060, h0067])
      (by linarith only [h0058, h0013, h0050, h0015, h0063, h0029, h0060, h0067])
      (by linarith only [h0058, h0013, h0050, h0015, h0063, h0029, h0060, h0067])
      (by linarith only [h0058, h0013, h0050, h0015, h0063, h0029, h0060, h0067])
    linarith only [step]
  have h0138 : 17600 ≤ 120 * (X 6 - X 5) + 120 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0021, h0022, h0023, h0024, h0025, h0026, h0027])
      (by linarith only [h0020, h0021, h0022, h0023, h0024, h0025, h0026, h0027])
      (by linarith only [h0020, h0021, h0022, h0023, h0024, h0025, h0026, h0027])
      (by linarith only [h0020, h0021, h0022, h0023, h0024, h0025, h0026, h0027])
    linarith only [step]
  have h0146 : 22560 ≤ 60 * (X 9 - X 6) + 204 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := 0) (b := 60) (c := 64) (d := 140)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0025, h0026, h0027, h0036, h0074, h0072, h0039])
      (by linarith only [h0024, h0025, h0026, h0027, h0036, h0074, h0072, h0039])
      (by linarith only [h0024, h0025, h0026, h0027, h0036, h0074, h0072, h0039])
      (by linarith only [h0024, h0025, h0026, h0027, h0036, h0074, h0072, h0039])
    linarith only [step]
  have h0151 : 24885 ≤ (-180 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-80 : ℝ)) (c := 45) (d := 73)
      (dp 7 10 (by decide))
      (by linarith only [h0063, h0029, h0060, h0067, h0040, h0062, h0068, h0043])
      (by linarith only [h0063, h0029, h0060, h0067, h0040, h0062, h0068, h0043])
      (by linarith only [h0063, h0029, h0060, h0067, h0040, h0062, h0068, h0043])
      (by linarith only [h0063, h0029, h0060, h0067, h0040, h0062, h0068, h0043])
    linarith only [step]
  have h0156 : 24176 ≤ 190 * (X 10 - X 9) + (-98 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 80) (b := 110) (c := (-74 : ℝ)) (d := (-24 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0074, h0072, h0039, h0040, h0062, h0068, h0043])
      (by linarith only [h0036, h0074, h0072, h0039, h0040, h0062, h0068, h0043])
      (by linarith only [h0036, h0074, h0072, h0039, h0040, h0062, h0068, h0043])
      (by linarith only [h0036, h0074, h0072, h0039, h0040, h0062, h0068, h0043])
    linarith only [step]
  exact ⟨h0104, h0105, h0107, h0108, h0114, h0126, h0138, h0146, h0151, h0156⟩

private theorem cut_133201112_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0029 : X 7 ≤ 300)
    (h0039 : Y 9 ≤ 300)
    (h0043 : Y 10 ≤ 240)
    (h0058 : 219 ≤ X 3)
    (h0067 : Y 7 ≤ 181)
    (h0104 : 21920 ≤ 101 * (X 2 - X 1) + (-167 : ℝ) * (Y 2 - Y 1))
    (h0105 : 24388 ≤ 219 * (X 3 - X 1) + 1 * (Y 3 - Y 1))
    (h0107 : 22000 ≤ (-200 : ℝ) * (X 5 - X 1) + 57 * (Y 5 - Y 1))
    (h0108 : 20620 ≤ (-80 : ℝ) * (X 6 - X 1) + 177 * (Y 6 - Y 1))
    (h0114 : 23440 ≤ 118 * (X 3 - X 2) + 168 * (Y 3 - Y 2))
    (h0126 : 24149 ≤ 131 * (X 7 - X 3) + 164 * (Y 7 - Y 3))
    (h0138 : 17600 ≤ 120 * (X 6 - X 5) + 120 * (Y 6 - Y 5))
    (h0146 : 22560 ≤ 60 * (X 9 - X 6) + 204 * (Y 9 - Y 6))
    (h0151 : 24885 ≤ (-180 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7))
    (h0156 : 24176 ≤ 190 * (X 10 - X 9) + (-98 : ℝ) * (Y 10 - Y 9))
    : False := by
  have h0161 : 101 ≤ X 1 := by
    linarith only [h0010, h0058, h0020, h0029, h0067, h0039, h0043, h0104, h0107, h0108, h0114, h0126, h0138, h0146, h0151, h0156]
  have h0162 : X 1 ≤ 109 := by
    linarith only [h0007, h0010, h0029, h0067, h0104, h0105, h0114, h0126]
  have h0163 : 95 ≤ Y 1 := by
    linarith only [h0010, h0058, h0020, h0029, h0067, h0039, h0043, h0104, h0107, h0108, h0114, h0126, h0138, h0146, h0151, h0156]
  have h0170 : X 5 ≤ 5 := by
    linarith only [h0007, h0010, h0029, h0067, h0039, h0043, h0104, h0105, h0107, h0108, h0114, h0126, h0138, h0146, h0151, h0156]
  have h0171 : 104 ≤ Y 5 := by
    linarith only [h0007, h0010, h0020, h0029, h0067, h0104, h0105, h0107, h0114, h0126]
  have h0172 : Y 5 ≤ 125 := by
    linarith only [h0010, h0058, h0020, h0029, h0067, h0039, h0043, h0104, h0107, h0108, h0114, h0126, h0138, h0146, h0151, h0156]
  have h0185 : False := by
    apply box_conflict (a := 109) (b := 30) (dp 1 5 (by decide))
    · linarith only [h0161, h0162, h0163, h0007, h0020, h0170, h0171, h0172]
    · linarith only [h0161, h0162, h0163, h0007, h0020, h0170, h0171, h0172]
    · linarith only [h0161, h0162, h0163, h0007, h0020, h0170, h0171, h0172]
    · linarith only [h0161, h0162, h0163, h0007, h0020, h0170, h0171, h0172]
    · norm_num
  exact h0185

private theorem case_133201112 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 240 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  obtain ⟨h0049, h0050, h0054, h0055, h0057, h0058, h0060⟩ :=
    cut_133201112_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0028 h0029 h0030 h0031
      h0040 h0041 h0042 h0043
  obtain ⟨h0062, h0063, h0067, h0068, h0072, h0073⟩ :=
    cut_133201112_02 X Y dp
      h0024 h0025 h0026 h0027 h0029 h0031 h0036 h0037 h0038 h0039 h0040 h0042
      h0043 h0054 h0055 h0060
  obtain ⟨h0104, h0105, h0107, h0108, h0114, h0126, h0138, h0146, h0151, h0156⟩ :=
    cut_133201112_03 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0013 h0015 h0020 h0021 h0022 h0023
      h0024 h0025 h0026 h0027 h0029 h0036 h0039 h0040 h0043 h0049 h0050 h0057
      h0058 h0060 h0062 h0063 h0067 h0068 h0072 h0073
  have h0185 :=
    cut_133201112_04 X Y dp
      h0007 h0010 h0020 h0029 h0039 h0043 h0058 h0067 h0104 h0105 h0107 h0108
      h0114 h0126 h0138 h0146 h0151 h0156
  exact h0185

/-- Closed corner boxes for `133 / 201 / 112` force a six-point strip. -/
theorem grid_pattern_133201112 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133201112 x y fit sep).elim

private theorem cut_212101133_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0036 : 160 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    : Y 9 ≤ 216 ∧ X 9 ≤ 181 ∧ Y 6 ≤ 158 ∧ X 6 ≤ 237 ∧ 263 ≤ X 4 := by
  have h0048 : 84 < (Y 10 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 10 - X 9)) (b := 80) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0039, h0042]
    · linarith only [h0036, h0037, h0040, h0041]
    · linarith only [h0036, h0037, h0040, h0041]
    · norm_num
  have h0049 : Y 9 ≤ 216 := by
    linarith only [h0048, h0043]
  have h0050 : 284 ≤ Y 10 := by
    linarith only [h0048, h0038]
  have h0051 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0049, h0050, h0043]
    · linarith only [h0038, h0049, h0050, h0043]
    · norm_num
  have h0052 : X 9 ≤ 181 := by
    linarith only [h0051, h0041]
  have h0053 : 219 ≤ X 10 := by
    linarith only [h0051, h0036]
  have h0054 : 83 < (Y 10 - Y 11) := by
    apply directed_gap (s := 20) (v := (X 10 - X 11)) (b := 81) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0050]
    · linarith only [h0044, h0045, h0053, h0041]
    · linarith only [h0044, h0045, h0053, h0041]
    · norm_num
  have h0055 : Y 11 ≤ 217 := by
    linarith only [h0054, h0043]
  have h0056 : 59 < (Y 11 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 11 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0027, h0046]
    · linarith only [h0024, h0025, h0044, h0045]
    · linarith only [h0024, h0025, h0044, h0045]
    · norm_num
  have h0057 : Y 6 ≤ 158 := by
    linarith only [h0056, h0055]
  have h0058 : 63 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 98) (dp 6 4 (by decide))
    · linarith only [h0025, h0016]
    · linarith only [h0026, h0057, h0018, h0019]
    · linarith only [h0026, h0057, h0018, h0019]
    · norm_num
  have h0059 : X 6 ≤ 237 := by
    linarith only [h0058, h0017]
  have h0060 : 263 ≤ X 4 := by
    linarith only [h0058, h0024]
  exact ⟨h0049, h0052, h0057, h0059, h0060⟩

private theorem cut_212101133_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0026 : 100 ≤ Y 6)
    (h0036 : 160 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0049 : Y 9 ≤ 216)
    (h0052 : X 9 ≤ 181)
    (h0057 : Y 6 ≤ 158)
    (h0059 : X 6 ≤ 237)
    (h0060 : 263 ≤ X 4)
    : False := by
  have h0061 : 87 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 77) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0057, h0038]
    · linarith only [h0024, h0059, h0036, h0052]
    · linarith only [h0024, h0059, h0036, h0052]
    · norm_num
  have h0062 : Y 6 ≤ 129 := by
    linarith only [h0061, h0049]
  have h0063 : 94 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 69) (dp 6 4 (by decide))
    · linarith only [h0059, h0060]
    · linarith only [h0026, h0062, h0018, h0019]
    · linarith only [h0026, h0062, h0018, h0019]
    · norm_num
  have h0064 : X 6 ≤ 206 := by
    linarith only [h0063, h0017]
  have h0065 : 294 ≤ X 4 := by
    linarith only [h0063, h0024]
  have h0066 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0065, h0017, h0024, h0064]
    · linarith only [h0065, h0017, h0024, h0064]
    · norm_num
  have h0068 : 119 ≤ Y 6 := by
    linarith only [h0066, h0018]
  have h0069 : False := by
    apply box_conflict (a := 46) (b := 97) (dp 6 9 (by decide))
    · linarith only [h0024, h0064, h0068, h0062, h0036, h0052, h0038, h0049]
    · linarith only [h0024, h0064, h0068, h0062, h0036, h0052, h0038, h0049]
    · linarith only [h0024, h0064, h0068, h0062, h0036, h0052, h0038, h0049]
    · linarith only [h0024, h0064, h0068, h0062, h0036, h0052, h0038, h0049]
    · norm_num
  exact h0069

private theorem case_212101133 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 1, 3, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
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
  have p9 : (8 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
    have h := fit 9
    change ((8 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0036 : 160 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 200 := by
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
  obtain ⟨h0049, h0052, h0057, h0059, h0060⟩ :=
    cut_212101133_01 X Y dp
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047
  have h0069 :=
    cut_212101133_02 X Y dp
      h0017 h0018 h0019 h0024 h0026 h0036 h0038 h0049 h0052 h0057 h0059 h0060
  exact h0069

/-- Closed corner boxes for `212 / 101 / 133` force a six-point strip. -/
theorem grid_pattern_212101133 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 1, 3, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212101133 x y fit sep).elim

private theorem cut_212102311_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 240)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    : Y 2 ≤ 37 ∧ X 2 ≤ 108 := by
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
  have h0060 : 63 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 98) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0059, h0004, h0005]
    · linarith only [h0008, h0059, h0004, h0005]
    · norm_num
  have h0061 : Y 2 ≤ 37 := by
    linarith only [h0060, h0007]
  have h0063 : 109 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 40) (dp 2 3 (by decide))
    · linarith only [h0059, h0012]
    · linarith only [h0010, h0061, h0014, h0015]
    · linarith only [h0010, h0061, h0014, h0015]
    · norm_num
  have h0064 : X 2 ≤ 108 := by
    linarith only [h0063, h0057]
  exact ⟨h0061, h0064⟩

private theorem cut_212102311_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0061 : Y 2 ≤ 37)
    (h0064 : X 2 ≤ 108)
    : False := by
  have h0066 : False := by
    apply box_conflict (a := 108) (b := 40) (dp 0 2 (by decide))
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0064, h0010, h0061]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0064, h0010, h0061]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0064, h0010, h0061]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0064, h0010, h0061]
    · norm_num
  exact h0066

private theorem case_212102311 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 2, 3, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p6 : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 12 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7 := by
    have h := fit 6
    change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((12 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((7 : ℕ) : ℝ) at h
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
  obtain ⟨h0061, h0064⟩ :=
    cut_212102311_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027
  have h0066 :=
    cut_212102311_02 X Y dp
      h0000 h0001 h0002 h0003 h0008 h0010 h0061 h0064
  exact h0066

/-- Closed corner boxes for `212 / 102 / 311` force a six-point strip. -/
theorem grid_pattern_212102311 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 2, 3, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212102311 x y fit sep).elim

private theorem cut_212110312l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212110312l_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212110312l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_212110312l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0048
  have h0067 :=
    cut_212110312l_02 X Y dp
      h0004 h0007 h0020 h0023 h0032 h0033 h0034 h0035 h0053 h0055 h0060 h0064
  exact h0067

private theorem cut_212110312r_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212110312r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_212110312r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0048
  exact h0065

/-- Closed corner boxes for `212 / 110 / 312` force a six-point strip. -/
theorem grid_pattern_212110312 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 3, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212110312l x y fit sep h0).elim
  · exact (case_212110312r x y fit sep h0).elim

private theorem cut_212111112l_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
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
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : 72 ≤ Y 4 ∧ 172 ≤ Y 7 ∧ 94 < (X 7 - X 10) := by
  have h0049 : 74 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 90) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0048, h0004, h0005]
    · linarith only [h0008, h0048, h0004, h0005]
    · norm_num
  have h0050 : Y 2 ≤ 26 := by
    linarith only [h0049, h0007]
  have h0054 : 109 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 40) (dp 2 3 (by decide))
    · linarith only [h0048, h0012]
    · linarith only [h0010, h0050, h0014, h0015]
    · linarith only [h0010, h0050, h0014, h0015]
    · norm_num
  have h0056 : 209 ≤ X 3 := by
    linarith only [h0054, h0008]
  have h0071 : 72 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0015, h0018]
    · linarith only [h0056, h0013, h0016, h0017]
    · linarith only [h0056, h0013, h0016, h0017]
    · norm_num
  have h0073 : 72 ≤ Y 4 := by
    linarith only [h0071, h0014]
  have h0074 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0075 : 131 ≤ Y 7 := by
    linarith only [h0074, h0073]
  have h0076 : 41 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 109) (dp 10 7 (by decide))
    · linarith only [h0041, h0028]
    · linarith only [h0042, h0043, h0075, h0031]
    · linarith only [h0042, h0043, h0075, h0031]
    · norm_num
  have h0077 : 241 ≤ X 7 := by
    linarith only [h0076, h0040]
  have h0078 : 100 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 59) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0075]
    · linarith only [h0016, h0017, h0077, h0029]
    · linarith only [h0016, h0017, h0077, h0029]
    · norm_num
  have h0079 : 172 ≤ Y 7 := by
    linarith only [h0078, h0073]
  have h0080 : 94 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 68) (dp 10 7 (by decide))
    · linarith only [h0041, h0077]
    · linarith only [h0042, h0043, h0079, h0031]
    · linarith only [h0042, h0043, h0079, h0031]
    · norm_num
  exact ⟨h0073, h0079, h0080⟩

private theorem cut_212111112l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0073 : 72 ≤ Y 4)
    (h0079 : 172 ≤ Y 7)
    (h0080 : 94 < (X 7 - X 10))
    : False := by
  have h0081 : X 10 ≤ 206 := by
    linarith only [h0080, h0029]
  have h0082 : 294 ≤ X 7 := by
    linarith only [h0080, h0040]
  have h0085 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0082, h0029, h0040, h0081]
    · linarith only [h0082, h0029, h0040, h0081]
    · norm_num
  have h0086 : Y 7 ≤ 181 := by
    linarith only [h0085, h0043]
  have h0088 : False := by
    apply box_conflict (a := 40) (b := 109) (dp 4 7 (by decide))
    · linarith only [h0016, h0017, h0073, h0019, h0082, h0029, h0079, h0086]
    · linarith only [h0016, h0017, h0073, h0019, h0082, h0029, h0079, h0086]
    · linarith only [h0016, h0017, h0073, h0019, h0082, h0029, h0079, h0086]
    · linarith only [h0016, h0017, h0073, h0019, h0082, h0029, h0079, h0086]
    · norm_num
  exact h0088

private theorem case_212111112l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0073, h0079, h0080⟩ :=
    cut_212111112l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012 h0013 h0014 h0015 h0016
      h0017 h0018 h0019 h0028 h0029 h0030 h0031 h0040 h0041 h0042 h0043 h0048
  have h0088 :=
    cut_212111112l_02 X Y dp
      h0016 h0017 h0019 h0029 h0031 h0040 h0042 h0043 h0073 h0079 h0080
  exact h0088

private theorem cut_212111112r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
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
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0048 : 150 ≤ X 2)
    : Y 3 ≤ 26 ∧ 74 ≤ Y 2 ∧ 133 ≤ Y 6 ∧ X 2 ≤ 181 ∧ 209 ≤ X 3 ∧ X 1 ≤ 72 ∧ 169 ≤ X 2 ∧ 91 < (Y 1 - Y 0) ∧ Y 0 ≤ 9 := by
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
  have h0061 : Y 0 ≤ 9 := by
    linarith only [h0060, h0007]
  exact ⟨h0050, h0051, h0053, h0055, h0056, h0058, h0059, h0060, h0061⟩

private theorem cut_212111112r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0011 : Y 2 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0050 : Y 3 ≤ 26)
    (h0051 : 74 ≤ Y 2)
    (h0053 : 133 ≤ Y 6)
    (h0055 : X 2 ≤ 181)
    (h0056 : 209 ≤ X 3)
    (h0058 : X 1 ≤ 72)
    (h0059 : 169 ≤ X 2)
    (h0060 : 91 < (Y 1 - Y 0))
    (h0061 : Y 0 ≤ 9)
    : 91 ≤ Y 1 ∧ 182 ≤ Y 5 ∧ X 5 ≤ 31 ∧ Y 3 ≤ 8 ∧ 92 ≤ Y 2 ∧ X 6 ≤ 138 ∧ 177 ≤ Y 6 ∧ 59 < (X 1 - X 0) := by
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
  have h0065 : 41 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 109) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0064, h0023, h0062, h0007]
    · linarith only [h0064, h0023, h0062, h0007]
    · norm_num
  have h0066 : X 5 ≤ 31 := by
    linarith only [h0065, h0058]
  have h0069 : 92 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 71) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0050, h0051]
    · linarith only [h0056, h0013, h0059, h0055]
    · linarith only [h0056, h0013, h0059, h0055]
    · norm_num
  have h0070 : Y 3 ≤ 8 := by
    linarith only [h0069, h0011]
  have h0071 : 92 ≤ Y 2 := by
    linarith only [h0069, h0014]
  have h0072 : 43 < (X 2 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 6)) (b := 108) (dp 6 2 (by decide))
    · linarith only [h0025, h0059]
    · linarith only [h0053, h0027, h0071, h0011]
    · linarith only [h0053, h0027, h0071, h0011]
    · norm_num
  have h0073 : X 6 ≤ 138 := by
    linarith only [h0072, h0055]
  have h0074 : 86 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 78) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0053]
    · linarith only [h0004, h0058, h0024, h0073]
    · linarith only [h0004, h0058, h0024, h0073]
    · norm_num
  have h0075 : 177 ≤ Y 6 := by
    linarith only [h0074, h0062]
  have h0078 : 59 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 100) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0061, h0062, h0007]
    · linarith only [h0002, h0061, h0062, h0007]
    · norm_num
  exact ⟨h0062, h0064, h0066, h0070, h0071, h0073, h0075, h0078⟩

private theorem cut_212111112r_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0055 : X 2 ≤ 181)
    (h0058 : X 1 ≤ 72)
    (h0059 : 169 ≤ X 2)
    (h0064 : 182 ≤ Y 5)
    (h0066 : X 5 ≤ 31)
    (h0071 : 92 ≤ Y 2)
    (h0075 : 177 ≤ Y 6)
    (h0078 : 59 < (X 1 - X 0))
    : X 0 ≤ 13 ∧ 114 ≤ X 6 ∧ Y 7 ≤ 181 ∧ Y 4 ≤ 79 ∧ 162 ≤ Y 7 ∧ X 10 ≤ 214 ∧ 286 ≤ X 7 := by
  have h0079 : X 0 ≤ 13 := by
    linarith only [h0078, h0058]
  have h0080 : 114 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 23) (dp 5 6 (by decide))
    · linarith only [h0066, h0024]
    · linarith only [h0064, h0023, h0075, h0027]
    · linarith only [h0064, h0023, h0075, h0027]
    · norm_num
  have h0082 : 114 ≤ X 6 := by
    linarith only [h0080, h0020]
  have h0094 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0028, h0029, h0040, h0041]
    · linarith only [h0028, h0029, h0040, h0041]
    · norm_num
  have h0095 : Y 7 ≤ 181 := by
    linarith only [h0094, h0043]
  have h0096 : 75 < (X 7 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 2)) (b := 89) (dp 2 7 (by decide))
    · linarith only [h0055, h0028]
    · linarith only [h0071, h0011, h0030, h0095]
    · linarith only [h0071, h0011, h0030, h0095]
    · norm_num
  have h0097 : 244 ≤ X 7 := by
    linarith only [h0096, h0059]
  have h0098 : 102 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 56) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0097, h0029]
    · linarith only [h0016, h0017, h0097, h0029]
    · norm_num
  have h0099 : Y 4 ≤ 79 := by
    linarith only [h0098, h0095]
  have h0100 : 162 ≤ Y 7 := by
    linarith only [h0098, h0018]
  have h0101 : 86 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 78) (dp 10 7 (by decide))
    · linarith only [h0041, h0097]
    · linarith only [h0042, h0043, h0100, h0095]
    · linarith only [h0042, h0043, h0100, h0095]
    · norm_num
  have h0102 : X 10 ≤ 214 := by
    linarith only [h0101, h0029]
  have h0103 : 286 ≤ X 7 := by
    linarith only [h0101, h0040]
  exact ⟨h0079, h0082, h0095, h0099, h0100, h0102, h0103⟩

private theorem cut_212111112r_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0011 : Y 2 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0055 : X 2 ≤ 181)
    (h0056 : 209 ≤ X 3)
    (h0058 : X 1 ≤ 72)
    (h0059 : 169 ≤ X 2)
    (h0061 : Y 0 ≤ 9)
    (h0062 : 91 ≤ Y 1)
    (h0070 : Y 3 ≤ 8)
    (h0071 : 92 ≤ Y 2)
    (h0073 : X 6 ≤ 138)
    (h0075 : 177 ≤ Y 6)
    (h0079 : X 0 ≤ 13)
    (h0082 : 114 ≤ X 6)
    (h0095 : Y 7 ≤ 181)
    (h0099 : Y 4 ≤ 79)
    (h0100 : 162 ≤ Y 7)
    (h0102 : X 10 ≤ 214)
    (h0103 : 286 ≤ X 7)
    : False := by
  have h0104 : 85 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 79) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0014, h0070, h0018, h0099]
    · linarith only [h0014, h0070, h0018, h0099]
    · norm_num
  have h0105 : X 3 ≤ 215 := by
    linarith only [h0104, h0017]
  have h0106 : 294 ≤ X 4 := by
    linarith only [h0104, h0056]
  have h0107 : 25184 ≤ 119 * (X 1 - X 0) + 182 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 47) (b := 72) (c := 82) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0079, h0002, h0061, h0004, h0058, h0062, h0007])
      (by linarith only [h0000, h0079, h0002, h0061, h0004, h0058, h0062, h0007])
      (by linarith only [h0000, h0079, h0002, h0061, h0004, h0058, h0062, h0007])
      (by linarith only [h0000, h0079, h0002, h0061, h0004, h0058, h0062, h0007])
    linarith only [step]
  have h0118 : 25265 ≤ 218 * (X 2 - X 1) + 1 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 97) (b := 121) (c := (-8 : ℝ)) (d := 9)
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0058, h0062, h0007, h0059, h0055, h0071, h0011])
      (by linarith only [h0004, h0058, h0062, h0007, h0059, h0055, h0071, h0011])
      (by linarith only [h0004, h0058, h0062, h0007, h0059, h0055, h0071, h0011])
      (by linarith only [h0004, h0058, h0062, h0007, h0059, h0055, h0071, h0011])
    linarith only [step]
  have h0128 : 23288 ≤ 74 * (X 3 - X 2) + (-184 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 28) (b := 46) (c := (-100 : ℝ)) (d := (-84 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0059, h0055, h0071, h0011, h0056, h0105, h0014, h0070])
      (by linarith only [h0059, h0055, h0071, h0011, h0056, h0105, h0014, h0070])
      (by linarith only [h0059, h0055, h0071, h0011, h0056, h0105, h0014, h0070])
      (by linarith only [h0059, h0055, h0071, h0011, h0056, h0105, h0014, h0070])
    linarith only [step]
  have h0131 : 23993 ≤ (-98 : ℝ) * (X 6 - X 2) + 185 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := (-67 : ℝ)) (b := (-31 : ℝ)) (c := 77) (d := 108)
      (dp 2 6 (by decide))
      (by linarith only [h0059, h0055, h0071, h0011, h0082, h0073, h0075, h0027])
      (by linarith only [h0059, h0055, h0071, h0011, h0082, h0073, h0075, h0027])
      (by linarith only [h0059, h0055, h0071, h0011, h0082, h0073, h0075, h0027])
      (by linarith only [h0059, h0055, h0071, h0011, h0082, h0073, h0075, h0027])
    linarith only [step]
  have h0137 : 24897 ≤ 170 * (X 4 - X 3) + 131 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 79) (b := 91) (c := 52) (d := 79)
      (dp 3 4 (by decide))
      (by linarith only [h0056, h0105, h0014, h0070, h0106, h0017, h0018, h0099])
      (by linarith only [h0056, h0105, h0014, h0070, h0106, h0017, h0018, h0099])
      (by linarith only [h0056, h0105, h0014, h0070, h0106, h0017, h0018, h0099])
      (by linarith only [h0056, h0105, h0014, h0070, h0106, h0017, h0018, h0099])
    linarith only [step]
  have h0147 : 23559 ≤ (-8 : ℝ) * (X 7 - X 4) + 204 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-14 : ℝ)) (b := 6) (c := 83) (d := 121)
      (dp 4 7 (by decide))
      (by linarith only [h0106, h0017, h0018, h0099, h0103, h0029, h0100, h0095])
      (by linarith only [h0106, h0017, h0018, h0099, h0103, h0029, h0100, h0095])
      (by linarith only [h0106, h0017, h0018, h0099, h0103, h0029, h0100, h0095])
      (by linarith only [h0106, h0017, h0018, h0099, h0103, h0029, h0100, h0095])
    linarith only [step]
  have h0161 : 19800 ≤ 162 * (X 10 - X 6) + 63 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 62) (b := 100) (c := 0) (d := 63)
      (dp 6 10 (by decide))
      (by linarith only [h0082, h0073, h0075, h0027, h0040, h0102, h0042, h0043])
      (by linarith only [h0082, h0073, h0075, h0027, h0040, h0102, h0042, h0043])
      (by linarith only [h0082, h0073, h0075, h0027, h0040, h0102, h0042, h0043])
      (by linarith only [h0082, h0073, h0075, h0027, h0040, h0102, h0042, h0043])
    linarith only [step]
  have h0165 : 22282 ≤ (-172 : ℝ) * (X 10 - X 7) + 97 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-72 : ℝ)) (c := 19) (d := 78)
      (dp 7 10 (by decide))
      (by linarith only [h0103, h0029, h0100, h0095, h0040, h0102, h0042, h0043])
      (by linarith only [h0103, h0029, h0100, h0095, h0040, h0102, h0042, h0043])
      (by linarith only [h0103, h0029, h0100, h0095, h0040, h0102, h0042, h0043])
      (by linarith only [h0103, h0029, h0100, h0095, h0040, h0102, h0042, h0043])
    linarith only [step]
  have h0173 : False := by
    have contradiction : (1 : ℝ) ≤ 0 := by
      linear_combination (((105810887019338723737039680630063359994701905739016776303893737162024840000 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0000
        + (((161828415452441509215930588117657534061467696891216163947908589479781649280 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0002
        + (((12627029341924119361201466482270436606689812206915152000039077220860404575740160 : ℝ) / 1047303772519676789648026332473901353793386585757097357314304634396786668791537703) : ℝ) * h0004
        + (((96156574804564653052802241096848766945534954065494947129025602119417350567680 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0011
        + (((159920674419008359108316117452768838900796914050549827904164122474154494455680 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0014
        + (((50583224143768883590213342271104925089151985053698875741411802352958121420800 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0017
        + (((80910604927755963992359148905392516593017435169762445866108937138063101939950 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0082
        + (((5046613488571473353075933690379693759537273523389469082915361468823986057984 : ℝ) / 224406207953648337186206627913842158515831708968737381040133840667835155087109) : ℝ) * h0029
        + (((63925928030518274994082861220685032675271875706007110461914881766135792060800 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0043
        + (((319210993402168345005825252047708605283804093993339687833149655514847564800 : ℝ) / 1047303772519676789648026332473901353793386585757097357314304634396786668791537703) : ℝ) * h0107
        + (((161828415452441509215930588117657534061467696891216163947908589479781649280 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0118
        + (((663506483411416856613169572357762807589793494805328394966308687181678265600 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0128
        + (((141029440857235081476956166514039173973235225273387533560665431954006659200 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0131
        + (((288820469233664753203681354295506245851317846129248262808193779956498926000 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0137
        + (((185468046438924044012523537659737661251074365037740059177191299196410824800 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0147
        + (((414134072368808185232206448068004182368150512919570787513356325966484255175 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0161
        + (((390056509804250614444560170525702272015676014613361753861415272776708515200 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0165
        + (((225084568765904040352515422209325296975099599840953042634900057348800 : ℝ) / 1047303772519676789648026332473901353793386585757097357314304634396786668791537703) : ℝ) * h0079
        + (((348231863017458885261556088566414558077158779671665946319539355297920 : ℝ) / 1047303772519676789648026332473901353793386585757097357314304634396786668791537703) : ℝ) * h0061
        + (((348231863017458885261556088566414558077158779671665946319539355297920 : ℝ) / 1047303772519676789648026332473901353793386585757097357314304634396786668791537703) : ℝ) * h0062
        + (((196439604440024173550733713132291383482800802082441986640860490240 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0055
        + (((2721839344748718124238385966920684773622096550113900258839374234400 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0105
        + (((1697574821810658726229164097752273163437880802489938858424334279280 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0070
        + (((2534483193487323739590962004419356291424750590601329366782017402400 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0106
        + (((3930422308872544269875164688696532624767449644273639861766448953200 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0018
        + (((646425596392115423187016304144965638356265904618343624397276124025 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0075
        + (((36609440257622976945793129377296876210866796887153802570689240737792 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0103
        + (((1732938105956343472430258654592199773092529380583826428979006329600 : ℝ) / 224406207953648337186206627913842158515831708968737381040133840667835155087109) : ℝ) * h0095
        + (((37415820323153095256595886756944108579472245913000297888976584723950 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0102
        + (((20271049723331518451407648800557819974578060724016151770906558010375 : ℝ) / 2917280703397428383420686162879948060705812216593585953521739928681857016132417) : ℝ) * h0042
    linarith only [contradiction]
  exact h0173

private theorem case_212111112r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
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
  obtain ⟨h0050, h0051, h0053, h0055, h0056, h0058, h0059, h0060, h0061⟩ :=
    cut_212111112r_01 X Y dp
      h0000 h0001 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012 h0013
      h0014 h0015 h0024 h0025 h0026 h0048
  obtain ⟨h0062, h0064, h0066, h0070, h0071, h0073, h0075, h0078⟩ :=
    cut_212111112r_02 X Y dp
      h0001 h0002 h0004 h0007 h0011 h0013 h0014 h0020 h0021 h0022 h0023 h0024
      h0025 h0027 h0050 h0051 h0053 h0055 h0056 h0058 h0059 h0060 h0061
  obtain ⟨h0079, h0082, h0095, h0099, h0100, h0102, h0103⟩ :=
    cut_212111112r_03 X Y dp
      h0011 h0016 h0017 h0018 h0019 h0020 h0023 h0024 h0027 h0028 h0029 h0030
      h0031 h0040 h0041 h0042 h0043 h0055 h0058 h0059 h0064 h0066 h0071 h0075
      h0078
  have h0173 :=
    cut_212111112r_04 X Y dp
      h0000 h0002 h0004 h0007 h0011 h0013 h0014 h0016 h0017 h0018 h0027 h0029
      h0040 h0042 h0043 h0055 h0056 h0058 h0059 h0061 h0062 h0070 h0071 h0073
      h0075 h0079 h0082 h0095 h0099 h0100 h0102 h0103
  exact h0173

/-- Closed corner boxes for `212 / 111 / 112` force a six-point strip. -/
theorem grid_pattern_212111112 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212111112l x y fit sep h0).elim
  · exact (case_212111112r x y fit sep h0).elim

private theorem cut_212111211l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212111211l_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212111211l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
    cut_212111211l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0032
      h0033 h0034 h0035 h0048
  have h0069 :=
    cut_212111211l_02 X Y dp
      h0004 h0005 h0021 h0035 h0051 h0057 h0058 h0061 h0066
  exact h0069

private theorem cut_212111211r_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212111211r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
    cut_212111211r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0048
  exact h0065

/-- Closed corner boxes for `212 / 111 / 211` force a six-point strip. -/
theorem grid_pattern_212111211 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212111211l x y fit sep h0).elim
  · exact (case_212111211r x y fit sep h0).elim

private theorem cut_212210112_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212210112 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 1, 0, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_212210112_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0020 h0021 h0022 h0023
  exact h0059

/-- Closed corner boxes for `212 / 210 / 112` force a six-point strip. -/
theorem grid_pattern_212210112 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 1, 0, 1, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212210112 x y fit sep).elim

private theorem cut_213011213ll_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0005 : X 1 ≤ 500)
    (h0006 : 300 ≤ Y 1)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 500 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 500)
    (h0012 : 1000 ≤ X 3)
    (h0015 : Y 3 ≤ 500)
    (h0024 : 1000 ≤ X 6)
    (h0025 : X 6 ≤ 1500)
    (h0026 : 500 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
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
    (h0049 : X 3 ≤ 1100)
    : Y 2 ≤ 130 ∧ 370 ≤ Y 1 ∧ X 1 ≤ 451 ∧ 599 ≤ X 2 ∧ X 9 ≤ 901 ∧ 599 ≤ X 9 ∧ Y 6 ≤ 901 ∧ 299 < (Y 6 - Y 3) := by
  have h0050 : 370 < (Y 1 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 1 - X 2)) (b := 450) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0048, h0004, h0005]
    · linarith only [h0008, h0048, h0004, h0005]
    · norm_num
  have h0051 : Y 2 ≤ 130 := by
    linarith only [h0050, h0007]
  have h0052 : 370 ≤ Y 1 := by
    linarith only [h0050, h0010]
  have h0053 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0052, h0007, h0010, h0051]
    · linarith only [h0052, h0007, h0010, h0051]
    · norm_num
  have h0054 : X 1 ≤ 451 := by
    linarith only [h0053, h0048]
  have h0055 : 599 ≤ X 2 := by
    linarith only [h0053, h0004]
  have h0056 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0057 : X 9 ≤ 901 := by
    linarith only [h0056, h0041]
  have h0058 : 299 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 500) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0059 : 599 ≤ X 9 := by
    linarith only [h0058, h0032]
  have h0060 : 299 < (Y 11 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 11 - X 6)) (b := 500) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0027, h0046]
    · linarith only [h0024, h0025, h0044, h0045]
    · linarith only [h0024, h0025, h0044, h0045]
    · norm_num
  have h0061 : Y 6 ≤ 901 := by
    linarith only [h0060, h0047]
  have h0062 : 299 < (Y 6 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 6 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0049, h0024, h0025]
    · linarith only [h0012, h0049, h0024, h0025]
    · norm_num
  exact ⟨h0051, h0052, h0054, h0055, h0057, h0059, h0061, h0062⟩

private theorem cut_213011213ll_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 200)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 200)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 200)
    (h0020 : 500 ≤ X 5)
    (h0021 : X 5 ≤ 1000)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 1000 ≤ X 6)
    (h0025 : X 6 ≤ 1500)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0047 : Y 11 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0051 : Y 2 ≤ 130)
    (h0052 : 370 ≤ Y 1)
    (h0054 : X 1 ≤ 451)
    (h0055 : 599 ≤ X 2)
    (h0061 : Y 6 ≤ 901)
    (h0062 : 299 < (Y 6 - Y 3))
    : 599 ≤ Y 6 ∧ Y 0 ≤ 131 ∧ X 0 ≤ 152 ∧ 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0) ∧ 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1) ∧ 374300 ≤ 749 * (X 5 - X 1) + 630 * (Y 5 - Y 1) ∧ 550250 ≤ 751 * (X 3 - X 2) + 670 * (Y 3 - Y 2) ∧ 490000 ≤ 700 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) ∧ 340000 ≤ (-600 : ℝ) * (X 5 - X 3) + 700 * (Y 5 - Y 3) ∧ 349499 ≤ 400 * (X 6 - X 3) + 700 * (Y 6 - Y 3) ∧ 299499 ≤ 300 * (X 11 - X 6) + 700 * (Y 11 - Y 6) := by
  have h0063 : 599 ≤ Y 6 := by
    linarith only [h0062, h0014]
  have h0064 : 369 < (Y 1 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 1 - X 0)) (b := 451) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0052]
    · linarith only [h0000, h0001, h0004, h0054]
    · linarith only [h0000, h0001, h0004, h0054]
    · norm_num
  have h0065 : Y 0 ≤ 131 := by
    linarith only [h0064, h0007]
  have h0066 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0065, h0052, h0007]
    · linarith only [h0002, h0065, h0052, h0007]
    · norm_num
  have h0067 : X 0 ≤ 152 := by
    linarith only [h0066, h0054]
  have h0068 : 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 239) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0052, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0052, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0052, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0052, h0007])
    linarith only [step]
  have h0079 : 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-240 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0054, h0052, h0007, h0055, h0048, h0010, h0051])
      (by linarith only [h0004, h0054, h0052, h0007, h0055, h0048, h0010, h0051])
      (by linarith only [h0004, h0054, h0052, h0007, h0055, h0048, h0010, h0051])
      (by linarith only [h0004, h0054, h0052, h0007, h0055, h0048, h0010, h0051])
    linarith only [step]
  have h0082 : 374300 ≤ 749 * (X 5 - X 1) + 630 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 0) (d := 630)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0054, h0052, h0007, h0020, h0021, h0022, h0023])
      (by linarith only [h0004, h0054, h0052, h0007, h0020, h0021, h0022, h0023])
      (by linarith only [h0004, h0054, h0052, h0007, h0020, h0021, h0022, h0023])
      (by linarith only [h0004, h0054, h0052, h0007, h0020, h0021, h0022, h0023])
    linarith only [step]
  have h0089 : 550250 ≤ 751 * (X 3 - X 2) + 670 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 170) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0055, h0048, h0010, h0051, h0012, h0049, h0014, h0015])
      (by linarith only [h0055, h0048, h0010, h0051, h0012, h0049, h0014, h0015])
      (by linarith only [h0055, h0048, h0010, h0051, h0012, h0049, h0014, h0015])
      (by linarith only [h0055, h0048, h0010, h0051, h0012, h0049, h0014, h0015])
    linarith only [step]
  have h0098 : 490000 ≤ 700 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0099 : 340000 ≤ (-600 : ℝ) * (X 5 - X 3) + 700 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 0) (d := 700)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0049, h0014, h0015, h0020, h0021, h0022, h0023])
      (by linarith only [h0012, h0049, h0014, h0015, h0020, h0021, h0022, h0023])
      (by linarith only [h0012, h0049, h0014, h0015, h0020, h0021, h0022, h0023])
      (by linarith only [h0012, h0049, h0014, h0015, h0020, h0021, h0022, h0023])
    linarith only [step]
  have h0100 : 349499 ≤ 400 * (X 6 - X 3) + 700 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 500) (c := 99) (d := 601)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0014, h0015, h0024, h0025, h0063, h0061])
      (by linarith only [h0012, h0049, h0014, h0015, h0024, h0025, h0063, h0061])
      (by linarith only [h0012, h0049, h0014, h0015, h0024, h0025, h0063, h0061])
      (by linarith only [h0012, h0049, h0014, h0015, h0024, h0025, h0063, h0061])
    linarith only [step]
  have h0123 : 299499 ≤ 300 * (X 11 - X 6) + 700 * (Y 11 - Y 6) := by
    have step := scaled_secant (a := (-200 : ℝ)) (b := 500) (c := 99) (d := 601)
      (dp 6 11 (by decide))
      (by linarith only [h0024, h0025, h0063, h0061, h0044, h0045, h0046, h0047])
      (by linarith only [h0024, h0025, h0063, h0061, h0044, h0045, h0046, h0047])
      (by linarith only [h0024, h0025, h0063, h0061, h0044, h0045, h0046, h0047])
      (by linarith only [h0024, h0025, h0063, h0061, h0044, h0045, h0046, h0047])
    linarith only [step]
  exact ⟨h0063, h0065, h0067, h0068, h0079, h0082, h0089, h0098, h0099, h0100, h0123⟩

private theorem cut_213011213ll_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 200)
    (h0020 : 500 ≤ X 5)
    (h0021 : X 5 ≤ 1000)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 1000 ≤ X 6)
    (h0025 : X 6 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0047 : Y 11 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0054 : X 1 ≤ 451)
    (h0055 : 599 ≤ X 2)
    (h0063 : 599 ≤ Y 6)
    (h0065 : Y 0 ≤ 131)
    (h0067 : X 0 ≤ 152)
    (h0068 : 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0))
    (h0079 : 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1))
    (h0082 : 374300 ≤ 749 * (X 5 - X 1) + 630 * (Y 5 - Y 1))
    (h0089 : 550250 ≤ 751 * (X 3 - X 2) + 670 * (Y 3 - Y 2))
    (h0098 : 490000 ≤ 700 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3))
    (h0099 : 340000 ≤ (-600 : ℝ) * (X 5 - X 3) + 700 * (Y 5 - Y 3))
    (h0100 : 349499 ≤ 400 * (X 6 - X 3) + 700 * (Y 6 - Y 3))
    (h0123 : 299499 ≤ 300 * (X 11 - X 6) + 700 * (Y 11 - Y 6))
    : 303 ≤ Y 3 ∧ 525 ≤ Y 5 ∧ 1307 ≤ X 11 ∧ 602 ≤ Y 6 ∧ 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0) ∧ 551100 ≤ 598 * (X 2 - X 1) + (-789 : ℝ) * (Y 2 - Y 1) ∧ 389100 ≤ 749 * (X 5 - X 1) + 617 * (Y 5 - Y 1) ∧ 557250 ≤ 751 * (X 3 - X 2) + 684 * (Y 3 - Y 2) ∧ 491500 ≤ 700 * (X 4 - X 3) + (-603 : ℝ) * (Y 4 - Y 3) := by
  have h0133 : 440000 ≤ 600 * (X 11 - X 10) + (-600 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0134 : 408 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0068, h0079]
  have h0135 : Y 2 ≤ 119 := by
    linarith only [h0004, h0007, h0049, h0015, h0079, h0089]
  have h0136 : 303 ≤ Y 3 := by
    linarith only [h0055, h0010, h0017, h0018, h0089, h0098]
  have h0137 : 525 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0068, h0079, h0082, h0089, h0098, h0099]
  have h0138 : 1307 ≤ X 11 := by
    linarith only [h0055, h0010, h0017, h0018, h0063, h0040, h0043, h0089, h0098, h0100, h0123, h0133]
  have h0139 : 299 < (Y 6 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 6 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0063]
    · linarith only [h0012, h0049, h0024, h0025]
    · linarith only [h0012, h0049, h0024, h0025]
    · norm_num
  have h0140 : 602 ≤ Y 6 := by
    linarith only [h0139, h0136]
  have h0141 : 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 277) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0134, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0134, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0134, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0134, h0007])
    linarith only [step]
  have h0152 : 551100 ≤ 598 * (X 2 - X 1) + (-789 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-289 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0054, h0134, h0007, h0055, h0048, h0010, h0135])
      (by linarith only [h0004, h0054, h0134, h0007, h0055, h0048, h0010, h0135])
      (by linarith only [h0004, h0054, h0134, h0007, h0055, h0048, h0010, h0135])
      (by linarith only [h0004, h0054, h0134, h0007, h0055, h0048, h0010, h0135])
    linarith only [step]
  have h0155 : 389100 ≤ 749 * (X 5 - X 1) + 617 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 25) (d := 592)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0054, h0134, h0007, h0020, h0021, h0137, h0023])
      (by linarith only [h0004, h0054, h0134, h0007, h0020, h0021, h0137, h0023])
      (by linarith only [h0004, h0054, h0134, h0007, h0020, h0021, h0137, h0023])
      (by linarith only [h0004, h0054, h0134, h0007, h0020, h0021, h0137, h0023])
    linarith only [step]
  have h0162 : 557250 ≤ 751 * (X 3 - X 2) + 684 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 184) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0055, h0048, h0010, h0135, h0012, h0049, h0136, h0015])
      (by linarith only [h0055, h0048, h0010, h0135, h0012, h0049, h0136, h0015])
      (by linarith only [h0055, h0048, h0010, h0135, h0012, h0049, h0136, h0015])
      (by linarith only [h0055, h0048, h0010, h0135, h0012, h0049, h0136, h0015])
    linarith only [step]
  have h0171 : 491500 ≤ 700 * (X 4 - X 3) + (-603 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-103 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0136, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0136, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0136, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0136, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  exact ⟨h0136, h0137, h0138, h0140, h0141, h0152, h0155, h0162, h0171⟩

private theorem cut_213011213ll_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 500 ≤ X 5)
    (h0021 : X 5 ≤ 1000)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 1000 ≤ X 6)
    (h0025 : X 6 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0047 : Y 11 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0055 : 599 ≤ X 2)
    (h0057 : X 9 ≤ 901)
    (h0061 : Y 6 ≤ 901)
    (h0136 : 303 ≤ Y 3)
    (h0137 : 525 ≤ Y 5)
    (h0138 : 1307 ≤ X 11)
    (h0140 : 602 ≤ Y 6)
    (h0141 : 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0))
    (h0152 : 551100 ≤ 598 * (X 2 - X 1) + (-789 : ℝ) * (Y 2 - Y 1))
    (h0155 : 389100 ≤ 749 * (X 5 - X 1) + 617 * (Y 5 - Y 1))
    (h0162 : 557250 ≤ 751 * (X 3 - X 2) + 684 * (Y 3 - Y 2))
    (h0171 : 491500 ≤ 700 * (X 4 - X 3) + (-603 : ℝ) * (Y 4 - Y 3))
    : 413 ≤ Y 1 ∧ Y 2 ≤ 110 ∧ 306 ≤ Y 3 ∧ 547 ≤ Y 5 ∧ 1317 ≤ X 11 ∧ 1002 ≤ Y 11 ∧ X 10 ≤ 1197 ∧ 299 < (X 10 - X 9) := by
  have h0172 : 357425 ≤ (-600 : ℝ) * (X 5 - X 3) + 722 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 25) (d := 697)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0049, h0136, h0015, h0020, h0021, h0137, h0023])
      (by linarith only [h0012, h0049, h0136, h0015, h0020, h0021, h0137, h0023])
      (by linarith only [h0012, h0049, h0136, h0015, h0020, h0021, h0137, h0023])
      (by linarith only [h0012, h0049, h0136, h0015, h0020, h0021, h0137, h0023])
    linarith only [step]
  have h0173 : 350996 ≤ 400 * (X 6 - X 3) + 700 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 500) (c := 102) (d := 598)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0136, h0015, h0024, h0025, h0140, h0061])
      (by linarith only [h0012, h0049, h0136, h0015, h0024, h0025, h0140, h0061])
      (by linarith only [h0012, h0049, h0136, h0015, h0024, h0025, h0140, h0061])
      (by linarith only [h0012, h0049, h0136, h0015, h0024, h0025, h0140, h0061])
    linarith only [step]
  have h0196 : 302702 ≤ 307 * (X 11 - X 6) + 697 * (Y 11 - Y 6) := by
    have step := scaled_secant (a := (-193 : ℝ)) (b := 500) (c := 99) (d := 598)
      (dp 6 11 (by decide))
      (by linarith only [h0024, h0025, h0140, h0061, h0138, h0045, h0046, h0047])
      (by linarith only [h0024, h0025, h0140, h0061, h0138, h0045, h0046, h0047])
      (by linarith only [h0024, h0025, h0140, h0061, h0138, h0045, h0046, h0047])
      (by linarith only [h0024, h0025, h0140, h0061, h0138, h0045, h0046, h0047])
    linarith only [step]
  have h0206 : 443500 ≤ 607 * (X 11 - X 10) + (-600 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 107) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0138, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0138, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0138, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0138, h0045, h0046, h0047])
    linarith only [step]
  have h0207 : 413 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0141, h0152]
  have h0208 : Y 2 ≤ 110 := by
    linarith only [h0004, h0007, h0049, h0025, h0045, h0047, h0152, h0162, h0173, h0196]
  have h0209 : 306 ≤ Y 3 := by
    linarith only [h0055, h0010, h0017, h0018, h0162, h0171]
  have h0210 : 547 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0141, h0152, h0155, h0162, h0171, h0172]
  have h0211 : 1317 ≤ X 11 := by
    linarith only [h0055, h0010, h0017, h0018, h0140, h0040, h0043, h0162, h0171, h0173, h0196, h0206]
  have h0212 : 1002 ≤ Y 11 := by
    linarith only [h0055, h0010, h0017, h0018, h0140, h0045, h0162, h0171, h0173, h0196]
  have h0213 : 303 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 498) (dp 10 11 (by decide))
    · linarith only [h0041, h0211]
    · linarith only [h0042, h0043, h0212, h0047]
    · linarith only [h0042, h0043, h0212, h0047]
    · norm_num
  have h0214 : X 10 ≤ 1197 := by
    linarith only [h0213, h0045]
  have h0215 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0057, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  exact ⟨h0207, h0208, h0209, h0210, h0211, h0212, h0214, h0215⟩

private theorem cut_213011213ll_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 200)
    (h0020 : 500 ≤ X 5)
    (h0021 : X 5 ≤ 1000)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 1000 ≤ X 6)
    (h0025 : X 6 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0042 : 1300 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0054 : X 1 ≤ 451)
    (h0055 : 599 ≤ X 2)
    (h0061 : Y 6 ≤ 901)
    (h0065 : Y 0 ≤ 131)
    (h0067 : X 0 ≤ 152)
    (h0140 : 602 ≤ Y 6)
    (h0207 : 413 ≤ Y 1)
    (h0208 : Y 2 ≤ 110)
    (h0209 : 306 ≤ Y 3)
    (h0210 : 547 ≤ Y 5)
    (h0211 : 1317 ≤ X 11)
    (h0212 : 1002 ≤ Y 11)
    (h0214 : X 10 ≤ 1197)
    (h0215 : 299 < (X 10 - X 9))
    : X 9 ≤ 898 ∧ 605 ≤ Y 6 ∧ 1301 ≤ Y 10 ∧ 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1) ∧ 401889 ≤ 749 * (X 5 - X 1) + 634 * (Y 5 - Y 1) ∧ 563250 ≤ 751 * (X 3 - X 2) + 696 * (Y 3 - Y 2) ∧ 493000 ≤ 700 * (X 4 - X 3) + (-606 : ℝ) * (Y 4 - Y 3) ∧ 372618 ≤ (-600 : ℝ) * (X 5 - X 3) + 741 * (Y 5 - Y 3) ∧ 352475 ≤ 400 * (X 6 - X 3) + 700 * (Y 6 - Y 3) ∧ 308595 ≤ 317 * (X 11 - X 6) + 696 * (Y 11 - Y 6) := by
  have h0216 : X 9 ≤ 898 := by
    linarith only [h0215, h0214]
  have h0217 : 299 < (Y 6 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 6 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0140]
    · linarith only [h0012, h0049, h0024, h0025]
    · linarith only [h0012, h0049, h0024, h0025]
    · norm_num
  have h0218 : 605 ≤ Y 6 := by
    linarith only [h0217, h0209]
  have h0219 : 299 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 500) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0042]
    · linarith only [h0211, h0045, h0040, h0214]
    · linarith only [h0211, h0045, h0040, h0214]
    · norm_num
  have h0220 : 1301 ≤ Y 10 := by
    linarith only [h0219, h0212]
  have h0221 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0207, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0207, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0207, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0207, h0007])
    linarith only [step]
  have h0232 : 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-303 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0054, h0207, h0007, h0055, h0048, h0010, h0208])
      (by linarith only [h0004, h0054, h0207, h0007, h0055, h0048, h0010, h0208])
      (by linarith only [h0004, h0054, h0207, h0007, h0055, h0048, h0010, h0208])
      (by linarith only [h0004, h0054, h0207, h0007, h0055, h0048, h0010, h0208])
    linarith only [step]
  have h0235 : 401889 ≤ 749 * (X 5 - X 1) + 634 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 47) (d := 587)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0054, h0207, h0007, h0020, h0021, h0210, h0023])
      (by linarith only [h0004, h0054, h0207, h0007, h0020, h0021, h0210, h0023])
      (by linarith only [h0004, h0054, h0207, h0007, h0020, h0021, h0210, h0023])
      (by linarith only [h0004, h0054, h0207, h0007, h0020, h0021, h0210, h0023])
    linarith only [step]
  have h0242 : 563250 ≤ 751 * (X 3 - X 2) + 696 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 196) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0055, h0048, h0010, h0208, h0012, h0049, h0209, h0015])
      (by linarith only [h0055, h0048, h0010, h0208, h0012, h0049, h0209, h0015])
      (by linarith only [h0055, h0048, h0010, h0208, h0012, h0049, h0209, h0015])
      (by linarith only [h0055, h0048, h0010, h0208, h0012, h0049, h0209, h0015])
    linarith only [step]
  have h0251 : 493000 ≤ 700 * (X 4 - X 3) + (-606 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-106 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0209, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0209, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0209, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0209, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0252 : 372618 ≤ (-600 : ℝ) * (X 5 - X 3) + 741 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 47) (d := 694)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0049, h0209, h0015, h0020, h0021, h0210, h0023])
      (by linarith only [h0012, h0049, h0209, h0015, h0020, h0021, h0210, h0023])
      (by linarith only [h0012, h0049, h0209, h0015, h0020, h0021, h0210, h0023])
      (by linarith only [h0012, h0049, h0209, h0015, h0020, h0021, h0210, h0023])
    linarith only [step]
  have h0253 : 352475 ≤ 400 * (X 6 - X 3) + 700 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 500) (c := 105) (d := 595)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0209, h0015, h0024, h0025, h0218, h0061])
      (by linarith only [h0012, h0049, h0209, h0015, h0024, h0025, h0218, h0061])
      (by linarith only [h0012, h0049, h0209, h0015, h0024, h0025, h0218, h0061])
      (by linarith only [h0012, h0049, h0209, h0015, h0024, h0025, h0218, h0061])
    linarith only [step]
  have h0276 : 308595 ≤ 317 * (X 11 - X 6) + 696 * (Y 11 - Y 6) := by
    have step := scaled_secant (a := (-183 : ℝ)) (b := 500) (c := 101) (d := 595)
      (dp 6 11 (by decide))
      (by linarith only [h0024, h0025, h0218, h0061, h0211, h0045, h0212, h0047])
      (by linarith only [h0024, h0025, h0218, h0061, h0211, h0045, h0212, h0047])
      (by linarith only [h0024, h0025, h0218, h0061, h0211, h0045, h0212, h0047])
      (by linarith only [h0024, h0025, h0218, h0061, h0211, h0045, h0212, h0047])
    linarith only [step]
  exact ⟨h0216, h0218, h0220, h0221, h0232, h0235, h0242, h0251, h0252, h0253, h0276⟩

private theorem cut_213011213ll_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0025 : X 6 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0055 : 599 ≤ X 2)
    (h0211 : 1317 ≤ X 11)
    (h0212 : 1002 ≤ Y 11)
    (h0214 : X 10 ≤ 1197)
    (h0216 : X 9 ≤ 898)
    (h0218 : 605 ≤ Y 6)
    (h0220 : 1301 ≤ Y 10)
    (h0221 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0232 : 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1))
    (h0235 : 401889 ≤ 749 * (X 5 - X 1) + 634 * (Y 5 - Y 1))
    (h0242 : 563250 ≤ 751 * (X 3 - X 2) + 696 * (Y 3 - Y 2))
    (h0251 : 493000 ≤ 700 * (X 4 - X 3) + (-606 : ℝ) * (Y 4 - Y 3))
    (h0252 : 372618 ≤ (-600 : ℝ) * (X 5 - X 3) + 741 * (Y 5 - Y 3))
    (h0253 : 352475 ≤ 400 * (X 6 - X 3) + 700 * (Y 6 - Y 3))
    (h0276 : 308595 ≤ 317 * (X 11 - X 6) + 696 * (Y 11 - Y 6))
    : 414 ≤ Y 1 ∧ Y 2 ≤ 104 ∧ 308 ≤ Y 3 ∧ 564 ≤ Y 5 ∧ 1331 ≤ X 11 ∧ 1014 ≤ Y 11 ∧ X 10 ≤ 1178 ∧ X 9 ≤ 879 ∧ 1313 ≤ Y 10 := by
  have h0286 : 450298 ≤ 620 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 120) (b := 500) (c := (-498 : ℝ)) (d := (-101 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0214, h0220, h0043, h0211, h0045, h0212, h0047])
      (by linarith only [h0040, h0214, h0220, h0043, h0211, h0045, h0212, h0047])
      (by linarith only [h0040, h0214, h0220, h0043, h0211, h0045, h0212, h0047])
      (by linarith only [h0040, h0214, h0220, h0043, h0211, h0045, h0212, h0047])
    linarith only [step]
  have h0287 : 414 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0221, h0232]
  have h0288 : Y 2 ≤ 104 := by
    linarith only [h0004, h0007, h0049, h0025, h0045, h0047, h0232, h0242, h0253, h0276]
  have h0289 : 308 ≤ Y 3 := by
    linarith only [h0055, h0010, h0017, h0018, h0242, h0251]
  have h0290 : 564 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0221, h0232, h0235, h0242, h0251, h0252]
  have h0291 : 1331 ≤ X 11 := by
    linarith only [h0055, h0010, h0017, h0018, h0218, h0040, h0043, h0242, h0251, h0253, h0276, h0286]
  have h0292 : 1014 ≤ Y 11 := by
    linarith only [h0055, h0010, h0017, h0018, h0218, h0045, h0242, h0251, h0253, h0276]
  have h0293 : 322 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 486) (dp 10 11 (by decide))
    · linarith only [h0214, h0291]
    · linarith only [h0220, h0043, h0292, h0047]
    · linarith only [h0220, h0043, h0292, h0047]
    · norm_num
  have h0294 : X 10 ≤ 1178 := by
    linarith only [h0293, h0045]
  have h0295 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0216, h0040]
    · linarith only [h0038, h0039, h0220, h0043]
    · linarith only [h0038, h0039, h0220, h0043]
    · norm_num
  have h0296 : X 9 ≤ 879 := by
    linarith only [h0295, h0294]
  have h0297 : 299 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 500) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0220]
    · linarith only [h0291, h0045, h0040, h0294]
    · linarith only [h0291, h0045, h0040, h0294]
    · norm_num
  have h0298 : 1313 ≤ Y 10 := by
    linarith only [h0297, h0292]
  exact ⟨h0287, h0288, h0289, h0290, h0291, h0292, h0294, h0296, h0298⟩

private theorem cut_213011213ll_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 200)
    (h0020 : 500 ≤ X 5)
    (h0021 : X 5 ≤ 1000)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 1000 ≤ X 6)
    (h0025 : X 6 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0054 : X 1 ≤ 451)
    (h0055 : 599 ≤ X 2)
    (h0059 : 599 ≤ X 9)
    (h0061 : Y 6 ≤ 901)
    (h0065 : Y 0 ≤ 131)
    (h0067 : X 0 ≤ 152)
    (h0218 : 605 ≤ Y 6)
    (h0287 : 414 ≤ Y 1)
    (h0288 : Y 2 ≤ 104)
    (h0289 : 308 ≤ Y 3)
    (h0290 : 564 ≤ Y 5)
    (h0291 : 1331 ≤ X 11)
    (h0292 : 1014 ≤ Y 11)
    (h0294 : X 10 ≤ 1178)
    (h0296 : X 9 ≤ 879)
    (h0298 : 1313 ≤ Y 10)
    : 607 ≤ Y 6 ∧ 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) ∧ 561600 ≤ 598 * (X 2 - X 1) + (-810 : ℝ) * (Y 2 - Y 1) ∧ 411804 ≤ 749 * (X 5 - X 1) + 650 * (Y 5 - Y 1) ∧ 567250 ≤ 751 * (X 3 - X 2) + 704 * (Y 3 - Y 2) ∧ 494000 ≤ 700 * (X 4 - X 3) + (-608 : ℝ) * (Y 4 - Y 3) ∧ 384288 ≤ (-600 : ℝ) * (X 5 - X 3) + 756 * (Y 5 - Y 3) ∧ 353451 ≤ 400 * (X 6 - X 3) + 700 * (Y 6 - Y 3) ∧ 322509 ≤ 331 * (X 11 - X 6) + 706 * (Y 11 - Y 6) ∧ 297321 ≤ 678 * (X 9 - X 8) + (-300 : ℝ) * (Y 9 - Y 8) ∧ 316559 ≤ 700 * (X 10 - X 9) + 313 * (Y 10 - Y 9) ∧ 471418 ≤ 653 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10) := by
  have h0299 : 299 < (Y 6 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 6 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0218]
    · linarith only [h0012, h0049, h0024, h0025]
    · linarith only [h0012, h0049, h0024, h0025]
    · norm_num
  have h0300 : 607 ≤ Y 6 := by
    linarith only [h0299, h0289]
  have h0301 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 283) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0287, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0287, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0287, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0287, h0007])
    linarith only [step]
  have h0312 : 561600 ≤ 598 * (X 2 - X 1) + (-810 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-310 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0054, h0287, h0007, h0055, h0048, h0010, h0288])
      (by linarith only [h0004, h0054, h0287, h0007, h0055, h0048, h0010, h0288])
      (by linarith only [h0004, h0054, h0287, h0007, h0055, h0048, h0010, h0288])
      (by linarith only [h0004, h0054, h0287, h0007, h0055, h0048, h0010, h0288])
    linarith only [step]
  have h0315 : 411804 ≤ 749 * (X 5 - X 1) + 650 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 64) (d := 586)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0054, h0287, h0007, h0020, h0021, h0290, h0023])
      (by linarith only [h0004, h0054, h0287, h0007, h0020, h0021, h0290, h0023])
      (by linarith only [h0004, h0054, h0287, h0007, h0020, h0021, h0290, h0023])
      (by linarith only [h0004, h0054, h0287, h0007, h0020, h0021, h0290, h0023])
    linarith only [step]
  have h0322 : 567250 ≤ 751 * (X 3 - X 2) + 704 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 204) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0055, h0048, h0010, h0288, h0012, h0049, h0289, h0015])
      (by linarith only [h0055, h0048, h0010, h0288, h0012, h0049, h0289, h0015])
      (by linarith only [h0055, h0048, h0010, h0288, h0012, h0049, h0289, h0015])
      (by linarith only [h0055, h0048, h0010, h0288, h0012, h0049, h0289, h0015])
    linarith only [step]
  have h0331 : 494000 ≤ 700 * (X 4 - X 3) + (-608 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-108 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0289, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0289, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0289, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0289, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0332 : 384288 ≤ (-600 : ℝ) * (X 5 - X 3) + 756 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 64) (d := 692)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0049, h0289, h0015, h0020, h0021, h0290, h0023])
      (by linarith only [h0012, h0049, h0289, h0015, h0020, h0021, h0290, h0023])
      (by linarith only [h0012, h0049, h0289, h0015, h0020, h0021, h0290, h0023])
      (by linarith only [h0012, h0049, h0289, h0015, h0020, h0021, h0290, h0023])
    linarith only [step]
  have h0333 : 353451 ≤ 400 * (X 6 - X 3) + 700 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 500) (c := 107) (d := 593)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0289, h0015, h0024, h0025, h0300, h0061])
      (by linarith only [h0012, h0049, h0289, h0015, h0024, h0025, h0300, h0061])
      (by linarith only [h0012, h0049, h0289, h0015, h0024, h0025, h0300, h0061])
      (by linarith only [h0012, h0049, h0289, h0015, h0024, h0025, h0300, h0061])
    linarith only [step]
  have h0356 : 322509 ≤ 331 * (X 11 - X 6) + 706 * (Y 11 - Y 6) := by
    have step := scaled_secant (a := (-169 : ℝ)) (b := 500) (c := 113) (d := 593)
      (dp 6 11 (by decide))
      (by linarith only [h0024, h0025, h0300, h0061, h0291, h0045, h0292, h0047])
      (by linarith only [h0024, h0025, h0300, h0061, h0291, h0045, h0292, h0047])
      (by linarith only [h0024, h0025, h0300, h0061, h0291, h0045, h0292, h0047])
      (by linarith only [h0024, h0025, h0300, h0061, h0291, h0045, h0292, h0047])
    linarith only [step]
  have h0361 : 297321 ≤ 678 * (X 9 - X 8) + (-300 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 99) (b := 579) (c := (-500 : ℝ)) (d := 200)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0296, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0296, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0296, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0296, h0038, h0039])
    linarith only [step]
  have h0364 : 316559 ≤ 700 * (X 10 - X 9) + 313 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 121) (b := 579) (c := (-187 : ℝ)) (d := 500)
      (dp 9 10 (by decide))
      (by linarith only [h0059, h0296, h0038, h0039, h0040, h0294, h0298, h0043])
      (by linarith only [h0059, h0296, h0038, h0039, h0040, h0294, h0298, h0043])
      (by linarith only [h0059, h0296, h0038, h0039, h0040, h0294, h0298, h0043])
      (by linarith only [h0059, h0296, h0038, h0039, h0040, h0294, h0298, h0043])
    linarith only [step]
  have h0366 : 471418 ≤ 653 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 153) (b := 500) (c := (-486 : ℝ)) (d := (-113 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0294, h0298, h0043, h0291, h0045, h0292, h0047])
      (by linarith only [h0040, h0294, h0298, h0043, h0291, h0045, h0292, h0047])
      (by linarith only [h0040, h0294, h0298, h0043, h0291, h0045, h0292, h0047])
      (by linarith only [h0040, h0294, h0298, h0043, h0291, h0045, h0292, h0047])
    linarith only [step]
  exact ⟨h0300, h0301, h0312, h0315, h0322, h0331, h0332, h0333, h0356, h0361, h0364, h0366⟩

private theorem cut_213011213ll_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0032 : 300 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0055 : 599 ≤ X 2)
    (h0059 : 599 ≤ X 9)
    (h0294 : X 10 ≤ 1178)
    (h0296 : X 9 ≤ 879)
    (h0298 : 1313 ≤ Y 10)
    (h0300 : 607 ≤ Y 6)
    (h0301 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0))
    (h0312 : 561600 ≤ 598 * (X 2 - X 1) + (-810 : ℝ) * (Y 2 - Y 1))
    (h0315 : 411804 ≤ 749 * (X 5 - X 1) + 650 * (Y 5 - Y 1))
    (h0322 : 567250 ≤ 751 * (X 3 - X 2) + 704 * (Y 3 - Y 2))
    (h0331 : 494000 ≤ 700 * (X 4 - X 3) + (-608 : ℝ) * (Y 4 - Y 3))
    (h0332 : 384288 ≤ (-600 : ℝ) * (X 5 - X 3) + 756 * (Y 5 - Y 3))
    (h0333 : 353451 ≤ 400 * (X 6 - X 3) + 700 * (Y 6 - Y 3))
    (h0356 : 322509 ≤ 331 * (X 11 - X 6) + 706 * (Y 11 - Y 6))
    (h0361 : 297321 ≤ 678 * (X 9 - X 8) + (-300 : ℝ) * (Y 9 - Y 8))
    (h0364 : 316559 ≤ 700 * (X 10 - X 9) + 313 * (Y 10 - Y 9))
    (h0366 : 471418 ≤ 653 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10))
    : 310 ≤ Y 3 ∧ 576 ≤ Y 5 ∧ 1353 ≤ X 11 ∧ 1029 ≤ Y 11 ∧ X 10 ≤ 1157 ∧ X 9 ≤ 858 ∧ 1328 ≤ Y 10 ∧ Y 9 ≤ 1331 := by
  have h0368 : 310 ≤ Y 3 := by
    linarith only [h0055, h0010, h0017, h0018, h0322, h0331]
  have h0369 : 576 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0301, h0312, h0315, h0322, h0331, h0332]
  have h0370 : Y 9 ≤ 1486 := by
    linarith only [h0032, h0035, h0294, h0043, h0361, h0364]
  have h0371 : 1353 ≤ X 11 := by
    linarith only [h0055, h0010, h0017, h0018, h0300, h0040, h0043, h0322, h0331, h0333, h0356, h0366]
  have h0372 : 1029 ≤ Y 11 := by
    linarith only [h0055, h0010, h0017, h0018, h0300, h0045, h0322, h0331, h0333, h0356]
  have h0373 : 343 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 471) (dp 10 11 (by decide))
    · linarith only [h0294, h0371]
    · linarith only [h0298, h0043, h0372, h0047]
    · linarith only [h0298, h0043, h0372, h0047]
    · norm_num
  have h0374 : X 10 ≤ 1157 := by
    linarith only [h0373, h0045]
  have h0375 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0296, h0040]
    · linarith only [h0038, h0370, h0298, h0043]
    · linarith only [h0038, h0370, h0298, h0043]
    · norm_num
  have h0376 : X 9 ≤ 858 := by
    linarith only [h0375, h0374]
  have h0377 : 299 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 500) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0298]
    · linarith only [h0371, h0045, h0040, h0374]
    · linarith only [h0371, h0045, h0040, h0374]
    · norm_num
  have h0378 : 1328 ≤ Y 10 := by
    linarith only [h0377, h0372]
  have h0379 : 169 < (Y 10 - Y 9) := by
    apply directed_gap (s := 100) (v := (X 10 - X 9)) (b := 558) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0370, h0378]
    · linarith only [h0059, h0376, h0040, h0374]
    · linarith only [h0059, h0376, h0040, h0374]
    · norm_num
  have h0380 : Y 9 ≤ 1331 := by
    linarith only [h0379, h0043]
  exact ⟨h0368, h0369, h0371, h0372, h0374, h0376, h0378, h0380⟩

private theorem cut_213011213ll_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0012 : 1000 ≤ X 3)
    (h0015 : Y 3 ≤ 500)
    (h0020 : 500 ≤ X 5)
    (h0021 : X 5 ≤ 1000)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 1000 ≤ X 6)
    (h0025 : X 6 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0049 : X 3 ≤ 1100)
    (h0054 : X 1 ≤ 451)
    (h0059 : 599 ≤ X 9)
    (h0061 : Y 6 ≤ 901)
    (h0287 : 414 ≤ Y 1)
    (h0300 : 607 ≤ Y 6)
    (h0368 : 310 ≤ Y 3)
    (h0369 : 576 ≤ Y 5)
    (h0371 : 1353 ≤ X 11)
    (h0372 : 1029 ≤ Y 11)
    (h0374 : X 10 ≤ 1157)
    (h0376 : X 9 ≤ 858)
    (h0378 : 1328 ≤ Y 10)
    (h0380 : Y 9 ≤ 1331)
    : Y 5 ≤ 908 ∧ 609 ≤ X 5 ∧ 478 < (X 11 - X 10) := by
  have h0381 : 423 < (Y 9 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 9 - X 5)) (b := 401) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0021, h0059, h0376]
    · linarith only [h0020, h0021, h0059, h0376]
    · norm_num
  have h0382 : Y 5 ≤ 908 := by
    linarith only [h0381, h0380]
  have h0383 : 309 < (X 5 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 5 - Y 1)) (b := 494) (dp 1 5 (by decide))
    · linarith only [h0054, h0020]
    · linarith only [h0287, h0007, h0369, h0382]
    · linarith only [h0287, h0007, h0369, h0382]
    · norm_num
  have h0384 : 609 ≤ X 5 := by
    linarith only [h0383, h0004]
  have h0385 : 484 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 325) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0369, h0382, h0300, h0061]
    · linarith only [h0369, h0382, h0300, h0061]
    · norm_num
  have h0386 : 1093 ≤ X 6 := by
    linarith only [h0385, h0384]
  have h0387 : 417 < (Y 11 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 11 - X 6)) (b := 407) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0061, h0372]
    · linarith only [h0386, h0025, h0371, h0045]
    · linarith only [h0386, h0025, h0371, h0045]
    · norm_num
  have h0388 : Y 6 ≤ 783 := by
    linarith only [h0387, h0047]
  have h0389 : 340 < (X 6 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 3)) (b := 473) (dp 3 6 (by decide))
    · linarith only [h0049, h0386]
    · linarith only [h0368, h0015, h0300, h0388]
    · linarith only [h0368, h0015, h0300, h0388]
    · norm_num
  have h0390 : 1340 ≤ X 6 := by
    linarith only [h0389, h0012]
  have h0391 : 560 < (Y 11 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 11 - X 6)) (b := 160) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0388, h0372]
    · linarith only [h0390, h0025, h0371, h0045]
    · linarith only [h0390, h0025, h0371, h0045]
    · norm_num
  have h0393 : 1167 ≤ Y 11 := by
    linarith only [h0391, h0300]
  have h0394 : 478 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 333) (dp 10 11 (by decide))
    · linarith only [h0374, h0371]
    · linarith only [h0378, h0043, h0393, h0047]
    · linarith only [h0378, h0043, h0393, h0047]
    · norm_num
  exact ⟨h0382, h0384, h0394⟩

private theorem cut_213011213ll_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0012 : 1000 ≤ X 3)
    (h0015 : Y 3 ≤ 500)
    (h0021 : X 5 ≤ 1000)
    (h0038 : 1000 ≤ Y 9)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0049 : X 3 ≤ 1100)
    (h0059 : 599 ≤ X 9)
    (h0368 : 310 ≤ Y 3)
    (h0369 : 576 ≤ Y 5)
    (h0376 : X 9 ≤ 858)
    (h0378 : 1328 ≤ Y 10)
    (h0380 : Y 9 ≤ 1331)
    (h0382 : Y 5 ≤ 908)
    (h0384 : 609 ≤ X 5)
    (h0394 : 478 < (X 11 - X 10))
    : False := by
  have h0395 : X 10 ≤ 1022 := by
    linarith only [h0394, h0045]
  have h0397 : 401 < (Y 10 - Y 9) := by
    apply directed_gap (s := 100) (v := (X 10 - X 9)) (b := 423) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0380, h0378]
    · linarith only [h0059, h0376, h0040, h0395]
    · linarith only [h0059, h0376, h0040, h0395]
    · norm_num
  have h0398 : Y 9 ≤ 1099 := by
    linarith only [h0397, h0043]
  have h0400 : 257 < (X 5 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 5 - Y 9)) (b := 523) (dp 9 5 (by decide))
    · linarith only [h0376, h0384]
    · linarith only [h0038, h0398, h0369, h0382]
    · linarith only [h0038, h0398, h0369, h0382]
    · norm_num
  have h0401 : X 9 ≤ 743 := by
    linarith only [h0400, h0021]
  have h0402 : 856 ≤ X 5 := by
    linarith only [h0400, h0059]
  have h0403 : 529 < (Y 5 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 5 - X 3)) (b := 244) (by simpa only [add_comm] using dp 3 5 (by decide : (3 : Fin 12) ≠ 5))
    · linarith only [h0015, h0369]
    · linarith only [h0012, h0049, h0402, h0021]
    · linarith only [h0012, h0049, h0402, h0021]
    · norm_num
  have h0405 : 839 ≤ Y 5 := by
    linarith only [h0403, h0368]
  have h0406 : False := by
    apply box_conflict (a := 401) (b := 260) (dp 5 9 (by decide))
    · linarith only [h0402, h0021, h0405, h0382, h0059, h0401, h0038, h0398]
    · linarith only [h0402, h0021, h0405, h0382, h0059, h0401, h0038, h0398]
    · linarith only [h0402, h0021, h0405, h0382, h0059, h0401, h0038, h0398]
    · linarith only [h0402, h0021, h0405, h0382, h0059, h0401, h0038, h0398]
    · norm_num
  exact h0406

private theorem case_213011213ll (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : x 2 ≤ ((15 : ℝ) / 2))
    (outside1 : x 3 ≤ 11)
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
  have p8 : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
    have h := fit 8
    change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0032 : 300 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 500 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 1300 ≤ Y 8 := by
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
  have h0048 : X 2 ≤ 750 := by
    dsimp only [X]
    linarith only [outside0]
  have h0049 : X 3 ≤ 1100 := by
    dsimp only [X]
    linarith only [outside1]
  obtain ⟨h0051, h0052, h0054, h0055, h0057, h0059, h0061, h0062⟩ :=
    cut_213011213ll_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012 h0015 h0024 h0025 h0026
      h0027 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042
      h0043 h0044 h0045 h0046 h0047 h0048 h0049
  obtain ⟨h0063, h0065, h0067, h0068, h0079, h0082, h0089, h0098, h0099, h0100, h0123⟩ :=
    cut_213011213ll_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0007 h0010 h0012 h0014 h0015 h0016 h0017
      h0018 h0019 h0020 h0021 h0022 h0023 h0024 h0025 h0044 h0045 h0046 h0047
      h0048 h0049 h0051 h0052 h0054 h0055 h0061 h0062
  obtain ⟨h0136, h0137, h0138, h0140, h0141, h0152, h0155, h0162, h0171⟩ :=
    cut_213011213ll_03 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0020
      h0021 h0023 h0024 h0025 h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047
      h0048 h0049 h0054 h0055 h0063 h0065 h0067 h0068 h0079 h0082 h0089 h0098
      h0099 h0100 h0123
  obtain ⟨h0207, h0208, h0209, h0210, h0211, h0212, h0214, h0215⟩ :=
    cut_213011213ll_04 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0017 h0018 h0020 h0021 h0023
      h0024 h0025 h0038 h0039 h0040 h0041 h0042 h0043 h0045 h0046 h0047 h0048
      h0049 h0055 h0057 h0061 h0136 h0137 h0138 h0140 h0141 h0152 h0155 h0162
      h0171
  obtain ⟨h0216, h0218, h0220, h0221, h0232, h0235, h0242, h0251, h0252, h0253, h0276⟩ :=
    cut_213011213ll_05 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0020
      h0021 h0023 h0024 h0025 h0040 h0042 h0045 h0047 h0048 h0049 h0054 h0055
      h0061 h0065 h0067 h0140 h0207 h0208 h0209 h0210 h0211 h0212 h0214 h0215
  obtain ⟨h0287, h0288, h0289, h0290, h0291, h0292, h0294, h0296, h0298⟩ :=
    cut_213011213ll_06 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0017 h0018 h0025 h0038 h0039 h0040 h0043
      h0045 h0047 h0048 h0049 h0055 h0211 h0212 h0214 h0216 h0218 h0220 h0221
      h0232 h0235 h0242 h0251 h0252 h0253 h0276
  obtain ⟨h0300, h0301, h0312, h0315, h0322, h0331, h0332, h0333, h0356, h0361, h0364, h0366⟩ :=
    cut_213011213ll_07 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0020
      h0021 h0023 h0024 h0025 h0032 h0033 h0034 h0035 h0038 h0039 h0040 h0043
      h0045 h0047 h0048 h0049 h0054 h0055 h0059 h0061 h0065 h0067 h0218 h0287
      h0288 h0289 h0290 h0291 h0292 h0294 h0296 h0298
  obtain ⟨h0368, h0369, h0371, h0372, h0374, h0376, h0378, h0380⟩ :=
    cut_213011213ll_08 X Y dp
      h0000 h0002 h0004 h0010 h0017 h0018 h0032 h0035 h0038 h0040 h0043 h0045
      h0047 h0055 h0059 h0294 h0296 h0298 h0300 h0301 h0312 h0315 h0322 h0331
      h0332 h0333 h0356 h0361 h0364 h0366
  obtain ⟨h0382, h0384, h0394⟩ :=
    cut_213011213ll_09 X Y dp
      h0004 h0007 h0012 h0015 h0020 h0021 h0023 h0024 h0025 h0038 h0043 h0045
      h0047 h0049 h0054 h0059 h0061 h0287 h0300 h0368 h0369 h0371 h0372 h0374
      h0376 h0378 h0380
  have h0406 :=
    cut_213011213ll_10 X Y dp
      h0012 h0015 h0021 h0038 h0040 h0043 h0045 h0049 h0059 h0368 h0369 h0376
      h0378 h0380 h0382 h0384 h0394
  exact h0406

private theorem cut_213011213lr_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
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
    (h0048 : X 2 ≤ 150)
    (h0049 : 220 ≤ X 3)
    : 168 ≤ Y 6 ∧ X 6 ≤ 209 ∧ 291 ≤ X 11 ∧ X 5 ≤ 150 ∧ 148 ≤ Y 5 := by
  have h0050 : 74 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 90) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0048, h0004, h0005]
    · linarith only [h0008, h0048, h0004, h0005]
    · norm_num
  have h0052 : 74 ≤ Y 1 := by
    linarith only [h0050, h0010]
  have h0053 : 84 < (Y 3 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 3 - X 4)) (b := 80) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0019, h0014]
    · linarith only [h0016, h0017, h0049, h0013]
    · linarith only [h0016, h0017, h0049, h0013]
    · norm_num
  have h0055 : 84 ≤ Y 3 := by
    linarith only [h0053, h0018]
  have h0056 : 84 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 80) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0049, h0013, h0024, h0025]
    · linarith only [h0049, h0013, h0024, h0025]
    · norm_num
  have h0057 : 168 ≤ Y 6 := by
    linarith only [h0056, h0055]
  have h0058 : 91 < (X 11 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 6)) (b := 72) (dp 6 11 (by decide))
    · linarith only [h0025, h0044]
    · linarith only [h0057, h0027, h0046, h0047]
    · linarith only [h0057, h0027, h0046, h0047]
    · norm_num
  have h0059 : X 6 ≤ 209 := by
    linarith only [h0058, h0045]
  have h0060 : 291 ≤ X 11 := by
    linarith only [h0058, h0024]
  have h0061 : 59 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 100) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0022, h0023, h0057, h0027]
    · linarith only [h0022, h0023, h0057, h0027]
    · norm_num
  have h0062 : X 5 ≤ 150 := by
    linarith only [h0061, h0059]
  have h0063 : 74 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 90) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0005, h0020, h0062]
    · linarith only [h0004, h0005, h0020, h0062]
    · norm_num
  have h0064 : 148 ≤ Y 5 := by
    linarith only [h0063, h0052]
  exact ⟨h0057, h0059, h0060, h0062, h0064⟩

private theorem cut_213011213lr_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 100 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0057 : 168 ≤ Y 6)
    (h0059 : X 6 ≤ 209)
    (h0060 : 291 ≤ X 11)
    (h0062 : X 5 ≤ 150)
    (h0064 : 148 ≤ Y 5)
    : False := by
  have h0065 : 41 < (Y 6 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 6 - X 5)) (b := 109) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0023, h0057]
    · linarith only [h0020, h0062, h0024, h0059]
    · linarith only [h0020, h0062, h0024, h0059]
    · norm_num
  have h0067 : 189 ≤ Y 6 := by
    linarith only [h0065, h0064]
  have h0068 : False := by
    apply box_conflict (a := 100) (b := 51) (dp 6 11 (by decide))
    · linarith only [h0024, h0059, h0067, h0027, h0060, h0045, h0046, h0047]
    · linarith only [h0024, h0059, h0067, h0027, h0060, h0045, h0046, h0047]
    · linarith only [h0024, h0059, h0067, h0027, h0060, h0045, h0046, h0047]
    · linarith only [h0024, h0059, h0067, h0027, h0060, h0045, h0046, h0047]
    · norm_num
  exact h0068

private theorem case_213011213lr (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : x 2 ≤ ((15 : ℝ) / 2))
    (outside1 : 11 ≤ x 3)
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
  have h0013 : X 3 ≤ 240 := by
    dsimp only [X]
    linarith only [p3.2.1]
  have h0014 : 60 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 100 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0016 : 260 ≤ X 4 := by
    dsimp only [X]
    linarith only [p4.1]
  have h0017 : X 4 ≤ 300 := by
    dsimp only [X]
    linarith only [p4.2.1]
  have h0018 : 0 ≤ Y 4 := by
    dsimp only [Y]
    linarith only [p4.2.2.1]
  have h0019 : Y 4 ≤ 40 := by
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
  have h0049 : 220 ≤ X 3 := by
    dsimp only [X]
    linarith only [outside1]
  obtain ⟨h0057, h0059, h0060, h0062, h0064⟩ :=
    cut_213011213lr_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0013 h0014 h0015 h0016 h0017
      h0018 h0019 h0020 h0021 h0022 h0023 h0024 h0025 h0026 h0027 h0044 h0045
      h0046 h0047 h0048 h0049
  have h0068 :=
    cut_213011213lr_02 X Y dp
      h0020 h0023 h0024 h0027 h0045 h0046 h0047 h0057 h0059 h0060 h0062 h0064
  exact h0068

private theorem cut_213011213r_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_213011213r_02 (X Y : Fin 12 → ℝ)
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

private theorem case_213011213r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_213011213r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0024
      h0025 h0026 h0027 h0044 h0045 h0046 h0047 h0048
  have h0072 :=
    cut_213011213r_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0020 h0022 h0027 h0063
      h0064
  exact h0072

/-- Closed corner boxes for `213 / 011 / 213` force a six-point strip. -/
theorem grid_pattern_213011213 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · rcases le_total (x 3) (11 : ℝ) with h1 | h1
    · exact (case_213011213ll x y fit sep h0 h1).elim
    · exact (case_213011213lr x y fit sep h0 h1).elim
  · exact (case_213011213r x y fit sep h0).elim

private theorem cut_213013211_01 (X Y : Fin 12 → ℝ)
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
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0028 : 260 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 140)
    : X 3 ≤ 216 ∧ 284 ≤ X 7 ∧ Y 2 ≤ 36 ∧ 64 ≤ Y 1 ∧ Y 3 ≤ 81 ∧ 119 ≤ Y 7 ∧ X 2 ≤ 133 := by
  have h0048 : 84 < (X 7 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 3)) (b := 80) (dp 3 7 (by decide))
    · linarith only [h0013, h0028]
    · linarith only [h0014, h0015, h0030, h0031]
    · linarith only [h0014, h0015, h0030, h0031]
    · norm_num
  have h0049 : X 3 ≤ 216 := by
    linarith only [h0048, h0029]
  have h0050 : 284 ≤ X 7 := by
    linarith only [h0048, h0012]
  have h0051 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0052 : X 2 ≤ 157 := by
    linarith only [h0051, h0049]
  have h0053 : 64 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 97) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0052, h0004, h0005]
    · linarith only [h0008, h0052, h0004, h0005]
    · norm_num
  have h0054 : Y 2 ≤ 36 := by
    linarith only [h0053, h0007]
  have h0055 : 64 ≤ Y 1 := by
    linarith only [h0053, h0010]
  have h0056 : 59 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0030]
    · linarith only [h0012, h0049, h0050, h0029]
    · linarith only [h0012, h0049, h0050, h0029]
    · norm_num
  have h0057 : Y 3 ≤ 81 := by
    linarith only [h0056, h0031]
  have h0058 : 119 ≤ Y 7 := by
    linarith only [h0056, h0014]
  have h0059 : 83 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 81) (dp 2 3 (by decide))
    · linarith only [h0052, h0012]
    · linarith only [h0010, h0054, h0014, h0057]
    · linarith only [h0010, h0054, h0014, h0057]
    · norm_num
  have h0060 : X 2 ≤ 133 := by
    linarith only [h0059, h0049]
  exact ⟨h0049, h0050, h0054, h0055, h0057, h0058, h0060⟩

private theorem cut_213013211_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 240)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 140)
    (h0050 : 284 ≤ X 7)
    (h0054 : Y 2 ≤ 36)
    (h0055 : 64 ≤ Y 1)
    (h0058 : 119 ≤ Y 7)
    (h0060 : X 2 ≤ 133)
    : 90 ≤ Y 1 ∧ X 1 ≤ 74 ∧ X 6 ≤ 217 ∧ 153 ≤ Y 5 ∧ 106 < (X 6 - X 5) ∧ X 5 ≤ 111 := by
  have h0061 : 90 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 73) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0054, h0055]
    · linarith only [h0008, h0060, h0004, h0005]
    · linarith only [h0008, h0060, h0004, h0005]
    · norm_num
  have h0062 : Y 2 ≤ 10 := by
    linarith only [h0061, h0007]
  have h0063 : 90 ≤ Y 1 := by
    linarith only [h0061, h0010]
  have h0064 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0063, h0007, h0010, h0062]
    · linarith only [h0063, h0007, h0010, h0062]
    · norm_num
  have h0065 : X 1 ≤ 74 := by
    linarith only [h0064, h0060]
  have h0071 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0025, h0050]
    · linarith only [h0026, h0027, h0058, h0031]
    · linarith only [h0026, h0027, h0058, h0031]
    · norm_num
  have h0072 : X 6 ≤ 217 := by
    linarith only [h0071, h0029]
  have h0073 : 59 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 100) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0022, h0023, h0026, h0027]
    · linarith only [h0022, h0023, h0026, h0027]
    · norm_num
  have h0074 : X 5 ≤ 158 := by
    linarith only [h0073, h0072]
  have h0075 : 63 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 98) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0065, h0020, h0074]
    · linarith only [h0004, h0065, h0020, h0074]
    · norm_num
  have h0076 : 153 ≤ Y 5 := by
    linarith only [h0075, h0063]
  have h0077 : 106 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 47) (dp 5 6 (by decide))
    · linarith only [h0074, h0024]
    · linarith only [h0076, h0023, h0026, h0027]
    · linarith only [h0076, h0023, h0026, h0027]
    · norm_num
  have h0078 : X 5 ≤ 111 := by
    linarith only [h0077, h0072]
  exact ⟨h0063, h0065, h0072, h0076, h0077, h0078⟩

private theorem cut_213013211_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0014 : 60 ≤ Y 3)
    (h0020 : 100 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0049 : X 3 ≤ 216)
    (h0057 : Y 3 ≤ 81)
    (h0063 : 90 ≤ Y 1)
    (h0065 : X 1 ≤ 74)
    (h0072 : X 6 ≤ 217)
    (h0076 : 153 ≤ Y 5)
    (h0077 : 106 < (X 6 - X 5))
    (h0078 : X 5 ≤ 111)
    : False := by
  have h0079 : 206 ≤ X 6 := by
    linarith only [h0077, h0020]
  have h0080 : 104 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 51) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0076]
    · linarith only [h0004, h0065, h0020, h0078]
    · linarith only [h0004, h0065, h0020, h0078]
    · norm_num
  have h0082 : 194 ≤ Y 5 := by
    linarith only [h0080, h0063]
  have h0088 : 107 < (X 5 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 8)) (b := 46) (dp 8 5 (by decide))
    · linarith only [h0033, h0020]
    · linarith only [h0034, h0035, h0082, h0023]
    · linarith only [h0034, h0035, h0082, h0023]
    · norm_num
  have h0090 : 107 ≤ X 5 := by
    linarith only [h0088, h0032]
  have h0091 : 38 < (Y 5 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 5 - X 6)) (b := 110) (by simpa only [add_comm] using dp 6 5 (by decide : (6 : Fin 12) ≠ 5))
    · linarith only [h0027, h0082]
    · linarith only [h0079, h0072, h0090, h0078]
    · linarith only [h0079, h0072, h0090, h0078]
    · norm_num
  have h0092 : Y 6 ≤ 162 := by
    linarith only [h0091, h0023]
  have h0094 : False := by
    apply box_conflict (a := 17) (b := 102) (dp 3 6 (by decide))
    · linarith only [h0012, h0049, h0014, h0057, h0079, h0072, h0026, h0092]
    · linarith only [h0012, h0049, h0014, h0057, h0079, h0072, h0026, h0092]
    · linarith only [h0012, h0049, h0014, h0057, h0079, h0072, h0026, h0092]
    · linarith only [h0012, h0049, h0014, h0057, h0079, h0072, h0026, h0092]
    · norm_num
  exact h0094

private theorem case_213013211 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 3, 2, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p6 : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 12 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((12 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (13 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 7 := by
    have h := fit 7
    change ((13 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((7 : ℕ) : ℝ) at h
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
  have h0025 : X 6 ≤ 240 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 160 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0028 : 260 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 300 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 100 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 140 := by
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
  obtain ⟨h0049, h0050, h0054, h0055, h0057, h0058, h0060⟩ :=
    cut_213013211_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0028 h0029 h0030 h0031
  obtain ⟨h0063, h0065, h0072, h0076, h0077, h0078⟩ :=
    cut_213013211_02 X Y dp
      h0004 h0005 h0007 h0008 h0010 h0020 h0021 h0022 h0023 h0024 h0025 h0026
      h0027 h0029 h0031 h0050 h0054 h0055 h0058 h0060
  have h0094 :=
    cut_213013211_03 X Y dp
      h0004 h0007 h0012 h0014 h0020 h0023 h0026 h0027 h0032 h0033 h0034 h0035
      h0049 h0057 h0063 h0065 h0072 h0076 h0077 h0078
  exact h0094

/-- Closed corner boxes for `213 / 013 / 211` force a six-point strip. -/
theorem grid_pattern_213013211 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 3, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_213013211 x y fit sep).elim

private theorem cut_213103311_01 (X Y : Fin 12 → ℝ)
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
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0028 : 260 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 140)
    : X 3 ≤ 216 ∧ 284 ≤ X 7 ∧ Y 2 ≤ 36 ∧ 64 ≤ Y 1 ∧ Y 3 ≤ 81 ∧ 119 ≤ Y 7 ∧ X 2 ≤ 133 := by
  have h0048 : 84 < (X 7 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 3)) (b := 80) (dp 3 7 (by decide))
    · linarith only [h0013, h0028]
    · linarith only [h0014, h0015, h0030, h0031]
    · linarith only [h0014, h0015, h0030, h0031]
    · norm_num
  have h0049 : X 3 ≤ 216 := by
    linarith only [h0048, h0029]
  have h0050 : 284 ≤ X 7 := by
    linarith only [h0048, h0012]
  have h0051 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0052 : X 2 ≤ 157 := by
    linarith only [h0051, h0049]
  have h0053 : 64 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 97) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0052, h0004, h0005]
    · linarith only [h0008, h0052, h0004, h0005]
    · norm_num
  have h0054 : Y 2 ≤ 36 := by
    linarith only [h0053, h0007]
  have h0055 : 64 ≤ Y 1 := by
    linarith only [h0053, h0010]
  have h0056 : 59 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0030]
    · linarith only [h0012, h0049, h0050, h0029]
    · linarith only [h0012, h0049, h0050, h0029]
    · norm_num
  have h0057 : Y 3 ≤ 81 := by
    linarith only [h0056, h0031]
  have h0058 : 119 ≤ Y 7 := by
    linarith only [h0056, h0014]
  have h0059 : 83 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 81) (dp 2 3 (by decide))
    · linarith only [h0052, h0012]
    · linarith only [h0010, h0054, h0014, h0057]
    · linarith only [h0010, h0054, h0014, h0057]
    · norm_num
  have h0060 : X 2 ≤ 133 := by
    linarith only [h0059, h0049]
  exact ⟨h0049, h0050, h0054, h0055, h0057, h0058, h0060⟩

private theorem cut_213103311_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 100 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0054 : Y 2 ≤ 36)
    (h0055 : 64 ≤ Y 1)
    (h0060 : X 2 ≤ 133)
    : Y 2 ≤ 10 ∧ 90 ≤ Y 1 ∧ 149 ≤ Y 5 ∧ X 5 ≤ 28 ∧ 72 ≤ X 9 ∧ X 1 ≤ 74 ∧ 119 ≤ X 2 ∧ 131 ≤ X 10 := by
  have h0061 : 90 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 73) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0054, h0055]
    · linarith only [h0008, h0060, h0004, h0005]
    · linarith only [h0008, h0060, h0004, h0005]
    · norm_num
  have h0062 : Y 2 ≤ 10 := by
    linarith only [h0061, h0007]
  have h0063 : 90 ≤ Y 1 := by
    linarith only [h0061, h0010]
  have h0064 : 59 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 100) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0005, h0020, h0021]
    · linarith only [h0004, h0005, h0020, h0021]
    · norm_num
  have h0065 : 149 ≤ Y 5 := by
    linarith only [h0064, h0063]
  have h0066 : 72 < (X 9 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 5)) (b := 91) (dp 5 9 (by decide))
    · linarith only [h0021, h0036]
    · linarith only [h0065, h0023, h0038, h0039]
    · linarith only [h0065, h0023, h0038, h0039]
    · norm_num
  have h0067 : X 5 ≤ 28 := by
    linarith only [h0066, h0037]
  have h0068 : 72 ≤ X 9 := by
    linarith only [h0066, h0020]
  have h0069 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0063, h0007, h0010, h0062]
    · linarith only [h0063, h0007, h0010, h0062]
    · norm_num
  have h0070 : X 1 ≤ 74 := by
    linarith only [h0069, h0060]
  have h0071 : 119 ≤ X 2 := by
    linarith only [h0069, h0004]
  have h0072 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0073 : 131 ≤ X 10 := by
    linarith only [h0072, h0068]
  exact ⟨h0062, h0063, h0065, h0067, h0068, h0070, h0071, h0073⟩

private theorem cut_213103311_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 200 ≤ X 11)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0063 : 90 ≤ Y 1)
    (h0065 : 149 ≤ Y 5)
    (h0067 : X 5 ≤ 28)
    (h0068 : 72 ≤ X 9)
    (h0070 : X 1 ≤ 74)
    (h0073 : 131 ≤ X 10)
    : 180 ≤ Y 5 ∧ Y 5 ≤ 181 ∧ 297 ≤ Y 10 ∧ 198 ≤ X 10 ∧ 257 ≤ X 11 := by
  have h0074 : 90 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 74) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0065]
    · linarith only [h0004, h0070, h0020, h0067]
    · linarith only [h0004, h0070, h0020, h0067]
    · norm_num
  have h0075 : 180 ≤ Y 5 := by
    linarith only [h0074, h0063]
  have h0076 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0067, h0068, h0037]
    · linarith only [h0020, h0067, h0068, h0037]
    · norm_num
  have h0077 : Y 5 ≤ 181 := by
    linarith only [h0076, h0039]
  have h0078 : 239 ≤ Y 9 := by
    linarith only [h0076, h0075]
  have h0079 : 99 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 61) (dp 8 9 (by decide))
    · linarith only [h0033, h0068]
    · linarith only [h0034, h0035, h0078, h0039]
    · linarith only [h0034, h0035, h0078, h0039]
    · norm_num
  have h0081 : 99 ≤ X 9 := by
    linarith only [h0079, h0032]
  have h0082 : 58 < (Y 10 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 10 - X 9)) (b := 101) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0039, h0042]
    · linarith only [h0081, h0037, h0073, h0041]
    · linarith only [h0081, h0037, h0073, h0041]
    · norm_num
  have h0083 : 297 ≤ Y 10 := by
    linarith only [h0082, h0078]
  have h0084 : 99 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 61) (dp 9 10 (by decide))
    · linarith only [h0037, h0073]
    · linarith only [h0078, h0039, h0083, h0043]
    · linarith only [h0078, h0039, h0083, h0043]
    · norm_num
  have h0085 : 198 ≤ X 10 := by
    linarith only [h0084, h0081]
  have h0086 : 59 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 100) (dp 10 11 (by decide))
    · linarith only [h0041, h0044]
    · linarith only [h0083, h0043, h0046, h0047]
    · linarith only [h0083, h0043, h0046, h0047]
    · norm_num
  have h0087 : 257 ≤ X 11 := by
    linarith only [h0086, h0085]
  exact ⟨h0075, h0077, h0083, h0085, h0087⟩

private theorem cut_213103311_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0014 : 60 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 240)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 140)
    (h0041 : X 10 ≤ 200)
    (h0043 : Y 10 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0049 : X 3 ≤ 216)
    (h0050 : 284 ≤ X 7)
    (h0057 : Y 3 ≤ 81)
    (h0058 : 119 ≤ Y 7)
    (h0060 : X 2 ≤ 133)
    (h0062 : Y 2 ≤ 10)
    (h0063 : 90 ≤ Y 1)
    (h0067 : X 5 ≤ 28)
    (h0070 : X 1 ≤ 74)
    (h0071 : 119 ≤ X 2)
    (h0075 : 180 ≤ Y 5)
    (h0077 : Y 5 ≤ 181)
    (h0083 : 297 ≤ Y 10)
    (h0085 : 198 ≤ X 10)
    (h0087 : 257 ≤ X 11)
    : False := by
  have h0088 : 56 < (Y 10 - Y 11) := by
    apply directed_gap (s := 20) (v := (X 10 - X 11)) (b := 102) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0083]
    · linarith only [h0087, h0045, h0085, h0041]
    · linarith only [h0087, h0045, h0085, h0041]
    · norm_num
  have h0089 : Y 11 ≤ 244 := by
    linarith only [h0088, h0043]
  have h0090 : 80 < (X 11 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 6)) (b := 84) (dp 6 11 (by decide))
    · linarith only [h0025, h0087]
    · linarith only [h0026, h0027, h0046, h0089]
    · linarith only [h0026, h0027, h0046, h0089]
    · norm_num
  have h0092 : 280 ≤ X 11 := by
    linarith only [h0090, h0024]
  have h0093 : 114 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 20) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0046]
    · linarith only [h0050, h0029, h0092, h0045]
    · linarith only [h0050, h0029, h0092, h0045]
    · norm_num
  have h0094 : Y 7 ≤ 130 := by
    linarith only [h0093, h0089]
  have h0098 : 20080 ≤ 94 * (X 1 - X 0) + 150 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 20) (b := 74) (c := 50) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0070, h0063, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0070, h0063, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0070, h0063, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0070, h0063, h0007])
    linarith only [step]
  have h0109 : 24885 ≤ 118 * (X 2 - X 1) + (-180 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 45) (b := 73) (c := (-100 : ℝ)) (d := (-80 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0070, h0063, h0007, h0071, h0060, h0010, h0062])
      (by linarith only [h0004, h0070, h0063, h0007, h0071, h0060, h0010, h0062])
      (by linarith only [h0004, h0070, h0063, h0007, h0071, h0060, h0010, h0062])
      (by linarith only [h0004, h0070, h0063, h0007, h0071, h0060, h0010, h0062])
    linarith only [step]
  have h0112 : 23248 ≤ (-106 : ℝ) * (X 5 - X 1) + 171 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-74 : ℝ)) (b := (-32 : ℝ)) (c := 80) (d := 91)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0070, h0063, h0007, h0020, h0067, h0075, h0077])
      (by linarith only [h0004, h0070, h0063, h0007, h0020, h0067, h0075, h0077])
      (by linarith only [h0004, h0070, h0063, h0007, h0020, h0067, h0075, h0077])
      (by linarith only [h0004, h0070, h0063, h0007, h0020, h0067, h0075, h0077])
    linarith only [step]
  have h0119 : 24149 ≤ 164 * (X 3 - X 2) + 131 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 67) (b := 97) (c := 50) (d := 81)
      (dp 2 3 (by decide))
      (by linarith only [h0071, h0060, h0010, h0062, h0012, h0049, h0014, h0057])
      (by linarith only [h0071, h0060, h0010, h0062, h0012, h0049, h0014, h0057])
      (by linarith only [h0071, h0060, h0010, h0062, h0012, h0049, h0014, h0057])
      (by linarith only [h0071, h0060, h0010, h0062, h0012, h0049, h0014, h0057])
    linarith only [step]
  have h0131 : 23060 ≤ 168 * (X 7 - X 3) + 108 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 68) (b := 100) (c := 38) (d := 70)
      (dp 3 7 (by decide))
      (by linarith only [h0012, h0049, h0014, h0057, h0050, h0029, h0058, h0094])
      (by linarith only [h0012, h0049, h0014, h0057, h0050, h0029, h0058, h0094])
      (by linarith only [h0012, h0049, h0014, h0057, h0050, h0029, h0058, h0094])
      (by linarith only [h0012, h0049, h0014, h0057, h0050, h0029, h0058, h0094])
    linarith only [step]
  have h0164 : False := by
    have contradiction : (1 : ℝ) ≤ 0 := by
      linear_combination (((657352824973010360650924817496721193947404 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0000
        + (((3146901821666504811134023498841135211271012 : ℝ) / 2477144439193755808689433572366100747177858977) : ℝ) * h0002
        + (((55849797479280677515531514553776023668462508 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0010
        + (((3746782307366420792893378374060680792154016 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0057
        + (((70116870388687240760060202119942855110657796 : ℝ) / 2477144439193755808689433572366100747177858977) : ℝ) * h0020
        + (((37704354831652572861541806800346629634976362 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0077
        + (((24029642955381971065372898452706151737480496 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0029
        + (((15447627614174124256311149005311097545523176 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0094
        + (((6993115154426709002074878510377302346486 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0098
        + (((610923125971716332234349454014177276559549 : ℝ) / 2477144439193755808689433572366100747177858977) : ℝ) * h0109
        + (((661479909327238120377926435093800519911866 : ℝ) / 2477144439193755808689433572366100747177858977) : ℝ) * h0112
        + (((146522213137234332682981277197903718128928 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0119
        + (((143033589020130780151029157456584236532622 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0131
        + (((456899714455886237521254773377720 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0001
        + (((2174485760200328169171349155352312 : ℝ) / 2477144439193755808689433572366100747177858977) : ℝ) * h0003
        + (((2426954505007917713803664261659934 : ℝ) / 2477144439193755808689433572366100747177858977) : ℝ) * h0004
        + (((185586577169607782939397689430522 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0063
        + (((1143235523626447192304289314594206 : ℝ) / 2477144439193755808689433572366100747177858977) : ℝ) * h0060
        + (((875540505363968992249941964336304 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0012
        + (((562847467733980066446391262787624 : ℝ) / 825714813064585269563144524122033582392619659) : ℝ) * h0014
    linarith only [contradiction]
  exact h0164

private theorem case_213103311 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 3, 3, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 12 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((12 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (13 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 7 := by
    have h := fit 7
    change ((13 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((7 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
    have h := fit 9
    change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (5 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((5 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0024 : 200 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 240 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 160 ≤ Y 6 := by
    dsimp only [Y]
    linarith only [p6.2.2.1]
  have h0027 : Y 6 ≤ 200 := by
    dsimp only [Y]
    linarith only [p6.2.2.2]
  have h0028 : 260 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 300 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 100 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 140 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
  have h0032 : 0 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 40 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 260 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 300 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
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
  have h0041 : X 10 ≤ 200 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 300 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0044 : 200 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 300 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 200 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 300 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  obtain ⟨h0049, h0050, h0054, h0055, h0057, h0058, h0060⟩ :=
    cut_213103311_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0028 h0029 h0030 h0031
  obtain ⟨h0062, h0063, h0065, h0067, h0068, h0070, h0071, h0073⟩ :=
    cut_213103311_02 X Y dp
      h0004 h0005 h0007 h0008 h0010 h0020 h0021 h0022 h0023 h0036 h0037 h0038
      h0039 h0040 h0042 h0043 h0054 h0055 h0060
  obtain ⟨h0075, h0077, h0083, h0085, h0087⟩ :=
    cut_213103311_03 X Y dp
      h0004 h0007 h0020 h0023 h0032 h0033 h0034 h0035 h0037 h0038 h0039 h0041
      h0042 h0043 h0044 h0046 h0047 h0063 h0065 h0067 h0068 h0070 h0073
  have h0164 :=
    cut_213103311_04 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0007 h0010 h0012 h0014 h0020 h0024 h0025
      h0026 h0027 h0029 h0031 h0041 h0043 h0045 h0046 h0047 h0049 h0050 h0057
      h0058 h0060 h0062 h0063 h0067 h0070 h0071 h0075 h0077 h0083 h0085 h0087
  exact h0164

/-- Closed corner boxes for `213 / 103 / 311` force a six-point strip. -/
theorem grid_pattern_213103311 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 3, 3, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_213103311 x y fit sep).elim

private theorem cut_213111121l_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : Y 2 ≤ 26 ∧ 74 ≤ Y 1 ∧ X 1 ≤ 91 ∧ 119 ≤ X 2 ∧ X 8 ≤ 81 ∧ Y 6 ≤ 181 ∧ 72 < (Y 5 - Y 1) := by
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
  have h0054 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0051, h0007, h0010, h0050]
    · linarith only [h0051, h0007, h0010, h0050]
    · norm_num
  have h0055 : X 1 ≤ 91 := by
    linarith only [h0054, h0048]
  have h0056 : 119 ≤ X 2 := by
    linarith only [h0054, h0004]
  have h0059 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0060 : X 8 ≤ 81 := by
    linarith only [h0059, h0037]
  have h0061 : 59 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0025, h0036, h0037]
    · linarith only [h0024, h0025, h0036, h0037]
    · norm_num
  have h0062 : Y 6 ≤ 181 := by
    linarith only [h0061, h0039]
  have h0065 : 72 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 91) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0053]
    · linarith only [h0004, h0055, h0020, h0021]
    · linarith only [h0004, h0055, h0020, h0021]
    · norm_num
  exact ⟨h0050, h0051, h0055, h0056, h0060, h0062, h0065⟩

private theorem cut_213111121l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0026 : 100 ≤ Y 6)
    (h0032 : 0 ≤ X 8)
    (h0034 : 200 ≤ Y 8)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0050 : Y 2 ≤ 26)
    (h0051 : 74 ≤ Y 1)
    (h0055 : X 1 ≤ 91)
    (h0056 : 119 ≤ X 2)
    (h0060 : X 8 ≤ 81)
    (h0062 : Y 6 ≤ 181)
    (h0065 : 72 < (Y 5 - Y 1))
    : 146 ≤ Y 5 ∧ X 5 ≤ 71 ∧ 229 ≤ Y 8 ∧ Y 0 ≤ 28 ∧ X 0 ≤ 32 ∧ 106 ≤ X 6 ∧ 20748 ≤ 119 * (X 1 - X 0) + 146 * (Y 1 - Y 0) ∧ 20920 ≤ 118 * (X 2 - X 1) + (-148 : ℝ) * (Y 2 - Y 1) := by
  have h0066 : 146 ≤ Y 5 := by
    linarith only [h0065, h0051]
  have h0067 : 69 < (X 9 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 5)) (b := 94) (dp 5 9 (by decide))
    · linarith only [h0021, h0036]
    · linarith only [h0066, h0023, h0038, h0039]
    · linarith only [h0066, h0023, h0038, h0039]
    · norm_num
  have h0068 : X 5 ≤ 71 := by
    linarith only [h0067, h0037]
  have h0069 : 83 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0068, h0032, h0060]
    · linarith only [h0020, h0068, h0032, h0060]
    · norm_num
  have h0070 : 229 ≤ Y 8 := by
    linarith only [h0069, h0066]
  have h0071 : 72 < (Y 1 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 1 - X 0)) (b := 91) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0051]
    · linarith only [h0000, h0001, h0004, h0055]
    · linarith only [h0000, h0001, h0004, h0055]
    · norm_num
  have h0072 : Y 0 ≤ 28 := by
    linarith only [h0071, h0007]
  have h0073 : 59 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 100) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0072, h0051, h0007]
    · linarith only [h0002, h0072, h0051, h0007]
    · norm_num
  have h0074 : X 0 ≤ 32 := by
    linarith only [h0073, h0055]
  have h0075 : 46 < (X 6 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 1)) (b := 107) (dp 1 6 (by decide))
    · linarith only [h0055, h0024]
    · linarith only [h0051, h0007, h0026, h0062]
    · linarith only [h0051, h0007, h0026, h0062]
    · norm_num
  have h0076 : 106 ≤ X 6 := by
    linarith only [h0075, h0004]
  have h0077 : 20748 ≤ 119 * (X 1 - X 0) + 146 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 28) (b := 91) (c := 46) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0051, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0051, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0051, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0051, h0007])
    linarith only [step]
  have h0088 : 20920 ≤ 118 * (X 2 - X 1) + (-148 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 90) (c := (-100 : ℝ)) (d := (-48 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0055, h0051, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0051, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0051, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0051, h0007, h0056, h0048, h0010, h0050])
    linarith only [step]
  exact ⟨h0066, h0068, h0070, h0072, h0074, h0076, h0077, h0088⟩

private theorem cut_213111121l_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0032 : 0 ≤ X 8)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0051 : 74 ≤ Y 1)
    (h0055 : X 1 ≤ 91)
    (h0060 : X 8 ≤ 81)
    (h0062 : Y 6 ≤ 181)
    (h0066 : 146 ≤ Y 5)
    (h0068 : X 5 ≤ 71)
    (h0070 : 229 ≤ Y 8)
    (h0076 : 106 ≤ X 6)
    (h0077 : 20748 ≤ 119 * (X 1 - X 0) + 146 * (Y 1 - Y 0))
    (h0088 : 20920 ≤ 118 * (X 2 - X 1) + (-148 : ℝ) * (Y 2 - Y 1))
    : 81 ≤ Y 1 ∧ X 5 ≤ 55 ∧ 153 ≤ Y 5 ∧ 112 ≤ X 6 ∧ 103 ≤ Y 6 ∧ 83 < (Y 8 - Y 5) := by
  have h0091 : 18395 ≤ (-80 : ℝ) * (X 5 - X 1) + 172 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-91 : ℝ)) (b := 11) (c := 46) (d := 126)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0055, h0051, h0007, h0020, h0068, h0066, h0023])
      (by linarith only [h0004, h0055, h0051, h0007, h0020, h0068, h0066, h0023])
      (by linarith only [h0004, h0055, h0051, h0007, h0020, h0068, h0066, h0023])
      (by linarith only [h0004, h0055, h0051, h0007, h0020, h0068, h0066, h0023])
    linarith only [step]
  have h0092 : 15700 ≤ 155 * (X 6 - X 1) + 107 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 15) (b := 140) (c := 0) (d := 107)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0055, h0051, h0007, h0076, h0025, h0026, h0062])
      (by linarith only [h0004, h0055, h0051, h0007, h0076, h0025, h0026, h0062])
      (by linarith only [h0004, h0055, h0051, h0007, h0076, h0025, h0026, h0062])
      (by linarith only [h0004, h0055, h0051, h0007, h0076, h0025, h0026, h0062])
    linarith only [step]
  have h0107 : 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 100) (c := (-100 : ℝ)) (d := (-20 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0109 : 13600 ≤ (-134 : ℝ) * (X 6 - X 3) + 121 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-134 : ℝ)) (b := 0) (c := 0) (d := 121)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0076, h0025, h0026, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0076, h0025, h0026, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0076, h0025, h0026, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0076, h0025, h0026, h0062])
    linarith only [step]
  have h0125 : 17660 ≤ 169 * (X 9 - X 5) + 94 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := 29) (b := 140) (c := 0) (d := 94)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0068, h0066, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0068, h0066, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0068, h0066, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0068, h0066, h0023, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0130 : 12860 ≤ (-66 : ℝ) * (X 9 - X 6) + 159 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 34) (c := 19) (d := 140)
      (dp 6 9 (by decide))
      (by linarith only [h0076, h0025, h0026, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0076, h0025, h0026, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0076, h0025, h0026, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0076, h0025, h0026, h0062, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0140 : 17600 ≤ 120 * (X 10 - X 9) + 120 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0143 : 81 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0077, h0088]
  have h0144 : X 5 ≤ 55 := by
    linarith only [h0000, h0002, h0048, h0010, h0037, h0041, h0043, h0077, h0088, h0091, h0125, h0140]
  have h0145 : 153 ≤ Y 5 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0077, h0088, h0091]
  have h0146 : 112 ≤ X 6 := by
    linarith only [h0000, h0002, h0004, h0036, h0039, h0077, h0092, h0130]
  have h0147 : 103 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0013, h0017, h0018, h0077, h0092, h0107, h0109]
  have h0148 : 83 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0070]
    · linarith only [h0020, h0144, h0032, h0060]
    · linarith only [h0020, h0144, h0032, h0060]
    · norm_num
  exact ⟨h0143, h0144, h0145, h0146, h0147, h0148⟩

private theorem cut_213111121l_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0025 : X 6 ≤ 200)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0050 : Y 2 ≤ 26)
    (h0055 : X 1 ≤ 91)
    (h0056 : 119 ≤ X 2)
    (h0062 : Y 6 ≤ 181)
    (h0072 : Y 0 ≤ 28)
    (h0074 : X 0 ≤ 32)
    (h0143 : 81 ≤ Y 1)
    (h0144 : X 5 ≤ 55)
    (h0145 : 153 ≤ Y 5)
    (h0146 : 112 ≤ X 6)
    (h0147 : 103 ≤ Y 6)
    (h0148 : 83 < (Y 8 - Y 5))
    : 236 ≤ Y 8 ∧ 21448 ≤ 119 * (X 1 - X 0) + 153 * (Y 1 - Y 0) ∧ 21620 ≤ 118 * (X 2 - X 1) + (-155 : ℝ) * (Y 2 - Y 1) ∧ 20362 ≤ (-96 : ℝ) * (X 5 - X 1) + 172 * (Y 5 - Y 1) ∧ 17820 ≤ 168 * (X 6 - X 1) + 103 * (Y 6 - Y 1) ∧ 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3) ∧ 13963 ≤ (-121 : ℝ) * (X 6 - X 3) + 124 * (Y 6 - Y 3) ∧ 19900 ≤ 185 * (X 9 - X 5) + 87 * (Y 9 - Y 5) ∧ 14103 ≤ (-79 : ℝ) * (X 9 - X 6) + 156 * (Y 9 - Y 6) ∧ 17600 ≤ 120 * (X 10 - X 9) + 120 * (Y 10 - Y 9) ∧ 82 ≤ Y 1 := by
  have h0149 : 236 ≤ Y 8 := by
    linarith only [h0148, h0145]
  have h0150 : 59 < (X 6 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 1)) (b := 100) (dp 1 6 (by decide))
    · linarith only [h0055, h0146]
    · linarith only [h0143, h0007, h0147, h0062]
    · linarith only [h0143, h0007, h0147, h0062]
    · norm_num
  have h0151 : 119 ≤ X 6 := by
    linarith only [h0150, h0004]
  have h0152 : 21448 ≤ 119 * (X 1 - X 0) + 153 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 28) (b := 91) (c := 53) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0143, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0143, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0143, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0143, h0007])
    linarith only [step]
  have h0163 : 21620 ≤ 118 * (X 2 - X 1) + (-155 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 90) (c := (-100 : ℝ)) (d := (-55 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0055, h0143, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0143, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0143, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0143, h0007, h0056, h0048, h0010, h0050])
    linarith only [step]
  have h0166 : 20362 ≤ (-96 : ℝ) * (X 5 - X 1) + 172 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-91 : ℝ)) (b := (-5 : ℝ)) (c := 53) (d := 119)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0055, h0143, h0007, h0020, h0144, h0145, h0023])
      (by linarith only [h0004, h0055, h0143, h0007, h0020, h0144, h0145, h0023])
      (by linarith only [h0004, h0055, h0143, h0007, h0020, h0144, h0145, h0023])
      (by linarith only [h0004, h0055, h0143, h0007, h0020, h0144, h0145, h0023])
    linarith only [step]
  have h0167 : 17820 ≤ 168 * (X 6 - X 1) + 103 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 140) (c := 3) (d := 100)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0055, h0143, h0007, h0151, h0025, h0147, h0062])
      (by linarith only [h0004, h0055, h0143, h0007, h0151, h0025, h0147, h0062])
      (by linarith only [h0004, h0055, h0143, h0007, h0151, h0025, h0147, h0062])
      (by linarith only [h0004, h0055, h0143, h0007, h0151, h0025, h0147, h0062])
    linarith only [step]
  have h0182 : 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 100) (c := (-100 : ℝ)) (d := (-20 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0184 : 13963 ≤ (-121 : ℝ) * (X 6 - X 3) + 124 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-121 : ℝ)) (b := 0) (c := 3) (d := 121)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0151, h0025, h0147, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0151, h0025, h0147, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0151, h0025, h0147, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0151, h0025, h0147, h0062])
    linarith only [step]
  have h0200 : 19900 ≤ 185 * (X 9 - X 5) + 87 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := 45) (b := 140) (c := 0) (d := 87)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0144, h0145, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0144, h0145, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0144, h0145, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0144, h0145, h0023, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0205 : 14103 ≤ (-79 : ℝ) * (X 9 - X 6) + 156 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 21) (c := 19) (d := 137)
      (dp 6 9 (by decide))
      (by linarith only [h0151, h0025, h0147, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0151, h0025, h0147, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0151, h0025, h0147, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0151, h0025, h0147, h0062, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0215 : 17600 ≤ 120 * (X 10 - X 9) + 120 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0218 : 82 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0152, h0163]
  exact ⟨h0149, h0152, h0163, h0166, h0167, h0182, h0184, h0200, h0205, h0215, h0218⟩

private theorem cut_213111121l_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0025 : X 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0039 : Y 9 ≤ 240)
    (h0041 : X 10 ≤ 200)
    (h0043 : Y 10 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0050 : Y 2 ≤ 26)
    (h0055 : X 1 ≤ 91)
    (h0056 : 119 ≤ X 2)
    (h0060 : X 8 ≤ 81)
    (h0062 : Y 6 ≤ 181)
    (h0072 : Y 0 ≤ 28)
    (h0074 : X 0 ≤ 32)
    (h0149 : 236 ≤ Y 8)
    (h0152 : 21448 ≤ 119 * (X 1 - X 0) + 153 * (Y 1 - Y 0))
    (h0163 : 21620 ≤ 118 * (X 2 - X 1) + (-155 : ℝ) * (Y 2 - Y 1))
    (h0166 : 20362 ≤ (-96 : ℝ) * (X 5 - X 1) + 172 * (Y 5 - Y 1))
    (h0167 : 17820 ≤ 168 * (X 6 - X 1) + 103 * (Y 6 - Y 1))
    (h0182 : 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3))
    (h0184 : 13963 ≤ (-121 : ℝ) * (X 6 - X 3) + 124 * (Y 6 - Y 3))
    (h0200 : 19900 ≤ 185 * (X 9 - X 5) + 87 * (Y 9 - Y 5))
    (h0205 : 14103 ≤ (-79 : ℝ) * (X 9 - X 6) + 156 * (Y 9 - Y 6))
    (h0215 : 17600 ≤ 120 * (X 10 - X 9) + 120 * (Y 10 - Y 9))
    (h0218 : 82 ≤ Y 1)
    : X 5 ≤ 46 ∧ 158 ≤ Y 5 ∧ 124 ≤ X 6 ∧ 114 ≤ Y 6 ∧ 241 ≤ Y 8 ∧ 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0) ∧ 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1) ∧ 21718 ≤ (-105 : ℝ) * (X 5 - X 1) + 176 * (Y 5 - Y 1) ∧ 19606 ≤ 173 * (X 6 - X 1) + 113 * (Y 6 - Y 1) ∧ 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2) ∧ 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3) ∧ 15294 ≤ (-116 : ℝ) * (X 6 - X 3) + 135 * (Y 6 - Y 3) := by
  have h0219 : X 5 ≤ 46 := by
    linarith only [h0000, h0002, h0048, h0010, h0037, h0041, h0043, h0152, h0163, h0166, h0200, h0215]
  have h0220 : 158 ≤ Y 5 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0152, h0163, h0166]
  have h0221 : 124 ≤ X 6 := by
    linarith only [h0000, h0002, h0004, h0036, h0039, h0152, h0167, h0205]
  have h0222 : 114 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0152, h0167, h0182, h0184]
  have h0223 : 83 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0149]
    · linarith only [h0020, h0219, h0032, h0060]
    · linarith only [h0020, h0219, h0032, h0060]
    · norm_num
  have h0224 : 241 ≤ Y 8 := by
    linarith only [h0223, h0220]
  have h0227 : 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 28) (b := 91) (c := 54) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
    linarith only [step]
  have h0238 : 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 90) (c := (-100 : ℝ)) (d := (-56 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
    linarith only [step]
  have h0241 : 21718 ≤ (-105 : ℝ) * (X 5 - X 1) + 176 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-91 : ℝ)) (b := (-14 : ℝ)) (c := 58) (d := 118)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0219, h0220, h0023])
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0219, h0220, h0023])
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0219, h0220, h0023])
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0219, h0220, h0023])
    linarith only [step]
  have h0242 : 19606 ≤ 173 * (X 6 - X 1) + 113 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 33) (b := 140) (c := 14) (d := 99)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0055, h0218, h0007, h0221, h0025, h0222, h0062])
      (by linarith only [h0004, h0055, h0218, h0007, h0221, h0025, h0222, h0062])
      (by linarith only [h0004, h0055, h0218, h0007, h0221, h0025, h0222, h0062])
      (by linarith only [h0004, h0055, h0218, h0007, h0221, h0025, h0222, h0062])
    linarith only [step]
  have h0248 : 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 50) (b := 121) (c := 34) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
    linarith only [step]
  have h0257 : 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 100) (c := (-100 : ℝ)) (d := (-20 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0259 : 15294 ≤ (-116 : ℝ) * (X 6 - X 3) + 135 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-116 : ℝ)) (b := 0) (c := 14) (d := 121)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0221, h0025, h0222, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0221, h0025, h0222, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0221, h0025, h0222, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0221, h0025, h0222, h0062])
    linarith only [step]
  exact ⟨h0219, h0220, h0221, h0222, h0224, h0227, h0238, h0241, h0242, h0248, h0257, h0259⟩

private theorem cut_213111121l_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0014 : 60 ≤ Y 3)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0025 : X 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0050 : Y 2 ≤ 26)
    (h0055 : X 1 ≤ 91)
    (h0056 : 119 ≤ X 2)
    (h0060 : X 8 ≤ 81)
    (h0062 : Y 6 ≤ 181)
    (h0072 : Y 0 ≤ 28)
    (h0074 : X 0 ≤ 32)
    (h0218 : 82 ≤ Y 1)
    (h0219 : X 5 ≤ 46)
    (h0220 : 158 ≤ Y 5)
    (h0221 : 124 ≤ X 6)
    (h0222 : 114 ≤ Y 6)
    (h0224 : 241 ≤ Y 8)
    (h0227 : 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0))
    (h0238 : 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1))
    (h0241 : 21718 ≤ (-105 : ℝ) * (X 5 - X 1) + 176 * (Y 5 - Y 1))
    (h0242 : 19606 ≤ 173 * (X 6 - X 1) + 113 * (Y 6 - Y 1))
    (h0248 : 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2))
    (h0257 : 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3))
    (h0259 : 15294 ≤ (-116 : ℝ) * (X 6 - X 3) + 135 * (Y 6 - Y 3))
    : X 5 ≤ 42 ∧ 161 ≤ Y 5 ∧ 130 ≤ X 6 ∧ 122 ≤ Y 6 ∧ 244 ≤ Y 8 ∧ 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0) ∧ 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1) ∧ 22436 ≤ (-109 : ℝ) * (X 5 - X 1) + 179 * (Y 5 - Y 1) ∧ 21238 ≤ 179 * (X 6 - X 1) + 121 * (Y 6 - Y 1) := by
  have h0275 : 21160 ≤ 194 * (X 9 - X 5) + 82 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := 54) (b := 140) (c := 0) (d := 82)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0219, h0220, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0219, h0220, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0219, h0220, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0219, h0220, h0023, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0280 : 14394 ≤ (-84 : ℝ) * (X 9 - X 6) + 145 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 16) (c := 19) (d := 126)
      (dp 6 9 (by decide))
      (by linarith only [h0221, h0025, h0222, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0221, h0025, h0222, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0221, h0025, h0222, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0221, h0025, h0222, h0062, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0290 : 17600 ≤ 120 * (X 10 - X 9) + 120 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0293 : X 5 ≤ 42 := by
    linarith only [h0000, h0002, h0048, h0010, h0017, h0018, h0041, h0043, h0227, h0238, h0241, h0242, h0248, h0257, h0259, h0275, h0280, h0290]
  have h0294 : 161 ≤ Y 5 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0227, h0238, h0241]
  have h0295 : 130 ≤ X 6 := by
    linarith only [h0000, h0002, h0004, h0036, h0039, h0227, h0242, h0280]
  have h0296 : 122 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0227, h0242, h0257, h0259]
  have h0299 : 83 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0224]
    · linarith only [h0020, h0293, h0032, h0060]
    · linarith only [h0020, h0293, h0032, h0060]
    · norm_num
  have h0300 : 244 ≤ Y 8 := by
    linarith only [h0299, h0294]
  have h0301 : 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 28) (b := 91) (c := 54) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
    linarith only [step]
  have h0312 : 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 90) (c := (-100 : ℝ)) (d := (-56 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
    linarith only [step]
  have h0315 : 22436 ≤ (-109 : ℝ) * (X 5 - X 1) + 179 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-91 : ℝ)) (b := (-18 : ℝ)) (c := 61) (d := 118)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0293, h0294, h0023])
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0293, h0294, h0023])
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0293, h0294, h0023])
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0293, h0294, h0023])
    linarith only [step]
  have h0316 : 21238 ≤ 179 * (X 6 - X 1) + 121 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 39) (b := 140) (c := 22) (d := 99)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0055, h0218, h0007, h0295, h0025, h0296, h0062])
      (by linarith only [h0004, h0055, h0218, h0007, h0295, h0025, h0296, h0062])
      (by linarith only [h0004, h0055, h0218, h0007, h0295, h0025, h0296, h0062])
      (by linarith only [h0004, h0055, h0218, h0007, h0295, h0025, h0296, h0062])
    linarith only [step]
  exact ⟨h0293, h0294, h0295, h0296, h0300, h0301, h0312, h0315, h0316⟩

private theorem cut_213111121l_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0025 : X 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0050 : Y 2 ≤ 26)
    (h0056 : 119 ≤ X 2)
    (h0060 : X 8 ≤ 81)
    (h0062 : Y 6 ≤ 181)
    (h0293 : X 5 ≤ 42)
    (h0294 : 161 ≤ Y 5)
    (h0295 : 130 ≤ X 6)
    (h0296 : 122 ≤ Y 6)
    (h0300 : 244 ≤ Y 8)
    (h0301 : 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0))
    (h0312 : 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1))
    (h0315 : 22436 ≤ (-109 : ℝ) * (X 5 - X 1) + 179 * (Y 5 - Y 1))
    (h0316 : 21238 ≤ 179 * (X 6 - X 1) + 121 * (Y 6 - Y 1))
    : 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2) ∧ 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3) ∧ 16262 ≤ (-110 : ℝ) * (X 6 - X 3) + 143 * (Y 6 - Y 3) ∧ 21720 ≤ 198 * (X 9 - X 5) + 79 * (Y 9 - Y 5) ∧ 14842 ≤ (-90 : ℝ) * (X 9 - X 6) + 137 * (Y 9 - Y 6) ∧ X 5 ≤ 36 ∧ 162 ≤ Y 5 ∧ 136 ≤ X 6 ∧ 128 ≤ Y 6 ∧ X 8 ≤ 78 ∧ X 9 ≤ 132 := by
  have h0322 : 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 50) (b := 121) (c := 34) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
    linarith only [step]
  have h0331 : 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 100) (c := (-100 : ℝ)) (d := (-20 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0333 : 16262 ≤ (-110 : ℝ) * (X 6 - X 3) + 143 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-110 : ℝ)) (b := 0) (c := 22) (d := 121)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0295, h0025, h0296, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0295, h0025, h0296, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0295, h0025, h0296, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0295, h0025, h0296, h0062])
    linarith only [step]
  have h0349 : 21720 ≤ 198 * (X 9 - X 5) + 79 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := 58) (b := 140) (c := 0) (d := 79)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0293, h0294, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0293, h0294, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0293, h0294, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0293, h0294, h0023, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0354 : 14842 ≤ (-90 : ℝ) * (X 9 - X 6) + 137 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 10) (c := 19) (d := 118)
      (dp 6 9 (by decide))
      (by linarith only [h0295, h0025, h0296, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0295, h0025, h0296, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0295, h0025, h0296, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0295, h0025, h0296, h0062, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0361 : 16660 ≤ 159 * (X 9 - X 8) + (-104 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 19) (b := 140) (c := (-100 : ℝ)) (d := (-4 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0060, h0300, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0060, h0300, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0060, h0300, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0060, h0300, h0035, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0364 : 17600 ≤ 120 * (X 10 - X 9) + 120 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0367 : X 5 ≤ 36 := by
    linarith only [h0000, h0002, h0048, h0010, h0017, h0018, h0041, h0043, h0301, h0312, h0315, h0316, h0322, h0331, h0333, h0349, h0354, h0364]
  have h0368 : 162 ≤ Y 5 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0301, h0312, h0315]
  have h0369 : 136 ≤ X 6 := by
    linarith only [h0000, h0002, h0004, h0036, h0039, h0301, h0316, h0354]
  have h0370 : 128 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0301, h0316, h0331, h0333]
  have h0371 : X 8 ≤ 78 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0035, h0041, h0043, h0301, h0316, h0331, h0333, h0354, h0361, h0364]
  have h0372 : X 9 ≤ 132 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0041, h0043, h0301, h0316, h0331, h0333, h0354, h0364]
  exact ⟨h0322, h0331, h0333, h0349, h0354, h0367, h0368, h0369, h0370, h0371, h0372⟩

private theorem cut_213111121l_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0025 : X 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 160 ≤ X 10)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0050 : Y 2 ≤ 26)
    (h0055 : X 1 ≤ 91)
    (h0056 : 119 ≤ X 2)
    (h0062 : Y 6 ≤ 181)
    (h0072 : Y 0 ≤ 28)
    (h0074 : X 0 ≤ 32)
    (h0218 : 82 ≤ Y 1)
    (h0300 : 244 ≤ Y 8)
    (h0301 : 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0))
    (h0312 : 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1))
    (h0315 : 22436 ≤ (-109 : ℝ) * (X 5 - X 1) + 179 * (Y 5 - Y 1))
    (h0316 : 21238 ≤ 179 * (X 6 - X 1) + 121 * (Y 6 - Y 1))
    (h0322 : 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2))
    (h0331 : 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3))
    (h0333 : 16262 ≤ (-110 : ℝ) * (X 6 - X 3) + 143 * (Y 6 - Y 3))
    (h0349 : 21720 ≤ 198 * (X 9 - X 5) + 79 * (Y 9 - Y 5))
    (h0354 : 14842 ≤ (-90 : ℝ) * (X 9 - X 6) + 137 * (Y 9 - Y 6))
    (h0367 : X 5 ≤ 36)
    (h0368 : 162 ≤ Y 5)
    (h0369 : 136 ≤ X 6)
    (h0370 : 128 ≤ Y 6)
    (h0371 : X 8 ≤ 78)
    (h0372 : X 9 ≤ 132)
    : 201 ≤ Y 9 ∧ X 8 ≤ 71 ∧ 254 ≤ Y 8 ∧ 161 ≤ X 10 ∧ 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0) ∧ 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1) ∧ 23100 ≤ (-115 : ℝ) * (X 5 - X 1) + 180 * (Y 5 - Y 1) ∧ 22672 ≤ 185 * (X 6 - X 1) + 127 * (Y 6 - Y 1) ∧ 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2) ∧ 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3) := by
  have h0373 : 201 ≤ Y 9 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0020, h0036, h0301, h0312, h0315, h0316, h0322, h0331, h0333, h0349, h0354]
  have h0376 : 61 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 99) (dp 8 9 (by decide))
    · linarith only [h0371, h0036]
    · linarith only [h0300, h0035, h0373, h0039]
    · linarith only [h0300, h0035, h0373, h0039]
    · norm_num
  have h0377 : X 8 ≤ 71 := by
    linarith only [h0376, h0372]
  have h0378 : 92 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 71) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0300]
    · linarith only [h0020, h0367, h0032, h0377]
    · linarith only [h0020, h0367, h0032, h0377]
    · norm_num
  have h0379 : 254 ≤ Y 8 := by
    linarith only [h0378, h0368]
  have h0392 : 61 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 99) (dp 9 10 (by decide))
    · linarith only [h0372, h0040]
    · linarith only [h0373, h0039, h0042, h0043]
    · linarith only [h0373, h0039, h0042, h0043]
    · norm_num
  have h0393 : 161 ≤ X 10 := by
    linarith only [h0392, h0036]
  have h0396 : 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 28) (b := 91) (c := 54) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
    linarith only [step]
  have h0407 : 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 90) (c := (-100 : ℝ)) (d := (-56 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
    linarith only [step]
  have h0410 : 23100 ≤ (-115 : ℝ) * (X 5 - X 1) + 180 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-91 : ℝ)) (b := (-24 : ℝ)) (c := 62) (d := 118)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0367, h0368, h0023])
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0367, h0368, h0023])
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0367, h0368, h0023])
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0367, h0368, h0023])
    linarith only [step]
  have h0411 : 22672 ≤ 185 * (X 6 - X 1) + 127 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 45) (b := 140) (c := 28) (d := 99)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0055, h0218, h0007, h0369, h0025, h0370, h0062])
      (by linarith only [h0004, h0055, h0218, h0007, h0369, h0025, h0370, h0062])
      (by linarith only [h0004, h0055, h0218, h0007, h0369, h0025, h0370, h0062])
      (by linarith only [h0004, h0055, h0218, h0007, h0369, h0025, h0370, h0062])
    linarith only [step]
  have h0417 : 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 50) (b := 121) (c := 34) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
    linarith only [step]
  have h0426 : 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 100) (c := (-100 : ℝ)) (d := (-20 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  exact ⟨h0373, h0377, h0379, h0393, h0396, h0407, h0410, h0411, h0417, h0426⟩

private theorem cut_213111121l_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0025 : X 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 240)
    (h0041 : X 10 ≤ 200)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0062 : Y 6 ≤ 181)
    (h0367 : X 5 ≤ 36)
    (h0368 : 162 ≤ Y 5)
    (h0369 : 136 ≤ X 6)
    (h0370 : 128 ≤ Y 6)
    (h0372 : X 9 ≤ 132)
    (h0373 : 201 ≤ Y 9)
    (h0377 : X 8 ≤ 71)
    (h0379 : 254 ≤ Y 8)
    (h0393 : 161 ≤ X 10)
    (h0396 : 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0))
    (h0407 : 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1))
    (h0410 : 23100 ≤ (-115 : ℝ) * (X 5 - X 1) + 180 * (Y 5 - Y 1))
    (h0411 : 22672 ≤ 185 * (X 6 - X 1) + 127 * (Y 6 - Y 1))
    (h0417 : 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2))
    (h0426 : 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3))
    : 16988 ≤ (-104 : ℝ) * (X 6 - X 3) + 149 * (Y 6 - Y 3) ∧ 22126 ≤ 196 * (X 9 - X 5) + 79 * (Y 9 - Y 5) ∧ 16240 ≤ (-104 : ℝ) * (X 9 - X 6) + 132 * (Y 9 - Y 6) ∧ 18480 ≤ 129 * (X 10 - X 9) + 119 * (Y 10 - Y 9) ∧ 266 ≤ X 4 ∧ Y 4 ≤ 34 ∧ X 5 ≤ 29 ∧ 143 ≤ X 6 ∧ 133 ≤ Y 6 ∧ X 8 ≤ 58 ∧ 255 ≤ Y 8 := by
  have h0428 : 16988 ≤ (-104 : ℝ) * (X 6 - X 3) + 149 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-104 : ℝ)) (b := 0) (c := 28) (d := 121)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0369, h0025, h0370, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0369, h0025, h0370, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0369, h0025, h0370, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0369, h0025, h0370, h0062])
    linarith only [step]
  have h0443 : 18496 ≤ 35 * (X 8 - X 5) + 192 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-36 : ℝ)) (b := 71) (c := 54) (d := 138)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0367, h0368, h0023, h0032, h0377, h0379, h0035])
      (by linarith only [h0020, h0367, h0368, h0023, h0032, h0377, h0379, h0035])
      (by linarith only [h0020, h0367, h0368, h0023, h0032, h0377, h0379, h0035])
      (by linarith only [h0020, h0367, h0368, h0023, h0032, h0377, h0379, h0035])
    linarith only [step]
  have h0444 : 22126 ≤ 196 * (X 9 - X 5) + 79 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := 64) (b := 132) (c := 1) (d := 78)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0367, h0368, h0023, h0036, h0372, h0373, h0039])
      (by linarith only [h0020, h0367, h0368, h0023, h0036, h0372, h0373, h0039])
      (by linarith only [h0020, h0367, h0368, h0023, h0036, h0372, h0373, h0039])
      (by linarith only [h0020, h0367, h0368, h0023, h0036, h0372, h0373, h0039])
    linarith only [step]
  have h0449 : 16240 ≤ (-104 : ℝ) * (X 9 - X 6) + 132 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-4 : ℝ)) (c := 20) (d := 112)
      (dp 6 9 (by decide))
      (by linarith only [h0369, h0025, h0370, h0062, h0036, h0372, h0373, h0039])
      (by linarith only [h0369, h0025, h0370, h0062, h0036, h0372, h0373, h0039])
      (by linarith only [h0369, h0025, h0370, h0062, h0036, h0372, h0373, h0039])
      (by linarith only [h0369, h0025, h0370, h0062, h0036, h0372, h0373, h0039])
    linarith only [step]
  have h0456 : 18814 ≤ 161 * (X 9 - X 8) + (-113 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 29) (b := 132) (c := (-99 : ℝ)) (d := (-14 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0377, h0379, h0035, h0036, h0372, h0373, h0039])
      (by linarith only [h0032, h0377, h0379, h0035, h0036, h0372, h0373, h0039])
      (by linarith only [h0032, h0377, h0379, h0035, h0036, h0372, h0373, h0039])
      (by linarith only [h0032, h0377, h0379, h0035, h0036, h0372, h0373, h0039])
    linarith only [step]
  have h0459 : 18480 ≤ 129 * (X 10 - X 9) + 119 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 29) (b := 100) (c := 20) (d := 99)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0372, h0373, h0039, h0393, h0041, h0042, h0043])
      (by linarith only [h0036, h0372, h0373, h0039, h0393, h0041, h0042, h0043])
      (by linarith only [h0036, h0372, h0373, h0039, h0393, h0041, h0042, h0043])
      (by linarith only [h0036, h0372, h0373, h0039, h0393, h0041, h0042, h0043])
    linarith only [step]
  have h0462 : 266 ≤ X 4 := by
    linarith only [h0012, h0018, h0062, h0036, h0039, h0426, h0428, h0449]
  have h0463 : Y 4 ≤ 34 := by
    linarith only [h0012, h0017, h0062, h0036, h0039, h0426, h0428, h0449]
  have h0464 : X 5 ≤ 29 := by
    linarith only [h0000, h0002, h0048, h0010, h0017, h0018, h0025, h0041, h0043, h0396, h0407, h0410, h0417, h0426, h0428, h0444, h0449, h0459]
  have h0465 : 143 ≤ X 6 := by
    linarith only [h0000, h0002, h0004, h0036, h0039, h0396, h0411, h0449]
  have h0466 : 133 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0396, h0411, h0426, h0428]
  have h0467 : X 8 ≤ 58 := by
    linarith only [h0014, h0017, h0018, h0025, h0035, h0041, h0043, h0426, h0428, h0449, h0456, h0459]
  have h0468 : 255 ≤ Y 8 := by
    linarith only [h0000, h0002, h0048, h0010, h0017, h0018, h0020, h0025, h0041, h0043, h0396, h0407, h0410, h0417, h0426, h0428, h0443, h0449, h0456, h0459]
  exact ⟨h0428, h0444, h0449, h0459, h0462, h0463, h0464, h0465, h0466, h0467, h0468⟩

private theorem cut_213111121l_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0014 : 60 ≤ Y 3)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0025 : X 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 240)
    (h0041 : X 10 ≤ 200)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0368 : 162 ≤ Y 5)
    (h0393 : 161 ≤ X 10)
    (h0396 : 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0))
    (h0407 : 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1))
    (h0410 : 23100 ≤ (-115 : ℝ) * (X 5 - X 1) + 180 * (Y 5 - Y 1))
    (h0417 : 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2))
    (h0426 : 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3))
    (h0428 : 16988 ≤ (-104 : ℝ) * (X 6 - X 3) + 149 * (Y 6 - Y 3))
    (h0444 : 22126 ≤ 196 * (X 9 - X 5) + 79 * (Y 9 - Y 5))
    (h0449 : 16240 ≤ (-104 : ℝ) * (X 9 - X 6) + 132 * (Y 9 - Y 6))
    (h0459 : 18480 ≤ 129 * (X 10 - X 9) + 119 * (Y 10 - Y 9))
    (h0464 : X 5 ≤ 29)
    (h0467 : X 8 ≤ 58)
    (h0468 : 255 ≤ Y 8)
    : X 9 ≤ 124 ∧ 209 ≤ Y 9 ∧ 172 ≤ X 10 ∧ 268 ≤ Y 10 ∧ X 8 ≤ 52 ∧ 104 < (Y 8 - Y 5) ∧ Y 5 ≤ 196 := by
  have h0469 : X 9 ≤ 124 := by
    linarith only [h0014, h0017, h0018, h0025, h0041, h0043, h0426, h0428, h0449, h0459]
  have h0470 : 209 ≤ Y 9 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0020, h0025, h0036, h0396, h0407, h0410, h0417, h0426, h0428, h0444, h0449]
  have h0471 : 72 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 91) (dp 9 10 (by decide))
    · linarith only [h0469, h0393]
    · linarith only [h0470, h0039, h0042, h0043]
    · linarith only [h0470, h0039, h0042, h0043]
    · norm_num
  have h0472 : 172 ≤ X 10 := by
    linarith only [h0471, h0036]
  have h0477 : 101 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 58) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0468]
    · linarith only [h0020, h0464, h0032, h0467]
    · linarith only [h0020, h0464, h0032, h0467]
    · norm_num
  have h0478 : Y 5 ≤ 199 := by
    linarith only [h0477, h0035]
  have h0479 : 263 ≤ Y 8 := by
    linarith only [h0477, h0368]
  have h0480 : 59 < (Y 10 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 10 - X 9)) (b := 100) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0039, h0042]
    · linarith only [h0036, h0469, h0472, h0041]
    · linarith only [h0036, h0469, h0472, h0041]
    · norm_num
  have h0481 : 268 ≤ Y 10 := by
    linarith only [h0480, h0470]
  have h0486 : 72 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 91) (dp 8 9 (by decide))
    · linarith only [h0467, h0036]
    · linarith only [h0479, h0035, h0470, h0039]
    · linarith only [h0479, h0035, h0470, h0039]
    · norm_num
  have h0487 : X 8 ≤ 52 := by
    linarith only [h0486, h0469]
  have h0488 : 104 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 52) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0478, h0479]
    · linarith only [h0020, h0464, h0032, h0487]
    · linarith only [h0020, h0464, h0032, h0487]
    · norm_num
  have h0489 : Y 5 ≤ 196 := by
    linarith only [h0488, h0035]
  exact ⟨h0469, h0470, h0472, h0481, h0487, h0488, h0489⟩

private theorem cut_213111121l_11 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0025 : X 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0050 : Y 2 ≤ 26)
    (h0055 : X 1 ≤ 91)
    (h0056 : 119 ≤ X 2)
    (h0062 : Y 6 ≤ 181)
    (h0072 : Y 0 ≤ 28)
    (h0074 : X 0 ≤ 32)
    (h0218 : 82 ≤ Y 1)
    (h0368 : 162 ≤ Y 5)
    (h0462 : 266 ≤ X 4)
    (h0463 : Y 4 ≤ 34)
    (h0464 : X 5 ≤ 29)
    (h0465 : 143 ≤ X 6)
    (h0466 : 133 ≤ Y 6)
    (h0469 : X 9 ≤ 124)
    (h0470 : 209 ≤ Y 9)
    (h0487 : X 8 ≤ 52)
    (h0488 : 104 < (Y 8 - Y 5))
    (h0489 : Y 5 ≤ 196)
    : 266 ≤ Y 8 ∧ 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0) ∧ 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1) ∧ 23489 ≤ (-122 : ℝ) * (X 5 - X 1) + 176 * (Y 5 - Y 1) ∧ 24567 ≤ 195 * (X 6 - X 1) + 132 * (Y 6 - Y 1) ∧ 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2) ∧ 18800 ≤ 126 * (X 4 - X 3) + (-126 : ℝ) * (Y 4 - Y 3) ∧ 17593 ≤ (-94 : ℝ) * (X 6 - X 3) + 154 * (Y 6 - Y 3) ∧ 21752 ≤ 23 * (X 8 - X 5) + 208 * (Y 8 - Y 5) ∧ 23418 ≤ 195 * (X 9 - X 5) + 91 * (Y 9 - Y 5) ∧ 18796 ≤ (-122 : ℝ) * (X 9 - X 6) + 135 * (Y 9 - Y 6) := by
  have h0490 : 266 ≤ Y 8 := by
    linarith only [h0488, h0368]
  have h0491 : 46 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 107) (dp 9 6 (by decide))
    · linarith only [h0469, h0465]
    · linarith only [h0470, h0039, h0466, h0062]
    · linarith only [h0470, h0039, h0466, h0062]
    · norm_num
  have h0492 : 146 ≤ X 6 := by
    linarith only [h0491, h0036]
  have h0499 : 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 28) (b := 91) (c := 54) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
      (by linarith only [h0000, h0074, h0002, h0072, h0004, h0055, h0218, h0007])
    linarith only [step]
  have h0510 : 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 90) (c := (-100 : ℝ)) (d := (-56 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
      (by linarith only [h0004, h0055, h0218, h0007, h0056, h0048, h0010, h0050])
    linarith only [step]
  have h0513 : 23489 ≤ (-122 : ℝ) * (X 5 - X 1) + 176 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-91 : ℝ)) (b := (-31 : ℝ)) (c := 62) (d := 114)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0464, h0368, h0489])
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0464, h0368, h0489])
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0464, h0368, h0489])
      (by linarith only [h0004, h0055, h0218, h0007, h0020, h0464, h0368, h0489])
    linarith only [step]
  have h0514 : 24567 ≤ 195 * (X 6 - X 1) + 132 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 55) (b := 140) (c := 33) (d := 99)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0055, h0218, h0007, h0492, h0025, h0466, h0062])
      (by linarith only [h0004, h0055, h0218, h0007, h0492, h0025, h0466, h0062])
      (by linarith only [h0004, h0055, h0218, h0007, h0492, h0025, h0466, h0062])
      (by linarith only [h0004, h0055, h0218, h0007, h0492, h0025, h0466, h0062])
    linarith only [step]
  have h0520 : 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 50) (b := 121) (c := 34) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0056, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
    linarith only [step]
  have h0529 : 18800 ≤ 126 * (X 4 - X 3) + (-126 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 26) (b := 100) (c := (-100 : ℝ)) (d := (-26 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0462, h0017, h0018, h0463])
      (by linarith only [h0012, h0013, h0014, h0015, h0462, h0017, h0018, h0463])
      (by linarith only [h0012, h0013, h0014, h0015, h0462, h0017, h0018, h0463])
      (by linarith only [h0012, h0013, h0014, h0015, h0462, h0017, h0018, h0463])
    linarith only [step]
  have h0531 : 17593 ≤ (-94 : ℝ) * (X 6 - X 3) + 154 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-94 : ℝ)) (b := 0) (c := 33) (d := 121)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0492, h0025, h0466, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0492, h0025, h0466, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0492, h0025, h0466, h0062])
      (by linarith only [h0012, h0013, h0014, h0015, h0492, h0025, h0466, h0062])
    linarith only [step]
  have h0546 : 21752 ≤ 23 * (X 8 - X 5) + 208 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-29 : ℝ)) (b := 52) (c := 70) (d := 138)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0464, h0368, h0489, h0032, h0487, h0490, h0035])
      (by linarith only [h0020, h0464, h0368, h0489, h0032, h0487, h0490, h0035])
      (by linarith only [h0020, h0464, h0368, h0489, h0032, h0487, h0490, h0035])
      (by linarith only [h0020, h0464, h0368, h0489, h0032, h0487, h0490, h0035])
    linarith only [step]
  have h0547 : 23418 ≤ 195 * (X 9 - X 5) + 91 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := 71) (b := 124) (c := 13) (d := 78)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0464, h0368, h0489, h0036, h0469, h0470, h0039])
      (by linarith only [h0020, h0464, h0368, h0489, h0036, h0469, h0470, h0039])
      (by linarith only [h0020, h0464, h0368, h0489, h0036, h0469, h0470, h0039])
      (by linarith only [h0020, h0464, h0368, h0489, h0036, h0469, h0470, h0039])
    linarith only [step]
  have h0552 : 18796 ≤ (-122 : ℝ) * (X 9 - X 6) + 135 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-22 : ℝ)) (c := 28) (d := 107)
      (dp 6 9 (by decide))
      (by linarith only [h0492, h0025, h0466, h0062, h0036, h0469, h0470, h0039])
      (by linarith only [h0492, h0025, h0466, h0062, h0036, h0469, h0470, h0039])
      (by linarith only [h0492, h0025, h0466, h0062, h0036, h0469, h0470, h0039])
      (by linarith only [h0492, h0025, h0466, h0062, h0036, h0469, h0470, h0039])
    linarith only [step]
  exact ⟨h0490, h0499, h0510, h0513, h0514, h0520, h0529, h0531, h0546, h0547, h0552⟩

private theorem cut_213111121l_12 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0025 : X 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 240)
    (h0041 : X 10 ≤ 200)
    (h0043 : Y 10 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0062 : Y 6 ≤ 181)
    (h0469 : X 9 ≤ 124)
    (h0470 : 209 ≤ Y 9)
    (h0472 : 172 ≤ X 10)
    (h0481 : 268 ≤ Y 10)
    (h0487 : X 8 ≤ 52)
    (h0490 : 266 ≤ Y 8)
    (h0499 : 21548 ≤ 119 * (X 1 - X 0) + 154 * (Y 1 - Y 0))
    (h0510 : 21720 ≤ 118 * (X 2 - X 1) + (-156 : ℝ) * (Y 2 - Y 1))
    (h0513 : 23489 ≤ (-122 : ℝ) * (X 5 - X 1) + 176 * (Y 5 - Y 1))
    (h0514 : 24567 ≤ 195 * (X 6 - X 1) + 132 * (Y 6 - Y 1))
    (h0520 : 23050 ≤ 171 * (X 3 - X 2) + 134 * (Y 3 - Y 2))
    (h0529 : 18800 ≤ 126 * (X 4 - X 3) + (-126 : ℝ) * (Y 4 - Y 3))
    (h0531 : 17593 ≤ (-94 : ℝ) * (X 6 - X 3) + 154 * (Y 6 - Y 3))
    (h0546 : 21752 ≤ 23 * (X 8 - X 5) + 208 * (Y 8 - Y 5))
    (h0547 : 23418 ≤ 195 * (X 9 - X 5) + 91 * (Y 9 - Y 5))
    (h0552 : 18796 ≤ (-122 : ℝ) * (X 9 - X 6) + 135 * (Y 9 - Y 6))
    : Y 3 ≤ 99 ∧ 275 ≤ X 4 ∧ Y 4 ≤ 25 ∧ X 5 ≤ 19 ∧ 163 ≤ Y 5 ∧ 150 ≤ X 6 ∧ 139 ≤ Y 6 ∧ X 8 ≤ 36 ∧ 267 ≤ Y 8 ∧ X 9 ≤ 115 ∧ 218 ≤ Y 9 := by
  have h0559 : 21918 ≤ 172 * (X 9 - X 8) + (-117 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 48) (b := 124) (c := (-91 : ℝ)) (d := (-26 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0487, h0490, h0035, h0036, h0469, h0470, h0039])
      (by linarith only [h0032, h0487, h0490, h0035, h0036, h0469, h0470, h0039])
      (by linarith only [h0032, h0487, h0490, h0035, h0036, h0469, h0470, h0039])
      (by linarith only [h0032, h0487, h0490, h0035, h0036, h0469, h0470, h0039])
    linarith only [step]
  have h0562 : 20948 ≤ 148 * (X 10 - X 9) + 119 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 48) (b := 100) (c := 28) (d := 91)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0469, h0470, h0039, h0472, h0041, h0481, h0043])
      (by linarith only [h0036, h0469, h0470, h0039, h0472, h0041, h0481, h0043])
      (by linarith only [h0036, h0469, h0470, h0039, h0472, h0041, h0481, h0043])
      (by linarith only [h0036, h0469, h0470, h0039, h0472, h0041, h0481, h0043])
    linarith only [step]
  have h0565 : Y 3 ≤ 99 := by
    linarith only [h0013, h0062, h0036, h0039, h0531, h0552]
  have h0566 : 275 ≤ X 4 := by
    linarith only [h0012, h0018, h0062, h0036, h0039, h0529, h0531, h0552]
  have h0567 : Y 4 ≤ 25 := by
    linarith only [h0012, h0017, h0062, h0036, h0039, h0529, h0531, h0552]
  have h0568 : X 5 ≤ 19 := by
    linarith only [h0000, h0002, h0048, h0010, h0017, h0018, h0025, h0041, h0043, h0499, h0510, h0513, h0520, h0529, h0531, h0547, h0552, h0562]
  have h0569 : 163 ≤ Y 5 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0499, h0510, h0513]
  have h0570 : 150 ≤ X 6 := by
    linarith only [h0000, h0002, h0004, h0036, h0039, h0499, h0514, h0552]
  have h0571 : 139 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0499, h0514, h0529, h0531]
  have h0572 : X 8 ≤ 36 := by
    linarith only [h0014, h0017, h0018, h0025, h0035, h0041, h0043, h0529, h0531, h0552, h0559, h0562]
  have h0573 : 267 ≤ Y 8 := by
    linarith only [h0000, h0002, h0048, h0010, h0017, h0018, h0020, h0025, h0041, h0043, h0499, h0510, h0513, h0520, h0529, h0531, h0546, h0552, h0559, h0562]
  have h0574 : X 9 ≤ 115 := by
    linarith only [h0014, h0017, h0018, h0025, h0041, h0043, h0529, h0531, h0552, h0562]
  have h0575 : 218 ≤ Y 9 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0020, h0025, h0036, h0499, h0510, h0513, h0520, h0529, h0531, h0547, h0552]
  exact ⟨h0565, h0566, h0567, h0568, h0569, h0570, h0571, h0572, h0573, h0574, h0575⟩

private theorem cut_213111121l_13 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0025 : X 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 240)
    (h0062 : Y 6 ≤ 181)
    (h0489 : Y 5 ≤ 196)
    (h0565 : Y 3 ≤ 99)
    (h0568 : X 5 ≤ 19)
    (h0569 : 163 ≤ Y 5)
    (h0570 : 150 ≤ X 6)
    (h0571 : 139 ≤ Y 6)
    (h0572 : X 8 ≤ 36)
    (h0573 : 267 ≤ Y 8)
    (h0574 : X 9 ≤ 115)
    (h0575 : 218 ≤ Y 9)
    : Y 5 ≤ 190 ∧ 273 ≤ Y 8 ∧ X 8 ≤ 33 ∧ 163 ≤ X 6 ∧ 87 < (Y 6 - Y 3) ∧ Y 3 ≤ 94 := by
  have h0579 : 110 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 36) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0489, h0573]
    · linarith only [h0020, h0568, h0032, h0572]
    · linarith only [h0020, h0568, h0032, h0572]
    · norm_num
  have h0580 : Y 5 ≤ 190 := by
    linarith only [h0579, h0035]
  have h0581 : 273 ≤ Y 8 := by
    linarith only [h0579, h0569]
  have h0582 : 58 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 101) (dp 9 6 (by decide))
    · linarith only [h0574, h0570]
    · linarith only [h0575, h0039, h0571, h0062]
    · linarith only [h0575, h0039, h0571, h0062]
    · norm_num
  have h0583 : 158 ≤ X 6 := by
    linarith only [h0582, h0036]
  have h0597 : 82 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 82) (dp 8 9 (by decide))
    · linarith only [h0572, h0036]
    · linarith only [h0581, h0035, h0575, h0039]
    · linarith only [h0581, h0035, h0575, h0039]
    · norm_num
  have h0598 : X 8 ≤ 33 := by
    linarith only [h0597, h0574]
  have h0599 : 82 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 82) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0565, h0571]
    · linarith only [h0012, h0013, h0583, h0025]
    · linarith only [h0012, h0013, h0583, h0025]
    · norm_num
  have h0600 : 142 ≤ Y 6 := by
    linarith only [h0599, h0014]
  have h0601 : 63 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 98) (dp 9 6 (by decide))
    · linarith only [h0574, h0583]
    · linarith only [h0575, h0039, h0600, h0062]
    · linarith only [h0575, h0039, h0600, h0062]
    · norm_num
  have h0602 : 163 ≤ X 6 := by
    linarith only [h0601, h0036]
  have h0603 : 87 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 77) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0565, h0600]
    · linarith only [h0012, h0013, h0602, h0025]
    · linarith only [h0012, h0013, h0602, h0025]
    · norm_num
  have h0604 : Y 3 ≤ 94 := by
    linarith only [h0603, h0062]
  exact ⟨h0580, h0581, h0598, h0602, h0603, h0604⟩

private theorem cut_213111121l_14 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0025 : X 6 ≤ 200)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 240)
    (h0062 : Y 6 ≤ 181)
    (h0566 : 275 ≤ X 4)
    (h0567 : Y 4 ≤ 25)
    (h0574 : X 9 ≤ 115)
    (h0575 : 218 ≤ Y 9)
    (h0602 : 163 ≤ X 6)
    (h0603 : 87 < (Y 6 - Y 3))
    (h0604 : Y 3 ≤ 94)
    : 178 ≤ X 6 ∧ Y 3 ≤ 78 ∧ 163 ≤ Y 6 ∧ 86 < (X 4 - X 3) ∧ X 3 ≤ 214 := by
  have h0605 : 147 ≤ Y 6 := by
    linarith only [h0603, h0014]
  have h0606 : 69 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 94) (dp 3 4 (by decide))
    · linarith only [h0013, h0566]
    · linarith only [h0014, h0604, h0018, h0567]
    · linarith only [h0014, h0604, h0018, h0567]
    · norm_num
  have h0607 : X 3 ≤ 231 := by
    linarith only [h0606, h0017]
  have h0608 : 94 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 68) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0604, h0605]
    · linarith only [h0012, h0607, h0602, h0025]
    · linarith only [h0012, h0607, h0602, h0025]
    · norm_num
  have h0609 : Y 3 ≤ 87 := by
    linarith only [h0608, h0062]
  have h0610 : 154 ≤ Y 6 := by
    linarith only [h0608, h0014]
  have h0611 : 78 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 86) (dp 9 6 (by decide))
    · linarith only [h0574, h0602]
    · linarith only [h0575, h0039, h0610, h0062]
    · linarith only [h0575, h0039, h0610, h0062]
    · norm_num
  have h0612 : 178 ≤ X 6 := by
    linarith only [h0611, h0036]
  have h0615 : 103 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 53) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0609, h0610]
    · linarith only [h0012, h0607, h0612, h0025]
    · linarith only [h0012, h0607, h0612, h0025]
    · norm_num
  have h0616 : Y 3 ≤ 78 := by
    linarith only [h0615, h0062]
  have h0617 : 163 ≤ Y 6 := by
    linarith only [h0615, h0014]
  have h0618 : 86 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 78) (dp 3 4 (by decide))
    · linarith only [h0607, h0566]
    · linarith only [h0014, h0616, h0018, h0567]
    · linarith only [h0014, h0616, h0018, h0567]
    · norm_num
  have h0619 : X 3 ≤ 214 := by
    linarith only [h0618, h0017]
  exact ⟨h0612, h0616, h0617, h0618, h0619⟩

private theorem cut_213111121l_15 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0014 : 60 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0050 : Y 2 ≤ 26)
    (h0055 : X 1 ≤ 91)
    (h0056 : 119 ≤ X 2)
    (h0218 : 82 ≤ Y 1)
    (h0568 : X 5 ≤ 19)
    (h0569 : 163 ≤ Y 5)
    (h0580 : Y 5 ≤ 190)
    (h0581 : 273 ≤ Y 8)
    (h0616 : Y 3 ≤ 78)
    (h0618 : 86 < (X 4 - X 3))
    (h0619 : X 3 ≤ 214)
    : 286 ≤ X 4 ∧ X 2 ≤ 128 ∧ 205 ≤ X 3 ∧ Y 2 ≤ 6 ∧ 94 ≤ Y 1 ∧ X 1 ≤ 69 ∧ Y 1 ≤ 96 ∧ 188 ≤ Y 5 ∧ 32 < (X 8 - X 5) := by
  have h0620 : 286 ≤ X 4 := by
    linarith only [h0618, h0012]
  have h0621 : 86 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 78) (dp 2 3 (by decide))
    · linarith only [h0048, h0012]
    · linarith only [h0010, h0050, h0014, h0616]
    · linarith only [h0010, h0050, h0014, h0616]
    · norm_num
  have h0622 : X 2 ≤ 128 := by
    linarith only [h0621, h0619]
  have h0623 : 205 ≤ X 3 := by
    linarith only [h0621, h0056]
  have h0624 : 94 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 68) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0050, h0218]
    · linarith only [h0056, h0622, h0004, h0055]
    · linarith only [h0056, h0622, h0004, h0055]
    · norm_num
  have h0625 : Y 2 ≤ 6 := by
    linarith only [h0624, h0007]
  have h0626 : 94 ≤ Y 1 := by
    linarith only [h0624, h0010]
  have h0627 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0055, h0056]
    · linarith only [h0626, h0007, h0010, h0625]
    · linarith only [h0626, h0007, h0010, h0625]
    · norm_num
  have h0628 : X 1 ≤ 69 := by
    linarith only [h0627, h0622]
  have h0629 : 94 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 69) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0569]
    · linarith only [h0004, h0628, h0020, h0568]
    · linarith only [h0004, h0628, h0020, h0568]
    · norm_num
  have h0630 : Y 1 ≤ 96 := by
    linarith only [h0629, h0580]
  have h0631 : 188 ≤ Y 5 := by
    linarith only [h0629, h0626]
  have h0632 : 32 < (X 8 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 8 - Y 5)) (b := 112) (dp 5 8 (by decide))
    · linarith only [h0568, h0032]
    · linarith only [h0631, h0580, h0581, h0035]
    · linarith only [h0631, h0580, h0581, h0035]
    · norm_num
  exact ⟨h0620, h0622, h0623, h0625, h0626, h0628, h0630, h0631, h0632⟩

private theorem cut_213111121l_16 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0014 : 60 ≤ Y 3)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0025 : X 6 ≤ 200)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 240)
    (h0056 : 119 ≤ X 2)
    (h0062 : Y 6 ≤ 181)
    (h0567 : Y 4 ≤ 25)
    (h0574 : X 9 ≤ 115)
    (h0575 : 218 ≤ Y 9)
    (h0580 : Y 5 ≤ 190)
    (h0581 : 273 ≤ Y 8)
    (h0598 : X 8 ≤ 33)
    (h0612 : 178 ≤ X 6)
    (h0616 : Y 3 ≤ 78)
    (h0617 : 163 ≤ Y 6)
    (h0619 : X 3 ≤ 214)
    (h0620 : 286 ≤ X 4)
    (h0622 : X 2 ≤ 128)
    (h0623 : 205 ≤ X 3)
    (h0625 : Y 2 ≤ 6)
    (h0626 : 94 ≤ Y 1)
    (h0628 : X 1 ≤ 69)
    (h0630 : Y 1 ≤ 96)
    (h0631 : 188 ≤ Y 5)
    (h0632 : 32 < (X 8 - X 5))
    : 32 ≤ X 8 ∧ 25448 ≤ 118 * (X 2 - X 1) + (-184 : ℝ) * (Y 2 - Y 1) ∧ 26503 ≤ (-128 : ℝ) * (X 5 - X 1) + 188 * (Y 5 - Y 1) ∧ 25127 ≤ 172 * (X 3 - X 2) + 132 * (Y 3 - Y 2) ∧ 23170 ≤ 167 * (X 4 - X 3) + (-113 : ℝ) * (Y 4 - Y 3) ∧ 24065 ≤ (-41 : ℝ) * (X 6 - X 3) + 206 * (Y 6 - Y 3) ∧ 25853 ≤ 214 * (X 9 - X 5) + 59 * (Y 9 - Y 5) ∧ 21972 ≤ (-163 : ℝ) * (X 9 - X 6) + 93 * (Y 9 - Y 6) ∧ 25721 ≤ 150 * (X 9 - X 8) + (-162 : ℝ) * (Y 9 - Y 8) := by
  have h0633 : X 5 ≤ 1 := by
    linarith only [h0632, h0598]
  have h0634 : 32 ≤ X 8 := by
    linarith only [h0632, h0020]
  have h0635 : 81 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 83) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0581]
    · linarith only [h0036, h0574, h0634, h0598]
    · linarith only [h0036, h0574, h0634, h0598]
    · norm_num
  have h0636 : Y 9 ≤ 219 := by
    linarith only [h0635, h0035]
  have h0637 : 299 ≤ Y 8 := by
    linarith only [h0635, h0575]
  have h0649 : 25448 ≤ 118 * (X 2 - X 1) + (-184 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 50) (b := 68) (c := (-96 : ℝ)) (d := (-88 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0628, h0626, h0630, h0056, h0622, h0010, h0625])
      (by linarith only [h0004, h0628, h0626, h0630, h0056, h0622, h0010, h0625])
      (by linarith only [h0004, h0628, h0626, h0630, h0056, h0622, h0010, h0625])
      (by linarith only [h0004, h0628, h0626, h0630, h0056, h0622, h0010, h0625])
    linarith only [step]
  have h0652 : 26503 ≤ (-128 : ℝ) * (X 5 - X 1) + 188 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-69 : ℝ)) (b := (-59 : ℝ)) (c := 92) (d := 96)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0628, h0626, h0630, h0020, h0633, h0631, h0580])
      (by linarith only [h0004, h0628, h0626, h0630, h0020, h0633, h0631, h0580])
      (by linarith only [h0004, h0628, h0626, h0630, h0020, h0633, h0631, h0580])
      (by linarith only [h0004, h0628, h0626, h0630, h0020, h0633, h0631, h0580])
    linarith only [step]
  have h0659 : 25127 ≤ 172 * (X 3 - X 2) + 132 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 77) (b := 95) (c := 54) (d := 78)
      (dp 2 3 (by decide))
      (by linarith only [h0056, h0622, h0010, h0625, h0623, h0619, h0014, h0616])
      (by linarith only [h0056, h0622, h0010, h0625, h0623, h0619, h0014, h0616])
      (by linarith only [h0056, h0622, h0010, h0625, h0623, h0619, h0014, h0616])
      (by linarith only [h0056, h0622, h0010, h0625, h0623, h0619, h0014, h0616])
    linarith only [step]
  have h0668 : 23170 ≤ 167 * (X 4 - X 3) + (-113 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 72) (b := 95) (c := (-78 : ℝ)) (d := (-35 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0623, h0619, h0014, h0616, h0620, h0017, h0018, h0567])
      (by linarith only [h0623, h0619, h0014, h0616, h0620, h0017, h0018, h0567])
      (by linarith only [h0623, h0619, h0014, h0616, h0620, h0017, h0018, h0567])
      (by linarith only [h0623, h0619, h0014, h0616, h0620, h0017, h0018, h0567])
    linarith only [step]
  have h0670 : 24065 ≤ (-41 : ℝ) * (X 6 - X 3) + 206 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-36 : ℝ)) (b := (-5 : ℝ)) (c := 85) (d := 121)
      (dp 3 6 (by decide))
      (by linarith only [h0623, h0619, h0014, h0616, h0612, h0025, h0617, h0062])
      (by linarith only [h0623, h0619, h0014, h0616, h0612, h0025, h0617, h0062])
      (by linarith only [h0623, h0619, h0014, h0616, h0612, h0025, h0617, h0062])
      (by linarith only [h0623, h0619, h0014, h0616, h0612, h0025, h0617, h0062])
    linarith only [step]
  have h0686 : 25853 ≤ 214 * (X 9 - X 5) + 59 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := 99) (b := 115) (c := 28) (d := 31)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0633, h0631, h0580, h0036, h0574, h0575, h0636])
      (by linarith only [h0020, h0633, h0631, h0580, h0036, h0574, h0575, h0636])
      (by linarith only [h0020, h0633, h0631, h0580, h0036, h0574, h0575, h0636])
      (by linarith only [h0020, h0633, h0631, h0580, h0036, h0574, h0575, h0636])
    linarith only [step]
  have h0691 : 21972 ≤ (-163 : ℝ) * (X 9 - X 6) + 93 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-63 : ℝ)) (c := 37) (d := 56)
      (dp 6 9 (by decide))
      (by linarith only [h0612, h0025, h0617, h0062, h0036, h0574, h0575, h0636])
      (by linarith only [h0612, h0025, h0617, h0062, h0036, h0574, h0575, h0636])
      (by linarith only [h0612, h0025, h0617, h0062, h0036, h0574, h0575, h0636])
      (by linarith only [h0612, h0025, h0617, h0062, h0036, h0574, h0575, h0636])
    linarith only [step]
  have h0698 : 25721 ≤ 150 * (X 9 - X 8) + (-162 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 67) (b := 83) (c := (-82 : ℝ)) (d := (-80 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0634, h0598, h0637, h0035, h0036, h0574, h0575, h0636])
      (by linarith only [h0634, h0598, h0637, h0035, h0036, h0574, h0575, h0636])
      (by linarith only [h0634, h0598, h0637, h0035, h0036, h0574, h0575, h0636])
      (by linarith only [h0634, h0598, h0637, h0035, h0036, h0574, h0575, h0636])
    linarith only [step]
  exact ⟨h0634, h0649, h0652, h0659, h0668, h0670, h0686, h0691, h0698⟩

private theorem cut_213111121l_17 (X Y : Fin 12 → ℝ)
    (h0004 : 60 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0025 : X 6 ≤ 200)
    (h0035 : Y 8 ≤ 300)
    (h0056 : 119 ≤ X 2)
    (h0062 : Y 6 ≤ 181)
    (h0567 : Y 4 ≤ 25)
    (h0574 : X 9 ≤ 115)
    (h0575 : 218 ≤ Y 9)
    (h0612 : 178 ≤ X 6)
    (h0616 : Y 3 ≤ 78)
    (h0619 : X 3 ≤ 214)
    (h0620 : 286 ≤ X 4)
    (h0630 : Y 1 ≤ 96)
    (h0631 : 188 ≤ Y 5)
    (h0634 : 32 ≤ X 8)
    (h0649 : 25448 ≤ 118 * (X 2 - X 1) + (-184 : ℝ) * (Y 2 - Y 1))
    (h0652 : 26503 ≤ (-128 : ℝ) * (X 5 - X 1) + 188 * (Y 5 - Y 1))
    (h0659 : 25127 ≤ 172 * (X 3 - X 2) + 132 * (Y 3 - Y 2))
    (h0668 : 23170 ≤ 167 * (X 4 - X 3) + (-113 : ℝ) * (Y 4 - Y 3))
    (h0670 : 24065 ≤ (-41 : ℝ) * (X 6 - X 3) + 206 * (Y 6 - Y 3))
    (h0686 : 25853 ≤ 214 * (X 9 - X 5) + 59 * (Y 9 - Y 5))
    (h0691 : 21972 ≤ (-163 : ℝ) * (X 9 - X 6) + 93 * (Y 9 - Y 6))
    (h0698 : 25721 ≤ 150 * (X 9 - X 8) + (-162 : ℝ) * (Y 9 - Y 8))
    : False := by
  have h0704 : False := by
    have contradiction : (1 : ℝ) ≤ 0 := by
      linear_combination (((52199720428076830086898014592585700556382812994465495916382400 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0630
        + (((2217045640448537532549442636287590333008083900562116059482213200 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0056
        + (((3042446200885827143980184929855271742600521958465835523550222400 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0010
        + (((26048337538197587427341784052337276447838049045469267658245931000 : ℝ) / 1848498098909776820417318050352381630367444265404651750472184721751) : ℝ) * h0017
        + (((2517931686764697778821011788668453790270745821688908508254942500 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0018
        + (((3646654144320186840824373921785909528962594876379578584882888000 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0020
        + (((7242673677409610048668641308706804605641759445161508525772336000 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0025
        + (((5100164969750882103370536565571861175955373552427487973972709600 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0634
        + (((5508178167330952671640179490817610070031803436621687011890526368 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0035
        + (((4884184355691074760038653649524496352918488522402261354374600 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0649
        + (((4502607452229153860426671579361285257343718484721013794088000 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0652
        + (((16240577874535374152523277714717912224723636896544086623828000 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0659
        + (((22282581298481301140252103329472099241678578667128532002478625 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0668
        + (((22629553232318968662717911123125234730395417259116361323896000 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0670
        + (((14347291544088108162101682054334883252442050982875181398316000 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0686
        + (((50125677043296100182357515556154652829963044242360014561739200 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0691
        + (((34001099798339214022470243770479074506369157016183253159818064 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0698
        + (((86215127549947168485646056704385679599177074172938800 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0004
        + (((98784778983336866957774953238355016418888869164221625 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0619
        + (((309348872461670643209313273511743504351373117902804625 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0616
        + (((272946394387075260184392434315790583596013747348418375 : ℝ) / 1848498098909776820417318050352381630367444265404651750472184721751) : ℝ) * h0620
        + (((36310749972524112438106575961066432303384391974857875 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0567
        + (((82117455803784984285836483513461932862085109212100000 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0631
        + (((1877423434115800629101730818303995341280596966488582400 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0612
        + (((831170227560640744641415641274892840838489078480830400 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0062
        + (((2128472920336021489546317780693996251258094419648844000 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0574
        + (((1203216973116931302889469244951159314092569955148136768 : ℝ) / 264071156987110974345331150050340232909634895057807392924597817393) : ℝ) * h0575
    linarith only [contradiction]
  exact h0704

private theorem case_213111121l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 1, 2, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
    have h := fit 9
    change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((7 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((8 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0014 : 60 ≤ Y 3 := by
    dsimp only [Y]
    linarith only [p3.2.2.1]
  have h0015 : Y 3 ≤ 100 := by
    dsimp only [Y]
    linarith only [p3.2.2.2]
  have h0016 : 260 ≤ X 4 := by
    dsimp only [X]
    linarith only [p4.1]
  have h0017 : X 4 ≤ 300 := by
    dsimp only [X]
    linarith only [p4.2.1]
  have h0018 : 0 ≤ Y 4 := by
    dsimp only [Y]
    linarith only [p4.2.2.1]
  have h0019 : Y 4 ≤ 40 := by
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
  have h0032 : 0 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 100 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 200 ≤ Y 8 := by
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
  have h0040 : 160 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 200 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 260 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 300 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0050, h0051, h0055, h0056, h0060, h0062, h0065⟩ :=
    cut_213111121l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0024 h0025
      h0027 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0048
  obtain ⟨h0066, h0068, h0070, h0072, h0074, h0076, h0077, h0088⟩ :=
    cut_213111121l_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0007 h0010 h0020 h0021 h0023 h0024 h0026
      h0032 h0034 h0036 h0037 h0038 h0039 h0048 h0050 h0051 h0055 h0056 h0060
      h0062 h0065
  obtain ⟨h0143, h0144, h0145, h0146, h0147, h0148⟩ :=
    cut_213111121l_03 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018
      h0019 h0020 h0023 h0025 h0026 h0032 h0036 h0037 h0038 h0039 h0040 h0041
      h0042 h0043 h0048 h0051 h0055 h0060 h0062 h0066 h0068 h0070 h0076 h0077
      h0088
  obtain ⟨h0149, h0152, h0163, h0166, h0167, h0182, h0184, h0200, h0205, h0215, h0218⟩ :=
    cut_213111121l_04 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018
      h0019 h0020 h0023 h0025 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
      h0048 h0050 h0055 h0056 h0062 h0072 h0074 h0143 h0144 h0145 h0146 h0147
      h0148
  obtain ⟨h0219, h0220, h0221, h0222, h0224, h0227, h0238, h0241, h0242, h0248, h0257, h0259⟩ :=
    cut_213111121l_05 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018
      h0019 h0020 h0023 h0025 h0032 h0036 h0037 h0039 h0041 h0043 h0048 h0050
      h0055 h0056 h0060 h0062 h0072 h0074 h0149 h0152 h0163 h0166 h0167 h0182
      h0184 h0200 h0205 h0215 h0218
  obtain ⟨h0293, h0294, h0295, h0296, h0300, h0301, h0312, h0315, h0316⟩ :=
    cut_213111121l_06 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0014 h0017 h0018 h0020 h0023 h0025 h0032
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0048 h0050 h0055 h0056
      h0060 h0062 h0072 h0074 h0218 h0219 h0220 h0221 h0222 h0224 h0227 h0238
      h0241 h0242 h0248 h0257 h0259
  obtain ⟨h0322, h0331, h0333, h0349, h0354, h0367, h0368, h0369, h0370, h0371, h0372⟩ :=
    cut_213111121l_07 X Y dp
      h0000 h0002 h0004 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0020 h0023 h0025 h0032 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042
      h0043 h0048 h0050 h0056 h0060 h0062 h0293 h0294 h0295 h0296 h0300 h0301
      h0312 h0315 h0316
  obtain ⟨h0373, h0377, h0379, h0393, h0396, h0407, h0410, h0411, h0417, h0426⟩ :=
    cut_213111121l_08 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018
      h0019 h0020 h0023 h0025 h0032 h0035 h0036 h0039 h0040 h0042 h0043 h0048
      h0050 h0055 h0056 h0062 h0072 h0074 h0218 h0300 h0301 h0312 h0315 h0316
      h0322 h0331 h0333 h0349 h0354 h0367 h0368 h0369 h0370 h0371 h0372
  obtain ⟨h0428, h0444, h0449, h0459, h0462, h0463, h0464, h0465, h0466, h0467, h0468⟩ :=
    cut_213111121l_09 X Y dp
      h0000 h0002 h0004 h0010 h0012 h0013 h0014 h0015 h0017 h0018 h0020 h0023
      h0025 h0032 h0035 h0036 h0039 h0041 h0042 h0043 h0048 h0062 h0367 h0368
      h0369 h0370 h0372 h0373 h0377 h0379 h0393 h0396 h0407 h0410 h0411 h0417
      h0426
  obtain ⟨h0469, h0470, h0472, h0481, h0487, h0488, h0489⟩ :=
    cut_213111121l_10 X Y dp
      h0000 h0002 h0010 h0014 h0017 h0018 h0020 h0023 h0025 h0032 h0035 h0036
      h0039 h0041 h0042 h0043 h0368 h0393 h0396 h0407 h0410 h0417 h0426 h0428
      h0444 h0449 h0459 h0464 h0467 h0468
  obtain ⟨h0490, h0499, h0510, h0513, h0514, h0520, h0529, h0531, h0546, h0547, h0552⟩ :=
    cut_213111121l_11 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0013 h0014 h0015 h0017 h0018 h0020
      h0025 h0032 h0035 h0036 h0039 h0048 h0050 h0055 h0056 h0062 h0072 h0074
      h0218 h0368 h0462 h0463 h0464 h0465 h0466 h0469 h0470 h0487 h0488 h0489
  obtain ⟨h0565, h0566, h0567, h0568, h0569, h0570, h0571, h0572, h0573, h0574, h0575⟩ :=
    cut_213111121l_12 X Y dp
      h0000 h0002 h0004 h0010 h0012 h0013 h0014 h0017 h0018 h0020 h0025 h0032
      h0035 h0036 h0039 h0041 h0043 h0048 h0062 h0469 h0470 h0472 h0481 h0487
      h0490 h0499 h0510 h0513 h0514 h0520 h0529 h0531 h0546 h0547 h0552
  obtain ⟨h0580, h0581, h0598, h0602, h0603, h0604⟩ :=
    cut_213111121l_13 X Y dp
      h0012 h0013 h0014 h0020 h0025 h0032 h0035 h0036 h0039 h0062 h0489 h0565
      h0568 h0569 h0570 h0571 h0572 h0573 h0574 h0575
  obtain ⟨h0612, h0616, h0617, h0618, h0619⟩ :=
    cut_213111121l_14 X Y dp
      h0012 h0013 h0014 h0017 h0018 h0025 h0036 h0039 h0062 h0566 h0567 h0574
      h0575 h0602 h0603 h0604
  obtain ⟨h0620, h0622, h0623, h0625, h0626, h0628, h0630, h0631, h0632⟩ :=
    cut_213111121l_15 X Y dp
      h0004 h0007 h0010 h0012 h0014 h0020 h0032 h0035 h0048 h0050 h0055 h0056
      h0218 h0568 h0569 h0580 h0581 h0616 h0618 h0619
  obtain ⟨h0634, h0649, h0652, h0659, h0668, h0670, h0686, h0691, h0698⟩ :=
    cut_213111121l_16 X Y dp
      h0004 h0010 h0014 h0017 h0018 h0020 h0025 h0035 h0036 h0039 h0056 h0062
      h0567 h0574 h0575 h0580 h0581 h0598 h0612 h0616 h0617 h0619 h0620 h0622
      h0623 h0625 h0626 h0628 h0630 h0631 h0632
  have h0704 :=
    cut_213111121l_17 X Y
      h0004 h0010 h0017 h0018 h0020 h0025 h0035 h0056 h0062 h0567 h0574 h0575
      h0612 h0616 h0619 h0620 h0630 h0631 h0634 h0649 h0652 h0659 h0668 h0670
      h0686 h0691 h0698
  exact h0704

private theorem cut_213111121r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : 74 ≤ Y 3 ∧ 209 ≤ X 3 ∧ Y 6 ≤ 171 ∧ X 6 ≤ 176 := by
  have h0049 : 74 < (Y 3 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 3 - X 2)) (b := 90) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0011, h0014]
    · linarith only [h0048, h0009, h0012, h0013]
    · linarith only [h0048, h0009, h0012, h0013]
    · norm_num
  have h0050 : Y 2 ≤ 26 := by
    linarith only [h0049, h0015]
  have h0051 : 74 ≤ Y 3 := by
    linarith only [h0049, h0010]
  have h0054 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0050, h0051, h0015]
    · linarith only [h0010, h0050, h0051, h0015]
    · norm_num
  have h0056 : 209 ≤ X 3 := by
    linarith only [h0054, h0048]
  have h0061 : 59 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0025, h0036, h0037]
    · linarith only [h0024, h0025, h0036, h0037]
    · norm_num
  have h0062 : Y 6 ≤ 181 := by
    linarith only [h0061, h0039]
  have h0071 : 46 < (X 3 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 6)) (b := 107) (dp 6 3 (by decide))
    · linarith only [h0025, h0056]
    · linarith only [h0026, h0062, h0051, h0015]
    · linarith only [h0026, h0062, h0051, h0015]
    · norm_num
  have h0072 : X 6 ≤ 194 := by
    linarith only [h0071, h0013]
  have h0073 : 69 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 94) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0062, h0038]
    · linarith only [h0024, h0072, h0036, h0037]
    · linarith only [h0024, h0072, h0036, h0037]
    · norm_num
  have h0074 : Y 6 ≤ 171 := by
    linarith only [h0073, h0039]
  have h0075 : 64 < (X 3 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 6)) (b := 97) (dp 6 3 (by decide))
    · linarith only [h0072, h0056]
    · linarith only [h0026, h0074, h0051, h0015]
    · linarith only [h0026, h0074, h0051, h0015]
    · norm_num
  have h0076 : X 6 ≤ 176 := by
    linarith only [h0075, h0013]
  exact ⟨h0051, h0056, h0074, h0076⟩

private theorem cut_213111121r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0026 : 100 ≤ Y 6)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0051 : 74 ≤ Y 3)
    (h0056 : 209 ≤ X 3)
    (h0074 : Y 6 ≤ 171)
    (h0076 : X 6 ≤ 176)
    : Y 1 ≤ 83 ∧ X 1 ≤ 67 := by
  have h0077 : 88 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 76) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0074, h0038]
    · linarith only [h0024, h0076, h0036, h0037]
    · linarith only [h0024, h0076, h0036, h0037]
    · norm_num
  have h0078 : Y 6 ≤ 152 := by
    linarith only [h0077, h0039]
  have h0079 : 71 < (X 6 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 1)) (b := 92) (dp 1 6 (by decide))
    · linarith only [h0005, h0024]
    · linarith only [h0006, h0007, h0026, h0078]
    · linarith only [h0006, h0007, h0026, h0078]
    · norm_num
  have h0080 : 131 ≤ X 6 := by
    linarith only [h0079, h0004]
  have h0081 : 86 < (X 3 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 6)) (b := 78) (dp 6 3 (by decide))
    · linarith only [h0076, h0056]
    · linarith only [h0026, h0078, h0051, h0015]
    · linarith only [h0026, h0078, h0051, h0015]
    · norm_num
  have h0082 : X 6 ≤ 154 := by
    linarith only [h0081, h0013]
  have h0084 : 69 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 94) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0026]
    · linarith only [h0004, h0005, h0080, h0082]
    · linarith only [h0004, h0005, h0080, h0082]
    · norm_num
  have h0085 : Y 1 ≤ 83 := by
    linarith only [h0084, h0078]
  have h0086 : 129 ≤ Y 6 := by
    linarith only [h0084, h0006]
  have h0087 : 103 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 54) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0078, h0038]
    · linarith only [h0080, h0082, h0036, h0037]
    · linarith only [h0080, h0082, h0036, h0037]
    · norm_num
  have h0088 : Y 6 ≤ 137 := by
    linarith only [h0087, h0039]
  have h0097 : 87 < (X 6 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 1)) (b := 77) (dp 1 6 (by decide))
    · linarith only [h0005, h0080]
    · linarith only [h0006, h0085, h0086, h0088]
    · linarith only [h0006, h0085, h0086, h0088]
    · norm_num
  have h0098 : X 1 ≤ 67 := by
    linarith only [h0097, h0082]
  exact ⟨h0085, h0098⟩

private theorem cut_213111121r_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0006 : 60 ≤ Y 1)
    (h0085 : Y 1 ≤ 83)
    (h0098 : X 1 ≤ 67)
    : False := by
  have h0100 : False := by
    apply box_conflict (a := 67) (b := 83) (dp 0 1 (by decide))
    · linarith only [h0000, h0001, h0002, h0003, h0004, h0098, h0006, h0085]
    · linarith only [h0000, h0001, h0002, h0003, h0004, h0098, h0006, h0085]
    · linarith only [h0000, h0001, h0002, h0003, h0004, h0098, h0006, h0085]
    · linarith only [h0000, h0001, h0002, h0003, h0004, h0098, h0006, h0085]
    · norm_num
  exact h0100

private theorem case_213111121r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 1, 2, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p6 : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p9 : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
    have h := fit 9
    change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((7 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0051, h0056, h0074, h0076⟩ :=
    cut_213111121r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027 h0036
      h0037 h0038 h0039 h0048
  obtain ⟨h0085, h0098⟩ :=
    cut_213111121r_02 X Y dp
      h0004 h0005 h0006 h0007 h0013 h0015 h0024 h0026 h0036 h0037 h0038 h0039
      h0051 h0056 h0074 h0076
  have h0100 :=
    cut_213111121r_03 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0006 h0085 h0098
  exact h0100

/-- Closed corner boxes for `213 / 111 / 121` force a six-point strip. -/
theorem grid_pattern_213111121 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 1, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_213111121l x y fit sep h0).elim
  · exact (case_213111121r x y fit sep h0).elim

private theorem cut_312021203_01 (X Y : Fin 12 → ℝ)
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

private theorem case_312021203 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 2, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_312021203_01 X Y dp
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031
      h0044 h0045 h0046 h0047
  exact h0058

/-- Closed corner boxes for `312 / 021 / 203` force a six-point strip. -/
theorem grid_pattern_312021203 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 2, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312021203 x y fit sep).elim

def gridPatterns09 : List Pattern := [
  ![1, 2, 2, 1, 1, 0, 3, 1, 2],
  ![1, 2, 2, 1, 1, 1, 3, 0, 3],
  ![1, 2, 2, 2, 1, 0, 2, 0, 3],
  ![1, 2, 2, 3, 0, 1, 3, 0, 2],
  ![1, 3, 3, 1, 1, 0, 3, 1, 2],
  ![1, 3, 3, 1, 1, 1, 2, 0, 3],
  ![1, 3, 3, 2, 0, 1, 1, 1, 2],
  ![2, 1, 2, 1, 0, 1, 1, 3, 3],
  ![2, 1, 2, 1, 0, 2, 3, 1, 1],
  ![2, 1, 2, 1, 1, 0, 3, 1, 2],
  ![2, 1, 2, 1, 1, 1, 1, 1, 2],
  ![2, 1, 2, 1, 1, 1, 2, 1, 1],
  ![2, 1, 2, 2, 1, 0, 1, 1, 2],
  ![2, 1, 3, 0, 1, 1, 2, 1, 3],
  ![2, 1, 3, 0, 1, 3, 2, 1, 1],
  ![2, 1, 3, 1, 0, 3, 3, 1, 1],
  ![2, 1, 3, 1, 1, 1, 1, 2, 1],
  ![3, 1, 2, 0, 2, 1, 2, 0, 3]
]

theorem gridPatterns09_forces_strip {p : Pattern} (hp : p ∈ gridPatterns09)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  simp only [gridPatterns09, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_pattern_122110312 x y fit sep
  · exact grid_pattern_122111303 x y fit sep
  · exact grid_pattern_122210203 x y fit sep
  · exact grid_pattern_122301302 x y fit sep
  · exact grid_pattern_133110312 x y fit sep
  · exact grid_pattern_133111203 x y fit sep
  · exact grid_pattern_133201112 x y fit sep
  · exact grid_pattern_212101133 x y fit sep
  · exact grid_pattern_212102311 x y fit sep
  · exact grid_pattern_212110312 x y fit sep
  · exact grid_pattern_212111112 x y fit sep
  · exact grid_pattern_212111211 x y fit sep
  · exact grid_pattern_212210112 x y fit sep
  · exact grid_pattern_213011213 x y fit sep
  · exact grid_pattern_213013211 x y fit sep
  · exact grid_pattern_213103311 x y fit sep
  · exact grid_pattern_213111121 x y fit sep
  · exact grid_pattern_312021203 x y fit sep

end PackingResearch.Twelve.BottomGrid

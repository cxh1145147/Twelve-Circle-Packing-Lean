import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

private theorem cut_122201203_01 (X Y : Fin 12 → ℝ)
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
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    : 84 ≤ Y 2 ∧ X 2 ≤ 181 ∧ 142 ≤ Y 7 ∧ X 7 ≤ 237 ∧ 263 ≤ X 11 := by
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
  have h0064 : 83 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0052, h0018]
    · linarith only [h0059, h0013, h0016, h0017]
    · linarith only [h0059, h0013, h0016, h0017]
    · norm_num
  have h0065 : 83 ≤ Y 4 := by
    linarith only [h0064, h0014]
  have h0066 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0067 : 142 ≤ Y 7 := by
    linarith only [h0066, h0065]
  have h0068 : 63 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 98) (dp 7 11 (by decide))
    · linarith only [h0029, h0044]
    · linarith only [h0067, h0031, h0046, h0047]
    · linarith only [h0067, h0031, h0046, h0047]
    · norm_num
  have h0069 : X 7 ≤ 237 := by
    linarith only [h0068, h0045]
  have h0070 : 263 ≤ X 11 := by
    linarith only [h0068, h0028]
  exact ⟨h0053, h0058, h0067, h0069, h0070⟩

private theorem cut_122201203_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0028 : 200 ≤ X 7)
    (h0031 : Y 7 ≤ 200)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0053 : 84 ≤ Y 2)
    (h0058 : X 2 ≤ 181)
    (h0067 : 142 ≤ Y 7)
    (h0069 : X 7 ≤ 237)
    (h0070 : 263 ≤ X 11)
    : False := by
  have h0071 : 87 < (Y 7 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 7 - X 2)) (b := 77) (by simpa only [add_comm] using dp 2 7 (by decide : (2 : Fin 12) ≠ 7))
    · linarith only [h0011, h0067]
    · linarith only [h0008, h0058, h0028, h0069]
    · linarith only [h0008, h0058, h0028, h0069]
    · norm_num
  have h0072 : 171 ≤ Y 7 := by
    linarith only [h0071, h0053]
  have h0073 : 94 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 69) (dp 7 11 (by decide))
    · linarith only [h0069, h0070]
    · linarith only [h0072, h0031, h0046, h0047]
    · linarith only [h0072, h0031, h0046, h0047]
    · norm_num
  have h0074 : X 7 ≤ 206 := by
    linarith only [h0073, h0045]
  have h0075 : 294 ≤ X 11 := by
    linarith only [h0073, h0028]
  have h0076 : 59 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0046]
    · linarith only [h0028, h0074, h0075, h0045]
    · linarith only [h0028, h0074, h0075, h0045]
    · norm_num
  have h0077 : Y 7 ≤ 181 := by
    linarith only [h0076, h0047]
  have h0079 : False := by
    apply box_conflict (a := 46) (b := 97) (dp 2 7 (by decide))
    · linarith only [h0008, h0058, h0053, h0011, h0028, h0074, h0072, h0077]
    · linarith only [h0008, h0058, h0053, h0011, h0028, h0074, h0072, h0077]
    · linarith only [h0008, h0058, h0053, h0011, h0028, h0074, h0072, h0077]
    · linarith only [h0008, h0058, h0053, h0011, h0028, h0074, h0072, h0077]
    · norm_num
  exact h0079

private theorem case_122201203 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0053, h0058, h0067, h0069, h0070⟩ :=
    cut_122201203_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0028 h0029 h0030 h0031 h0044 h0045 h0046 h0047
  have h0079 :=
    cut_122201203_02 X Y dp
      h0008 h0011 h0028 h0031 h0045 h0046 h0047 h0053 h0058 h0067 h0069 h0070
  exact h0079

/-- Closed corner boxes for `122 / 201 / 203` force a six-point strip. -/
theorem grid_pattern_122201203 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122201203 x y fit sep).elim

private theorem cut_122210202_01 (X Y : Fin 12 → ℝ)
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
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : False := by
  have h0048 : 84 < (X 6 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 8)) (b := 80) (dp 8 6 (by decide))
    · linarith only [h0033, h0024]
    · linarith only [h0034, h0035, h0026, h0027]
    · linarith only [h0034, h0035, h0026, h0027]
    · norm_num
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
  have h0059 : False := by
    apply box_conflict (a := 97) (b := 55) (dp 7 10 (by decide))
    · linarith only [h0055, h0029, h0058, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0055, h0029, h0058, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0055, h0029, h0058, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0055, h0029, h0058, h0031, h0040, h0041, h0042, h0043]
    · norm_num
  exact h0059

private theorem case_122210202 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 1, 0, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0059 :=
    cut_122210202_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0040 h0041 h0042 h0043
  exact h0059

/-- Closed corner boxes for `122 / 210 / 202` force a six-point strip. -/
theorem grid_pattern_122210202 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 1, 0, 2, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122210202 x y fit sep).elim

private theorem cut_122301112_01 (X Y : Fin 12 → ℝ)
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
  have h0075 : 83 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0049, h0018]
    · linarith only [h0053, h0013, h0016, h0017]
    · linarith only [h0053, h0013, h0016, h0017]
    · norm_num
  have h0076 : 83 ≤ Y 4 := by
    linarith only [h0075, h0014]
  have h0077 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0078 : 142 ≤ Y 7 := by
    linarith only [h0077, h0076]
  have h0079 : 63 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 98) (dp 10 7 (by decide))
    · linarith only [h0041, h0028]
    · linarith only [h0042, h0043, h0078, h0031]
    · linarith only [h0042, h0043, h0078, h0031]
    · norm_num
  have h0080 : X 10 ≤ 237 := by
    linarith only [h0079, h0029]
  have h0081 : 263 ≤ X 7 := by
    linarith only [h0079, h0040]
  have h0082 : 109 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 40) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0078]
    · linarith only [h0016, h0017, h0081, h0029]
    · linarith only [h0016, h0017, h0081, h0029]
    · norm_num
  exact ⟨h0076, h0080, h0081, h0082⟩

private theorem cut_122301112_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0076 : 83 ≤ Y 4)
    (h0080 : X 10 ≤ 237)
    (h0081 : 263 ≤ X 7)
    (h0082 : 109 < (Y 7 - Y 4))
    : False := by
  have h0084 : 192 ≤ Y 7 := by
    linarith only [h0082, h0076]
  have h0085 : False := by
    apply box_conflict (a := 100) (b := 48) (dp 7 10 (by decide))
    · linarith only [h0081, h0029, h0084, h0031, h0040, h0080, h0042, h0043]
    · linarith only [h0081, h0029, h0084, h0031, h0040, h0080, h0042, h0043]
    · linarith only [h0081, h0029, h0084, h0031, h0040, h0080, h0042, h0043]
    · linarith only [h0081, h0029, h0084, h0031, h0040, h0080, h0042, h0043]
    · norm_num
  exact h0085

private theorem case_122301112 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0076, h0080, h0081, h0082⟩ :=
    cut_122301112_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0028 h0029 h0030 h0031 h0040 h0041 h0042 h0043
  have h0085 :=
    cut_122301112_02 X Y dp
      h0029 h0031 h0040 h0042 h0043 h0076 h0080 h0081 h0082
  exact h0085

/-- Closed corner boxes for `122 / 301 / 112` force a six-point strip. -/
theorem grid_pattern_122301112 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122301112 x y fit sep).elim

private theorem cut_122310113_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 60 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0028 : 100 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    : Y 3 ≤ 16 ∧ 84 ≤ Y 2 ∧ X 2 ≤ 181 ∧ 219 ≤ X 3 ∧ 167 ≤ Y 7 ∧ 226 ≤ Y 9 ∧ 90 < (X 10 - X 9) := by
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
  have h0056 : 83 < (Y 7 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 7 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 7 (by decide : (2 : Fin 12) ≠ 7))
    · linarith only [h0011, h0052]
    · linarith only [h0008, h0054, h0028, h0029]
    · linarith only [h0008, h0054, h0028, h0029]
    · norm_num
  have h0057 : 167 ≤ Y 7 := by
    linarith only [h0056, h0050]
  have h0058 : 59 < (Y 9 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 9 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 9 (by decide : (7 : Fin 12) ≠ 9))
    · linarith only [h0031, h0038]
    · linarith only [h0028, h0029, h0036, h0037]
    · linarith only [h0028, h0029, h0036, h0037]
    · norm_num
  have h0059 : 226 ≤ Y 9 := by
    linarith only [h0058, h0057]
  have h0060 : 90 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 74) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0059, h0039, h0042, h0043]
    · linarith only [h0059, h0039, h0042, h0043]
    · norm_num
  exact ⟨h0049, h0050, h0054, h0055, h0057, h0059, h0060⟩

private theorem cut_122310113_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 100)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 100 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 160 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 40)
    (h0022 : 160 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 60 ≤ X 6)
    (h0025 : X 6 ≤ 100)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0041 : X 10 ≤ 240)
    (h0050 : 84 ≤ Y 2)
    (h0054 : X 2 ≤ 181)
    (h0060 : 90 < (X 10 - X 9))
    : X 9 ≤ 150 ∧ X 6 ≤ 79 ∧ 162 ≤ X 2 ∧ Y 6 ≤ 115 ∧ 185 ≤ Y 5 ∧ 109 ≤ X 1 ∧ 244 ≤ Y 8 := by
  have h0061 : X 9 ≤ 150 := by
    linarith only [h0060, h0041]
  have h0062 : 102 < (X 2 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 6)) (b := 56) (dp 6 2 (by decide))
    · linarith only [h0025, h0008]
    · linarith only [h0026, h0027, h0050, h0011]
    · linarith only [h0026, h0027, h0050, h0011]
    · norm_num
  have h0063 : X 6 ≤ 79 := by
    linarith only [h0062, h0054]
  have h0064 : 162 ≤ X 2 := by
    linarith only [h0062, h0024]
  have h0065 : 85 < (Y 5 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 5 - X 6)) (b := 79) (by simpa only [add_comm] using dp 6 5 (by decide : (6 : Fin 12) ≠ 5))
    · linarith only [h0027, h0022]
    · linarith only [h0024, h0063, h0020, h0021]
    · linarith only [h0024, h0063, h0020, h0021]
    · norm_num
  have h0066 : Y 6 ≤ 115 := by
    linarith only [h0065, h0023]
  have h0067 : 185 ≤ Y 5 := by
    linarith only [h0065, h0026]
  have h0068 : 85 < (Y 6 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 6 - X 0)) (b := 79) (by simpa only [add_comm] using dp 0 6 (by decide : (0 : Fin 12) ≠ 6))
    · linarith only [h0003, h0026]
    · linarith only [h0000, h0001, h0024, h0063]
    · linarith only [h0000, h0001, h0024, h0063]
    · norm_num
  have h0069 : Y 0 ≤ 30 := by
    linarith only [h0068, h0066]
  have h0070 : 109 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 40) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0069, h0006, h0007]
    · linarith only [h0002, h0069, h0006, h0007]
    · norm_num
  have h0072 : 109 ≤ X 1 := by
    linarith only [h0070, h0000]
  have h0073 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0033]
    · linarith only [h0020, h0021, h0032, h0033]
    · norm_num
  have h0074 : 244 ≤ Y 8 := by
    linarith only [h0073, h0067]
  exact ⟨h0061, h0063, h0064, h0066, h0067, h0072, h0074⟩

private theorem cut_122310113_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0005 : X 1 ≤ 140)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0011 : Y 2 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 40)
    (h0023 : Y 5 ≤ 200)
    (h0028 : 100 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0031 : Y 7 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0050 : 84 ≤ Y 2)
    (h0054 : X 2 ≤ 181)
    (h0057 : 167 ≤ Y 7)
    (h0059 : 226 ≤ Y 9)
    (h0061 : X 9 ≤ 150)
    (h0064 : 162 ≤ X 2)
    (h0067 : 185 ≤ Y 5)
    (h0072 : 109 ≤ X 1)
    (h0074 : 244 ≤ Y 8)
    : Y 1 ≤ 9 ∧ 91 ≤ Y 2 ∧ X 7 ≤ 140 ∧ Y 7 ≤ 195 ∧ 272 ≤ Y 9 ∧ 113 < (X 9 - X 8) := by
  have h0075 : 90 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 74) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0074, h0035, h0059, h0039]
    · linarith only [h0074, h0035, h0059, h0039]
    · norm_num
  have h0076 : X 8 ≤ 60 := by
    linarith only [h0075, h0061]
  have h0077 : 99 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 60) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0074]
    · linarith only [h0020, h0021, h0032, h0076]
    · linarith only [h0020, h0021, h0032, h0076]
    · norm_num
  have h0078 : 284 ≤ Y 8 := by
    linarith only [h0077, h0067]
  have h0079 : 91 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 72) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0050]
    · linarith only [h0072, h0005, h0064, h0054]
    · linarith only [h0072, h0005, h0064, h0054]
    · norm_num
  have h0080 : Y 1 ≤ 9 := by
    linarith only [h0079, h0011]
  have h0081 : 91 ≤ Y 2 := by
    linarith only [h0079, h0006]
  have h0082 : 41 < (X 2 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 7)) (b := 109) (dp 7 2 (by decide))
    · linarith only [h0029, h0064]
    · linarith only [h0057, h0031, h0081, h0011]
    · linarith only [h0057, h0031, h0081, h0011]
    · norm_num
  have h0083 : X 7 ≤ 140 := by
    linarith only [h0082, h0054]
  have h0084 : 105 < (Y 9 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 9 - X 7)) (b := 50) (by simpa only [add_comm] using dp 7 9 (by decide : (7 : Fin 12) ≠ 9))
    · linarith only [h0031, h0059]
    · linarith only [h0028, h0083, h0036, h0061]
    · linarith only [h0028, h0083, h0036, h0061]
    · norm_num
  have h0085 : Y 7 ≤ 195 := by
    linarith only [h0084, h0039]
  have h0086 : 272 ≤ Y 9 := by
    linarith only [h0084, h0057]
  have h0087 : 113 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 28) (dp 8 9 (by decide))
    · linarith only [h0076, h0036]
    · linarith only [h0078, h0035, h0086, h0039]
    · linarith only [h0078, h0035, h0086, h0039]
    · norm_num
  exact ⟨h0080, h0081, h0083, h0085, h0086, h0087⟩

private theorem cut_122310113_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0005 : X 1 ≤ 140)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0024 : 60 ≤ X 6)
    (h0026 : 100 ≤ Y 6)
    (h0028 : 100 ≤ X 7)
    (h0032 : 0 ≤ X 8)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0049 : Y 3 ≤ 16)
    (h0054 : X 2 ≤ 181)
    (h0055 : 219 ≤ X 3)
    (h0057 : 167 ≤ Y 7)
    (h0061 : X 9 ≤ 150)
    (h0063 : X 6 ≤ 79)
    (h0064 : 162 ≤ X 2)
    (h0066 : Y 6 ≤ 115)
    (h0072 : 109 ≤ X 1)
    (h0080 : Y 1 ≤ 9)
    (h0081 : 91 ≤ Y 2)
    (h0083 : X 7 ≤ 140)
    (h0085 : Y 7 ≤ 195)
    (h0086 : 272 ≤ Y 9)
    (h0087 : 113 < (X 9 - X 8))
    : False := by
  have h0089 : 113 ≤ X 9 := by
    linarith only [h0087, h0032]
  have h0090 : 109 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 40) (dp 9 10 (by decide))
    · linarith only [h0061, h0040]
    · linarith only [h0086, h0039, h0042, h0043]
    · linarith only [h0086, h0039, h0042, h0043]
    · norm_num
  have h0091 : X 9 ≤ 131 := by
    linarith only [h0090, h0041]
  have h0096 : 67 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 95) (dp 6 7 (by decide))
    · linarith only [h0063, h0028]
    · linarith only [h0026, h0066, h0057, h0085]
    · linarith only [h0026, h0066, h0057, h0085]
    · norm_num
  have h0098 : 127 ≤ X 7 := by
    linarith only [h0096, h0024]
  have h0110 : 23384 ≤ 94 * (X 2 - X 1) + 182 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 22) (b := 72) (c := 82) (d := 100)
      (dp 1 2 (by decide))
      (by linarith only [h0072, h0005, h0006, h0080, h0064, h0054, h0081, h0011])
      (by linarith only [h0072, h0005, h0006, h0080, h0064, h0054, h0081, h0011])
      (by linarith only [h0072, h0005, h0006, h0080, h0064, h0054, h0081, h0011])
      (by linarith only [h0072, h0005, h0006, h0080, h0064, h0054, h0081, h0011])
    linarith only [step]
  have h0120 : 24064 ≤ 116 * (X 3 - X 2) + (-175 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 38) (b := 78) (c := (-100 : ℝ)) (d := (-75 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0064, h0054, h0081, h0011, h0055, h0013, h0014, h0049])
      (by linarith only [h0064, h0054, h0081, h0011, h0055, h0013, h0014, h0049])
      (by linarith only [h0064, h0054, h0081, h0011, h0055, h0013, h0014, h0049])
      (by linarith only [h0064, h0054, h0081, h0011, h0055, h0013, h0014, h0049])
    linarith only [step]
  have h0124 : 21756 ≤ (-76 : ℝ) * (X 7 - X 2) + 171 * (Y 7 - Y 2) := by
    have step := scaled_secant (a := (-54 : ℝ)) (b := (-22 : ℝ)) (c := 67) (d := 104)
      (dp 2 7 (by decide))
      (by linarith only [h0064, h0054, h0081, h0011, h0098, h0083, h0057, h0085])
      (by linarith only [h0064, h0054, h0081, h0011, h0098, h0083, h0057, h0085])
      (by linarith only [h0064, h0054, h0081, h0011, h0098, h0083, h0057, h0085])
      (by linarith only [h0064, h0054, h0081, h0011, h0098, h0083, h0057, h0085])
    linarith only [step]
  have h0156 : 23733 ≤ (-23 : ℝ) * (X 9 - X 7) + 210 * (Y 9 - Y 7) := by
    have step := scaled_secant (a := (-27 : ℝ)) (b := 4) (c := 77) (d := 133)
      (dp 7 9 (by decide))
      (by linarith only [h0098, h0083, h0057, h0085, h0089, h0091, h0086, h0039])
      (by linarith only [h0098, h0083, h0057, h0085, h0089, h0091, h0086, h0039])
      (by linarith only [h0098, h0083, h0057, h0085, h0089, h0091, h0086, h0039])
      (by linarith only [h0098, h0083, h0057, h0085, h0089, h0091, h0086, h0039])
    linarith only [step]
  have h0165 : False := by
    have contradiction : (1 : ℝ) ≤ 0 := by
      linear_combination (((12788929782657426926230800 : ℝ) / 1576818860120875952948460779) : ℝ) * h0072
        + (((3537363556905245745553200 : ℝ) / 225259837160125136135494397) : ℝ) * h0006
        + (((72212207924193581082970200 : ℝ) / 1576818860120875952948460779) : ℝ) * h0013
        + (((15562975845731375233398750 : ℝ) / 225259837160125136135494397) : ℝ) * h0014
        + (((44779684599506511524611200 : ℝ) / 1576818860120875952948460779) : ℝ) * h0098
        + (((14643593542214373894034800 : ℝ) / 1576818860120875952948460779) : ℝ) * h0089
        + (((19100339402888313774828000 : ℝ) / 225259837160125136135494397) : ℝ) * h0039
        + (((136052444496355605598200 : ℝ) / 1576818860120875952948460779) : ℝ) * h0110
        + (((622519033829255009335950 : ℝ) / 1576818860120875952948460779) : ℝ) * h0120
        + (((781885238699655663134977 : ℝ) / 1576818860120875952948460779) : ℝ) * h0124
        + (((636677980096277125827600 : ℝ) / 1576818860120875952948460779) : ℝ) * h0156
        + (((362323758481148 : ℝ) / 1576818860120875952948460779) : ℝ) * h0064
        + (((815228456582583 : ℝ) / 1576818860120875952948460779) : ℝ) * h0011
        + (((547055020387748 : ℝ) / 1576818860120875952948460779) : ℝ) * h0083
        + (((2577078027714933 : ℝ) / 1576818860120875952948460779) : ℝ) * h0057
    linarith only [contradiction]
  exact h0165

private theorem case_122310113 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 1, 0, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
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
  obtain ⟨h0049, h0050, h0054, h0055, h0057, h0059, h0060⟩ :=
    cut_122310113_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0028 h0029 h0030 h0031
      h0036 h0037 h0038 h0039 h0040 h0042 h0043
  obtain ⟨h0061, h0063, h0064, h0066, h0067, h0072, h0074⟩ :=
    cut_122310113_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0006 h0007 h0008 h0011 h0020 h0021 h0022
      h0023 h0024 h0025 h0026 h0027 h0032 h0033 h0034 h0041 h0050 h0054 h0060
  obtain ⟨h0080, h0081, h0083, h0085, h0086, h0087⟩ :=
    cut_122310113_03 X Y dp
      h0005 h0006 h0007 h0011 h0020 h0021 h0023 h0028 h0029 h0031 h0032 h0033
      h0035 h0036 h0039 h0050 h0054 h0057 h0059 h0061 h0064 h0067 h0072 h0074
  have h0165 :=
    cut_122310113_04 X Y dp
      h0005 h0006 h0011 h0013 h0014 h0024 h0026 h0028 h0032 h0039 h0040 h0041
      h0042 h0043 h0049 h0054 h0055 h0057 h0061 h0063 h0064 h0066 h0072 h0080
      h0081 h0083 h0085 h0086 h0087
  exact h0165

/-- Closed corner boxes for `122 / 310 / 113` force a six-point strip. -/
theorem grid_pattern_122310113 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 1, 0, 1, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122310113 x y fit sep).elim

private theorem cut_133111302_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_133111302_02 (X Y : Fin 12 → ℝ)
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
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0049 : Y 2 ≤ 16)
    (h0054 : X 10 ≤ 236)
    (h0055 : 264 ≤ X 7)
    (h0057 : X 2 ≤ 181)
    (h0060 : 167 ≤ Y 7)
    : 83 ≤ Y 1 ∧ 142 ≤ Y 6 ∧ X 6 ≤ 147 ∧ Y 6 ≤ 163 := by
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
  have h0079 : 77 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 87) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0078, h0036, h0037]
    · linarith only [h0024, h0078, h0036, h0037]
    · norm_num
  have h0080 : Y 6 ≤ 163 := by
    linarith only [h0079, h0039]
  exact ⟨h0074, h0076, h0078, h0080⟩

private theorem cut_133111302_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0007 : Y 1 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0074 : 83 ≤ Y 1)
    (h0076 : 142 ≤ Y 6)
    (h0078 : X 6 ≤ 147)
    (h0080 : Y 6 ≤ 163)
    : False := by
  have h0082 : False := by
    apply box_conflict (a := 47) (b := 80) (dp 1 6 (by decide))
    · linarith only [h0004, h0005, h0074, h0007, h0024, h0078, h0076, h0080]
    · linarith only [h0004, h0005, h0074, h0007, h0024, h0078, h0076, h0080]
    · linarith only [h0004, h0005, h0074, h0007, h0024, h0078, h0076, h0080]
    · linarith only [h0004, h0005, h0074, h0007, h0024, h0078, h0076, h0080]
    · norm_num
  exact h0082

private theorem case_133111302 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_133111302_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0028 h0029 h0030 h0031
      h0040 h0041 h0042 h0043
  obtain ⟨h0074, h0076, h0078, h0080⟩ :=
    cut_133111302_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0024 h0025 h0026 h0027 h0029 h0031
      h0036 h0037 h0038 h0039 h0040 h0042 h0043 h0049 h0054 h0055 h0057 h0060
  have h0082 :=
    cut_133111302_03 X Y dp
      h0004 h0005 h0007 h0024 h0074 h0076 h0078 h0080
  exact h0082

/-- Closed corner boxes for `133 / 111 / 302` force a six-point strip. -/
theorem grid_pattern_133111302 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133111302 x y fit sep).elim

private theorem cut_133210203_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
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
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    : 84 ≤ X 6 ∧ 84 ≤ Y 3 ∧ 148 ≤ Y 7 ∧ X 6 ≤ 96 ∧ 188 ≤ X 7 ∧ 66 < (Y 8 - Y 6) := by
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
  have h0051 : 84 < (Y 3 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 3 - X 2)) (b := 80) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0011, h0014]
    · linarith only [h0008, h0009, h0012, h0013]
    · linarith only [h0008, h0009, h0012, h0013]
    · norm_num
  have h0053 : 84 ≤ Y 3 := by
    linarith only [h0051, h0010]
  have h0054 : 59 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 100) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0030, h0031]
    · linarith only [h0026, h0027, h0030, h0031]
    · norm_num
  have h0055 : 143 ≤ X 7 := by
    linarith only [h0054, h0050]
  have h0056 : 64 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 97) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0030]
    · linarith only [h0012, h0013, h0055, h0029]
    · linarith only [h0012, h0013, h0055, h0029]
    · norm_num
  have h0057 : 148 ≤ Y 7 := by
    linarith only [h0056, h0053]
  have h0058 : 104 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 52) (dp 6 7 (by decide))
    · linarith only [h0025, h0055]
    · linarith only [h0026, h0027, h0057, h0031]
    · linarith only [h0026, h0027, h0057, h0031]
    · norm_num
  have h0059 : X 6 ≤ 96 := by
    linarith only [h0058, h0029]
  have h0060 : 188 ≤ X 7 := by
    linarith only [h0058, h0050]
  have h0061 : 66 < (Y 8 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 8 - X 6)) (b := 96) (by simpa only [add_comm] using dp 6 8 (by decide : (6 : Fin 12) ≠ 8))
    · linarith only [h0027, h0034]
    · linarith only [h0050, h0059, h0032, h0049]
    · linarith only [h0050, h0059, h0032, h0049]
    · norm_num
  exact ⟨h0050, h0053, h0057, h0059, h0060, h0061⟩

private theorem cut_133210203_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 40)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 140)
    (h0026 : 160 ≤ Y 6)
    (h0029 : X 7 ≤ 200)
    (h0031 : Y 7 ≤ 200)
    (h0035 : Y 8 ≤ 240)
    (h0050 : 84 ≤ X 6)
    (h0053 : 84 ≤ Y 3)
    (h0057 : 148 ≤ Y 7)
    (h0059 : X 6 ≤ 96)
    (h0060 : 188 ≤ X 7)
    (h0061 : 66 < (Y 8 - Y 6))
    : False := by
  have h0062 : Y 6 ≤ 174 := by
    linarith only [h0061, h0035]
  have h0064 : 104 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 52) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0057]
    · linarith only [h0012, h0013, h0060, h0029]
    · linarith only [h0012, h0013, h0060, h0029]
    · norm_num
  have h0066 : 188 ≤ Y 7 := by
    linarith only [h0064, h0053]
  have h0070 : 90 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 74) (dp 5 6 (by decide))
    · linarith only [h0021, h0050]
    · linarith only [h0022, h0023, h0026, h0062]
    · linarith only [h0022, h0023, h0026, h0062]
    · norm_num
  have h0071 : X 5 ≤ 6 := by
    linarith only [h0070, h0059]
  have h0072 : 90 ≤ X 6 := by
    linarith only [h0070, h0020]
  have h0076 : 66 < (Y 6 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 6 - X 5)) (b := 96) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0023, h0026]
    · linarith only [h0020, h0071, h0072, h0059]
    · linarith only [h0020, h0071, h0072, h0059]
    · norm_num
  have h0078 : 166 ≤ Y 6 := by
    linarith only [h0076, h0022]
  have h0079 : False := by
    apply box_conflict (a := 110) (b := 34) (dp 6 7 (by decide))
    · linarith only [h0072, h0059, h0078, h0062, h0060, h0029, h0066, h0031]
    · linarith only [h0072, h0059, h0078, h0062, h0060, h0029, h0066, h0031]
    · linarith only [h0072, h0059, h0078, h0062, h0060, h0029, h0066, h0031]
    · linarith only [h0072, h0059, h0078, h0062, h0060, h0029, h0066, h0031]
    · norm_num
  exact h0079

private theorem case_133210203 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 1, 0, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0053, h0057, h0059, h0060, h0061⟩ :=
    cut_133210203_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035
  have h0079 :=
    cut_133210203_02 X Y dp
      h0012 h0013 h0015 h0020 h0021 h0022 h0023 h0026 h0029 h0031 h0035 h0050
      h0053 h0057 h0059 h0060 h0061
  exact h0079

/-- Closed corner boxes for `133 / 210 / 203` force a six-point strip. -/
theorem grid_pattern_133210203 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 1, 0, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133210203 x y fit sep).elim

private theorem cut_212011212l_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : 94 < (X 6 - X 10) := by
  have h0049 : 74 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 90) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0048, h0004, h0005]
    · linarith only [h0008, h0048, h0004, h0005]
    · norm_num
  have h0050 : Y 2 ≤ 26 := by
    linarith only [h0049, h0007]
  have h0052 : 109 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 40) (dp 2 3 (by decide))
    · linarith only [h0048, h0012]
    · linarith only [h0010, h0050, h0014, h0015]
    · linarith only [h0010, h0050, h0014, h0015]
    · norm_num
  have h0054 : 209 ≤ X 3 := by
    linarith only [h0052, h0008]
  have h0063 : 72 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0015, h0018]
    · linarith only [h0054, h0013, h0016, h0017]
    · linarith only [h0054, h0013, h0016, h0017]
    · norm_num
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
  have h0068 : 41 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 109) (dp 10 6 (by decide))
    · linarith only [h0041, h0024]
    · linarith only [h0042, h0043, h0067, h0027]
    · linarith only [h0042, h0043, h0067, h0027]
    · norm_num
  have h0069 : 241 ≤ X 6 := by
    linarith only [h0068, h0040]
  have h0070 : 100 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 59) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0067]
    · linarith only [h0016, h0017, h0069, h0025]
    · linarith only [h0016, h0017, h0069, h0025]
    · norm_num
  have h0071 : 172 ≤ Y 6 := by
    linarith only [h0070, h0065]
  have h0072 : 94 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 68) (dp 10 6 (by decide))
    · linarith only [h0041, h0069]
    · linarith only [h0042, h0043, h0071, h0027]
    · linarith only [h0042, h0043, h0071, h0027]
    · norm_num
  exact h0072

private theorem cut_212011212l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0025 : X 6 ≤ 300)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0072 : 94 < (X 6 - X 10))
    : False := by
  have h0073 : X 10 ≤ 206 := by
    linarith only [h0072, h0025]
  have h0075 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0076 : X 9 ≤ 147 := by
    linarith only [h0075, h0073]
  have h0077 : 77 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 87) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0034]
    · linarith only [h0036, h0076, h0032, h0033]
    · linarith only [h0036, h0076, h0032, h0033]
    · norm_num
  have h0078 : Y 9 ≤ 223 := by
    linarith only [h0077, h0035]
  have h0080 : False := by
    apply box_conflict (a := 106) (b := 40) (dp 9 10 (by decide))
    · linarith only [h0036, h0076, h0038, h0078, h0040, h0073, h0042, h0043]
    · linarith only [h0036, h0076, h0038, h0078, h0040, h0073, h0042, h0043]
    · linarith only [h0036, h0076, h0038, h0078, h0040, h0073, h0042, h0043]
    · linarith only [h0036, h0076, h0038, h0078, h0040, h0073, h0042, h0043]
    · norm_num
  exact h0080

private theorem case_212011212l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0034 : 260 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 300 := by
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
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 240 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  have h0072 :=
    cut_212011212l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012 h0013 h0014 h0015 h0016
      h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0040 h0041 h0042 h0043 h0048
  have h0080 :=
    cut_212011212l_02 X Y dp
      h0025 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0042 h0043
      h0072
  exact h0080

private theorem cut_212011212r_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212011212r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0011 : Y 2 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0050 : Y 3 ≤ 26)
    (h0051 : 74 ≤ Y 2)
    (h0053 : 133 ≤ Y 5)
    (h0055 : X 2 ≤ 181)
    (h0056 : 209 ≤ X 3)
    (h0058 : X 1 ≤ 72)
    (h0059 : 169 ≤ X 2)
    (h0062 : 91 ≤ Y 1)
    : 92 ≤ Y 2 ∧ Y 10 ≤ 219 ∧ 59 < (Y 10 - Y 6) := by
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
  have h0068 : 86 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 78) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0053]
    · linarith only [h0004, h0058, h0020, h0067]
    · linarith only [h0004, h0058, h0020, h0067]
    · norm_num
  have h0069 : 177 ≤ Y 5 := by
    linarith only [h0068, h0062]
  have h0070 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0067, h0036, h0037]
    · linarith only [h0020, h0067, h0036, h0037]
    · norm_num
  have h0071 : 236 ≤ Y 9 := by
    linarith only [h0070, h0069]
  have h0072 : 97 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 64) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0071, h0039]
    · linarith only [h0034, h0035, h0071, h0039]
    · norm_num
  have h0073 : 157 ≤ X 9 := by
    linarith only [h0072, h0032]
  have h0074 : 81 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 83) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0071]
    · linarith only [h0040, h0041, h0073, h0037]
    · linarith only [h0040, h0041, h0073, h0037]
    · norm_num
  have h0075 : Y 10 ≤ 219 := by
    linarith only [h0074, h0039]
  have h0077 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0024, h0025, h0040, h0041]
    · linarith only [h0024, h0025, h0040, h0041]
    · norm_num
  exact ⟨h0065, h0075, h0077⟩

private theorem cut_212011212r_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0055 : X 2 ≤ 181)
    (h0059 : 169 ≤ X 2)
    (h0065 : 92 ≤ Y 2)
    (h0075 : Y 10 ≤ 219)
    (h0077 : 59 < (Y 10 - Y 6))
    : False := by
  have h0078 : Y 6 ≤ 160 := by
    linarith only [h0077, h0075]
  have h0079 : 94 < (X 6 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 2)) (b := 68) (dp 2 6 (by decide))
    · linarith only [h0055, h0024]
    · linarith only [h0065, h0011, h0026, h0078]
    · linarith only [h0065, h0011, h0026, h0078]
    · norm_num
  have h0080 : 263 ≤ X 6 := by
    linarith only [h0079, h0059]
  have h0081 : False := by
    apply box_conflict (a := 40) (b := 100) (dp 4 6 (by decide))
    · linarith only [h0016, h0017, h0018, h0019, h0080, h0025, h0026, h0078]
    · linarith only [h0016, h0017, h0018, h0019, h0080, h0025, h0026, h0078]
    · linarith only [h0016, h0017, h0018, h0019, h0080, h0025, h0026, h0078]
    · linarith only [h0016, h0017, h0018, h0019, h0080, h0025, h0026, h0078]
    · norm_num
  exact h0081

private theorem case_212011212r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0034 : 260 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 300 := by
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
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 240 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0050, h0051, h0053, h0055, h0056, h0058, h0059, h0062⟩ :=
    cut_212011212r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0048
  obtain ⟨h0065, h0075, h0077⟩ :=
    cut_212011212r_02 X Y dp
      h0004 h0007 h0011 h0013 h0014 h0020 h0021 h0023 h0024 h0025 h0027 h0032
      h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0050
      h0051 h0053 h0055 h0056 h0058 h0059 h0062
  have h0081 :=
    cut_212011212r_03 X Y dp
      h0011 h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0055 h0059 h0065 h0075
      h0077
  exact h0081

/-- Closed corner boxes for `212 / 011 / 212` force a six-point strip. -/
theorem grid_pattern_212011212 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212011212l x y fit sep h0).elim
  · exact (case_212011212r x y fit sep h0).elim

private theorem cut_212101212l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212101212l_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212101212l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_212101212l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0028
      h0029 h0030 h0031 h0048
  have h0065 :=
    cut_212101212l_02 X Y dp
      h0004 h0005 h0021 h0031 h0051 h0057 h0058 h0061 h0062
  exact h0065

private theorem cut_212101212r_01 (X Y : Fin 12 → ℝ)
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
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0030 : 200 ≤ Y 7)
    (h0031 : Y 7 ≤ 240)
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
  have h0052 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0051, h0011, h0014, h0050]
    · linarith only [h0051, h0011, h0014, h0050]
    · norm_num
  have h0053 : X 2 ≤ 181 := by
    linarith only [h0052, h0013]
  have h0055 : 109 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 40) (dp 1 2 (by decide))
    · linarith only [h0005, h0048]
    · linarith only [h0006, h0007, h0051, h0011]
    · linarith only [h0006, h0007, h0051, h0011]
    · norm_num
  have h0056 : X 1 ≤ 72 := by
    linarith only [h0055, h0053]
  have h0058 : 91 < (Y 1 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 1 - X 0)) (b := 72) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0006]
    · linarith only [h0000, h0001, h0004, h0056]
    · linarith only [h0000, h0001, h0004, h0056]
    · norm_num
  have h0060 : 91 ≤ Y 1 := by
    linarith only [h0058, h0002]
  have h0061 : 91 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 72) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0056, h0020, h0021]
    · linarith only [h0004, h0056, h0020, h0021]
    · norm_num
  have h0062 : 182 ≤ Y 5 := by
    linarith only [h0061, h0060]
  have h0063 : False := by
    apply box_conflict (a := 100) (b := 58) (dp 5 7 (by decide))
    · linarith only [h0020, h0021, h0062, h0023, h0028, h0029, h0030, h0031]
    · linarith only [h0020, h0021, h0062, h0023, h0028, h0029, h0030, h0031]
    · linarith only [h0020, h0021, h0062, h0023, h0028, h0029, h0030, h0031]
    · linarith only [h0020, h0021, h0062, h0023, h0028, h0029, h0030, h0031]
    · norm_num
  exact h0063

private theorem case_212101212r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p7 : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12 := by
    have h := fit 7
    change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  have h0063 :=
    cut_212101212r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0028 h0029 h0030 h0031 h0048
  exact h0063

/-- Closed corner boxes for `212 / 101 / 212` force a six-point strip. -/
theorem grid_pattern_212101212 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212101212l x y fit sep h0).elim
  · exact (case_212101212r x y fit sep h0).elim

private theorem cut_212102131_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 240)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0044 : 200 ≤ X 11)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    : X 6 ≤ 216 ∧ 284 ≤ X 4 ∧ Y 4 ≤ 81 ∧ 119 ≤ Y 6 ∧ Y 6 ≤ 138 ∧ 221 ≤ Y 10 ∧ 185 ≤ X 10 ∧ 270 ≤ X 11 := by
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
  have h0054 : 102 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 56) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0024, h0049, h0040, h0041]
    · linarith only [h0024, h0049, h0040, h0041]
    · norm_num
  have h0055 : Y 6 ≤ 138 := by
    linarith only [h0054, h0043]
  have h0056 : 221 ≤ Y 10 := by
    linarith only [h0054, h0053]
  have h0057 : 85 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 79) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0056, h0043]
    · linarith only [h0038, h0039, h0056, h0043]
    · norm_num
  have h0059 : 185 ≤ X 10 := by
    linarith only [h0057, h0036]
  have h0060 : 85 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 79) (dp 10 11 (by decide))
    · linarith only [h0041, h0044]
    · linarith only [h0056, h0043, h0046, h0047]
    · linarith only [h0056, h0043, h0046, h0047]
    · norm_num
  have h0061 : 270 ≤ X 11 := by
    linarith only [h0060, h0059]
  exact ⟨h0049, h0050, h0052, h0053, h0055, h0056, h0059, h0061⟩

private theorem cut_212102131_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0008 : 100 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0024 : 200 ≤ X 6)
    (h0028 : 260 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 160 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0041 : X 10 ≤ 200)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0049 : X 6 ≤ 216)
    (h0050 : 284 ≤ X 4)
    (h0052 : Y 4 ≤ 81)
    (h0053 : 119 ≤ Y 6)
    (h0055 : Y 6 ≤ 138)
    (h0056 : 221 ≤ Y 10)
    (h0059 : 185 ≤ X 10)
    (h0061 : 270 ≤ X 11)
    : Y 3 ≤ 17 ∧ X 3 ≤ 217 ∧ X 2 ≤ 158 ∧ 63 < (Y 1 - Y 2) := by
  have h0062 : 109 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 40) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0046]
    · linarith only [h0028, h0029, h0061, h0045]
    · linarith only [h0028, h0029, h0061, h0045]
    · norm_num
  have h0063 : Y 7 ≤ 191 := by
    linarith only [h0062, h0047]
  have h0067 : 91 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 72) (dp 6 7 (by decide))
    · linarith only [h0049, h0028]
    · linarith only [h0053, h0055, h0030, h0063]
    · linarith only [h0053, h0055, h0030, h0063]
    · norm_num
  have h0068 : X 6 ≤ 209 := by
    linarith only [h0067, h0029]
  have h0070 : 114 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 24) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0055, h0056]
    · linarith only [h0024, h0068, h0059, h0041]
    · linarith only [h0024, h0068, h0059, h0041]
    · norm_num
  have h0071 : Y 6 ≤ 126 := by
    linarith only [h0070, h0043]
  have h0075 : 109 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 40) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0053]
    · linarith only [h0012, h0013, h0024, h0068]
    · linarith only [h0012, h0013, h0024, h0068]
    · norm_num
  have h0076 : Y 3 ≤ 17 := by
    linarith only [h0075, h0071]
  have h0077 : 83 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 81) (dp 3 4 (by decide))
    · linarith only [h0013, h0050]
    · linarith only [h0014, h0076, h0018, h0052]
    · linarith only [h0014, h0076, h0018, h0052]
    · norm_num
  have h0078 : X 3 ≤ 217 := by
    linarith only [h0077, h0017]
  have h0079 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0076]
    · linarith only [h0010, h0011, h0014, h0076]
    · norm_num
  have h0080 : X 2 ≤ 158 := by
    linarith only [h0079, h0078]
  have h0081 : 63 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 98) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0080, h0004, h0005]
    · linarith only [h0008, h0080, h0004, h0005]
    · norm_num
  exact ⟨h0076, h0078, h0080, h0081⟩

private theorem cut_212102131_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0014 : 0 ≤ Y 3)
    (h0076 : Y 3 ≤ 17)
    (h0078 : X 3 ≤ 217)
    (h0080 : X 2 ≤ 158)
    (h0081 : 63 < (Y 1 - Y 2))
    : False := by
  have h0082 : Y 2 ≤ 37 := by
    linarith only [h0081, h0007]
  have h0084 : 110 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 37) (dp 2 3 (by decide))
    · linarith only [h0080, h0012]
    · linarith only [h0010, h0082, h0014, h0076]
    · linarith only [h0010, h0082, h0014, h0076]
    · norm_num
  have h0085 : X 2 ≤ 107 := by
    linarith only [h0084, h0078]
  have h0087 : False := by
    apply box_conflict (a := 107) (b := 40) (dp 0 2 (by decide))
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0085, h0010, h0082]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0085, h0010, h0082]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0085, h0010, h0082]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0085, h0010, h0082]
    · norm_num
  exact h0087

private theorem case_212102131 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 2, 1, 3, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p7 : (13 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (8 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((13 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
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
  have h0028 : 260 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 300 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 160 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 200 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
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
  obtain ⟨h0049, h0050, h0052, h0053, h0055, h0056, h0059, h0061⟩ :=
    cut_212102131_01 X Y dp
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043 h0044 h0046 h0047
  obtain ⟨h0076, h0078, h0080, h0081⟩ :=
    cut_212102131_02 X Y dp
      h0004 h0005 h0006 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0017
      h0018 h0024 h0028 h0029 h0030 h0031 h0041 h0043 h0045 h0046 h0047 h0049
      h0050 h0052 h0053 h0055 h0056 h0059 h0061
  have h0087 :=
    cut_212102131_03 X Y dp
      h0000 h0001 h0002 h0003 h0007 h0008 h0010 h0012 h0014 h0076 h0078 h0080
      h0081
  exact h0087

/-- Closed corner boxes for `212 / 102 / 131` force a six-point strip. -/
theorem grid_pattern_212102131 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 2, 1, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212102131 x y fit sep).elim

private theorem cut_212102211_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212102211_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212102211 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 2, 2, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
    cut_212102211_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027
  have h0066 :=
    cut_212102211_02 X Y dp
      h0000 h0001 h0002 h0003 h0008 h0010 h0061 h0064
  exact h0066

/-- Closed corner boxes for `212 / 102 / 211` force a six-point strip. -/
theorem grid_pattern_212102211 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 2, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212102211 x y fit sep).elim

private theorem cut_212111113l_01 (X Y : Fin 12 → ℝ)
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
    (h0048 : X 2 ≤ 150)
    : Y 2 ≤ 26 ∧ X 2 ≤ 131 ∧ 209 ≤ X 3 ∧ X 1 ≤ 72 ∧ 119 ≤ X 2 ∧ Y 0 ≤ 9 ∧ 91 ≤ Y 1 ∧ 59 < (X 1 - X 0) := by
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
  have h0054 : 109 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 40) (dp 2 3 (by decide))
    · linarith only [h0048, h0012]
    · linarith only [h0010, h0050, h0014, h0015]
    · linarith only [h0010, h0050, h0014, h0015]
    · norm_num
  have h0055 : X 2 ≤ 131 := by
    linarith only [h0054, h0013]
  have h0056 : 209 ≤ X 3 := by
    linarith only [h0054, h0008]
  have h0057 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0051, h0007, h0010, h0050]
    · linarith only [h0051, h0007, h0010, h0050]
    · norm_num
  have h0058 : X 1 ≤ 72 := by
    linarith only [h0057, h0055]
  have h0059 : 119 ≤ X 2 := by
    linarith only [h0057, h0004]
  have h0060 : 91 < (Y 1 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 1 - X 0)) (b := 72) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0051]
    · linarith only [h0000, h0001, h0004, h0058]
    · linarith only [h0000, h0001, h0004, h0058]
    · norm_num
  have h0061 : Y 0 ≤ 9 := by
    linarith only [h0060, h0007]
  have h0062 : 91 ≤ Y 1 := by
    linarith only [h0060, h0002]
  have h0069 : 59 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 100) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0061, h0062, h0007]
    · linarith only [h0002, h0061, h0062, h0007]
    · norm_num
  exact ⟨h0050, h0055, h0056, h0058, h0059, h0061, h0062, h0069⟩

private theorem cut_212111113l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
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
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0050 : Y 2 ≤ 26)
    (h0055 : X 2 ≤ 131)
    (h0056 : 209 ≤ X 3)
    (h0058 : X 1 ≤ 72)
    (h0059 : 119 ≤ X 2)
    (h0069 : 59 < (X 1 - X 0))
    : X 0 ≤ 13 ∧ 131 ≤ Y 7 ∧ X 7 ≤ 259 ∧ X 2 ≤ 127 ∧ 232 ≤ X 3 ∧ 94 < (Y 4 - Y 3) ∧ Y 3 ≤ 6 := by
  have h0070 : X 0 ≤ 13 := by
    linarith only [h0069, h0058]
  have h0071 : 72 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0015, h0018]
    · linarith only [h0056, h0013, h0016, h0017]
    · linarith only [h0056, h0013, h0016, h0017]
    · norm_num
  have h0072 : Y 3 ≤ 28 := by
    linarith only [h0071, h0019]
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
  have h0076 : 41 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 109) (dp 7 11 (by decide))
    · linarith only [h0029, h0044]
    · linarith only [h0075, h0031, h0046, h0047]
    · linarith only [h0075, h0031, h0046, h0047]
    · norm_num
  have h0077 : X 7 ≤ 259 := by
    linarith only [h0076, h0045]
  have h0078 : 113 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 28) (dp 2 3 (by decide))
    · linarith only [h0055, h0056]
    · linarith only [h0010, h0050, h0014, h0072]
    · linarith only [h0010, h0050, h0014, h0072]
    · norm_num
  have h0079 : X 2 ≤ 127 := by
    linarith only [h0078, h0013]
  have h0080 : 232 ≤ X 3 := by
    linarith only [h0078, h0059]
  have h0081 : 94 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 68) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0072, h0073]
    · linarith only [h0080, h0013, h0016, h0017]
    · linarith only [h0080, h0013, h0016, h0017]
    · norm_num
  have h0082 : Y 3 ≤ 6 := by
    linarith only [h0081, h0019]
  exact ⟨h0070, h0075, h0077, h0079, h0080, h0081, h0082⟩

private theorem cut_212111113l_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0031 : Y 7 ≤ 200)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0050 : Y 2 ≤ 26)
    (h0058 : X 1 ≤ 72)
    (h0059 : 119 ≤ X 2)
    (h0062 : 91 ≤ Y 1)
    (h0075 : 131 ≤ Y 7)
    (h0077 : X 7 ≤ 259)
    (h0079 : X 2 ≤ 127)
    (h0080 : 232 ≤ X 3)
    (h0081 : 94 < (Y 4 - Y 3))
    (h0082 : Y 3 ≤ 6)
    : 94 ≤ Y 4 ∧ 291 ≤ X 4 ∧ 95 ≤ Y 1 ∧ 153 ≤ Y 7 ∧ X 7 ≤ 223 ∧ 277 ≤ X 11 ∧ X 6 ≤ 164 ∧ 52 < (Y 6 - Y 1) := by
  have h0083 : 94 ≤ Y 4 := by
    linarith only [h0081, h0014]
  have h0084 : 59 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 100) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0014, h0082, h0083, h0019]
    · linarith only [h0014, h0082, h0083, h0019]
    · norm_num
  have h0085 : 291 ≤ X 4 := by
    linarith only [h0084, h0080]
  have h0086 : 95 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 67) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0050, h0062]
    · linarith only [h0059, h0079, h0004, h0058]
    · linarith only [h0059, h0079, h0004, h0058]
    · norm_num
  have h0088 : 95 ≤ Y 1 := by
    linarith only [h0086, h0010]
  have h0089 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0075]
    · linarith only [h0085, h0017, h0028, h0077]
    · linarith only [h0085, h0017, h0028, h0077]
    · norm_num
  have h0090 : 153 ≤ Y 7 := by
    linarith only [h0089, h0083]
  have h0091 : 77 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 87) (dp 7 11 (by decide))
    · linarith only [h0077, h0044]
    · linarith only [h0090, h0031, h0046, h0047]
    · linarith only [h0090, h0031, h0046, h0047]
    · norm_num
  have h0092 : X 7 ≤ 223 := by
    linarith only [h0091, h0045]
  have h0093 : 277 ≤ X 11 := by
    linarith only [h0091, h0028]
  have h0094 : 59 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 100) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0090, h0031]
    · linarith only [h0026, h0027, h0090, h0031]
    · norm_num
  have h0095 : X 6 ≤ 164 := by
    linarith only [h0094, h0092]
  have h0096 : 52 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 104) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0026]
    · linarith only [h0004, h0058, h0024, h0095]
    · linarith only [h0004, h0058, h0024, h0095]
    · norm_num
  exact ⟨h0083, h0085, h0088, h0090, h0092, h0093, h0095, h0096⟩

private theorem cut_212111113l_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0031 : Y 7 ≤ 200)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0058 : X 1 ≤ 72)
    (h0061 : Y 0 ≤ 9)
    (h0070 : X 0 ≤ 13)
    (h0088 : 95 ≤ Y 1)
    (h0090 : 153 ≤ Y 7)
    (h0092 : X 7 ≤ 223)
    (h0095 : X 6 ≤ 164)
    (h0096 : 52 < (Y 6 - Y 1))
    : X 6 ≤ 120 ∧ 203 ≤ X 7 ∧ 194 ≤ Y 6 ∧ 253 ≤ Y 9 ∧ X 9 ≤ 134 ∧ 206 ≤ X 10 ∧ 25584 ≤ 119 * (X 1 - X 0) + 186 * (Y 1 - Y 0) ∧ 25150 ≤ 88 * (X 6 - X 1) + 199 * (Y 6 - Y 1) := by
  have h0097 : 147 ≤ Y 6 := by
    linarith only [h0096, h0088]
  have h0098 : 103 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 53) (dp 6 7 (by decide))
    · linarith only [h0095, h0028]
    · linarith only [h0097, h0027, h0090, h0031]
    · linarith only [h0097, h0027, h0090, h0031]
    · norm_num
  have h0099 : X 6 ≤ 120 := by
    linarith only [h0098, h0092]
  have h0100 : 203 ≤ X 7 := by
    linarith only [h0098, h0024]
  have h0101 : 99 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 60) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0097]
    · linarith only [h0004, h0058, h0024, h0099]
    · linarith only [h0004, h0058, h0024, h0099]
    · norm_num
  have h0102 : 194 ≤ Y 6 := by
    linarith only [h0101, h0088]
  have h0103 : 59 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0099, h0036, h0037]
    · linarith only [h0024, h0099, h0036, h0037]
    · norm_num
  have h0104 : 253 ≤ Y 9 := by
    linarith only [h0103, h0102]
  have h0105 : 106 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 47) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0104, h0039, h0042, h0043]
    · linarith only [h0104, h0039, h0042, h0043]
    · norm_num
  have h0106 : X 9 ≤ 134 := by
    linarith only [h0105, h0041]
  have h0107 : 206 ≤ X 10 := by
    linarith only [h0105, h0036]
  have h0108 : 25584 ≤ 119 * (X 1 - X 0) + 186 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 47) (b := 72) (c := 86) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0070, h0002, h0061, h0004, h0058, h0088, h0007])
      (by linarith only [h0000, h0070, h0002, h0061, h0004, h0058, h0088, h0007])
      (by linarith only [h0000, h0070, h0002, h0061, h0004, h0058, h0088, h0007])
      (by linarith only [h0000, h0070, h0002, h0061, h0004, h0058, h0088, h0007])
    linarith only [step]
  have h0123 : 25150 ≤ 88 * (X 6 - X 1) + 199 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 60) (c := 94) (d := 105)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0058, h0088, h0007, h0024, h0099, h0102, h0027])
      (by linarith only [h0004, h0058, h0088, h0007, h0024, h0099, h0102, h0027])
      (by linarith only [h0004, h0058, h0088, h0007, h0024, h0099, h0102, h0027])
      (by linarith only [h0004, h0058, h0088, h0007, h0024, h0099, h0102, h0027])
    linarith only [step]
  exact ⟨h0099, h0100, h0102, h0104, h0106, h0107, h0108, h0123⟩

private theorem cut_212111113l_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0031 : Y 7 ≤ 200)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0058 : X 1 ≤ 72)
    (h0061 : Y 0 ≤ 9)
    (h0070 : X 0 ≤ 13)
    (h0083 : 94 ≤ Y 4)
    (h0085 : 291 ≤ X 4)
    (h0088 : 95 ≤ Y 1)
    (h0090 : 153 ≤ Y 7)
    (h0092 : X 7 ≤ 223)
    (h0093 : 277 ≤ X 11)
    (h0099 : X 6 ≤ 120)
    (h0100 : 203 ≤ X 7)
    (h0102 : 194 ≤ Y 6)
    (h0104 : 253 ≤ Y 9)
    (h0106 : X 9 ≤ 134)
    (h0107 : 206 ≤ X 10)
    (h0108 : 25584 ≤ 119 * (X 1 - X 0) + 186 * (Y 1 - Y 0))
    (h0123 : 25150 ≤ 88 * (X 6 - X 1) + 199 * (Y 6 - Y 1))
    : False := by
  have h0148 : 25814 ≤ (-165 : ℝ) * (X 7 - X 4) + 159 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-97 : ℝ)) (b := (-68 : ℝ)) (c := 53) (d := 106)
      (dp 4 7 (by decide))
      (by linarith only [h0085, h0017, h0083, h0019, h0100, h0092, h0090, h0031])
      (by linarith only [h0085, h0017, h0083, h0019, h0100, h0092, h0090, h0031])
      (by linarith only [h0085, h0017, h0083, h0019, h0100, h0092, h0090, h0031])
      (by linarith only [h0085, h0017, h0083, h0019, h0100, h0092, h0090, h0031])
    linarith only [step]
  have h0159 : 23527 ≤ 206 * (X 7 - X 6) + (-41 : ℝ) * (Y 7 - Y 6) := by
    have step := scaled_secant (a := 83) (b := 123) (c := (-47 : ℝ)) (d := 6)
      (dp 6 7 (by decide))
      (by linarith only [h0024, h0099, h0102, h0027, h0100, h0092, h0090, h0031])
      (by linarith only [h0024, h0099, h0102, h0027, h0100, h0092, h0090, h0031])
      (by linarith only [h0024, h0099, h0102, h0027, h0100, h0092, h0090, h0031])
      (by linarith only [h0024, h0099, h0102, h0027, h0100, h0092, h0090, h0031])
    linarith only [step]
  have h0161 : 18538 ≤ 14 * (X 9 - X 6) + 159 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-20 : ℝ)) (b := 34) (c := 53) (d := 106)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0099, h0102, h0027, h0036, h0106, h0104, h0039])
      (by linarith only [h0024, h0099, h0102, h0027, h0036, h0106, h0104, h0039])
      (by linarith only [h0024, h0099, h0102, h0027, h0036, h0106, h0104, h0039])
      (by linarith only [h0024, h0099, h0102, h0027, h0036, h0106, h0104, h0039])
    linarith only [step]
  have h0167 : 18838 ≤ 151 * (X 11 - X 7) + 87 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := 54) (b := 97) (c := 0) (d := 87)
      (dp 7 11 (by decide))
      (by linarith only [h0100, h0092, h0090, h0031, h0093, h0045, h0046, h0047])
      (by linarith only [h0100, h0092, h0090, h0031, h0093, h0045, h0046, h0047])
      (by linarith only [h0100, h0092, h0090, h0031, h0093, h0045, h0046, h0047])
      (by linarith only [h0100, h0092, h0090, h0031, h0093, h0045, h0046, h0047])
    linarith only [step]
  have h0171 : 21800 ≤ 212 * (X 10 - X 9) + 7 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 72) (b := 140) (c := (-40 : ℝ)) (d := 47)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0106, h0104, h0039, h0107, h0041, h0042, h0043])
      (by linarith only [h0036, h0106, h0104, h0039, h0107, h0041, h0042, h0043])
      (by linarith only [h0036, h0106, h0104, h0039, h0107, h0041, h0042, h0043])
      (by linarith only [h0036, h0106, h0104, h0039, h0107, h0041, h0042, h0043])
    linarith only [step]
  have h0173 : 19078 ≤ 131 * (X 11 - X 10) + (-120 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 37) (b := 94) (c := (-100 : ℝ)) (d := (-20 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0107, h0041, h0042, h0043, h0093, h0045, h0046, h0047])
      (by linarith only [h0107, h0041, h0042, h0043, h0093, h0045, h0046, h0047])
      (by linarith only [h0107, h0041, h0042, h0043, h0093, h0045, h0046, h0047])
      (by linarith only [h0107, h0041, h0042, h0043, h0093, h0045, h0046, h0047])
    linarith only [step]
  have h0174 : False := by
    have contradiction : (1 : ℝ) ≤ 0 := by
      linear_combination (((90719120665574395551246519770726642269632327095605158797636354590193362565492441730 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0000
        + (((141796272636869187278722526453133173406135344201514270914169926823810824468244633600 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0002
        + (((63352647959010950312051484558523429269404431930864783467998347519381960028516970390 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0088
        + (((34801765361067832244673002357726415180884024460559445748513405227028509724255959735 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0017
        + (((33536246620655379418645910213142768959172274392573825455279464255991778969684068520 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0083
        + (((26300159153630062123654185432772387602325339641450768357481561672733935118328962880 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0102
        + (((244494768826040979576135426066074350620908718250858046462113453694370309032497506480 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0039
        + (((20490557543985606164660313264830617748851209092542374647796765467344903472531149090 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0043
        + (((55917355323385329518118577094676648409312598187101944273001870109839905842424179211 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0045
        + (((762345551788058056025621778452973277706616444971195521202888287114458453674116105 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0108
        + (((1030899098424948013792542867454791032998984072796335190201111192427231545108014770 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0123
        + (((210919790027187375144282911919238317807464185049976680223227682108033708423138405 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0148
        + (((335575284134857899618632117184275813852488283760764415636712220307594986078029020 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0159
        + (((1542186581067445853790780709816547871302359684038445360054137672945688094490711270 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0161
        + (((227329425067727334056807713792915586089272498068537967069280611102709319877745216 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0167
        + (((101842510014279344062843577163842460108630614692176367935132536774794471096425670 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0171
        + (((164813833115713756301836735205697671067423289914142833935423647582677851457134745 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0173
        + (((2795486884197528134822822222544970144032891774492648423572806578272625235 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0070
        + (((4290388857956875660880143752704685436871903970432705420521552084859038070 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0061
        + (((1383483453305219299882209143176758545494770285445921233024180017714516735 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0058
        + (((5025093988101104727273043356037260209036447561714441629652154935407626690 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0007
        + (((6581915345866321891052092742652433927313293511680837679202947834438122910 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0085
        + (((6332586770704927217983876427785468969627533299786262800814419330405062125 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0019
        + (((5329544060765373741370876947935023625178207924222859871007824485438636140 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0024
        + (((7932017019946429109443758284099151286877915643131222440970102059283386321 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0100
        + (((16098659299365204909380071826331921543207852020639412743369745619284017217 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0090
        + (((11917021011748091578697068655203345261796845038509829624983205450427715740 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0106
        + (((6417044231841198245390136304593942791590468789051491453429463306149394240 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0104
        + (((15131281134217773953211793366802760664011321243292400037074370668442409555 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0107
        + (((7006627306721862875299935461675912542265663062776575456014368654507664392 : ℝ) / 4568501172264062925244501267998885335396985646539674110352438445876987616515632310137) : ℝ) * h0047
    linarith only [contradiction]
  exact h0174

private theorem case_212111113l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0055, h0056, h0058, h0059, h0061, h0062, h0069⟩ :=
    cut_212111113l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012
      h0013 h0014 h0015 h0048
  obtain ⟨h0070, h0075, h0077, h0079, h0080, h0081, h0082⟩ :=
    cut_212111113l_02 X Y dp
      h0010 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0028 h0029 h0030 h0031
      h0044 h0045 h0046 h0047 h0050 h0055 h0056 h0058 h0059 h0069
  obtain ⟨h0083, h0085, h0088, h0090, h0092, h0093, h0095, h0096⟩ :=
    cut_212111113l_03 X Y dp
      h0004 h0007 h0010 h0013 h0014 h0016 h0017 h0019 h0024 h0025 h0026 h0027
      h0028 h0031 h0044 h0045 h0046 h0047 h0050 h0058 h0059 h0062 h0075 h0077
      h0079 h0080 h0081 h0082
  obtain ⟨h0099, h0100, h0102, h0104, h0106, h0107, h0108, h0123⟩ :=
    cut_212111113l_04 X Y dp
      h0000 h0002 h0004 h0007 h0024 h0027 h0028 h0031 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043 h0058 h0061 h0070 h0088 h0090 h0092 h0095 h0096
  have h0174 :=
    cut_212111113l_05 X Y dp
      h0000 h0002 h0007 h0017 h0019 h0024 h0027 h0031 h0036 h0039 h0041 h0042
      h0043 h0045 h0046 h0047 h0058 h0061 h0070 h0083 h0085 h0088 h0090 h0092
      h0093 h0099 h0100 h0102 h0104 h0106 h0107 h0108 h0123
  exact h0174

private theorem cut_212111113r_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0048 : 150 ≤ X 2)
    : Y 3 ≤ 26 ∧ 74 ≤ Y 2 ∧ 133 ≤ Y 6 ∧ X 2 ≤ 181 ∧ 209 ≤ X 3 ∧ X 1 ≤ 72 ∧ 169 ≤ X 2 ∧ 91 ≤ Y 1 := by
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
  have h0062 : 91 ≤ Y 1 := by
    linarith only [h0060, h0002]
  exact ⟨h0050, h0051, h0053, h0055, h0056, h0058, h0059, h0062⟩

private theorem cut_212111113r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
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
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0050 : Y 3 ≤ 26)
    (h0051 : 74 ≤ Y 2)
    (h0053 : 133 ≤ Y 6)
    (h0055 : X 2 ≤ 181)
    (h0056 : 209 ≤ X 3)
    (h0058 : X 1 ≤ 72)
    (h0059 : 169 ≤ X 2)
    (h0062 : 91 ≤ Y 1)
    : 182 ≤ Y 5 ∧ X 5 ≤ 31 ∧ 241 ≤ Y 8 ∧ 92 ≤ Y 2 ∧ X 6 ≤ 138 ∧ 177 ≤ Y 6 ∧ 59 < (Y 9 - Y 6) := by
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
  have h0067 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0066, h0032, h0033]
    · linarith only [h0020, h0066, h0032, h0033]
    · norm_num
  have h0068 : 241 ≤ Y 8 := by
    linarith only [h0067, h0064]
  have h0069 : 92 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 71) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0050, h0051]
    · linarith only [h0056, h0013, h0059, h0055]
    · linarith only [h0056, h0013, h0059, h0055]
    · norm_num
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
  have h0076 : 59 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0073, h0036, h0037]
    · linarith only [h0024, h0073, h0036, h0037]
    · norm_num
  exact ⟨h0064, h0066, h0068, h0071, h0073, h0075, h0076⟩

private theorem cut_212111113r_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0064 : 182 ≤ Y 5)
    (h0066 : X 5 ≤ 31)
    (h0068 : 241 ≤ Y 8)
    (h0073 : X 6 ≤ 138)
    (h0075 : 177 ≤ Y 6)
    (h0076 : 59 < (Y 9 - Y 6))
    : 224 ≤ X 10 := by
  have h0077 : 236 ≤ Y 9 := by
    linarith only [h0076, h0075]
  have h0078 : 97 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 64) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0077, h0039, h0042, h0043]
    · linarith only [h0077, h0039, h0042, h0043]
    · norm_num
  have h0079 : X 9 ≤ 143 := by
    linarith only [h0078, h0041]
  have h0080 : 108 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 43) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0077]
    · linarith only [h0024, h0073, h0036, h0079]
    · linarith only [h0024, h0073, h0036, h0079]
    · norm_num
  have h0082 : 285 ≤ Y 9 := by
    linarith only [h0080, h0075]
  have h0083 : 100 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 59) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0068, h0035, h0082, h0039]
    · linarith only [h0068, h0035, h0082, h0039]
    · norm_num
  have h0084 : X 8 ≤ 43 := by
    linarith only [h0083, h0079]
  have h0085 : 108 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 43) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0068]
    · linarith only [h0020, h0066, h0032, h0084]
    · linarith only [h0020, h0066, h0032, h0084]
    · norm_num
  have h0087 : 290 ≤ Y 8 := by
    linarith only [h0085, h0064]
  have h0088 : 115 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 15) (dp 8 9 (by decide))
    · linarith only [h0084, h0036]
    · linarith only [h0087, h0035, h0082, h0039]
    · linarith only [h0087, h0035, h0082, h0039]
    · norm_num
  have h0090 : 115 ≤ X 9 := by
    linarith only [h0088, h0032]
  have h0091 : 109 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 40) (dp 9 10 (by decide))
    · linarith only [h0079, h0040]
    · linarith only [h0082, h0039, h0042, h0043]
    · linarith only [h0082, h0039, h0042, h0043]
    · norm_num
  have h0093 : 224 ≤ X 10 := by
    linarith only [h0091, h0090]
  exact h0093

private theorem cut_212111113r_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0055 : X 2 ≤ 181)
    (h0059 : 169 ≤ X 2)
    (h0071 : 92 ≤ Y 2)
    (h0093 : 224 ≤ X 10)
    : False := by
  have h0094 : 88 < (Y 10 - Y 11) := by
    apply directed_gap (s := 20) (v := (X 10 - X 11)) (b := 76) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0042]
    · linarith only [h0044, h0045, h0093, h0041]
    · linarith only [h0044, h0045, h0093, h0041]
    · norm_num
  have h0095 : Y 11 ≤ 212 := by
    linarith only [h0094, h0043]
  have h0097 : 59 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0046]
    · linarith only [h0028, h0029, h0044, h0045]
    · linarith only [h0028, h0029, h0044, h0045]
    · norm_num
  have h0098 : Y 7 ≤ 153 := by
    linarith only [h0097, h0095]
  have h0099 : 70 < (X 4 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 7)) (b := 93) (dp 7 4 (by decide))
    · linarith only [h0029, h0016]
    · linarith only [h0030, h0098, h0018, h0019]
    · linarith only [h0030, h0098, h0018, h0019]
    · norm_num
  have h0100 : X 7 ≤ 230 := by
    linarith only [h0099, h0017]
  have h0102 : False := by
    apply box_conflict (a := 61) (b := 61) (dp 2 7 (by decide))
    · linarith only [h0059, h0055, h0071, h0011, h0028, h0100, h0030, h0098]
    · linarith only [h0059, h0055, h0071, h0011, h0028, h0100, h0030, h0098]
    · linarith only [h0059, h0055, h0071, h0011, h0028, h0100, h0030, h0098]
    · linarith only [h0059, h0055, h0071, h0011, h0028, h0100, h0030, h0098]
    · norm_num
  exact h0102

private theorem case_212111113r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0051, h0053, h0055, h0056, h0058, h0059, h0062⟩ :=
    cut_212111113r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0024 h0025 h0026 h0048
  obtain ⟨h0064, h0066, h0068, h0071, h0073, h0075, h0076⟩ :=
    cut_212111113r_02 X Y dp
      h0004 h0007 h0011 h0013 h0014 h0020 h0021 h0022 h0023 h0024 h0025 h0027
      h0032 h0033 h0034 h0036 h0037 h0038 h0050 h0051 h0053 h0055 h0056 h0058
      h0059 h0062
  have h0093 :=
    cut_212111113r_03 X Y dp
      h0020 h0023 h0024 h0027 h0032 h0033 h0035 h0036 h0037 h0039 h0040 h0041
      h0042 h0043 h0064 h0066 h0068 h0073 h0075 h0076
  have h0102 :=
    cut_212111113r_04 X Y dp
      h0011 h0016 h0017 h0018 h0019 h0028 h0029 h0030 h0031 h0041 h0042 h0043
      h0044 h0045 h0046 h0047 h0055 h0059 h0071 h0093
  exact h0102

/-- Closed corner boxes for `212 / 111 / 113` force a six-point strip. -/
theorem grid_pattern_212111113 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212111113l x y fit sep h0).elim
  · exact (case_212111113r x y fit sep h0).elim

private theorem cut_212111311l_01 (X Y : Fin 12 → ℝ)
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
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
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
  have h0054 : 46 < (X 9 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 5)) (b := 107) (dp 5 9 (by decide))
    · linarith only [h0021, h0036]
    · linarith only [h0053, h0023, h0038, h0039]
    · linarith only [h0053, h0023, h0038, h0039]
    · norm_num
  have h0055 : X 5 ≤ 54 := by
    linarith only [h0054, h0037]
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

private theorem cut_212111311l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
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
    apply box_conflict (a := 100) (b := 58) (dp 5 9 (by decide))
    · linarith only [h0020, h0055, h0066, h0023, h0036, h0037, h0038, h0039]
    · linarith only [h0020, h0055, h0066, h0023, h0036, h0037, h0038, h0039]
    · linarith only [h0020, h0055, h0066, h0023, h0036, h0037, h0038, h0039]
    · linarith only [h0020, h0055, h0066, h0023, h0036, h0037, h0038, h0039]
    · norm_num
  exact h0067

private theorem case_212111311l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 3, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p9 : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
    have h := fit 9
    change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0053, h0055, h0060, h0064⟩ :=
    cut_212111311l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0036 h0037 h0038 h0039 h0048
  have h0067 :=
    cut_212111311l_02 X Y dp
      h0004 h0007 h0020 h0023 h0036 h0037 h0038 h0039 h0053 h0055 h0060 h0064
  exact h0067

private theorem cut_212111311r_01 (X Y : Fin 12 → ℝ)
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
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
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
    apply box_conflict (a := 100) (b := 58) (dp 5 9 (by decide))
    · linarith only [h0020, h0021, h0064, h0023, h0036, h0037, h0038, h0039]
    · linarith only [h0020, h0021, h0064, h0023, h0036, h0037, h0038, h0039]
    · linarith only [h0020, h0021, h0064, h0023, h0036, h0037, h0038, h0039]
    · linarith only [h0020, h0021, h0064, h0023, h0036, h0037, h0038, h0039]
    · norm_num
  exact h0065

private theorem case_212111311r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 3, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p9 : (3 : ℝ) ≤ x 9 ∧ x 9 ≤ 5 ∧ (10 : ℝ) ≤ y 9 ∧ y 9 ≤ 12 := by
    have h := fit 9
    change ((3 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  have h0065 :=
    cut_212111311r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0036 h0037 h0038 h0039 h0048
  exact h0065

/-- Closed corner boxes for `212 / 111 / 311` force a six-point strip. -/
theorem grid_pattern_212111311 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 3, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212111311l x y fit sep h0).elim
  · exact (case_212111311r x y fit sep h0).elim

private theorem cut_212201033_01 (X Y : Fin 12 → ℝ)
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
  have h0051 : 84 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 80) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0022, h0023, h0006, h0007]
    · linarith only [h0022, h0023, h0006, h0007]
    · norm_num
  have h0053 : 84 ≤ X 1 := by
    linarith only [h0051, h0020]
  have h0054 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0007, h0010, h0011]
    · linarith only [h0006, h0007, h0010, h0011]
    · norm_num
  have h0055 : 143 ≤ X 2 := by
    linarith only [h0054, h0053]
  have h0056 : 64 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 97) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0055, h0009]
    · linarith only [h0012, h0013, h0055, h0009]
    · norm_num
  have h0057 : Y 3 ≤ 36 := by
    linarith only [h0056, h0011]
  have h0058 : 64 ≤ Y 2 := by
    linarith only [h0056, h0014]
  have h0059 : 109 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 40) (dp 1 2 (by decide))
    · linarith only [h0005, h0055]
    · linarith only [h0006, h0007, h0058, h0011]
    · linarith only [h0006, h0007, h0058, h0011]
    · norm_num
  have h0061 : 193 ≤ X 2 := by
    linarith only [h0059, h0053]
  have h0062 : False := by
    apply box_conflict (a := 47) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0061, h0009, h0058, h0011, h0012, h0013, h0014, h0057]
    · linarith only [h0061, h0009, h0058, h0011, h0012, h0013, h0014, h0057]
    · linarith only [h0061, h0009, h0058, h0011, h0012, h0013, h0014, h0057]
    · linarith only [h0061, h0009, h0058, h0011, h0012, h0013, h0014, h0057]
    · norm_num
  exact h0062

private theorem case_212201033 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 0, 1, 0, 3, 3] x y) (sep : SeparatedAt 1 x y)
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
  have h0062 :=
    cut_212201033_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0020 h0021 h0022 h0023
  exact h0062

/-- Closed corner boxes for `212 / 201 / 033` force a six-point strip. -/
theorem grid_pattern_212201033 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 0, 1, 0, 3, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212201033 x y fit sep).elim

private theorem cut_213101133_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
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
    : Y 11 ≤ 217 ∧ X 3 ≤ 237 ∧ 263 ≤ X 6 ∧ 109 < (Y 11 - Y 6) := by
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
  have h0058 : 63 < (X 6 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 3)) (b := 98) (dp 3 6 (by decide))
    · linarith only [h0013, h0024]
    · linarith only [h0014, h0015, h0026, h0057]
    · linarith only [h0014, h0015, h0026, h0057]
    · norm_num
  have h0059 : X 3 ≤ 237 := by
    linarith only [h0058, h0025]
  have h0060 : 263 ≤ X 6 := by
    linarith only [h0058, h0012]
  have h0061 : 109 < (Y 11 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 11 - X 6)) (b := 40) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0057, h0046]
    · linarith only [h0060, h0025, h0044, h0045]
    · linarith only [h0060, h0025, h0044, h0045]
    · norm_num
  exact ⟨h0055, h0059, h0060, h0061⟩

private theorem cut_213101133_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0012 : 200 ≤ X 3)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0055 : Y 11 ≤ 217)
    (h0059 : X 3 ≤ 237)
    (h0060 : 263 ≤ X 6)
    (h0061 : 109 < (Y 11 - Y 6))
    : False := by
  have h0062 : Y 6 ≤ 108 := by
    linarith only [h0061, h0055]
  have h0064 : False := by
    apply box_conflict (a := 100) (b := 48) (dp 3 6 (by decide))
    · linarith only [h0012, h0059, h0014, h0015, h0060, h0025, h0026, h0062]
    · linarith only [h0012, h0059, h0014, h0015, h0060, h0025, h0026, h0062]
    · linarith only [h0012, h0059, h0014, h0015, h0060, h0025, h0026, h0062]
    · linarith only [h0012, h0059, h0014, h0015, h0060, h0025, h0026, h0062]
    · norm_num
  exact h0064

private theorem case_213101133 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 1, 1, 3, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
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
  obtain ⟨h0055, h0059, h0060, h0061⟩ :=
    cut_213101133_01 X Y dp
      h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047
  have h0064 :=
    cut_213101133_02 X Y dp
      h0012 h0014 h0015 h0025 h0026 h0055 h0059 h0060 h0061
  exact h0064

/-- Closed corner boxes for `213 / 101 / 133` force a six-point strip. -/
theorem grid_pattern_213101133 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 1, 1, 3, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_213101133 x y fit sep).elim

private theorem cut_213111302l_01 (X Y : Fin 12 → ℝ)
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
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : Y 2 ≤ 26 ∧ 74 ≤ Y 1 ∧ X 5 ≤ 54 ∧ X 1 ≤ 91 ∧ 119 ≤ X 2 ∧ Y 5 ≤ 181 ∧ 72 < (Y 5 - Y 1) := by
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
  have h0054 : 46 < (X 9 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 5)) (b := 107) (dp 5 9 (by decide))
    · linarith only [h0021, h0036]
    · linarith only [h0053, h0023, h0038, h0039]
    · linarith only [h0053, h0023, h0038, h0039]
    · norm_num
  have h0055 : X 5 ≤ 54 := by
    linarith only [h0054, h0037]
  have h0056 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0051, h0007, h0010, h0050]
    · linarith only [h0051, h0007, h0010, h0050]
    · norm_num
  have h0057 : X 1 ≤ 91 := by
    linarith only [h0056, h0048]
  have h0058 : 119 ≤ X 2 := by
    linarith only [h0056, h0004]
  have h0061 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0055, h0036, h0037]
    · linarith only [h0020, h0055, h0036, h0037]
    · norm_num
  have h0062 : Y 5 ≤ 181 := by
    linarith only [h0061, h0039]
  have h0065 : 72 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 91) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0053]
    · linarith only [h0004, h0057, h0020, h0055]
    · linarith only [h0004, h0057, h0020, h0055]
    · norm_num
  exact ⟨h0050, h0051, h0055, h0057, h0058, h0062, h0065⟩

private theorem cut_213111302l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0051 : 74 ≤ Y 1)
    (h0055 : X 5 ≤ 54)
    (h0057 : X 1 ≤ 91)
    (h0062 : Y 5 ≤ 181)
    (h0065 : 72 < (Y 5 - Y 1))
    : 146 ≤ Y 5 ∧ X 5 ≤ 31 ∧ 69 ≤ X 9 ∧ Y 0 ≤ 28 ∧ X 0 ≤ 32 ∧ 205 ≤ Y 9 ∧ X 8 ≤ 33 ∧ 59 < (Y 8 - Y 9) := by
  have h0066 : 146 ≤ Y 5 := by
    linarith only [h0065, h0051]
  have h0067 : 69 < (X 9 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 5)) (b := 94) (dp 5 9 (by decide))
    · linarith only [h0055, h0036]
    · linarith only [h0066, h0062, h0038, h0039]
    · linarith only [h0066, h0062, h0038, h0039]
    · norm_num
  have h0068 : X 5 ≤ 31 := by
    linarith only [h0067, h0037]
  have h0069 : 69 ≤ X 9 := by
    linarith only [h0067, h0020]
  have h0070 : 72 < (Y 1 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 1 - X 0)) (b := 91) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0051]
    · linarith only [h0000, h0001, h0004, h0057]
    · linarith only [h0000, h0001, h0004, h0057]
    · norm_num
  have h0071 : Y 0 ≤ 28 := by
    linarith only [h0070, h0007]
  have h0072 : 59 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 100) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0071, h0051, h0007]
    · linarith only [h0002, h0071, h0051, h0007]
    · norm_num
  have h0073 : X 0 ≤ 32 := by
    linarith only [h0072, h0057]
  have h0074 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0062, h0038]
    · linarith only [h0020, h0068, h0069, h0037]
    · linarith only [h0020, h0068, h0069, h0037]
    · norm_num
  have h0075 : 205 ≤ Y 9 := by
    linarith only [h0074, h0066]
  have h0076 : 67 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 95) (dp 8 9 (by decide))
    · linarith only [h0033, h0069]
    · linarith only [h0034, h0035, h0075, h0039]
    · linarith only [h0034, h0035, h0075, h0039]
    · norm_num
  have h0077 : X 8 ≤ 33 := by
    linarith only [h0076, h0037]
  have h0078 : 59 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 100) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0034]
    · linarith only [h0069, h0037, h0032, h0077]
    · linarith only [h0069, h0037, h0032, h0077]
    · norm_num
  exact ⟨h0066, h0068, h0069, h0071, h0073, h0075, h0077, h0078⟩

private theorem cut_213111302l_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0037 : X 9 ≤ 100)
    (h0039 : Y 9 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0050 : Y 2 ≤ 26)
    (h0051 : 74 ≤ Y 1)
    (h0057 : X 1 ≤ 91)
    (h0058 : 119 ≤ X 2)
    (h0062 : Y 5 ≤ 181)
    (h0066 : 146 ≤ Y 5)
    (h0068 : X 5 ≤ 31)
    (h0069 : 69 ≤ X 9)
    (h0071 : Y 0 ≤ 28)
    (h0073 : X 0 ≤ 32)
    (h0075 : 205 ≤ Y 9)
    (h0077 : X 8 ≤ 33)
    (h0078 : 59 < (Y 8 - Y 9))
    : 20748 ≤ 119 * (X 1 - X 0) + 146 * (Y 1 - Y 0) ∧ 20920 ≤ 118 * (X 2 - X 1) + (-148 : ℝ) * (Y 2 - Y 1) ∧ 21161 ≤ (-120 : ℝ) * (X 5 - X 1) + 153 * (Y 5 - Y 1) ∧ 14860 ≤ 149 * (X 6 - X 1) + 126 * (Y 6 - Y 1) ∧ 25359 ≤ 2 * (X 8 - X 5) + 237 * (Y 8 - Y 5) ∧ 19656 ≤ 138 * (X 9 - X 5) + 118 * (Y 9 - Y 5) ∧ 14300 ≤ (-131 : ℝ) * (X 9 - X 6) + 145 * (Y 9 - Y 6) ∧ 19480 ≤ 136 * (X 9 - X 8) + (-119 : ℝ) * (Y 9 - Y 8) ∧ 62 ≤ X 1 ∧ 81 ≤ Y 1 ∧ 124 ≤ X 2 ∧ Y 2 ≤ 21 := by
  have h0079 : 264 ≤ Y 8 := by
    linarith only [h0078, h0075]
  have h0080 : 20748 ≤ 119 * (X 1 - X 0) + 146 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 28) (b := 91) (c := 46) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0073, h0002, h0071, h0004, h0057, h0051, h0007])
      (by linarith only [h0000, h0073, h0002, h0071, h0004, h0057, h0051, h0007])
      (by linarith only [h0000, h0073, h0002, h0071, h0004, h0057, h0051, h0007])
      (by linarith only [h0000, h0073, h0002, h0071, h0004, h0057, h0051, h0007])
    linarith only [step]
  have h0091 : 20920 ≤ 118 * (X 2 - X 1) + (-148 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 90) (c := (-100 : ℝ)) (d := (-48 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0057, h0051, h0007, h0058, h0048, h0010, h0050])
      (by linarith only [h0004, h0057, h0051, h0007, h0058, h0048, h0010, h0050])
      (by linarith only [h0004, h0057, h0051, h0007, h0058, h0048, h0010, h0050])
      (by linarith only [h0004, h0057, h0051, h0007, h0058, h0048, h0010, h0050])
    linarith only [step]
  have h0094 : 21161 ≤ (-120 : ℝ) * (X 5 - X 1) + 153 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-91 : ℝ)) (b := (-29 : ℝ)) (c := 46) (d := 107)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0057, h0051, h0007, h0020, h0068, h0066, h0062])
      (by linarith only [h0004, h0057, h0051, h0007, h0020, h0068, h0066, h0062])
      (by linarith only [h0004, h0057, h0051, h0007, h0020, h0068, h0066, h0062])
      (by linarith only [h0004, h0057, h0051, h0007, h0020, h0068, h0066, h0062])
    linarith only [step]
  have h0095 : 14860 ≤ 149 * (X 6 - X 1) + 126 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 9) (b := 140) (c := 0) (d := 126)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0057, h0051, h0007, h0024, h0025, h0026, h0027])
      (by linarith only [h0004, h0057, h0051, h0007, h0024, h0025, h0026, h0027])
      (by linarith only [h0004, h0057, h0051, h0007, h0024, h0025, h0026, h0027])
      (by linarith only [h0004, h0057, h0051, h0007, h0024, h0025, h0026, h0027])
    linarith only [step]
  have h0127 : 25359 ≤ 2 * (X 8 - X 5) + 237 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-31 : ℝ)) (b := 33) (c := 83) (d := 154)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0068, h0066, h0062, h0032, h0077, h0079, h0035])
      (by linarith only [h0020, h0068, h0066, h0062, h0032, h0077, h0079, h0035])
      (by linarith only [h0020, h0068, h0066, h0062, h0032, h0077, h0079, h0035])
      (by linarith only [h0020, h0068, h0066, h0062, h0032, h0077, h0079, h0035])
    linarith only [step]
  have h0128 : 19656 ≤ 138 * (X 9 - X 5) + 118 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := 38) (b := 100) (c := 24) (d := 94)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0068, h0066, h0062, h0069, h0037, h0075, h0039])
      (by linarith only [h0020, h0068, h0066, h0062, h0069, h0037, h0075, h0039])
      (by linarith only [h0020, h0068, h0066, h0062, h0069, h0037, h0075, h0039])
      (by linarith only [h0020, h0068, h0066, h0062, h0069, h0037, h0075, h0039])
    linarith only [step]
  have h0133 : 14300 ≤ (-131 : ℝ) * (X 9 - X 6) + 145 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-131 : ℝ)) (b := 0) (c := 5) (d := 140)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0025, h0026, h0027, h0069, h0037, h0075, h0039])
      (by linarith only [h0024, h0025, h0026, h0027, h0069, h0037, h0075, h0039])
      (by linarith only [h0024, h0025, h0026, h0027, h0069, h0037, h0075, h0039])
      (by linarith only [h0024, h0025, h0026, h0027, h0069, h0037, h0075, h0039])
    linarith only [step]
  have h0140 : 19480 ≤ 136 * (X 9 - X 8) + (-119 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 36) (b := 100) (c := (-95 : ℝ)) (d := (-24 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0077, h0079, h0035, h0069, h0037, h0075, h0039])
      (by linarith only [h0032, h0077, h0079, h0035, h0069, h0037, h0075, h0039])
      (by linarith only [h0032, h0077, h0079, h0035, h0069, h0037, h0075, h0039])
      (by linarith only [h0032, h0077, h0079, h0035, h0069, h0037, h0075, h0039])
    linarith only [step]
  have h0146 : 62 ≤ X 1 := by
    linarith only [h0000, h0002, h0020, h0062, h0080, h0094]
  have h0147 : 81 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0080, h0091]
  have h0148 : 124 ≤ X 2 := by
    linarith only [h0000, h0002, h0010, h0020, h0062, h0080, h0091, h0094]
  have h0149 : Y 2 ≤ 21 := by
    linarith only [h0000, h0002, h0048, h0020, h0062, h0080, h0091, h0094]
  exact ⟨h0080, h0091, h0094, h0095, h0127, h0128, h0133, h0140, h0146, h0147, h0148, h0149⟩

private theorem cut_213111302l_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0037 : X 9 ≤ 100)
    (h0039 : Y 9 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0062 : Y 5 ≤ 181)
    (h0077 : X 8 ≤ 33)
    (h0080 : 20748 ≤ 119 * (X 1 - X 0) + 146 * (Y 1 - Y 0))
    (h0091 : 20920 ≤ 118 * (X 2 - X 1) + (-148 : ℝ) * (Y 2 - Y 1))
    (h0094 : 21161 ≤ (-120 : ℝ) * (X 5 - X 1) + 153 * (Y 5 - Y 1))
    (h0095 : 14860 ≤ 149 * (X 6 - X 1) + 126 * (Y 6 - Y 1))
    (h0127 : 25359 ≤ 2 * (X 8 - X 5) + 237 * (Y 8 - Y 5))
    (h0128 : 19656 ≤ 138 * (X 9 - X 5) + 118 * (Y 9 - Y 5))
    (h0133 : 14300 ≤ (-131 : ℝ) * (X 9 - X 6) + 145 * (Y 9 - Y 6))
    (h0140 : 19480 ≤ 136 * (X 9 - X 8) + (-119 : ℝ) * (Y 9 - Y 8))
    : X 5 ≤ 16 ∧ 161 ≤ Y 5 ∧ 107 ≤ X 6 ∧ 220 ≤ Y 9 ∧ X 8 ≤ 16 ∧ 84 ≤ X 9 ∧ 279 ≤ Y 8 := by
  have h0150 : X 5 ≤ 16 := by
    linarith only [h0000, h0002, h0048, h0010, h0037, h0039, h0080, h0091, h0094, h0128]
  have h0151 : 161 ≤ Y 5 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0080, h0091, h0094]
  have h0152 : 107 ≤ X 6 := by
    linarith only [h0000, h0002, h0020, h0032, h0035, h0039, h0080, h0094, h0095, h0128, h0133, h0140]
  have h0153 : 267 ≤ Y 8 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0037, h0080, h0091, h0094, h0127, h0128, h0140]
  have h0154 : 82 ≤ X 9 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0032, h0035, h0080, h0091, h0094, h0128, h0140]
  have h0155 : 210 ≤ Y 9 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0037, h0080, h0091, h0094, h0128]
  have h0156 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0062, h0155]
    · linarith only [h0020, h0150, h0154, h0037]
    · linarith only [h0020, h0150, h0154, h0037]
    · norm_num
  have h0157 : 220 ≤ Y 9 := by
    linarith only [h0156, h0151]
  have h0158 : 84 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 80) (dp 8 9 (by decide))
    · linarith only [h0077, h0154]
    · linarith only [h0153, h0035, h0157, h0039]
    · linarith only [h0153, h0035, h0157, h0039]
    · norm_num
  have h0159 : X 8 ≤ 16 := by
    linarith only [h0158, h0037]
  have h0160 : 84 ≤ X 9 := by
    linarith only [h0158, h0032]
  have h0161 : 59 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 100) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0153]
    · linarith only [h0160, h0037, h0032, h0159]
    · linarith only [h0160, h0037, h0032, h0159]
    · norm_num
  have h0162 : 279 ≤ Y 8 := by
    linarith only [h0161, h0157]
  exact ⟨h0150, h0151, h0152, h0157, h0159, h0160, h0162⟩

private theorem cut_213111302l_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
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
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0037 : X 9 ≤ 100)
    (h0039 : Y 9 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0057 : X 1 ≤ 91)
    (h0062 : Y 5 ≤ 181)
    (h0071 : Y 0 ≤ 28)
    (h0073 : X 0 ≤ 32)
    (h0146 : 62 ≤ X 1)
    (h0147 : 81 ≤ Y 1)
    (h0148 : 124 ≤ X 2)
    (h0149 : Y 2 ≤ 21)
    (h0150 : X 5 ≤ 16)
    (h0151 : 161 ≤ Y 5)
    (h0152 : 107 ≤ X 6)
    (h0157 : 220 ≤ Y 9)
    (h0159 : X 8 ≤ 16)
    (h0160 : 84 ≤ X 9)
    (h0162 : 279 ≤ Y 8)
    : 85 ≤ X 9 ∧ 21630 ≤ 121 * (X 1 - X 0) + 153 * (Y 1 - Y 0) ∧ 22504 ≤ 121 * (X 2 - X 1) + (-160 : ℝ) * (Y 2 - Y 1) ∧ 23977 ≤ (-138 : ℝ) * (X 5 - X 1) + 161 * (Y 5 - Y 1) ∧ 15808 ≤ 154 * (X 6 - X 1) + 119 * (Y 6 - Y 1) ∧ 23300 ≤ 166 * (X 3 - X 2) + 139 * (Y 3 - Y 2) ∧ 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3) ∧ 13600 ≤ (-133 : ℝ) * (X 6 - X 3) + 140 * (Y 6 - Y 3) ∧ 26982 ≤ 1 * (X 8 - X 5) + 237 * (Y 8 - Y 5) ∧ 23681 ≤ 170 * (X 9 - X 5) + 118 * (Y 9 - Y 5) ∧ 17205 ≤ (-122 : ℝ) * (X 9 - X 6) + 160 * (Y 9 - Y 6) := by
  have h0163 : 85 < (X 9 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 5)) (b := 79) (dp 5 9 (by decide))
    · linarith only [h0150, h0160]
    · linarith only [h0151, h0062, h0157, h0039]
    · linarith only [h0151, h0062, h0157, h0039]
    · norm_num
  have h0164 : X 5 ≤ 15 := by
    linarith only [h0163, h0037]
  have h0165 : 85 ≤ X 9 := by
    linarith only [h0163, h0020]
  have h0166 : 21630 ≤ 121 * (X 1 - X 0) + 153 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 30) (b := 91) (c := 53) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0073, h0002, h0071, h0146, h0057, h0147, h0007])
      (by linarith only [h0000, h0073, h0002, h0071, h0146, h0057, h0147, h0007])
      (by linarith only [h0000, h0073, h0002, h0071, h0146, h0057, h0147, h0007])
      (by linarith only [h0000, h0073, h0002, h0071, h0146, h0057, h0147, h0007])
    linarith only [step]
  have h0177 : 22504 ≤ 121 * (X 2 - X 1) + (-160 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 33) (b := 88) (c := (-100 : ℝ)) (d := (-60 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0146, h0057, h0147, h0007, h0148, h0048, h0010, h0149])
      (by linarith only [h0146, h0057, h0147, h0007, h0148, h0048, h0010, h0149])
      (by linarith only [h0146, h0057, h0147, h0007, h0148, h0048, h0010, h0149])
      (by linarith only [h0146, h0057, h0147, h0007, h0148, h0048, h0010, h0149])
    linarith only [step]
  have h0180 : 23977 ≤ (-138 : ℝ) * (X 5 - X 1) + 161 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-91 : ℝ)) (b := (-47 : ℝ)) (c := 61) (d := 100)
      (dp 1 5 (by decide))
      (by linarith only [h0146, h0057, h0147, h0007, h0020, h0164, h0151, h0062])
      (by linarith only [h0146, h0057, h0147, h0007, h0020, h0164, h0151, h0062])
      (by linarith only [h0146, h0057, h0147, h0007, h0020, h0164, h0151, h0062])
      (by linarith only [h0146, h0057, h0147, h0007, h0020, h0164, h0151, h0062])
    linarith only [step]
  have h0181 : 15808 ≤ 154 * (X 6 - X 1) + 119 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 16) (b := 138) (c := 0) (d := 119)
      (dp 1 6 (by decide))
      (by linarith only [h0146, h0057, h0147, h0007, h0152, h0025, h0026, h0027])
      (by linarith only [h0146, h0057, h0147, h0007, h0152, h0025, h0026, h0027])
      (by linarith only [h0146, h0057, h0147, h0007, h0152, h0025, h0026, h0027])
      (by linarith only [h0146, h0057, h0147, h0007, h0152, h0025, h0026, h0027])
    linarith only [step]
  have h0187 : 23300 ≤ 166 * (X 3 - X 2) + 139 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 50) (b := 116) (c := 39) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0148, h0048, h0010, h0149, h0012, h0013, h0014, h0015])
      (by linarith only [h0148, h0048, h0010, h0149, h0012, h0013, h0014, h0015])
      (by linarith only [h0148, h0048, h0010, h0149, h0012, h0013, h0014, h0015])
      (by linarith only [h0148, h0048, h0010, h0149, h0012, h0013, h0014, h0015])
    linarith only [step]
  have h0196 : 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 100) (c := (-100 : ℝ)) (d := (-20 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0198 : 13600 ≤ (-133 : ℝ) * (X 6 - X 3) + 140 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-133 : ℝ)) (b := 0) (c := 0) (d := 140)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0152, h0025, h0026, h0027])
      (by linarith only [h0012, h0013, h0014, h0015, h0152, h0025, h0026, h0027])
      (by linarith only [h0012, h0013, h0014, h0015, h0152, h0025, h0026, h0027])
      (by linarith only [h0012, h0013, h0014, h0015, h0152, h0025, h0026, h0027])
    linarith only [step]
  have h0213 : 26982 ≤ 1 * (X 8 - X 5) + 237 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-15 : ℝ)) (b := 16) (c := 98) (d := 139)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0164, h0151, h0062, h0032, h0159, h0162, h0035])
      (by linarith only [h0020, h0164, h0151, h0062, h0032, h0159, h0162, h0035])
      (by linarith only [h0020, h0164, h0151, h0062, h0032, h0159, h0162, h0035])
      (by linarith only [h0020, h0164, h0151, h0062, h0032, h0159, h0162, h0035])
    linarith only [step]
  have h0214 : 23681 ≤ 170 * (X 9 - X 5) + 118 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := 70) (b := 100) (c := 39) (d := 79)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0164, h0151, h0062, h0165, h0037, h0157, h0039])
      (by linarith only [h0020, h0164, h0151, h0062, h0165, h0037, h0157, h0039])
      (by linarith only [h0020, h0164, h0151, h0062, h0165, h0037, h0157, h0039])
      (by linarith only [h0020, h0164, h0151, h0062, h0165, h0037, h0157, h0039])
    linarith only [step]
  have h0219 : 17205 ≤ (-122 : ℝ) * (X 9 - X 6) + 160 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-115 : ℝ)) (b := (-7 : ℝ)) (c := 20) (d := 140)
      (dp 6 9 (by decide))
      (by linarith only [h0152, h0025, h0026, h0027, h0165, h0037, h0157, h0039])
      (by linarith only [h0152, h0025, h0026, h0027, h0165, h0037, h0157, h0039])
      (by linarith only [h0152, h0025, h0026, h0027, h0165, h0037, h0157, h0039])
      (by linarith only [h0152, h0025, h0026, h0027, h0165, h0037, h0157, h0039])
    linarith only [step]
  exact ⟨h0165, h0166, h0177, h0180, h0181, h0187, h0196, h0198, h0213, h0214, h0219⟩

private theorem cut_213111302l_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0037 : X 9 ≤ 100)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 260 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0057 : X 1 ≤ 91)
    (h0062 : Y 5 ≤ 181)
    (h0152 : 107 ≤ X 6)
    (h0157 : 220 ≤ Y 9)
    (h0159 : X 8 ≤ 16)
    (h0162 : 279 ≤ Y 8)
    (h0165 : 85 ≤ X 9)
    (h0166 : 21630 ≤ 121 * (X 1 - X 0) + 153 * (Y 1 - Y 0))
    (h0177 : 22504 ≤ 121 * (X 2 - X 1) + (-160 : ℝ) * (Y 2 - Y 1))
    (h0180 : 23977 ≤ (-138 : ℝ) * (X 5 - X 1) + 161 * (Y 5 - Y 1))
    (h0181 : 15808 ≤ 154 * (X 6 - X 1) + 119 * (Y 6 - Y 1))
    (h0187 : 23300 ≤ 166 * (X 3 - X 2) + 139 * (Y 3 - Y 2))
    (h0196 : 17600 ≤ 120 * (X 4 - X 3) + (-120 : ℝ) * (Y 4 - Y 3))
    (h0198 : 13600 ≤ (-133 : ℝ) * (X 6 - X 3) + 140 * (Y 6 - Y 3))
    (h0214 : 23681 ≤ 170 * (X 9 - X 5) + 118 * (Y 9 - Y 5))
    (h0219 : 17205 ≤ (-122 : ℝ) * (X 9 - X 6) + 160 * (Y 9 - Y 6))
    : 13600 ≤ 133 * (X 10 - X 6) + 140 * (Y 10 - Y 6) ∧ 23620 ≤ 169 * (X 9 - X 8) + (-119 : ℝ) * (Y 9 - Y 8) ∧ 28300 ≤ 255 * (X 10 - X 9) + (-20 : ℝ) * (Y 10 - Y 9) ∧ 17600 ≤ 120 * (X 11 - X 10) + 120 * (Y 11 - Y 10) ∧ 66 ≤ X 1 ∧ 83 ≤ Y 1 ∧ 132 ≤ X 2 ∧ Y 2 ≤ 13 ∧ 65 ≤ Y 3 ∧ X 5 ≤ 8 ∧ 166 ≤ Y 5 ∧ 121 ≤ X 6 ∧ 104 ≤ Y 6 := by
  have h0220 : 13600 ≤ 133 * (X 10 - X 6) + 140 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 0) (b := 133) (c := 0) (d := 140)
      (dp 6 10 (by decide))
      (by linarith only [h0152, h0025, h0026, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0152, h0025, h0026, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0152, h0025, h0026, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0152, h0025, h0026, h0027, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0226 : 23620 ≤ 169 * (X 9 - X 8) + (-119 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 69) (b := 100) (c := (-80 : ℝ)) (d := (-39 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0159, h0162, h0035, h0165, h0037, h0157, h0039])
      (by linarith only [h0032, h0159, h0162, h0035, h0165, h0037, h0157, h0039])
      (by linarith only [h0032, h0159, h0162, h0035, h0165, h0037, h0157, h0039])
      (by linarith only [h0032, h0159, h0162, h0035, h0165, h0037, h0157, h0039])
    linarith only [step]
  have h0229 : 28300 ≤ 255 * (X 10 - X 9) + (-20 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 100) (b := 155) (c := (-40 : ℝ)) (d := 20)
      (dp 9 10 (by decide))
      (by linarith only [h0165, h0037, h0157, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0165, h0037, h0157, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0165, h0037, h0157, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0165, h0037, h0157, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0231 : 17600 ≤ 120 * (X 11 - X 10) + 120 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0232 : 66 ≤ X 1 := by
    linarith only [h0000, h0002, h0020, h0062, h0166, h0180]
  have h0233 : 83 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0166, h0177]
  have h0234 : 132 ≤ X 2 := by
    linarith only [h0007, h0010, h0020, h0062, h0177, h0180]
  have h0235 : Y 2 ≤ 13 := by
    linarith only [h0007, h0048, h0020, h0062, h0177, h0180]
  have h0236 : 65 ≤ Y 3 := by
    linarith only [h0007, h0010, h0017, h0018, h0020, h0062, h0177, h0180, h0187, h0196]
  have h0237 : X 5 ≤ 8 := by
    linarith only [h0057, h0048, h0010, h0037, h0039, h0177, h0180, h0214]
  have h0238 : 166 ≤ Y 5 := by
    linarith only [h0057, h0048, h0010, h0020, h0177, h0180]
  have h0239 : 121 ≤ X 6 := by
    linarith only [h0000, h0002, h0020, h0032, h0035, h0039, h0166, h0180, h0181, h0214, h0219, h0226]
  have h0240 : 104 ≤ Y 6 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0020, h0062, h0166, h0177, h0180, h0181, h0187, h0196, h0198]
  exact ⟨h0220, h0226, h0229, h0231, h0232, h0233, h0234, h0235, h0236, h0237, h0238, h0239, h0240⟩

private theorem cut_213111302l_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0037 : X 9 ≤ 100)
    (h0039 : Y 9 ≤ 240)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 260 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0057 : X 1 ≤ 91)
    (h0177 : 22504 ≤ 121 * (X 2 - X 1) + (-160 : ℝ) * (Y 2 - Y 1))
    (h0180 : 23977 ≤ (-138 : ℝ) * (X 5 - X 1) + 161 * (Y 5 - Y 1))
    (h0213 : 26982 ≤ 1 * (X 8 - X 5) + 237 * (Y 8 - Y 5))
    (h0214 : 23681 ≤ 170 * (X 9 - X 5) + 118 * (Y 9 - Y 5))
    (h0219 : 17205 ≤ (-122 : ℝ) * (X 9 - X 6) + 160 * (Y 9 - Y 6))
    (h0220 : 13600 ≤ 133 * (X 10 - X 6) + 140 * (Y 10 - Y 6))
    (h0226 : 23620 ≤ 169 * (X 9 - X 8) + (-119 : ℝ) * (Y 9 - Y 8))
    (h0229 : 28300 ≤ 255 * (X 10 - X 9) + (-20 : ℝ) * (Y 10 - Y 9))
    (h0231 : 17600 ≤ 120 * (X 11 - X 10) + 120 * (Y 11 - Y 10))
    : Y 6 ≤ 187 ∧ 93 ≤ X 9 ∧ 223 ≤ Y 9 ∧ 201 ≤ X 10 ∧ Y 10 ≤ 239 ∧ 261 ≤ Y 11 ∧ 282 ≤ Y 8 ∧ X 8 ≤ 13 := by
  have h0241 : Y 6 ≤ 187 := by
    linarith only [h0032, h0035, h0039, h0043, h0045, h0047, h0219, h0220, h0226, h0231]
  have h0243 : X 8 ≤ 15 := by
    linarith only [h0057, h0048, h0010, h0020, h0035, h0037, h0177, h0180, h0214, h0226]
  have h0244 : 280 ≤ Y 8 := by
    linarith only [h0057, h0048, h0010, h0020, h0037, h0177, h0180, h0213, h0214, h0226]
  have h0245 : 93 ≤ X 9 := by
    linarith only [h0057, h0048, h0010, h0020, h0032, h0035, h0177, h0180, h0214, h0226]
  have h0246 : 223 ≤ Y 9 := by
    linarith only [h0057, h0048, h0010, h0020, h0037, h0177, h0180, h0214]
  have h0247 : 201 ≤ X 10 := by
    linarith only [h0057, h0048, h0010, h0020, h0032, h0035, h0042, h0177, h0180, h0214, h0226, h0229]
  have h0250 : 61 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 99) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0046]
    · linarith only [h0247, h0041, h0044, h0045]
    · linarith only [h0247, h0041, h0044, h0045]
    · norm_num
  have h0251 : Y 10 ≤ 239 := by
    linarith only [h0250, h0047]
  have h0252 : 261 ≤ Y 11 := by
    linarith only [h0250, h0042]
  have h0257 : 59 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 100) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0244]
    · linarith only [h0245, h0037, h0032, h0243]
    · linarith only [h0245, h0037, h0032, h0243]
    · norm_num
  have h0258 : 282 ≤ Y 8 := by
    linarith only [h0257, h0246]
  have h0259 : 87 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 77) (dp 8 9 (by decide))
    · linarith only [h0243, h0245]
    · linarith only [h0258, h0035, h0246, h0039]
    · linarith only [h0258, h0035, h0246, h0039]
    · norm_num
  have h0260 : X 8 ≤ 13 := by
    linarith only [h0259, h0037]
  exact ⟨h0241, h0245, h0246, h0247, h0251, h0252, h0258, h0260⟩

private theorem cut_213111302l_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 0 ≤ X 5)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0037 : X 9 ≤ 100)
    (h0039 : Y 9 ≤ 240)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0062 : Y 5 ≤ 181)
    (h0237 : X 5 ≤ 8)
    (h0238 : 166 ≤ Y 5)
    (h0245 : 93 ≤ X 9)
    (h0246 : 223 ≤ Y 9)
    (h0247 : 201 ≤ X 10)
    (h0251 : Y 10 ≤ 239)
    (h0252 : 261 ≤ Y 11)
    (h0258 : 282 ≤ Y 8)
    (h0260 : X 8 ≤ 13)
    : 225 ≤ Y 9 ∧ 284 ≤ Y 8 ∧ X 8 ≤ 11 ∧ 202 ≤ X 10 ∧ Y 10 ≤ 237 ∧ 263 ≤ Y 11 ∧ 261 ≤ X 11 := by
  have h0261 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0062, h0246]
    · linarith only [h0020, h0237, h0245, h0037]
    · linarith only [h0020, h0237, h0245, h0037]
    · norm_num
  have h0262 : 225 ≤ Y 9 := by
    linarith only [h0261, h0238]
  have h0263 : 59 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 100) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0258]
    · linarith only [h0245, h0037, h0032, h0260]
    · linarith only [h0245, h0037, h0032, h0260]
    · norm_num
  have h0264 : 284 ≤ Y 8 := by
    linarith only [h0263, h0262]
  have h0265 : 89 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 75) (dp 8 9 (by decide))
    · linarith only [h0260, h0245]
    · linarith only [h0264, h0035, h0262, h0039]
    · linarith only [h0264, h0035, h0262, h0039]
    · norm_num
  have h0266 : X 8 ≤ 11 := by
    linarith only [h0265, h0037]
  have h0267 : 109 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 40) (dp 9 10 (by decide))
    · linarith only [h0037, h0247]
    · linarith only [h0262, h0039, h0042, h0251]
    · linarith only [h0262, h0039, h0042, h0251]
    · norm_num
  have h0268 : 202 ≤ X 10 := by
    linarith only [h0267, h0245]
  have h0269 : 63 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 98) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0251, h0252]
    · linarith only [h0268, h0041, h0044, h0045]
    · linarith only [h0268, h0041, h0044, h0045]
    · norm_num
  have h0270 : Y 10 ≤ 237 := by
    linarith only [h0269, h0047]
  have h0271 : 263 ≤ Y 11 := by
    linarith only [h0269, h0042]
  have h0276 : 59 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 100) (dp 10 11 (by decide))
    · linarith only [h0041, h0044]
    · linarith only [h0042, h0270, h0271, h0047]
    · linarith only [h0042, h0270, h0271, h0047]
    · norm_num
  have h0277 : 261 ≤ X 11 := by
    linarith only [h0276, h0268]
  exact ⟨h0262, h0264, h0266, h0268, h0270, h0271, h0277⟩

private theorem cut_213111302l_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0025 : X 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0037 : X 9 ≤ 100)
    (h0039 : Y 9 ≤ 240)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0057 : X 1 ≤ 91)
    (h0062 : Y 5 ≤ 181)
    (h0071 : Y 0 ≤ 28)
    (h0073 : X 0 ≤ 32)
    (h0232 : 66 ≤ X 1)
    (h0233 : 83 ≤ Y 1)
    (h0234 : 132 ≤ X 2)
    (h0235 : Y 2 ≤ 13)
    (h0236 : 65 ≤ Y 3)
    (h0237 : X 5 ≤ 8)
    (h0238 : 166 ≤ Y 5)
    (h0239 : 121 ≤ X 6)
    (h0240 : 104 ≤ Y 6)
    (h0241 : Y 6 ≤ 187)
    (h0245 : 93 ≤ X 9)
    (h0262 : 225 ≤ Y 9)
    (h0264 : 284 ≤ Y 8)
    (h0266 : X 8 ≤ 11)
    (h0268 : 202 ≤ X 10)
    (h0270 : Y 10 ≤ 237)
    (h0271 : 263 ≤ Y 11)
    (h0277 : 261 ≤ X 11)
    : 22194 ≤ 125 * (X 1 - X 0) + 155 * (Y 1 - Y 0) ∧ 24044 ≤ 125 * (X 2 - X 1) + (-170 : ℝ) * (Y 2 - Y 1) ∧ 25346 ≤ (-149 : ℝ) * (X 5 - X 1) + 164 * (Y 5 - Y 1) ∧ 18036 ≤ 164 * (X 6 - X 1) + 108 * (Y 6 - Y 1) ∧ 24200 ≤ 158 * (X 3 - X 2) + 152 * (Y 3 - Y 2) ∧ 18100 ≤ 120 * (X 4 - X 3) + (-125 : ℝ) * (Y 4 - Y 3) ∧ 14088 ≤ (-119 : ℝ) * (X 6 - X 3) + 126 * (Y 6 - Y 3) ∧ 25356 ≤ 185 * (X 9 - X 5) + 118 * (Y 9 - Y 5) ∧ 21015 ≤ (-128 : ℝ) * (X 9 - X 6) + 174 * (Y 9 - Y 6) ∧ 15567 ≤ 121 * (X 10 - X 6) + 146 * (Y 10 - Y 6) ∧ 25100 ≤ 182 * (X 9 - X 8) + (-119 : ℝ) * (Y 9 - Y 8) ∧ 18258 ≤ 119 * (X 11 - X 10) + 126 * (Y 11 - Y 10) ∧ 68 ≤ X 1 := by
  have h0278 : 22194 ≤ 125 * (X 1 - X 0) + 155 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 34) (b := 91) (c := 55) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0073, h0002, h0071, h0232, h0057, h0233, h0007])
      (by linarith only [h0000, h0073, h0002, h0071, h0232, h0057, h0233, h0007])
      (by linarith only [h0000, h0073, h0002, h0071, h0232, h0057, h0233, h0007])
      (by linarith only [h0000, h0073, h0002, h0071, h0232, h0057, h0233, h0007])
    linarith only [step]
  have h0289 : 24044 ≤ 125 * (X 2 - X 1) + (-170 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 41) (b := 84) (c := (-100 : ℝ)) (d := (-70 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0232, h0057, h0233, h0007, h0234, h0048, h0010, h0235])
      (by linarith only [h0232, h0057, h0233, h0007, h0234, h0048, h0010, h0235])
      (by linarith only [h0232, h0057, h0233, h0007, h0234, h0048, h0010, h0235])
      (by linarith only [h0232, h0057, h0233, h0007, h0234, h0048, h0010, h0235])
    linarith only [step]
  have h0292 : 25346 ≤ (-149 : ℝ) * (X 5 - X 1) + 164 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-91 : ℝ)) (b := (-58 : ℝ)) (c := 66) (d := 98)
      (dp 1 5 (by decide))
      (by linarith only [h0232, h0057, h0233, h0007, h0020, h0237, h0238, h0062])
      (by linarith only [h0232, h0057, h0233, h0007, h0020, h0237, h0238, h0062])
      (by linarith only [h0232, h0057, h0233, h0007, h0020, h0237, h0238, h0062])
      (by linarith only [h0232, h0057, h0233, h0007, h0020, h0237, h0238, h0062])
    linarith only [step]
  have h0293 : 18036 ≤ 164 * (X 6 - X 1) + 108 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 30) (b := 134) (c := 4) (d := 104)
      (dp 1 6 (by decide))
      (by linarith only [h0232, h0057, h0233, h0007, h0239, h0025, h0240, h0241])
      (by linarith only [h0232, h0057, h0233, h0007, h0239, h0025, h0240, h0241])
      (by linarith only [h0232, h0057, h0233, h0007, h0239, h0025, h0240, h0241])
      (by linarith only [h0232, h0057, h0233, h0007, h0239, h0025, h0240, h0241])
    linarith only [step]
  have h0299 : 24200 ≤ 158 * (X 3 - X 2) + 152 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 50) (b := 108) (c := 52) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0234, h0048, h0010, h0235, h0012, h0013, h0236, h0015])
      (by linarith only [h0234, h0048, h0010, h0235, h0012, h0013, h0236, h0015])
      (by linarith only [h0234, h0048, h0010, h0235, h0012, h0013, h0236, h0015])
      (by linarith only [h0234, h0048, h0010, h0235, h0012, h0013, h0236, h0015])
    linarith only [step]
  have h0308 : 18100 ≤ 120 * (X 4 - X 3) + (-125 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 100) (c := (-100 : ℝ)) (d := (-25 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0236, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0236, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0236, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0236, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0310 : 14088 ≤ (-119 : ℝ) * (X 6 - X 3) + 126 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-119 : ℝ)) (b := 0) (c := 4) (d := 122)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0013, h0236, h0015, h0239, h0025, h0240, h0241])
      (by linarith only [h0012, h0013, h0236, h0015, h0239, h0025, h0240, h0241])
      (by linarith only [h0012, h0013, h0236, h0015, h0239, h0025, h0240, h0241])
      (by linarith only [h0012, h0013, h0236, h0015, h0239, h0025, h0240, h0241])
    linarith only [step]
  have h0326 : 25356 ≤ 185 * (X 9 - X 5) + 118 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := 85) (b := 100) (c := 44) (d := 74)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0237, h0238, h0062, h0245, h0037, h0262, h0039])
      (by linarith only [h0020, h0237, h0238, h0062, h0245, h0037, h0262, h0039])
      (by linarith only [h0020, h0237, h0238, h0062, h0245, h0037, h0262, h0039])
      (by linarith only [h0020, h0237, h0238, h0062, h0245, h0037, h0262, h0039])
    linarith only [step]
  have h0331 : 21015 ≤ (-128 : ℝ) * (X 9 - X 6) + 174 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-107 : ℝ)) (b := (-21 : ℝ)) (c := 38) (d := 136)
      (dp 6 9 (by decide))
      (by linarith only [h0239, h0025, h0240, h0241, h0245, h0037, h0262, h0039])
      (by linarith only [h0239, h0025, h0240, h0241, h0245, h0037, h0262, h0039])
      (by linarith only [h0239, h0025, h0240, h0241, h0245, h0037, h0262, h0039])
      (by linarith only [h0239, h0025, h0240, h0241, h0245, h0037, h0262, h0039])
    linarith only [step]
  have h0332 : 15567 ≤ 121 * (X 10 - X 6) + 146 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 2) (b := 119) (c := 13) (d := 133)
      (dp 6 10 (by decide))
      (by linarith only [h0239, h0025, h0240, h0241, h0268, h0041, h0042, h0270])
      (by linarith only [h0239, h0025, h0240, h0241, h0268, h0041, h0042, h0270])
      (by linarith only [h0239, h0025, h0240, h0241, h0268, h0041, h0042, h0270])
      (by linarith only [h0239, h0025, h0240, h0241, h0268, h0041, h0042, h0270])
    linarith only [step]
  have h0338 : 25100 ≤ 182 * (X 9 - X 8) + (-119 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 82) (b := 100) (c := (-75 : ℝ)) (d := (-44 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0266, h0264, h0035, h0245, h0037, h0262, h0039])
      (by linarith only [h0032, h0266, h0264, h0035, h0245, h0037, h0262, h0039])
      (by linarith only [h0032, h0266, h0264, h0035, h0245, h0037, h0262, h0039])
      (by linarith only [h0032, h0266, h0264, h0035, h0245, h0037, h0262, h0039])
    linarith only [step]
  have h0343 : 18258 ≤ 119 * (X 11 - X 10) + 126 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 21) (b := 98) (c := 26) (d := 100)
      (dp 10 11 (by decide))
      (by linarith only [h0268, h0041, h0042, h0270, h0277, h0045, h0271, h0047])
      (by linarith only [h0268, h0041, h0042, h0270, h0277, h0045, h0271, h0047])
      (by linarith only [h0268, h0041, h0042, h0270, h0277, h0045, h0271, h0047])
      (by linarith only [h0268, h0041, h0042, h0270, h0277, h0045, h0271, h0047])
    linarith only [step]
  have h0344 : 68 ≤ X 1 := by
    linarith only [h0000, h0002, h0020, h0062, h0278, h0292]
  exact ⟨h0278, h0289, h0292, h0293, h0299, h0308, h0310, h0326, h0331, h0332, h0338, h0343, h0344⟩

private theorem cut_213111302l_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0037 : X 9 ≤ 100)
    (h0039 : Y 9 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0057 : X 1 ≤ 91)
    (h0062 : Y 5 ≤ 181)
    (h0270 : Y 10 ≤ 237)
    (h0278 : 22194 ≤ 125 * (X 1 - X 0) + 155 * (Y 1 - Y 0))
    (h0289 : 24044 ≤ 125 * (X 2 - X 1) + (-170 : ℝ) * (Y 2 - Y 1))
    (h0292 : 25346 ≤ (-149 : ℝ) * (X 5 - X 1) + 164 * (Y 5 - Y 1))
    (h0293 : 18036 ≤ 164 * (X 6 - X 1) + 108 * (Y 6 - Y 1))
    (h0299 : 24200 ≤ 158 * (X 3 - X 2) + 152 * (Y 3 - Y 2))
    (h0308 : 18100 ≤ 120 * (X 4 - X 3) + (-125 : ℝ) * (Y 4 - Y 3))
    (h0310 : 14088 ≤ (-119 : ℝ) * (X 6 - X 3) + 126 * (Y 6 - Y 3))
    (h0326 : 25356 ≤ 185 * (X 9 - X 5) + 118 * (Y 9 - Y 5))
    (h0331 : 21015 ≤ (-128 : ℝ) * (X 9 - X 6) + 174 * (Y 9 - Y 6))
    (h0332 : 15567 ≤ 121 * (X 10 - X 6) + 146 * (Y 10 - Y 6))
    (h0338 : 25100 ≤ 182 * (X 9 - X 8) + (-119 : ℝ) * (Y 9 - Y 8))
    (h0343 : 18258 ≤ 119 * (X 11 - X 10) + 126 * (Y 11 - Y 10))
    : 84 ≤ Y 1 ∧ 201 ≤ X 3 ∧ 70 ≤ Y 3 ∧ 138 ≤ X 6 ∧ 120 ≤ Y 6 ∧ X 6 ≤ 181 ∧ Y 6 ≤ 162 := by
  have h0345 : 84 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0278, h0289]
  have h0348 : 201 ≤ X 3 := by
    linarith only [h0007, h0010, h0020, h0062, h0039, h0289, h0292, h0293, h0299, h0310, h0326, h0331]
  have h0349 : 70 ≤ Y 3 := by
    linarith only [h0007, h0010, h0017, h0018, h0020, h0062, h0289, h0292, h0299, h0308]
  have h0352 : 138 ≤ X 6 := by
    linarith only [h0000, h0002, h0020, h0032, h0035, h0039, h0278, h0292, h0293, h0326, h0331, h0338]
  have h0353 : X 6 ≤ 189 := by
    linarith only [h0007, h0010, h0017, h0018, h0020, h0062, h0270, h0045, h0047, h0289, h0292, h0299, h0308, h0310, h0332, h0343]
  have h0354 : 120 ≤ Y 6 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0020, h0062, h0278, h0289, h0292, h0293, h0299, h0308, h0310]
  have h0355 : Y 6 ≤ 170 := by
    linarith only [h0032, h0035, h0039, h0270, h0045, h0047, h0331, h0332, h0338, h0343]
  have h0360 : 95 ≤ X 9 := by
    linarith only [h0057, h0048, h0010, h0020, h0032, h0035, h0289, h0292, h0326, h0338]
  have h0361 : 228 ≤ Y 9 := by
    linarith only [h0057, h0048, h0010, h0020, h0037, h0289, h0292, h0326]
  have h0363 : 59 < (X 3 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 6)) (b := 100) (dp 6 3 (by decide))
    · linarith only [h0353, h0348]
    · linarith only [h0354, h0355, h0349, h0015]
    · linarith only [h0354, h0355, h0349, h0015]
    · norm_num
  have h0364 : X 6 ≤ 181 := by
    linarith only [h0363, h0013]
  have h0365 : 78 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 86) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0355, h0361]
    · linarith only [h0352, h0364, h0360, h0037]
    · linarith only [h0352, h0364, h0360, h0037]
    · norm_num
  have h0366 : Y 6 ≤ 162 := by
    linarith only [h0365, h0039]
  exact ⟨h0345, h0348, h0349, h0352, h0354, h0364, h0366⟩

private theorem cut_213111302l_11 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0007 : Y 1 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
    (h0057 : X 1 ≤ 91)
    (h0344 : 68 ≤ X 1)
    (h0345 : 84 ≤ Y 1)
    (h0348 : 201 ≤ X 3)
    (h0349 : 70 ≤ Y 3)
    (h0352 : 138 ≤ X 6)
    (h0354 : 120 ≤ Y 6)
    (h0364 : X 6 ≤ 181)
    (h0366 : Y 6 ≤ 162)
    : False := by
  have h0367 : 71 < (X 3 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 6)) (b := 92) (dp 6 3 (by decide))
    · linarith only [h0364, h0348]
    · linarith only [h0354, h0366, h0349, h0015]
    · linarith only [h0354, h0366, h0349, h0015]
    · norm_num
  have h0368 : X 6 ≤ 169 := by
    linarith only [h0367, h0013]
  have h0369 : 209 ≤ X 3 := by
    linarith only [h0367, h0352]
  have h0370 : 86 < (X 6 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 1)) (b := 78) (dp 1 6 (by decide))
    · linarith only [h0057, h0352]
    · linarith only [h0345, h0007, h0354, h0366]
    · linarith only [h0345, h0007, h0354, h0366]
    · norm_num
  have h0372 : 154 ≤ X 6 := by
    linarith only [h0370, h0344]
  have h0373 : 78 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 86) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0354]
    · linarith only [h0369, h0013, h0372, h0368]
    · linarith only [h0369, h0013, h0372, h0368]
    · norm_num
  have h0374 : Y 3 ≤ 84 := by
    linarith only [h0373, h0366]
  have h0375 : 148 ≤ Y 6 := by
    linarith only [h0373, h0349]
  have h0376 : 80 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 84) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0349, h0374, h0018, h0019]
    · linarith only [h0349, h0374, h0018, h0019]
    · norm_num
  have h0377 : X 3 ≤ 220 := by
    linarith only [h0376, h0017]
  have h0379 : False := by
    apply box_conflict (a := 66) (b := 92) (dp 3 6 (by decide))
    · linarith only [h0369, h0377, h0349, h0374, h0372, h0368, h0375, h0366]
    · linarith only [h0369, h0377, h0349, h0374, h0372, h0368, h0375, h0366]
    · linarith only [h0369, h0377, h0349, h0374, h0372, h0368, h0375, h0366]
    · linarith only [h0369, h0377, h0349, h0374, h0372, h0368, h0375, h0366]
    · norm_num
  exact h0379

private theorem case_213111302l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0051, h0055, h0057, h0058, h0062, h0065⟩ :=
    cut_213111302l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0036
      h0037 h0038 h0039 h0048
  obtain ⟨h0066, h0068, h0069, h0071, h0073, h0075, h0077, h0078⟩ :=
    cut_213111302l_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0007 h0020 h0032 h0033 h0034 h0035 h0036
      h0037 h0038 h0039 h0051 h0055 h0057 h0062 h0065
  obtain ⟨h0080, h0091, h0094, h0095, h0127, h0128, h0133, h0140, h0146, h0147, h0148, h0149⟩ :=
    cut_213111302l_03 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0020 h0024 h0025 h0026 h0027 h0032 h0035
      h0037 h0039 h0048 h0050 h0051 h0057 h0058 h0062 h0066 h0068 h0069 h0071
      h0073 h0075 h0077 h0078
  obtain ⟨h0150, h0151, h0152, h0157, h0159, h0160, h0162⟩ :=
    cut_213111302l_04 X Y dp
      h0000 h0002 h0010 h0020 h0032 h0035 h0037 h0039 h0048 h0062 h0077 h0080
      h0091 h0094 h0095 h0127 h0128 h0133 h0140
  obtain ⟨h0165, h0166, h0177, h0180, h0181, h0187, h0196, h0198, h0213, h0214, h0219⟩ :=
    cut_213111302l_05 X Y dp
      h0000 h0002 h0007 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0020 h0025 h0026 h0027 h0032 h0035 h0037 h0039 h0048 h0057 h0062 h0071
      h0073 h0146 h0147 h0148 h0149 h0150 h0151 h0152 h0157 h0159 h0160 h0162
  obtain ⟨h0220, h0226, h0229, h0231, h0232, h0233, h0234, h0235, h0236, h0237, h0238, h0239, h0240⟩ :=
    cut_213111302l_06 X Y dp
      h0000 h0002 h0007 h0010 h0017 h0018 h0020 h0025 h0026 h0027 h0032 h0035
      h0037 h0039 h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047 h0048 h0057
      h0062 h0152 h0157 h0159 h0162 h0165 h0166 h0177 h0180 h0181 h0187 h0196
      h0198 h0214 h0219
  obtain ⟨h0241, h0245, h0246, h0247, h0251, h0252, h0258, h0260⟩ :=
    cut_213111302l_07 X Y dp
      h0010 h0020 h0032 h0035 h0037 h0039 h0041 h0042 h0043 h0044 h0045 h0046
      h0047 h0048 h0057 h0177 h0180 h0213 h0214 h0219 h0220 h0226 h0229 h0231
  obtain ⟨h0262, h0264, h0266, h0268, h0270, h0271, h0277⟩ :=
    cut_213111302l_08 X Y dp
      h0020 h0032 h0035 h0037 h0039 h0041 h0042 h0044 h0045 h0047 h0062 h0237
      h0238 h0245 h0246 h0247 h0251 h0252 h0258 h0260
  obtain ⟨h0278, h0289, h0292, h0293, h0299, h0308, h0310, h0326, h0331, h0332, h0338, h0343, h0344⟩ :=
    cut_213111302l_09 X Y dp
      h0000 h0002 h0007 h0010 h0012 h0013 h0015 h0016 h0017 h0018 h0019 h0020
      h0025 h0032 h0035 h0037 h0039 h0041 h0042 h0045 h0047 h0048 h0057 h0062
      h0071 h0073 h0232 h0233 h0234 h0235 h0236 h0237 h0238 h0239 h0240 h0241
      h0245 h0262 h0264 h0266 h0268 h0270 h0271 h0277
  obtain ⟨h0345, h0348, h0349, h0352, h0354, h0364, h0366⟩ :=
    cut_213111302l_10 X Y dp
      h0000 h0002 h0007 h0010 h0013 h0015 h0017 h0018 h0020 h0032 h0035 h0037
      h0039 h0045 h0047 h0048 h0057 h0062 h0270 h0278 h0289 h0292 h0293 h0299
      h0308 h0310 h0326 h0331 h0332 h0338 h0343
  have h0379 :=
    cut_213111302l_11 X Y dp
      h0007 h0013 h0015 h0016 h0017 h0018 h0019 h0057 h0344 h0345 h0348 h0349
      h0352 h0354 h0364 h0366
  exact h0379

private theorem cut_213111302r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0023 : Y 5 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : Y 2 ≤ 26 ∧ 74 ≤ Y 3 ∧ 133 ≤ Y 7 ∧ 246 ≤ X 7 ∧ X 2 ≤ 181 ∧ 209 ≤ X 3 ∧ Y 7 ≤ 181 ∧ 59 < (Y 9 - Y 5) := by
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
  have h0052 : 59 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0030]
    · linarith only [h0012, h0013, h0028, h0029]
    · linarith only [h0012, h0013, h0028, h0029]
    · norm_num
  have h0053 : 133 ≤ Y 7 := by
    linarith only [h0052, h0051]
  have h0054 : 46 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 107) (dp 10 7 (by decide))
    · linarith only [h0041, h0028]
    · linarith only [h0042, h0043, h0053, h0031]
    · linarith only [h0042, h0043, h0053, h0031]
    · norm_num
  have h0055 : 246 ≤ X 7 := by
    linarith only [h0054, h0040]
  have h0056 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0050, h0051, h0015]
    · linarith only [h0010, h0050, h0051, h0015]
    · norm_num
  have h0057 : X 2 ≤ 181 := by
    linarith only [h0056, h0013]
  have h0058 : 209 ≤ X 3 := by
    linarith only [h0056, h0048]
  have h0059 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0055, h0029, h0040, h0041]
    · linarith only [h0055, h0029, h0040, h0041]
    · norm_num
  have h0060 : Y 7 ≤ 181 := by
    linarith only [h0059, h0043]
  have h0061 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0021, h0036, h0037]
    · linarith only [h0020, h0021, h0036, h0037]
    · norm_num
  exact ⟨h0050, h0051, h0053, h0055, h0057, h0058, h0060, h0061⟩

private theorem cut_213111302r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0029 : X 7 ≤ 300)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0051 : 74 ≤ Y 3)
    (h0053 : 133 ≤ Y 7)
    (h0055 : 246 ≤ X 7)
    (h0058 : 209 ≤ X 3)
    (h0060 : Y 7 ≤ 181)
    (h0061 : 59 < (Y 9 - Y 5))
    : Y 5 ≤ 181 ∧ 119 ≤ Y 5 ∧ 146 ≤ Y 7 ∧ X 10 ≤ 231 ∧ 269 ≤ X 7 ∧ Y 4 ≤ 28 ∧ 268 ≤ X 4 ∧ 59 < (Y 10 - Y 7) := by
  have h0062 : Y 5 ≤ 181 := by
    linarith only [h0061, h0039]
  have h0063 : 59 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 100) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0005, h0020, h0021]
    · linarith only [h0004, h0005, h0020, h0021]
    · norm_num
  have h0064 : 119 ≤ Y 5 := by
    linarith only [h0063, h0006]
  have h0065 : 72 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0053]
    · linarith only [h0058, h0013, h0055, h0029]
    · linarith only [h0058, h0013, h0055, h0029]
    · norm_num
  have h0066 : 146 ≤ Y 7 := by
    linarith only [h0065, h0051]
  have h0067 : 69 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 94) (dp 10 7 (by decide))
    · linarith only [h0041, h0055]
    · linarith only [h0042, h0043, h0066, h0060]
    · linarith only [h0042, h0043, h0066, h0060]
    · norm_num
  have h0068 : X 10 ≤ 231 := by
    linarith only [h0067, h0029]
  have h0069 : 269 ≤ X 7 := by
    linarith only [h0067, h0040]
  have h0070 : 72 < (Y 3 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 3 - X 4)) (b := 91) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0019, h0051]
    · linarith only [h0016, h0017, h0058, h0013]
    · linarith only [h0016, h0017, h0058, h0013]
    · norm_num
  have h0071 : Y 4 ≤ 28 := by
    linarith only [h0070, h0015]
  have h0072 : 59 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 100) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0051, h0015, h0018, h0071]
    · linarith only [h0051, h0015, h0018, h0071]
    · norm_num
  have h0073 : 268 ≤ X 4 := by
    linarith only [h0072, h0058]
  have h0074 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0060, h0042]
    · linarith only [h0069, h0029, h0040, h0068]
    · linarith only [h0069, h0029, h0040, h0068]
    · norm_num
  exact ⟨h0062, h0064, h0066, h0068, h0069, h0071, h0073, h0074⟩

private theorem cut_213111302r_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 260 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0050 : Y 2 ≤ 26)
    (h0051 : 74 ≤ Y 3)
    (h0057 : X 2 ≤ 181)
    (h0058 : 209 ≤ X 3)
    (h0060 : Y 7 ≤ 181)
    (h0066 : 146 ≤ Y 7)
    (h0068 : X 10 ≤ 231)
    (h0069 : 269 ≤ X 7)
    (h0071 : Y 4 ≤ 28)
    (h0073 : 268 ≤ X 4)
    (h0074 : 59 < (Y 10 - Y 7))
    : 267 ≤ X 11 ∧ 20920 ≤ 118 * (X 3 - X 2) + 148 * (Y 3 - Y 2) ∧ 20748 ≤ 119 * (X 4 - X 3) + (-146 : ℝ) * (Y 4 - Y 3) ∧ 14860 ≤ (-149 : ℝ) * (X 6 - X 3) + 126 * (Y 6 - Y 3) ∧ 21161 ≤ 120 * (X 7 - X 3) + 153 * (Y 7 - Y 3) ∧ 14300 ≤ 131 * (X 10 - X 6) + 145 * (Y 10 - Y 6) ∧ 19656 ≤ (-138 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) ∧ 25359 ≤ (-2 : ℝ) * (X 11 - X 7) + 237 * (Y 11 - Y 7) ∧ 19480 ≤ 136 * (X 11 - X 10) + 119 * (Y 11 - Y 10) := by
  have h0075 : 205 ≤ Y 10 := by
    linarith only [h0074, h0066]
  have h0076 : 67 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 95) (dp 10 11 (by decide))
    · linarith only [h0068, h0044]
    · linarith only [h0075, h0043, h0046, h0047]
    · linarith only [h0075, h0043, h0046, h0047]
    · norm_num
  have h0077 : 267 ≤ X 11 := by
    linarith only [h0076, h0040]
  have h0078 : 59 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 100) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0046]
    · linarith only [h0040, h0068, h0077, h0045]
    · linarith only [h0040, h0068, h0077, h0045]
    · norm_num
  have h0079 : 264 ≤ Y 11 := by
    linarith only [h0078, h0075]
  have h0101 : 20920 ≤ 118 * (X 3 - X 2) + 148 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 28) (b := 90) (c := 48) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0048, h0057, h0010, h0050, h0058, h0013, h0051, h0015])
      (by linarith only [h0048, h0057, h0010, h0050, h0058, h0013, h0051, h0015])
      (by linarith only [h0048, h0057, h0010, h0050, h0058, h0013, h0051, h0015])
      (by linarith only [h0048, h0057, h0010, h0050, h0058, h0013, h0051, h0015])
    linarith only [step]
  have h0110 : 20748 ≤ 119 * (X 4 - X 3) + (-146 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 28) (b := 91) (c := (-100 : ℝ)) (d := (-46 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0058, h0013, h0051, h0015, h0073, h0017, h0018, h0071])
      (by linarith only [h0058, h0013, h0051, h0015, h0073, h0017, h0018, h0071])
      (by linarith only [h0058, h0013, h0051, h0015, h0073, h0017, h0018, h0071])
      (by linarith only [h0058, h0013, h0051, h0015, h0073, h0017, h0018, h0071])
    linarith only [step]
  have h0112 : 14860 ≤ (-149 : ℝ) * (X 6 - X 3) + 126 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-140 : ℝ)) (b := (-9 : ℝ)) (c := 0) (d := 126)
      (dp 3 6 (by decide))
      (by linarith only [h0058, h0013, h0051, h0015, h0024, h0025, h0026, h0027])
      (by linarith only [h0058, h0013, h0051, h0015, h0024, h0025, h0026, h0027])
      (by linarith only [h0058, h0013, h0051, h0015, h0024, h0025, h0026, h0027])
      (by linarith only [h0058, h0013, h0051, h0015, h0024, h0025, h0026, h0027])
    linarith only [step]
  have h0113 : 21161 ≤ 120 * (X 7 - X 3) + 153 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 29) (b := 91) (c := 46) (d := 107)
      (dp 3 7 (by decide))
      (by linarith only [h0058, h0013, h0051, h0015, h0069, h0029, h0066, h0060])
      (by linarith only [h0058, h0013, h0051, h0015, h0069, h0029, h0066, h0060])
      (by linarith only [h0058, h0013, h0051, h0015, h0069, h0029, h0066, h0060])
      (by linarith only [h0058, h0013, h0051, h0015, h0069, h0029, h0066, h0060])
    linarith only [step]
  have h0134 : 14300 ≤ 131 * (X 10 - X 6) + 145 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 0) (b := 131) (c := 5) (d := 140)
      (dp 6 10 (by decide))
      (by linarith only [h0024, h0025, h0026, h0027, h0040, h0068, h0075, h0043])
      (by linarith only [h0024, h0025, h0026, h0027, h0040, h0068, h0075, h0043])
      (by linarith only [h0024, h0025, h0026, h0027, h0040, h0068, h0075, h0043])
      (by linarith only [h0024, h0025, h0026, h0027, h0040, h0068, h0075, h0043])
    linarith only [step]
  have h0138 : 19656 ≤ (-138 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-38 : ℝ)) (c := 24) (d := 94)
      (dp 7 10 (by decide))
      (by linarith only [h0069, h0029, h0066, h0060, h0040, h0068, h0075, h0043])
      (by linarith only [h0069, h0029, h0066, h0060, h0040, h0068, h0075, h0043])
      (by linarith only [h0069, h0029, h0066, h0060, h0040, h0068, h0075, h0043])
      (by linarith only [h0069, h0029, h0066, h0060, h0040, h0068, h0075, h0043])
    linarith only [step]
  have h0139 : 25359 ≤ (-2 : ℝ) * (X 11 - X 7) + 237 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-33 : ℝ)) (b := 31) (c := 83) (d := 154)
      (dp 7 11 (by decide))
      (by linarith only [h0069, h0029, h0066, h0060, h0077, h0045, h0079, h0047])
      (by linarith only [h0069, h0029, h0066, h0060, h0077, h0045, h0079, h0047])
      (by linarith only [h0069, h0029, h0066, h0060, h0077, h0045, h0079, h0047])
      (by linarith only [h0069, h0029, h0066, h0060, h0077, h0045, h0079, h0047])
    linarith only [step]
  have h0145 : 19480 ≤ 136 * (X 11 - X 10) + 119 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 36) (b := 100) (c := 24) (d := 95)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0068, h0075, h0043, h0077, h0045, h0079, h0047])
      (by linarith only [h0040, h0068, h0075, h0043, h0077, h0045, h0079, h0047])
      (by linarith only [h0040, h0068, h0075, h0043, h0077, h0045, h0079, h0047])
      (by linarith only [h0040, h0068, h0075, h0043, h0077, h0045, h0079, h0047])
    linarith only [step]
  exact ⟨h0077, h0101, h0110, h0112, h0113, h0134, h0138, h0139, h0145⟩

private theorem cut_213111302r_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0029 : X 7 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0060 : Y 7 ≤ 181)
    (h0077 : 267 ≤ X 11)
    (h0101 : 20920 ≤ 118 * (X 3 - X 2) + 148 * (Y 3 - Y 2))
    (h0110 : 20748 ≤ 119 * (X 4 - X 3) + (-146 : ℝ) * (Y 4 - Y 3))
    (h0112 : 14860 ≤ (-149 : ℝ) * (X 6 - X 3) + 126 * (Y 6 - Y 3))
    (h0113 : 21161 ≤ 120 * (X 7 - X 3) + 153 * (Y 7 - Y 3))
    (h0134 : 14300 ≤ 131 * (X 10 - X 6) + 145 * (Y 10 - Y 6))
    (h0138 : 19656 ≤ (-138 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7))
    (h0139 : 25359 ≤ (-2 : ℝ) * (X 11 - X 7) + 237 * (Y 11 - Y 7))
    (h0145 : 19480 ≤ 136 * (X 11 - X 10) + 119 * (Y 11 - Y 10))
    : X 2 ≤ 176 ∧ Y 2 ≤ 21 ∧ X 3 ≤ 238 ∧ 81 ≤ Y 3 ∧ X 6 ≤ 193 ∧ 284 ≤ X 7 ∧ 161 ≤ Y 7 ∧ 267 ≤ Y 11 ∧ 220 ≤ Y 10 ∧ 84 < (X 11 - X 10) := by
  have h0146 : X 2 ≤ 176 := by
    linarith only [h0010, h0017, h0018, h0029, h0060, h0101, h0110, h0113]
  have h0147 : Y 2 ≤ 21 := by
    linarith only [h0048, h0017, h0018, h0029, h0060, h0101, h0110, h0113]
  have h0148 : X 3 ≤ 238 := by
    linarith only [h0017, h0018, h0029, h0060, h0110, h0113]
  have h0149 : 81 ≤ Y 3 := by
    linarith only [h0048, h0010, h0017, h0018, h0101, h0110]
  have h0150 : X 6 ≤ 193 := by
    linarith only [h0017, h0018, h0029, h0043, h0045, h0047, h0110, h0112, h0113, h0134, h0138, h0145]
  have h0151 : 284 ≤ X 7 := by
    linarith only [h0048, h0010, h0017, h0018, h0040, h0043, h0101, h0110, h0113, h0138]
  have h0152 : 161 ≤ Y 7 := by
    linarith only [h0048, h0010, h0017, h0018, h0029, h0101, h0110, h0113]
  have h0153 : X 10 ≤ 218 := by
    linarith only [h0048, h0010, h0017, h0018, h0029, h0045, h0047, h0101, h0110, h0113, h0138, h0145]
  have h0154 : 210 ≤ Y 10 := by
    linarith only [h0048, h0010, h0017, h0018, h0029, h0040, h0101, h0110, h0113, h0138]
  have h0155 : 267 ≤ Y 11 := by
    linarith only [h0048, h0010, h0017, h0018, h0029, h0040, h0101, h0110, h0113, h0138, h0139, h0145]
  have h0156 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0060, h0154]
    · linarith only [h0151, h0029, h0040, h0153]
    · linarith only [h0151, h0029, h0040, h0153]
    · norm_num
  have h0157 : 220 ≤ Y 10 := by
    linarith only [h0156, h0152]
  have h0158 : 84 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 80) (dp 10 11 (by decide))
    · linarith only [h0153, h0077]
    · linarith only [h0157, h0043, h0155, h0047]
    · linarith only [h0157, h0043, h0155, h0047]
    · norm_num
  exact ⟨h0146, h0147, h0148, h0149, h0150, h0151, h0152, h0155, h0157, h0158⟩

private theorem cut_213111302r_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0058 : 209 ≤ X 3)
    (h0060 : Y 7 ≤ 181)
    (h0062 : Y 5 ≤ 181)
    (h0064 : 119 ≤ Y 5)
    (h0071 : Y 4 ≤ 28)
    (h0073 : 268 ≤ X 4)
    (h0146 : X 2 ≤ 176)
    (h0147 : Y 2 ≤ 21)
    (h0148 : X 3 ≤ 238)
    (h0149 : 81 ≤ Y 3)
    (h0150 : X 6 ≤ 193)
    (h0151 : 284 ≤ X 7)
    (h0152 : 161 ≤ Y 7)
    (h0155 : 267 ≤ Y 11)
    (h0157 : 220 ≤ Y 10)
    (h0158 : 84 < (X 11 - X 10))
    : 284 ≤ X 11 ∧ 279 ≤ Y 11 ∧ X 10 ≤ 215 ∧ 285 ≤ X 7 ∧ 17600 ≤ 120 * (X 1 - X 0) + 120 * (Y 1 - Y 0) ∧ 23300 ≤ 166 * (X 2 - X 1) + (-139 : ℝ) * (Y 2 - Y 1) ∧ 11899 ≤ (-60 : ℝ) * (X 5 - X 1) + 140 * (Y 5 - Y 1) ∧ 13600 ≤ 133 * (X 6 - X 1) + 140 * (Y 6 - Y 1) ∧ 22504 ≤ 121 * (X 3 - X 2) + 160 * (Y 3 - Y 2) ∧ 21630 ≤ 121 * (X 4 - X 3) + (-153 : ℝ) * (Y 4 - Y 3) := by
  have h0159 : X 10 ≤ 216 := by
    linarith only [h0158, h0045]
  have h0160 : 284 ≤ X 11 := by
    linarith only [h0158, h0040]
  have h0161 : 59 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 100) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0155]
    · linarith only [h0040, h0159, h0160, h0045]
    · linarith only [h0040, h0159, h0160, h0045]
    · norm_num
  have h0162 : 279 ≤ Y 11 := by
    linarith only [h0161, h0157]
  have h0163 : 85 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 79) (dp 10 7 (by decide))
    · linarith only [h0159, h0151]
    · linarith only [h0157, h0043, h0152, h0060]
    · linarith only [h0157, h0043, h0152, h0060]
    · norm_num
  have h0164 : X 10 ≤ 215 := by
    linarith only [h0163, h0029]
  have h0165 : 285 ≤ X 7 := by
    linarith only [h0163, h0040]
  have h0166 : 17600 ≤ 120 * (X 1 - X 0) + 120 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0006, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0006, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0006, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0006, h0007])
    linarith only [step]
  have h0177 : 23300 ≤ 166 * (X 2 - X 1) + (-139 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 50) (b := 116) (c := (-100 : ℝ)) (d := (-39 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0005, h0006, h0007, h0048, h0146, h0010, h0147])
      (by linarith only [h0004, h0005, h0006, h0007, h0048, h0146, h0010, h0147])
      (by linarith only [h0004, h0005, h0006, h0007, h0048, h0146, h0010, h0147])
      (by linarith only [h0004, h0005, h0006, h0007, h0048, h0146, h0010, h0147])
    linarith only [step]
  have h0180 : 11899 ≤ (-60 : ℝ) * (X 5 - X 1) + 140 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 40) (c := 19) (d := 121)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0005, h0006, h0007, h0020, h0021, h0064, h0062])
      (by linarith only [h0004, h0005, h0006, h0007, h0020, h0021, h0064, h0062])
      (by linarith only [h0004, h0005, h0006, h0007, h0020, h0021, h0064, h0062])
      (by linarith only [h0004, h0005, h0006, h0007, h0020, h0021, h0064, h0062])
    linarith only [step]
  have h0181 : 13600 ≤ 133 * (X 6 - X 1) + 140 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 0) (b := 133) (c := 0) (d := 140)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0005, h0006, h0007, h0024, h0150, h0026, h0027])
      (by linarith only [h0004, h0005, h0006, h0007, h0024, h0150, h0026, h0027])
      (by linarith only [h0004, h0005, h0006, h0007, h0024, h0150, h0026, h0027])
      (by linarith only [h0004, h0005, h0006, h0007, h0024, h0150, h0026, h0027])
    linarith only [step]
  have h0187 : 22504 ≤ 121 * (X 3 - X 2) + 160 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 33) (b := 88) (c := 60) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0048, h0146, h0010, h0147, h0058, h0148, h0149, h0015])
      (by linarith only [h0048, h0146, h0010, h0147, h0058, h0148, h0149, h0015])
      (by linarith only [h0048, h0146, h0010, h0147, h0058, h0148, h0149, h0015])
      (by linarith only [h0048, h0146, h0010, h0147, h0058, h0148, h0149, h0015])
    linarith only [step]
  have h0196 : 21630 ≤ 121 * (X 4 - X 3) + (-153 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 30) (b := 91) (c := (-100 : ℝ)) (d := (-53 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0058, h0148, h0149, h0015, h0073, h0017, h0018, h0071])
      (by linarith only [h0058, h0148, h0149, h0015, h0073, h0017, h0018, h0071])
      (by linarith only [h0058, h0148, h0149, h0015, h0073, h0017, h0018, h0071])
      (by linarith only [h0058, h0148, h0149, h0015, h0073, h0017, h0018, h0071])
    linarith only [step]
  exact ⟨h0160, h0162, h0164, h0165, h0166, h0177, h0180, h0181, h0187, h0196⟩

private theorem cut_213111302r_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0015 : Y 3 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0058 : 209 ≤ X 3)
    (h0060 : Y 7 ≤ 181)
    (h0062 : Y 5 ≤ 181)
    (h0064 : 119 ≤ Y 5)
    (h0148 : X 3 ≤ 238)
    (h0149 : 81 ≤ Y 3)
    (h0150 : X 6 ≤ 193)
    (h0152 : 161 ≤ Y 7)
    (h0157 : 220 ≤ Y 10)
    (h0160 : 284 ≤ X 11)
    (h0162 : 279 ≤ Y 11)
    (h0164 : X 10 ≤ 215)
    (h0165 : 285 ≤ X 7)
    (h0166 : 17600 ≤ 120 * (X 1 - X 0) + 120 * (Y 1 - Y 0))
    (h0177 : 23300 ≤ 166 * (X 2 - X 1) + (-139 : ℝ) * (Y 2 - Y 1))
    (h0187 : 22504 ≤ 121 * (X 3 - X 2) + 160 * (Y 3 - Y 2))
    : 15808 ≤ (-154 : ℝ) * (X 6 - X 3) + 119 * (Y 6 - Y 3) ∧ 23977 ≤ 138 * (X 7 - X 3) + 161 * (Y 7 - Y 3) ∧ 11899 ≤ 60 * (X 9 - X 5) + 140 * (Y 9 - Y 5) ∧ 13600 ≤ (-133 : ℝ) * (X 9 - X 6) + 140 * (Y 9 - Y 6) ∧ 17205 ≤ 122 * (X 10 - X 6) + 160 * (Y 10 - Y 6) ∧ 23681 ≤ (-170 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) ∧ 26982 ≤ (-1 : ℝ) * (X 11 - X 7) + 237 * (Y 11 - Y 7) ∧ 17600 ≤ 120 * (X 9 - X 8) + (-120 : ℝ) * (Y 9 - Y 8) ∧ 28300 ≤ 255 * (X 10 - X 9) + 20 * (Y 10 - Y 9) ∧ 23620 ≤ 169 * (X 11 - X 10) + 119 * (Y 11 - Y 10) ∧ 65 ≤ Y 1 ∧ X 2 ≤ 168 ∧ Y 2 ≤ 13 := by
  have h0198 : 15808 ≤ (-154 : ℝ) * (X 6 - X 3) + 119 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-138 : ℝ)) (b := (-16 : ℝ)) (c := 0) (d := 119)
      (dp 3 6 (by decide))
      (by linarith only [h0058, h0148, h0149, h0015, h0024, h0150, h0026, h0027])
      (by linarith only [h0058, h0148, h0149, h0015, h0024, h0150, h0026, h0027])
      (by linarith only [h0058, h0148, h0149, h0015, h0024, h0150, h0026, h0027])
      (by linarith only [h0058, h0148, h0149, h0015, h0024, h0150, h0026, h0027])
    linarith only [step]
  have h0199 : 23977 ≤ 138 * (X 7 - X 3) + 161 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 47) (b := 91) (c := 61) (d := 100)
      (dp 3 7 (by decide))
      (by linarith only [h0058, h0148, h0149, h0015, h0165, h0029, h0152, h0060])
      (by linarith only [h0058, h0148, h0149, h0015, h0165, h0029, h0152, h0060])
      (by linarith only [h0058, h0148, h0149, h0015, h0165, h0029, h0152, h0060])
      (by linarith only [h0058, h0148, h0149, h0015, h0165, h0029, h0152, h0060])
    linarith only [step]
  have h0214 : 11899 ≤ 60 * (X 9 - X 5) + 140 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := (-40 : ℝ)) (b := 100) (c := 19) (d := 121)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0021, h0064, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0021, h0064, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0021, h0064, h0062, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0021, h0064, h0062, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0219 : 13600 ≤ (-133 : ℝ) * (X 9 - X 6) + 140 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-133 : ℝ)) (b := 0) (c := 0) (d := 140)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0150, h0026, h0027, h0036, h0037, h0038, h0039])
      (by linarith only [h0024, h0150, h0026, h0027, h0036, h0037, h0038, h0039])
      (by linarith only [h0024, h0150, h0026, h0027, h0036, h0037, h0038, h0039])
      (by linarith only [h0024, h0150, h0026, h0027, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0220 : 17205 ≤ 122 * (X 10 - X 6) + 160 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 7) (b := 115) (c := 20) (d := 140)
      (dp 6 10 (by decide))
      (by linarith only [h0024, h0150, h0026, h0027, h0040, h0164, h0157, h0043])
      (by linarith only [h0024, h0150, h0026, h0027, h0040, h0164, h0157, h0043])
      (by linarith only [h0024, h0150, h0026, h0027, h0040, h0164, h0157, h0043])
      (by linarith only [h0024, h0150, h0026, h0027, h0040, h0164, h0157, h0043])
    linarith only [step]
  have h0224 : 23681 ≤ (-170 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-70 : ℝ)) (c := 39) (d := 79)
      (dp 7 10 (by decide))
      (by linarith only [h0165, h0029, h0152, h0060, h0040, h0164, h0157, h0043])
      (by linarith only [h0165, h0029, h0152, h0060, h0040, h0164, h0157, h0043])
      (by linarith only [h0165, h0029, h0152, h0060, h0040, h0164, h0157, h0043])
      (by linarith only [h0165, h0029, h0152, h0060, h0040, h0164, h0157, h0043])
    linarith only [step]
  have h0225 : 26982 ≤ (-1 : ℝ) * (X 11 - X 7) + 237 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-16 : ℝ)) (b := 15) (c := 98) (d := 139)
      (dp 7 11 (by decide))
      (by linarith only [h0165, h0029, h0152, h0060, h0160, h0045, h0162, h0047])
      (by linarith only [h0165, h0029, h0152, h0060, h0160, h0045, h0162, h0047])
      (by linarith only [h0165, h0029, h0152, h0060, h0160, h0045, h0162, h0047])
      (by linarith only [h0165, h0029, h0152, h0060, h0160, h0045, h0162, h0047])
    linarith only [step]
  have h0226 : 17600 ≤ 120 * (X 9 - X 8) + (-120 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 20) (b := 100) (c := (-100 : ℝ)) (d := (-20 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0229 : 28300 ≤ 255 * (X 10 - X 9) + 20 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 100) (b := 155) (c := (-20 : ℝ)) (d := 40)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0164, h0157, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0164, h0157, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0164, h0157, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0164, h0157, h0043])
    linarith only [step]
  have h0231 : 23620 ≤ 169 * (X 11 - X 10) + 119 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 69) (b := 100) (c := 39) (d := 80)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0164, h0157, h0043, h0160, h0045, h0162, h0047])
      (by linarith only [h0040, h0164, h0157, h0043, h0160, h0045, h0162, h0047])
      (by linarith only [h0040, h0164, h0157, h0043, h0160, h0045, h0162, h0047])
      (by linarith only [h0040, h0164, h0157, h0043, h0160, h0045, h0162, h0047])
    linarith only [step]
  have h0232 : 65 ≤ Y 1 := by
    linarith only [h0000, h0002, h0010, h0015, h0029, h0060, h0166, h0177, h0187, h0199]
  have h0233 : X 2 ≤ 168 := by
    linarith only [h0010, h0015, h0029, h0060, h0187, h0199]
  have h0234 : Y 2 ≤ 13 := by
    linarith only [h0048, h0015, h0029, h0060, h0187, h0199]
  exact ⟨h0198, h0199, h0214, h0219, h0220, h0224, h0225, h0226, h0229, h0231, h0232, h0233, h0234⟩

private theorem cut_213111302r_07 (X Y : Fin 12 → ℝ)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0029 : X 7 ≤ 300)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0058 : 209 ≤ X 3)
    (h0060 : Y 7 ≤ 181)
    (h0166 : 17600 ≤ 120 * (X 1 - X 0) + 120 * (Y 1 - Y 0))
    (h0177 : 23300 ≤ 166 * (X 2 - X 1) + (-139 : ℝ) * (Y 2 - Y 1))
    (h0180 : 11899 ≤ (-60 : ℝ) * (X 5 - X 1) + 140 * (Y 5 - Y 1))
    (h0181 : 13600 ≤ 133 * (X 6 - X 1) + 140 * (Y 6 - Y 1))
    (h0187 : 22504 ≤ 121 * (X 3 - X 2) + 160 * (Y 3 - Y 2))
    (h0196 : 21630 ≤ 121 * (X 4 - X 3) + (-153 : ℝ) * (Y 4 - Y 3))
    (h0198 : 15808 ≤ (-154 : ℝ) * (X 6 - X 3) + 119 * (Y 6 - Y 3))
    (h0199 : 23977 ≤ 138 * (X 7 - X 3) + 161 * (Y 7 - Y 3))
    (h0214 : 11899 ≤ 60 * (X 9 - X 5) + 140 * (Y 9 - Y 5))
    (h0219 : 13600 ≤ (-133 : ℝ) * (X 9 - X 6) + 140 * (Y 9 - Y 6))
    (h0220 : 17205 ≤ 122 * (X 10 - X 6) + 160 * (Y 10 - Y 6))
    (h0224 : 23681 ≤ (-170 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7))
    (h0225 : 26982 ≤ (-1 : ℝ) * (X 11 - X 7) + 237 * (Y 11 - Y 7))
    (h0226 : 17600 ≤ 120 * (X 9 - X 8) + (-120 : ℝ) * (Y 9 - Y 8))
    (h0229 : 28300 ≤ 255 * (X 10 - X 9) + 20 * (Y 10 - Y 9))
    (h0231 : 23620 ≤ 169 * (X 11 - X 10) + 119 * (Y 11 - Y 10))
    : X 3 ≤ 234 ∧ 83 ≤ Y 3 ∧ X 5 ≤ 92 ∧ X 6 ≤ 179 ∧ 104 ≤ Y 6 ∧ Y 6 ≤ 187 ∧ 292 ≤ X 7 ∧ 166 ≤ Y 7 ∧ X 9 ≤ 99 ∧ X 10 ≤ 207 ∧ 223 ≤ Y 10 ∧ 285 ≤ X 11 ∧ 280 ≤ Y 11 := by
  have h0235 : X 3 ≤ 234 := by
    linarith only [h0017, h0018, h0029, h0060, h0196, h0199]
  have h0236 : 83 ≤ Y 3 := by
    linarith only [h0048, h0010, h0017, h0018, h0187, h0196]
  have h0237 : X 5 ≤ 92 := by
    linarith only [h0000, h0002, h0010, h0015, h0029, h0060, h0039, h0043, h0166, h0177, h0180, h0187, h0199, h0214, h0224, h0229]
  have h0238 : X 6 ≤ 179 := by
    linarith only [h0017, h0018, h0029, h0043, h0045, h0047, h0196, h0198, h0199, h0220, h0224, h0231]
  have h0239 : 104 ≤ Y 6 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0029, h0060, h0166, h0177, h0181, h0187, h0196, h0198, h0199]
  have h0240 : Y 6 ≤ 187 := by
    linarith only [h0032, h0035, h0039, h0043, h0045, h0047, h0219, h0220, h0226, h0231]
  have h0241 : 292 ≤ X 7 := by
    linarith only [h0048, h0010, h0058, h0040, h0043, h0187, h0199, h0224]
  have h0242 : 166 ≤ Y 7 := by
    linarith only [h0048, h0010, h0058, h0029, h0187, h0199]
  have h0243 : X 9 ≤ 99 := by
    linarith only [h0048, h0010, h0058, h0029, h0038, h0045, h0047, h0187, h0199, h0224, h0229, h0231]
  have h0244 : X 10 ≤ 207 := by
    linarith only [h0048, h0010, h0058, h0029, h0045, h0047, h0187, h0199, h0224, h0231]
  have h0245 : 223 ≤ Y 10 := by
    linarith only [h0048, h0010, h0058, h0029, h0040, h0187, h0199, h0224]
  have h0246 : 285 ≤ X 11 := by
    linarith only [h0048, h0010, h0058, h0029, h0040, h0047, h0187, h0199, h0224, h0231]
  have h0247 : 280 ≤ Y 11 := by
    linarith only [h0048, h0010, h0058, h0029, h0040, h0187, h0199, h0224, h0225, h0231]
  exact ⟨h0235, h0236, h0237, h0238, h0239, h0240, h0241, h0242, h0243, h0244, h0245, h0246, h0247⟩

private theorem cut_213111302r_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0024 : 100 ≤ X 6)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 60 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0062 : Y 5 ≤ 181)
    (h0064 : 119 ≤ Y 5)
    (h0232 : 65 ≤ Y 1)
    (h0237 : X 5 ≤ 92)
    (h0238 : X 6 ≤ 179)
    (h0239 : 104 ≤ Y 6)
    (h0240 : Y 6 ≤ 187)
    (h0243 : X 9 ≤ 99)
    (h0244 : X 10 ≤ 207)
    (h0245 : 223 ≤ Y 10)
    (h0246 : 285 ≤ X 11)
    (h0247 : 280 ≤ Y 11)
    : 124 ≤ Y 5 ∧ 282 ≤ Y 11 ∧ 287 ≤ X 11 ∧ Y 9 ≤ 239 ∧ 261 ≤ Y 8 ∧ Y 5 ≤ 178 ∧ X 5 ≤ 89 := by
  have h0248 : 59 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 100) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0064]
    · linarith only [h0004, h0005, h0020, h0237]
    · linarith only [h0004, h0005, h0020, h0237]
    · norm_num
  have h0249 : 124 ≤ Y 5 := by
    linarith only [h0248, h0232]
  have h0250 : 59 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 100) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0247]
    · linarith only [h0040, h0244, h0246, h0045]
    · linarith only [h0040, h0244, h0246, h0045]
    · norm_num
  have h0251 : 282 ≤ Y 11 := by
    linarith only [h0250, h0245]
  have h0252 : 87 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 77) (dp 10 11 (by decide))
    · linarith only [h0244, h0246]
    · linarith only [h0245, h0043, h0251, h0047]
    · linarith only [h0245, h0043, h0251, h0047]
    · norm_num
  have h0253 : 287 ≤ X 11 := by
    linarith only [h0252, h0040]
  have h0254 : 61 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 99) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0034]
    · linarith only [h0036, h0243, h0032, h0033]
    · linarith only [h0036, h0243, h0032, h0033]
    · norm_num
  have h0255 : Y 9 ≤ 239 := by
    linarith only [h0254, h0035]
  have h0256 : 261 ≤ Y 8 := by
    linarith only [h0254, h0038]
  have h0257 : 61 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 99) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0062, h0038]
    · linarith only [h0020, h0237, h0036, h0243]
    · linarith only [h0020, h0237, h0036, h0243]
    · norm_num
  have h0258 : Y 5 ≤ 178 := by
    linarith only [h0257, h0255]
  have h0259 : 90 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 74) (dp 5 6 (by decide))
    · linarith only [h0237, h0024]
    · linarith only [h0249, h0258, h0239, h0240]
    · linarith only [h0249, h0258, h0239, h0240]
    · norm_num
  have h0260 : X 5 ≤ 89 := by
    linarith only [h0259, h0238]
  exact ⟨h0249, h0251, h0253, h0255, h0256, h0258, h0260⟩

private theorem cut_213111302r_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 0 ≤ X 5)
    (h0029 : X 7 ≤ 300)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 60 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0060 : Y 7 ≤ 181)
    (h0241 : 292 ≤ X 7)
    (h0242 : 166 ≤ Y 7)
    (h0243 : X 9 ≤ 99)
    (h0244 : X 10 ≤ 207)
    (h0245 : 223 ≤ Y 10)
    (h0251 : 282 ≤ Y 11)
    (h0253 : 287 ≤ X 11)
    (h0255 : Y 9 ≤ 239)
    (h0256 : 261 ≤ Y 8)
    (h0258 : Y 5 ≤ 178)
    (h0260 : X 5 ≤ 89)
    : 225 ≤ Y 10 ∧ 284 ≤ Y 11 ∧ 289 ≤ X 11 ∧ X 9 ≤ 98 ∧ Y 9 ≤ 237 ∧ 263 ≤ Y 8 ∧ Y 5 ≤ 174 := by
  have h0261 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0060, h0245]
    · linarith only [h0241, h0029, h0040, h0244]
    · linarith only [h0241, h0029, h0040, h0244]
    · norm_num
  have h0262 : 225 ≤ Y 10 := by
    linarith only [h0261, h0242]
  have h0263 : 59 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 100) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0251]
    · linarith only [h0040, h0244, h0253, h0045]
    · linarith only [h0040, h0244, h0253, h0045]
    · norm_num
  have h0264 : 284 ≤ Y 11 := by
    linarith only [h0263, h0262]
  have h0265 : 89 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 75) (dp 10 11 (by decide))
    · linarith only [h0244, h0253]
    · linarith only [h0262, h0043, h0264, h0047]
    · linarith only [h0262, h0043, h0264, h0047]
    · norm_num
  have h0266 : 289 ≤ X 11 := by
    linarith only [h0265, h0040]
  have h0267 : 109 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 40) (dp 9 10 (by decide))
    · linarith only [h0243, h0040]
    · linarith only [h0038, h0255, h0262, h0043]
    · linarith only [h0038, h0255, h0262, h0043]
    · norm_num
  have h0268 : X 9 ≤ 98 := by
    linarith only [h0267, h0244]
  have h0269 : 63 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 98) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0255, h0256]
    · linarith only [h0036, h0268, h0032, h0033]
    · linarith only [h0036, h0268, h0032, h0033]
    · norm_num
  have h0270 : Y 9 ≤ 237 := by
    linarith only [h0269, h0035]
  have h0271 : 263 ≤ Y 8 := by
    linarith only [h0269, h0038]
  have h0272 : 63 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 98) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0258, h0038]
    · linarith only [h0020, h0260, h0036, h0268]
    · linarith only [h0020, h0260, h0036, h0268]
    · norm_num
  have h0273 : Y 5 ≤ 174 := by
    linarith only [h0272, h0270]
  exact ⟨h0262, h0264, h0266, h0268, h0270, h0271, h0273⟩

private theorem cut_213111302r_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0024 : 100 ≤ X 6)
    (h0029 : X 7 ≤ 300)
    (h0033 : X 8 ≤ 40)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 60 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0048 : 150 ≤ X 2)
    (h0058 : 209 ≤ X 3)
    (h0060 : Y 7 ≤ 181)
    (h0071 : Y 4 ≤ 28)
    (h0073 : 268 ≤ X 4)
    (h0232 : 65 ≤ Y 1)
    (h0233 : X 2 ≤ 168)
    (h0234 : Y 2 ≤ 13)
    (h0235 : X 3 ≤ 234)
    (h0236 : 83 ≤ Y 3)
    (h0238 : X 6 ≤ 179)
    (h0239 : 104 ≤ Y 6)
    (h0240 : Y 6 ≤ 187)
    (h0241 : 292 ≤ X 7)
    (h0242 : 166 ≤ Y 7)
    (h0249 : 124 ≤ Y 5)
    (h0260 : X 5 ≤ 89)
    (h0268 : X 9 ≤ 98)
    (h0270 : Y 9 ≤ 237)
    (h0271 : 263 ≤ Y 8)
    (h0273 : Y 5 ≤ 174)
    : X 8 ≤ 39 ∧ 18100 ≤ 120 * (X 1 - X 0) + 125 * (Y 1 - Y 0) ∧ 24200 ≤ 158 * (X 2 - X 1) + (-152 : ℝ) * (Y 2 - Y 1) ∧ 16316 ≤ (-101 : ℝ) * (X 5 - X 1) + 133 * (Y 5 - Y 1) ∧ 14088 ≤ 119 * (X 6 - X 1) + 126 * (Y 6 - Y 1) ∧ 24044 ≤ 125 * (X 3 - X 2) + 170 * (Y 3 - Y 2) ∧ 22194 ≤ 125 * (X 4 - X 3) + (-155 : ℝ) * (Y 4 - Y 3) ∧ 18036 ≤ (-164 : ℝ) * (X 6 - X 3) + 108 * (Y 6 - Y 3) ∧ 25346 ≤ 149 * (X 7 - X 3) + 164 * (Y 7 - Y 3) ∧ 16636 ≤ 99 * (X 9 - X 5) + 139 * (Y 9 - Y 5) := by
  have h0274 : 41 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 109) (dp 5 1 (by decide))
    · linarith only [h0260, h0004]
    · linarith only [h0249, h0273, h0232, h0007]
    · linarith only [h0249, h0273, h0232, h0007]
    · norm_num
  have h0275 : X 5 ≤ 59 := by
    linarith only [h0274, h0005]
  have h0276 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0271, h0035, h0038, h0270]
    · linarith only [h0271, h0035, h0038, h0270]
    · norm_num
  have h0277 : X 8 ≤ 39 := by
    linarith only [h0276, h0268]
  have h0278 : 18100 ≤ 120 * (X 1 - X 0) + 125 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 25) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0232, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0232, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0232, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0232, h0007])
    linarith only [step]
  have h0289 : 24200 ≤ 158 * (X 2 - X 1) + (-152 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 50) (b := 108) (c := (-100 : ℝ)) (d := (-52 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0005, h0232, h0007, h0048, h0233, h0010, h0234])
      (by linarith only [h0004, h0005, h0232, h0007, h0048, h0233, h0010, h0234])
      (by linarith only [h0004, h0005, h0232, h0007, h0048, h0233, h0010, h0234])
      (by linarith only [h0004, h0005, h0232, h0007, h0048, h0233, h0010, h0234])
    linarith only [step]
  have h0292 : 16316 ≤ (-101 : ℝ) * (X 5 - X 1) + 133 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-1 : ℝ)) (c := 24) (d := 109)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0005, h0232, h0007, h0020, h0275, h0249, h0273])
      (by linarith only [h0004, h0005, h0232, h0007, h0020, h0275, h0249, h0273])
      (by linarith only [h0004, h0005, h0232, h0007, h0020, h0275, h0249, h0273])
      (by linarith only [h0004, h0005, h0232, h0007, h0020, h0275, h0249, h0273])
    linarith only [step]
  have h0293 : 14088 ≤ 119 * (X 6 - X 1) + 126 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 0) (b := 119) (c := 4) (d := 122)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0005, h0232, h0007, h0024, h0238, h0239, h0240])
      (by linarith only [h0004, h0005, h0232, h0007, h0024, h0238, h0239, h0240])
      (by linarith only [h0004, h0005, h0232, h0007, h0024, h0238, h0239, h0240])
      (by linarith only [h0004, h0005, h0232, h0007, h0024, h0238, h0239, h0240])
    linarith only [step]
  have h0299 : 24044 ≤ 125 * (X 3 - X 2) + 170 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 41) (b := 84) (c := 70) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0048, h0233, h0010, h0234, h0058, h0235, h0236, h0015])
      (by linarith only [h0048, h0233, h0010, h0234, h0058, h0235, h0236, h0015])
      (by linarith only [h0048, h0233, h0010, h0234, h0058, h0235, h0236, h0015])
      (by linarith only [h0048, h0233, h0010, h0234, h0058, h0235, h0236, h0015])
    linarith only [step]
  have h0308 : 22194 ≤ 125 * (X 4 - X 3) + (-155 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 34) (b := 91) (c := (-100 : ℝ)) (d := (-55 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0058, h0235, h0236, h0015, h0073, h0017, h0018, h0071])
      (by linarith only [h0058, h0235, h0236, h0015, h0073, h0017, h0018, h0071])
      (by linarith only [h0058, h0235, h0236, h0015, h0073, h0017, h0018, h0071])
      (by linarith only [h0058, h0235, h0236, h0015, h0073, h0017, h0018, h0071])
    linarith only [step]
  have h0310 : 18036 ≤ (-164 : ℝ) * (X 6 - X 3) + 108 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-134 : ℝ)) (b := (-30 : ℝ)) (c := 4) (d := 104)
      (dp 3 6 (by decide))
      (by linarith only [h0058, h0235, h0236, h0015, h0024, h0238, h0239, h0240])
      (by linarith only [h0058, h0235, h0236, h0015, h0024, h0238, h0239, h0240])
      (by linarith only [h0058, h0235, h0236, h0015, h0024, h0238, h0239, h0240])
      (by linarith only [h0058, h0235, h0236, h0015, h0024, h0238, h0239, h0240])
    linarith only [step]
  have h0311 : 25346 ≤ 149 * (X 7 - X 3) + 164 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 58) (b := 91) (c := 66) (d := 98)
      (dp 3 7 (by decide))
      (by linarith only [h0058, h0235, h0236, h0015, h0241, h0029, h0242, h0060])
      (by linarith only [h0058, h0235, h0236, h0015, h0241, h0029, h0242, h0060])
      (by linarith only [h0058, h0235, h0236, h0015, h0241, h0029, h0242, h0060])
      (by linarith only [h0058, h0235, h0236, h0015, h0241, h0029, h0242, h0060])
    linarith only [step]
  have h0326 : 16636 ≤ 99 * (X 9 - X 5) + 139 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := 1) (b := 98) (c := 26) (d := 113)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0275, h0249, h0273, h0036, h0268, h0038, h0270])
      (by linarith only [h0020, h0275, h0249, h0273, h0036, h0268, h0038, h0270])
      (by linarith only [h0020, h0275, h0249, h0273, h0036, h0268, h0038, h0270])
      (by linarith only [h0020, h0275, h0249, h0273, h0036, h0268, h0038, h0270])
    linarith only [step]
  exact ⟨h0277, h0278, h0289, h0292, h0293, h0299, h0308, h0310, h0311, h0326⟩

private theorem cut_213111302r_11 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0024 : 100 ≤ X 6)
    (h0029 : X 7 ≤ 300)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 60 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0060 : Y 7 ≤ 181)
    (h0238 : X 6 ≤ 179)
    (h0239 : 104 ≤ Y 6)
    (h0240 : Y 6 ≤ 187)
    (h0241 : 292 ≤ X 7)
    (h0242 : 166 ≤ Y 7)
    (h0244 : X 10 ≤ 207)
    (h0262 : 225 ≤ Y 10)
    (h0264 : 284 ≤ Y 11)
    (h0266 : 289 ≤ X 11)
    (h0268 : X 9 ≤ 98)
    (h0270 : Y 9 ≤ 237)
    (h0271 : 263 ≤ Y 8)
    (h0277 : X 8 ≤ 39)
    (h0278 : 18100 ≤ 120 * (X 1 - X 0) + 125 * (Y 1 - Y 0))
    (h0289 : 24200 ≤ 158 * (X 2 - X 1) + (-152 : ℝ) * (Y 2 - Y 1))
    (h0292 : 16316 ≤ (-101 : ℝ) * (X 5 - X 1) + 133 * (Y 5 - Y 1))
    (h0293 : 14088 ≤ 119 * (X 6 - X 1) + 126 * (Y 6 - Y 1))
    (h0299 : 24044 ≤ 125 * (X 3 - X 2) + 170 * (Y 3 - Y 2))
    (h0308 : 22194 ≤ 125 * (X 4 - X 3) + (-155 : ℝ) * (Y 4 - Y 3))
    (h0310 : 18036 ≤ (-164 : ℝ) * (X 6 - X 3) + 108 * (Y 6 - Y 3))
    (h0311 : 25346 ≤ 149 * (X 7 - X 3) + 164 * (Y 7 - Y 3))
    (h0326 : 16636 ≤ 99 * (X 9 - X 5) + 139 * (Y 9 - Y 5))
    : 15567 ≤ (-121 : ℝ) * (X 9 - X 6) + 146 * (Y 9 - Y 6) ∧ 21015 ≤ 128 * (X 10 - X 6) + 174 * (Y 10 - Y 6) ∧ 25356 ≤ (-185 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) ∧ 18258 ≤ 119 * (X 9 - X 8) + (-126 : ℝ) * (Y 9 - Y 8) ∧ 28114 ≤ 249 * (X 10 - X 9) + 28 * (Y 10 - Y 9) ∧ 25100 ≤ 182 * (X 11 - X 10) + 119 * (Y 11 - Y 10) ∧ X 1 ≤ 99 ∧ 70 ≤ Y 1 ∧ X 3 ≤ 232 ∧ 84 ≤ Y 3 ∧ X 5 ≤ 31 ∧ 134 ≤ Y 5 ∧ 111 ≤ X 6 := by
  have h0331 : 15567 ≤ (-121 : ℝ) * (X 9 - X 6) + 146 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-119 : ℝ)) (b := (-2 : ℝ)) (c := 13) (d := 133)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0238, h0239, h0240, h0036, h0268, h0038, h0270])
      (by linarith only [h0024, h0238, h0239, h0240, h0036, h0268, h0038, h0270])
      (by linarith only [h0024, h0238, h0239, h0240, h0036, h0268, h0038, h0270])
      (by linarith only [h0024, h0238, h0239, h0240, h0036, h0268, h0038, h0270])
    linarith only [step]
  have h0332 : 21015 ≤ 128 * (X 10 - X 6) + 174 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 21) (b := 107) (c := 38) (d := 136)
      (dp 6 10 (by decide))
      (by linarith only [h0024, h0238, h0239, h0240, h0040, h0244, h0262, h0043])
      (by linarith only [h0024, h0238, h0239, h0240, h0040, h0244, h0262, h0043])
      (by linarith only [h0024, h0238, h0239, h0240, h0040, h0244, h0262, h0043])
      (by linarith only [h0024, h0238, h0239, h0240, h0040, h0244, h0262, h0043])
    linarith only [step]
  have h0336 : 25356 ≤ (-185 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-85 : ℝ)) (c := 44) (d := 74)
      (dp 7 10 (by decide))
      (by linarith only [h0241, h0029, h0242, h0060, h0040, h0244, h0262, h0043])
      (by linarith only [h0241, h0029, h0242, h0060, h0040, h0244, h0262, h0043])
      (by linarith only [h0241, h0029, h0242, h0060, h0040, h0244, h0262, h0043])
      (by linarith only [h0241, h0029, h0242, h0060, h0040, h0244, h0262, h0043])
    linarith only [step]
  have h0338 : 18258 ≤ 119 * (X 9 - X 8) + (-126 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 21) (b := 98) (c := (-100 : ℝ)) (d := (-26 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0277, h0271, h0035, h0036, h0268, h0038, h0270])
      (by linarith only [h0032, h0277, h0271, h0035, h0036, h0268, h0038, h0270])
      (by linarith only [h0032, h0277, h0271, h0035, h0036, h0268, h0038, h0270])
      (by linarith only [h0032, h0277, h0271, h0035, h0036, h0268, h0038, h0270])
    linarith only [step]
  have h0341 : 28114 ≤ 249 * (X 10 - X 9) + 28 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 102) (b := 147) (c := (-12 : ℝ)) (d := 40)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0268, h0038, h0270, h0040, h0244, h0262, h0043])
      (by linarith only [h0036, h0268, h0038, h0270, h0040, h0244, h0262, h0043])
      (by linarith only [h0036, h0268, h0038, h0270, h0040, h0244, h0262, h0043])
      (by linarith only [h0036, h0268, h0038, h0270, h0040, h0244, h0262, h0043])
    linarith only [step]
  have h0343 : 25100 ≤ 182 * (X 11 - X 10) + 119 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 82) (b := 100) (c := 44) (d := 75)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0244, h0262, h0043, h0266, h0045, h0264, h0047])
      (by linarith only [h0040, h0244, h0262, h0043, h0266, h0045, h0264, h0047])
      (by linarith only [h0040, h0244, h0262, h0043, h0266, h0045, h0264, h0047])
      (by linarith only [h0040, h0244, h0262, h0043, h0266, h0045, h0264, h0047])
    linarith only [step]
  have h0344 : X 1 ≤ 99 := by
    linarith only [h0010, h0015, h0029, h0060, h0043, h0289, h0293, h0299, h0310, h0311, h0332, h0336]
  have h0345 : 70 ≤ Y 1 := by
    linarith only [h0000, h0002, h0010, h0015, h0029, h0060, h0278, h0289, h0299, h0311]
  have h0348 : X 3 ≤ 232 := by
    linarith only [h0017, h0018, h0029, h0060, h0308, h0311]
  have h0349 : 84 ≤ Y 3 := by
    linarith only [h0048, h0010, h0017, h0018, h0299, h0308]
  have h0350 : X 5 ≤ 31 := by
    linarith only [h0000, h0002, h0010, h0015, h0029, h0060, h0270, h0043, h0278, h0289, h0292, h0299, h0311, h0326, h0336, h0341]
  have h0351 : 134 ≤ Y 5 := by
    linarith only [h0000, h0002, h0010, h0015, h0020, h0029, h0060, h0278, h0289, h0292, h0299, h0311]
  have h0352 : 111 ≤ X 6 := by
    linarith only [h0000, h0002, h0010, h0015, h0029, h0060, h0032, h0035, h0270, h0278, h0289, h0293, h0299, h0311, h0331, h0338]
  exact ⟨h0331, h0332, h0336, h0338, h0341, h0343, h0344, h0345, h0348, h0349, h0350, h0351, h0352⟩

private theorem cut_213111302r_12 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0029 : X 7 ≤ 300)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 60 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0058 : 209 ≤ X 3)
    (h0060 : Y 7 ≤ 181)
    (h0270 : Y 9 ≤ 237)
    (h0271 : 263 ≤ Y 8)
    (h0277 : X 8 ≤ 39)
    (h0278 : 18100 ≤ 120 * (X 1 - X 0) + 125 * (Y 1 - Y 0))
    (h0289 : 24200 ≤ 158 * (X 2 - X 1) + (-152 : ℝ) * (Y 2 - Y 1))
    (h0293 : 14088 ≤ 119 * (X 6 - X 1) + 126 * (Y 6 - Y 1))
    (h0299 : 24044 ≤ 125 * (X 3 - X 2) + 170 * (Y 3 - Y 2))
    (h0308 : 22194 ≤ 125 * (X 4 - X 3) + (-155 : ℝ) * (Y 4 - Y 3))
    (h0310 : 18036 ≤ (-164 : ℝ) * (X 6 - X 3) + 108 * (Y 6 - Y 3))
    (h0311 : 25346 ≤ 149 * (X 7 - X 3) + 164 * (Y 7 - Y 3))
    (h0331 : 15567 ≤ (-121 : ℝ) * (X 9 - X 6) + 146 * (Y 9 - Y 6))
    (h0332 : 21015 ≤ 128 * (X 10 - X 6) + 174 * (Y 10 - Y 6))
    (h0336 : 25356 ≤ (-185 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7))
    (h0338 : 18258 ≤ 119 * (X 9 - X 8) + (-126 : ℝ) * (Y 9 - Y 8))
    (h0341 : 28114 ≤ 249 * (X 10 - X 9) + 28 * (Y 10 - Y 9))
    (h0343 : 25100 ≤ 182 * (X 11 - X 10) + 119 * (Y 11 - Y 10))
    (h0344 : X 1 ≤ 99)
    (h0345 : 70 ≤ Y 1)
    (h0348 : X 3 ≤ 232)
    (h0349 : 84 ≤ Y 3)
    (h0352 : 111 ≤ X 6)
    : Y 6 ≤ 170 ∧ X 6 ≤ 154 ∧ 139 ≤ Y 6 ∧ X 9 ≤ 91 ∧ 123 ≤ X 6 ∧ 72 < (Y 8 - Y 9) ∧ Y 9 ≤ 228 := by
  have h0353 : X 6 ≤ 162 := by
    linarith only [h0017, h0018, h0029, h0043, h0045, h0047, h0308, h0310, h0311, h0332, h0336, h0343]
  have h0354 : 120 ≤ Y 6 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0029, h0060, h0278, h0289, h0293, h0299, h0308, h0310, h0311]
  have h0355 : Y 6 ≤ 170 := by
    linarith only [h0032, h0035, h0270, h0043, h0045, h0047, h0331, h0332, h0338, h0343]
  have h0358 : X 9 ≤ 96 := by
    linarith only [h0000, h0002, h0048, h0010, h0029, h0038, h0045, h0047, h0278, h0289, h0293, h0299, h0310, h0311, h0331, h0336, h0341, h0343]
  have h0363 : 78 < (X 3 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 6)) (b := 86) (dp 6 3 (by decide))
    · linarith only [h0353, h0058]
    · linarith only [h0354, h0355, h0349, h0015]
    · linarith only [h0354, h0355, h0349, h0015]
    · norm_num
  have h0364 : X 6 ≤ 154 := by
    linarith only [h0363, h0348]
  have h0365 : 69 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 94) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0354]
    · linarith only [h0004, h0344, h0352, h0364]
    · linarith only [h0004, h0344, h0352, h0364]
    · norm_num
  have h0366 : 139 ≤ Y 6 := by
    linarith only [h0365, h0345]
  have h0367 : 63 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 98) (dp 9 6 (by decide))
    · linarith only [h0358, h0352]
    · linarith only [h0038, h0270, h0366, h0355]
    · linarith only [h0038, h0270, h0366, h0355]
    · norm_num
  have h0368 : X 9 ≤ 91 := by
    linarith only [h0367, h0364]
  have h0369 : 123 ≤ X 6 := by
    linarith only [h0367, h0036]
  have h0370 : 72 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 91) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0270, h0271]
    · linarith only [h0036, h0368, h0032, h0277]
    · linarith only [h0036, h0368, h0032, h0277]
    · norm_num
  have h0371 : Y 9 ≤ 228 := by
    linarith only [h0370, h0035]
  exact ⟨h0355, h0364, h0366, h0368, h0369, h0370, h0371⟩

private theorem cut_213111302r_13 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 0 ≤ X 5)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 60 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0273 : Y 5 ≤ 174)
    (h0277 : X 8 ≤ 39)
    (h0350 : X 5 ≤ 31)
    (h0351 : 134 ≤ Y 5)
    (h0355 : Y 6 ≤ 170)
    (h0364 : X 6 ≤ 154)
    (h0366 : 139 ≤ Y 6)
    (h0368 : X 9 ≤ 91)
    (h0369 : 123 ≤ X 6)
    (h0370 : 72 < (Y 8 - Y 9))
    (h0371 : Y 9 ≤ 228)
    : False := by
  have h0372 : 272 ≤ Y 8 := by
    linarith only [h0370, h0038]
  have h0373 : 75 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 89) (dp 9 6 (by decide))
    · linarith only [h0368, h0369]
    · linarith only [h0038, h0371, h0366, h0355]
    · linarith only [h0038, h0371, h0366, h0355]
    · norm_num
  have h0374 : X 9 ≤ 79 := by
    linarith only [h0373, h0364]
  have h0376 : 85 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 79) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0273, h0038]
    · linarith only [h0020, h0350, h0036, h0374]
    · linarith only [h0020, h0350, h0036, h0374]
    · norm_num
  have h0378 : 219 ≤ Y 9 := by
    linarith only [h0376, h0351]
  have h0379 : False := by
    apply box_conflict (a := 79) (b := 81) (dp 8 9 (by decide))
    · linarith only [h0032, h0277, h0372, h0035, h0036, h0374, h0378, h0371]
    · linarith only [h0032, h0277, h0372, h0035, h0036, h0374, h0378, h0371]
    · linarith only [h0032, h0277, h0372, h0035, h0036, h0374, h0378, h0371]
    · linarith only [h0032, h0277, h0372, h0035, h0036, h0374, h0378, h0371]
    · norm_num
  exact h0379

private theorem case_213111302r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p7 : (10 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((10 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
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
  obtain ⟨h0050, h0051, h0053, h0055, h0057, h0058, h0060, h0061⟩ :=
    cut_213111302r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0023 h0028 h0029
      h0030 h0031 h0036 h0037 h0038 h0040 h0041 h0042 h0043 h0048
  obtain ⟨h0062, h0064, h0066, h0068, h0069, h0071, h0073, h0074⟩ :=
    cut_213111302r_02 X Y dp
      h0004 h0005 h0006 h0007 h0013 h0015 h0016 h0017 h0018 h0019 h0020 h0021
      h0022 h0029 h0039 h0040 h0041 h0042 h0043 h0051 h0053 h0055 h0058 h0060
      h0061
  obtain ⟨h0077, h0101, h0110, h0112, h0113, h0134, h0138, h0139, h0145⟩ :=
    cut_213111302r_03 X Y dp
      h0010 h0013 h0015 h0017 h0018 h0024 h0025 h0026 h0027 h0029 h0040 h0043
      h0044 h0045 h0046 h0047 h0048 h0050 h0051 h0057 h0058 h0060 h0066 h0068
      h0069 h0071 h0073 h0074
  obtain ⟨h0146, h0147, h0148, h0149, h0150, h0151, h0152, h0155, h0157, h0158⟩ :=
    cut_213111302r_04 X Y dp
      h0010 h0017 h0018 h0029 h0040 h0043 h0045 h0047 h0048 h0060 h0077 h0101
      h0110 h0112 h0113 h0134 h0138 h0139 h0145
  obtain ⟨h0160, h0162, h0164, h0165, h0166, h0177, h0180, h0181, h0187, h0196⟩ :=
    cut_213111302r_05 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0010 h0015 h0017 h0018
      h0020 h0021 h0024 h0026 h0027 h0029 h0040 h0043 h0045 h0048 h0058 h0060
      h0062 h0064 h0071 h0073 h0146 h0147 h0148 h0149 h0150 h0151 h0152 h0155
      h0157 h0158
  obtain ⟨h0198, h0199, h0214, h0219, h0220, h0224, h0225, h0226, h0229, h0231, h0232, h0233, h0234⟩ :=
    cut_213111302r_06 X Y dp
      h0000 h0002 h0010 h0015 h0020 h0021 h0024 h0026 h0027 h0029 h0032 h0033
      h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0043 h0045 h0047 h0048 h0058
      h0060 h0062 h0064 h0148 h0149 h0150 h0152 h0157 h0160 h0162 h0164 h0165
      h0166 h0177 h0187
  obtain ⟨h0235, h0236, h0237, h0238, h0239, h0240, h0241, h0242, h0243, h0244, h0245, h0246, h0247⟩ :=
    cut_213111302r_07 X Y
      h0000 h0002 h0010 h0015 h0017 h0018 h0029 h0032 h0035 h0038 h0039 h0040
      h0043 h0045 h0047 h0048 h0058 h0060 h0166 h0177 h0180 h0181 h0187 h0196
      h0198 h0199 h0214 h0219 h0220 h0224 h0225 h0226 h0229 h0231
  obtain ⟨h0249, h0251, h0253, h0255, h0256, h0258, h0260⟩ :=
    cut_213111302r_08 X Y dp
      h0004 h0005 h0007 h0020 h0024 h0032 h0033 h0034 h0035 h0036 h0038 h0039
      h0040 h0043 h0045 h0047 h0062 h0064 h0232 h0237 h0238 h0239 h0240 h0243
      h0244 h0245 h0246 h0247
  obtain ⟨h0262, h0264, h0266, h0268, h0270, h0271, h0273⟩ :=
    cut_213111302r_09 X Y dp
      h0020 h0029 h0032 h0033 h0035 h0036 h0038 h0040 h0043 h0045 h0047 h0060
      h0241 h0242 h0243 h0244 h0245 h0251 h0253 h0255 h0256 h0258 h0260
  obtain ⟨h0277, h0278, h0289, h0292, h0293, h0299, h0308, h0310, h0311, h0326⟩ :=
    cut_213111302r_10 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0007 h0010 h0015 h0017 h0018 h0020
      h0024 h0029 h0033 h0035 h0036 h0038 h0048 h0058 h0060 h0071 h0073 h0232
      h0233 h0234 h0235 h0236 h0238 h0239 h0240 h0241 h0242 h0249 h0260 h0268
      h0270 h0271 h0273
  obtain ⟨h0331, h0332, h0336, h0338, h0341, h0343, h0344, h0345, h0348, h0349, h0350, h0351, h0352⟩ :=
    cut_213111302r_11 X Y dp
      h0000 h0002 h0010 h0015 h0017 h0018 h0020 h0024 h0029 h0032 h0035 h0036
      h0038 h0040 h0043 h0045 h0047 h0048 h0060 h0238 h0239 h0240 h0241 h0242
      h0244 h0262 h0264 h0266 h0268 h0270 h0271 h0277 h0278 h0289 h0292 h0293
      h0299 h0308 h0310 h0311 h0326
  obtain ⟨h0355, h0364, h0366, h0368, h0369, h0370, h0371⟩ :=
    cut_213111302r_12 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0015 h0017 h0018 h0029 h0032 h0035 h0036
      h0038 h0043 h0045 h0047 h0048 h0058 h0060 h0270 h0271 h0277 h0278 h0289
      h0293 h0299 h0308 h0310 h0311 h0331 h0332 h0336 h0338 h0341 h0343 h0344
      h0345 h0348 h0349 h0352
  have h0379 :=
    cut_213111302r_13 X Y dp
      h0020 h0032 h0035 h0036 h0038 h0273 h0277 h0350 h0351 h0355 h0364 h0366
      h0368 h0369 h0370 h0371
  exact h0379

/-- Closed corner boxes for `213 / 111 / 302` force a six-point strip. -/
theorem grid_pattern_213111302 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_213111302l x y fit sep h0).elim
  · exact (case_213111302r x y fit sep h0).elim

private theorem cut_312002331_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 200 ≤ X 5)
    (h0021 : X 5 ≤ 240)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 140)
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
    : False := by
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
  have h0054 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0049, h0050, h0039]
    · linarith only [h0034, h0049, h0050, h0039]
    · norm_num
  have h0056 : 119 ≤ X 9 := by
    linarith only [h0054, h0032]
  have h0057 : 59 < (Y 5 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 5 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 5 (by decide : (4 : Fin 12) ≠ 5))
    · linarith only [h0019, h0022]
    · linarith only [h0053, h0017, h0020, h0052]
    · linarith only [h0053, h0017, h0020, h0052]
    · norm_num
  have h0059 : 119 ≤ Y 5 := by
    linarith only [h0057, h0018]
  have h0060 : 83 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 81) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0050]
    · linarith only [h0040, h0041, h0056, h0037]
    · linarith only [h0040, h0041, h0056, h0037]
    · norm_num
  have h0061 : Y 10 ≤ 217 := by
    linarith only [h0060, h0039]
  have h0062 : False := by
    apply box_conflict (a := 56) (b := 98) (dp 5 10 (by decide))
    · linarith only [h0020, h0052, h0059, h0023, h0040, h0041, h0042, h0061]
    · linarith only [h0020, h0052, h0059, h0023, h0040, h0041, h0042, h0061]
    · linarith only [h0020, h0052, h0059, h0023, h0040, h0041, h0042, h0061]
    · linarith only [h0020, h0052, h0059, h0023, h0040, h0041, h0042, h0061]
    · norm_num
  exact h0062

private theorem case_312002331 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 0, 2, 3, 3, 1] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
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
  have h0062 :=
    cut_312002331_01 X Y dp
      h0016 h0017 h0018 h0019 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  exact h0062

/-- Closed corner boxes for `312 / 002 / 331` force a six-point strip. -/
theorem grid_pattern_312002331 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 0, 2, 3, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312002331 x y fit sep).elim

private theorem cut_312012330_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 100 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0011 : Y 2 ≤ 100)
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
    : Y 5 ≤ 112 ∧ 59 < (Y 5 - Y 2) := by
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
  have h0064 : 104 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 52) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0057, h0038]
    · linarith only [h0020, h0059, h0036, h0037]
    · linarith only [h0020, h0059, h0036, h0037]
    · norm_num
  have h0065 : Y 5 ≤ 112 := by
    linarith only [h0064, h0049]
  have h0070 : 59 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0022]
    · linarith only [h0008, h0009, h0020, h0059]
    · linarith only [h0008, h0009, h0020, h0059]
    · norm_num
  exact ⟨h0065, h0070⟩

private theorem cut_312012330_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0065 : Y 5 ≤ 112)
    (h0070 : 59 < (Y 5 - Y 2))
    : False := by
  have h0071 : Y 2 ≤ 53 := by
    linarith only [h0070, h0065]
  have h0072 : 103 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 53) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0071, h0014, h0015]
    · linarith only [h0010, h0071, h0014, h0015]
    · norm_num
  have h0073 : X 2 ≤ 137 := by
    linarith only [h0072, h0013]
  have h0075 : False := by
    apply box_conflict (a := 77) (b := 53) (dp 1 2 (by decide))
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0073, h0010, h0071]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0073, h0010, h0071]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0073, h0010, h0071]
    · linarith only [h0004, h0005, h0006, h0007, h0008, h0073, h0010, h0071]
    · norm_num
  exact h0075

private theorem case_312012330 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 2, 3, 3, 0] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0065, h0070⟩ :=
    cut_312012330_01 X Y dp
      h0008 h0009 h0011 h0016 h0017 h0018 h0019 h0020 h0021 h0022 h0023 h0024
      h0025 h0026 h0027 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0075 :=
    cut_312012330_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0012 h0013 h0014 h0015 h0065
      h0070
  exact h0075

/-- Closed corner boxes for `312 / 012 / 330` force a six-point strip. -/
theorem grid_pattern_312012330 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 2, 3, 3, 0] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312012330 x y fit sep).elim

def gridPatterns03 : List Pattern := [
  ![1, 2, 2, 2, 0, 1, 2, 0, 3],
  ![1, 2, 2, 2, 1, 0, 2, 0, 2],
  ![1, 2, 2, 3, 0, 1, 1, 1, 2],
  ![1, 2, 2, 3, 1, 0, 1, 1, 3],
  ![1, 3, 3, 1, 1, 1, 3, 0, 2],
  ![1, 3, 3, 2, 1, 0, 2, 0, 3],
  ![2, 1, 2, 0, 1, 1, 2, 1, 2],
  ![2, 1, 2, 1, 0, 1, 2, 1, 2],
  ![2, 1, 2, 1, 0, 2, 1, 3, 1],
  ![2, 1, 2, 1, 0, 2, 2, 1, 1],
  ![2, 1, 2, 1, 1, 1, 1, 1, 3],
  ![2, 1, 2, 1, 1, 1, 3, 1, 1],
  ![2, 1, 2, 2, 0, 1, 0, 3, 3],
  ![2, 1, 3, 1, 0, 1, 1, 3, 3],
  ![2, 1, 3, 1, 1, 1, 3, 0, 2],
  ![3, 1, 2, 0, 0, 2, 3, 3, 1],
  ![3, 1, 2, 0, 1, 2, 3, 3, 0]
]

theorem gridPatterns03_forces_strip {p : Pattern} (hp : p ∈ gridPatterns03)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  simp only [gridPatterns03, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_pattern_122201203 x y fit sep
  · exact grid_pattern_122210202 x y fit sep
  · exact grid_pattern_122301112 x y fit sep
  · exact grid_pattern_122310113 x y fit sep
  · exact grid_pattern_133111302 x y fit sep
  · exact grid_pattern_133210203 x y fit sep
  · exact grid_pattern_212011212 x y fit sep
  · exact grid_pattern_212101212 x y fit sep
  · exact grid_pattern_212102131 x y fit sep
  · exact grid_pattern_212102211 x y fit sep
  · exact grid_pattern_212111113 x y fit sep
  · exact grid_pattern_212111311 x y fit sep
  · exact grid_pattern_212201033 x y fit sep
  · exact grid_pattern_213101133 x y fit sep
  · exact grid_pattern_213111302 x y fit sep
  · exact grid_pattern_312002331 x y fit sep
  · exact grid_pattern_312012330 x y fit sep

end PackingResearch.Twelve.BottomGrid

import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

private theorem cut_122101313_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    : 84 ≤ Y 2 ∧ X 2 ≤ 181 ∧ 142 ≤ Y 6 ∧ X 6 ≤ 237 ∧ 263 ≤ X 11 := by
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
  have h0052 : X 2 ≤ 181 := by
    linarith only [h0051, h0013]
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
  have h0056 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0016, h0017, h0024, h0025]
    · linarith only [h0016, h0017, h0024, h0025]
    · norm_num
  have h0057 : 142 ≤ Y 6 := by
    linarith only [h0056, h0055]
  have h0058 : 63 < (X 11 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 6)) (b := 98) (dp 6 11 (by decide))
    · linarith only [h0025, h0044]
    · linarith only [h0057, h0027, h0046, h0047]
    · linarith only [h0057, h0027, h0046, h0047]
    · norm_num
  have h0059 : X 6 ≤ 237 := by
    linarith only [h0058, h0045]
  have h0060 : 263 ≤ X 11 := by
    linarith only [h0058, h0024]
  exact ⟨h0050, h0052, h0057, h0059, h0060⟩

private theorem cut_122101313_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0050 : 84 ≤ Y 2)
    (h0052 : X 2 ≤ 181)
    (h0057 : 142 ≤ Y 6)
    (h0059 : X 6 ≤ 237)
    (h0060 : 263 ≤ X 11)
    : False := by
  have h0061 : 87 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 77) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0057]
    · linarith only [h0008, h0052, h0024, h0059]
    · linarith only [h0008, h0052, h0024, h0059]
    · norm_num
  have h0062 : 171 ≤ Y 6 := by
    linarith only [h0061, h0050]
  have h0063 : 94 < (X 11 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 6)) (b := 69) (dp 6 11 (by decide))
    · linarith only [h0059, h0060]
    · linarith only [h0062, h0027, h0046, h0047]
    · linarith only [h0062, h0027, h0046, h0047]
    · norm_num
  have h0064 : X 6 ≤ 206 := by
    linarith only [h0063, h0045]
  have h0065 : 294 ≤ X 11 := by
    linarith only [h0063, h0024]
  have h0066 : 59 < (Y 11 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 11 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0027, h0046]
    · linarith only [h0024, h0064, h0065, h0045]
    · linarith only [h0024, h0064, h0065, h0045]
    · norm_num
  have h0067 : Y 6 ≤ 181 := by
    linarith only [h0066, h0047]
  have h0069 : False := by
    apply box_conflict (a := 46) (b := 97) (dp 2 6 (by decide))
    · linarith only [h0008, h0052, h0050, h0011, h0024, h0064, h0062, h0067]
    · linarith only [h0008, h0052, h0050, h0011, h0024, h0064, h0062, h0067]
    · linarith only [h0008, h0052, h0050, h0011, h0024, h0064, h0062, h0067]
    · linarith only [h0008, h0052, h0050, h0011, h0024, h0064, h0062, h0067]
    · norm_num
  exact h0069

private theorem case_122101313 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 0, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0052, h0057, h0059, h0060⟩ :=
    cut_122101313_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0024 h0025 h0026 h0027 h0044 h0045 h0046 h0047
  have h0069 :=
    cut_122101313_02 X Y dp
      h0008 h0011 h0024 h0027 h0045 h0046 h0047 h0050 h0052 h0057 h0059 h0060
  exact h0069

/-- Closed corner boxes for `122 / 101 / 313` force a six-point strip. -/
theorem grid_pattern_122101313 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 0, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122101313 x y fit sep).elim

private theorem cut_122200212_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0024 : 60 ≤ X 6)
    (h0025 : X 6 ≤ 100)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0030 : 200 ≤ Y 7)
    (h0031 : Y 7 ≤ 240)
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
    : 83 ≤ X 8 ∧ Y 10 ≤ 237 ∧ 263 ≤ Y 9 ∧ 109 < (X 9 - X 8) := by
  have h0048 : 84 < (X 6 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 7)) (b := 80) (dp 7 6 (by decide))
    · linarith only [h0029, h0024]
    · linarith only [h0030, h0031, h0026, h0027]
    · linarith only [h0030, h0031, h0026, h0027]
    · norm_num
  have h0049 : X 7 ≤ 16 := by
    linarith only [h0048, h0025]
  have h0050 : 84 ≤ X 6 := by
    linarith only [h0048, h0028]
  have h0054 : 59 < (Y 7 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 7 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 7 (by decide : (6 : Fin 12) ≠ 7))
    · linarith only [h0027, h0030]
    · linarith only [h0050, h0025, h0028, h0049]
    · linarith only [h0050, h0025, h0028, h0049]
    · norm_num
  have h0056 : 219 ≤ Y 7 := by
    linarith only [h0054, h0026]
  have h0060 : 83 < (X 8 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 8 - Y 7)) (b := 81) (dp 7 8 (by decide))
    · linarith only [h0049, h0032]
    · linarith only [h0056, h0031, h0034, h0035]
    · linarith only [h0056, h0031, h0034, h0035]
    · norm_num
  have h0061 : 83 ≤ X 8 := by
    linarith only [h0060, h0028]
  have h0062 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0063 : 142 ≤ X 9 := by
    linarith only [h0062, h0061]
  have h0064 : 63 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 98) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0038]
    · linarith only [h0040, h0041, h0063, h0037]
    · linarith only [h0040, h0041, h0063, h0037]
    · norm_num
  have h0065 : Y 10 ≤ 237 := by
    linarith only [h0064, h0039]
  have h0066 : 263 ≤ Y 9 := by
    linarith only [h0064, h0042]
  have h0067 : 109 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 40) (dp 8 9 (by decide))
    · linarith only [h0033, h0063]
    · linarith only [h0034, h0035, h0066, h0039]
    · linarith only [h0034, h0035, h0066, h0039]
    · norm_num
  exact ⟨h0061, h0065, h0066, h0067⟩

private theorem cut_122200212_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0037 : X 9 ≤ 200)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0061 : 83 ≤ X 8)
    (h0065 : Y 10 ≤ 237)
    (h0066 : 263 ≤ Y 9)
    (h0067 : 109 < (X 9 - X 8))
    : False := by
  have h0069 : 192 ≤ X 9 := by
    linarith only [h0067, h0061]
  have h0070 : False := by
    apply box_conflict (a := 48) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0069, h0037, h0066, h0039, h0040, h0041, h0042, h0065]
    · linarith only [h0069, h0037, h0066, h0039, h0040, h0041, h0042, h0065]
    · linarith only [h0069, h0037, h0066, h0039, h0040, h0041, h0042, h0065]
    · linarith only [h0069, h0037, h0066, h0039, h0040, h0041, h0042, h0065]
    · norm_num
  exact h0070

private theorem case_122200212 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 0, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p6 : (3 : ℝ) ≤ x 6 ∧ x 6 ≤ 5 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((3 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((5 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12 := by
    have h := fit 7
    change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((12 : ℕ) : ℝ) at h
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
  obtain ⟨h0061, h0065, h0066, h0067⟩ :=
    cut_122200212_01 X Y dp
      h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0070 :=
    cut_122200212_02 X Y dp
      h0037 h0039 h0040 h0041 h0042 h0061 h0065 h0066 h0067
  exact h0070

/-- Closed corner boxes for `122 / 200 / 212` force a six-point strip. -/
theorem grid_pattern_122200212 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 0, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122200212 x y fit sep).elim

private theorem cut_133101212_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 40)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : 90 < (X 6 - X 10) := by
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
  have h0051 : 59 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0013, h0024, h0025]
    · linarith only [h0012, h0013, h0024, h0025]
    · norm_num
  have h0052 : 143 ≤ Y 6 := by
    linarith only [h0051, h0050]
  have h0053 : 64 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 97) (dp 10 6 (by decide))
    · linarith only [h0041, h0024]
    · linarith only [h0042, h0043, h0052, h0027]
    · linarith only [h0042, h0043, h0052, h0027]
    · norm_num
  have h0054 : X 10 ≤ 236 := by
    linarith only [h0053, h0025]
  have h0055 : 264 ≤ X 6 := by
    linarith only [h0053, h0040]
  have h0056 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0049, h0050, h0015]
    · linarith only [h0010, h0049, h0050, h0015]
    · norm_num
  have h0058 : 219 ≤ X 3 := by
    linarith only [h0056, h0008]
  have h0059 : 83 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0052]
    · linarith only [h0058, h0013, h0055, h0025]
    · linarith only [h0058, h0013, h0055, h0025]
    · norm_num
  have h0060 : 167 ≤ Y 6 := by
    linarith only [h0059, h0050]
  have h0061 : 90 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 73) (dp 10 6 (by decide))
    · linarith only [h0054, h0055]
    · linarith only [h0042, h0043, h0060, h0027]
    · linarith only [h0042, h0043, h0060, h0027]
    · norm_num
  exact h0061

private theorem cut_133101212_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0025 : X 6 ≤ 300)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0030 : 200 ≤ Y 7)
    (h0031 : Y 7 ≤ 240)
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
    (h0061 : 90 < (X 6 - X 10))
    : False := by
  have h0062 : X 10 ≤ 210 := by
    linarith only [h0061, h0025]
  have h0064 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0065 : X 9 ≤ 151 := by
    linarith only [h0064, h0062]
  have h0066 : 72 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 91) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0034]
    · linarith only [h0036, h0065, h0032, h0033]
    · linarith only [h0036, h0065, h0032, h0033]
    · norm_num
  have h0067 : Y 9 ≤ 228 := by
    linarith only [h0066, h0035]
  have h0069 : 38 < (Y 10 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 10 - X 9)) (b := 110) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0067, h0042]
    · linarith only [h0036, h0065, h0040, h0062]
    · linarith only [h0036, h0065, h0040, h0062]
    · norm_num
  have h0070 : Y 9 ≤ 202 := by
    linarith only [h0069, h0043]
  have h0071 : 238 ≤ Y 10 := by
    linarith only [h0069, h0038]
  have h0072 : 109 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 40) (dp 9 10 (by decide))
    · linarith only [h0065, h0040]
    · linarith only [h0038, h0070, h0071, h0043]
    · linarith only [h0038, h0070, h0071, h0043]
    · norm_num
  have h0073 : X 9 ≤ 101 := by
    linarith only [h0072, h0062]
  have h0075 : False := by
    apply box_conflict (a := 101) (b := 40) (dp 7 9 (by decide))
    · linarith only [h0028, h0029, h0030, h0031, h0036, h0073, h0038, h0070]
    · linarith only [h0028, h0029, h0030, h0031, h0036, h0073, h0038, h0070]
    · linarith only [h0028, h0029, h0030, h0031, h0036, h0073, h0038, h0070]
    · linarith only [h0028, h0029, h0030, h0031, h0036, h0073, h0038, h0070]
    · norm_num
  exact h0075

private theorem case_133101212 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p6 : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p7 : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12 := by
    have h := fit 7
    change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0061 :=
    cut_133101212_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0040 h0041 h0042 h0043
  have h0075 :=
    cut_133101212_02 X Y dp
      h0025 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0036 h0037 h0038
      h0039 h0040 h0042 h0043 h0061
  exact h0075

/-- Closed corner boxes for `133 / 101 / 212` force a six-point strip. -/
theorem grid_pattern_133101212 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133101212 x y fit sep).elim

private theorem cut_133101213_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 40)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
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
  have h0051 : 59 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0013, h0024, h0025]
    · linarith only [h0012, h0013, h0024, h0025]
    · norm_num
  have h0052 : 143 ≤ Y 6 := by
    linarith only [h0051, h0050]
  have h0053 : 64 < (X 11 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 6)) (b := 97) (dp 6 11 (by decide))
    · linarith only [h0025, h0044]
    · linarith only [h0052, h0027, h0046, h0047]
    · linarith only [h0052, h0027, h0046, h0047]
    · norm_num
  have h0054 : X 6 ≤ 236 := by
    linarith only [h0053, h0045]
  have h0056 : 109 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 40) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0052]
    · linarith only [h0012, h0013, h0024, h0054]
    · linarith only [h0012, h0013, h0024, h0054]
    · norm_num
  have h0058 : 193 ≤ Y 6 := by
    linarith only [h0056, h0050]
  have h0059 : False := by
    apply box_conflict (a := 40) (b := 107) (dp 6 10 (by decide))
    · linarith only [h0024, h0054, h0058, h0027, h0040, h0041, h0042, h0043]
    · linarith only [h0024, h0054, h0058, h0027, h0040, h0041, h0042, h0043]
    · linarith only [h0024, h0054, h0058, h0027, h0040, h0041, h0042, h0043]
    · linarith only [h0024, h0054, h0058, h0027, h0040, h0041, h0042, h0043]
    · norm_num
  exact h0059

private theorem case_133101213 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 0, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  have p6 : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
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
    cut_133101213_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047
  exact h0059

/-- Closed corner boxes for `133 / 101 / 213` force a six-point strip. -/
theorem grid_pattern_133101213 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 0, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133101213 x y fit sep).elim

private theorem cut_133101312_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 40)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : Y 2 ≤ 16 ∧ 84 ≤ Y 3 ∧ X 10 ≤ 236 ∧ 264 ≤ X 6 ∧ X 2 ≤ 181 ∧ 219 ≤ X 3 ∧ 167 ≤ Y 6 := by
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
  have h0051 : 59 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0013, h0024, h0025]
    · linarith only [h0012, h0013, h0024, h0025]
    · norm_num
  have h0052 : 143 ≤ Y 6 := by
    linarith only [h0051, h0050]
  have h0053 : 64 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 97) (dp 10 6 (by decide))
    · linarith only [h0041, h0024]
    · linarith only [h0042, h0043, h0052, h0027]
    · linarith only [h0042, h0043, h0052, h0027]
    · norm_num
  have h0054 : X 10 ≤ 236 := by
    linarith only [h0053, h0025]
  have h0055 : 264 ≤ X 6 := by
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
  have h0059 : 83 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0052]
    · linarith only [h0058, h0013, h0055, h0025]
    · linarith only [h0058, h0013, h0055, h0025]
    · norm_num
  have h0060 : 167 ≤ Y 6 := by
    linarith only [h0059, h0050]
  exact ⟨h0049, h0050, h0054, h0055, h0057, h0058, h0060⟩

private theorem cut_133101312_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0025 : X 6 ≤ 300)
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
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0054 : X 10 ≤ 236)
    (h0055 : 264 ≤ X 6)
    (h0060 : 167 ≤ Y 6)
    : X 10 ≤ 210 ∧ 290 ≤ X 6 ∧ Y 8 ≤ 228 ∧ 272 ≤ Y 9 ∧ Y 6 ≤ 181 ∧ 226 ≤ Y 10 ∧ X 9 ≤ 120 := by
  have h0061 : 90 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 73) (dp 10 6 (by decide))
    · linarith only [h0054, h0055]
    · linarith only [h0042, h0043, h0060, h0027]
    · linarith only [h0042, h0043, h0060, h0027]
    · norm_num
  have h0062 : X 10 ≤ 210 := by
    linarith only [h0061, h0025]
  have h0063 : 290 ≤ X 6 := by
    linarith only [h0061, h0040]
  have h0064 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0065 : X 9 ≤ 151 := by
    linarith only [h0064, h0062]
  have h0066 : 72 < (Y 9 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 9 - X 8)) (b := 91) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0035, h0038]
    · linarith only [h0032, h0033, h0036, h0065]
    · linarith only [h0032, h0033, h0036, h0065]
    · norm_num
  have h0067 : Y 8 ≤ 228 := by
    linarith only [h0066, h0039]
  have h0068 : 272 ≤ Y 9 := by
    linarith only [h0066, h0034]
  have h0069 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0063, h0025, h0040, h0062]
    · linarith only [h0063, h0025, h0040, h0062]
    · norm_num
  have h0070 : Y 6 ≤ 181 := by
    linarith only [h0069, h0043]
  have h0071 : 226 ≤ Y 10 := by
    linarith only [h0069, h0060]
  have h0072 : 90 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 74) (dp 9 10 (by decide))
    · linarith only [h0065, h0040]
    · linarith only [h0068, h0039, h0071, h0043]
    · linarith only [h0068, h0039, h0071, h0043]
    · norm_num
  have h0073 : X 9 ≤ 120 := by
    linarith only [h0072, h0062]
  exact ⟨h0062, h0063, h0067, h0068, h0070, h0071, h0073⟩

private theorem cut_133101312_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0030 : 260 ≤ Y 7)
    (h0031 : Y 7 ≤ 300)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0062 : X 10 ≤ 210)
    (h0067 : Y 8 ≤ 228)
    (h0068 : 272 ≤ Y 9)
    (h0071 : 226 ≤ Y 10)
    (h0073 : X 9 ≤ 120)
    : 119 ≤ X 9 ∧ Y 8 ≤ 201 ∧ X 5 ≤ 3 ∧ Y 10 ≤ 228 ∧ 298 ≤ Y 9 ∧ 99 < (Y 8 - Y 5) := by
  have h0074 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0067, h0068, h0039]
    · linarith only [h0034, h0067, h0068, h0039]
    · norm_num
  have h0075 : X 8 ≤ 61 := by
    linarith only [h0074, h0073]
  have h0076 : 119 ≤ X 9 := by
    linarith only [h0074, h0032]
  have h0077 : 99 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 61) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0075]
    · linarith only [h0020, h0021, h0032, h0075]
    · norm_num
  have h0078 : Y 5 ≤ 129 := by
    linarith only [h0077, h0067]
  have h0079 : 99 < (Y 7 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 7 - X 8)) (b := 61) (by simpa only [add_comm] using dp 8 7 (by decide : (8 : Fin 12) ≠ 7))
    · linarith only [h0067, h0030]
    · linarith only [h0032, h0075, h0028, h0029]
    · linarith only [h0032, h0075, h0028, h0029]
    · norm_num
  have h0080 : Y 8 ≤ 201 := by
    linarith only [h0079, h0031]
  have h0082 : 58 < (X 8 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 8 - Y 5)) (b := 101) (dp 5 8 (by decide))
    · linarith only [h0021, h0032]
    · linarith only [h0022, h0078, h0034, h0080]
    · linarith only [h0022, h0078, h0034, h0080]
    · norm_num
  have h0083 : X 5 ≤ 3 := by
    linarith only [h0082, h0075]
  have h0084 : 72 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 91) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0068]
    · linarith only [h0040, h0062, h0076, h0073]
    · linarith only [h0040, h0062, h0076, h0073]
    · norm_num
  have h0085 : Y 10 ≤ 228 := by
    linarith only [h0084, h0039]
  have h0086 : 298 ≤ Y 9 := by
    linarith only [h0084, h0071]
  have h0093 : 99 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 61) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0078, h0034]
    · linarith only [h0020, h0083, h0032, h0075]
    · linarith only [h0020, h0083, h0032, h0075]
    · norm_num
  exact ⟨h0076, h0080, h0083, h0085, h0086, h0093⟩

private theorem cut_133101312_04 (X Y : Fin 12 → ℝ)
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
    (h0022 : 100 ≤ Y 5)
    (h0025 : X 6 ≤ 300)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0049 : Y 2 ≤ 16)
    (h0050 : 84 ≤ Y 3)
    (h0057 : X 2 ≤ 181)
    (h0058 : 219 ≤ X 3)
    (h0060 : 167 ≤ Y 6)
    (h0062 : X 10 ≤ 210)
    (h0063 : 290 ≤ X 6)
    (h0070 : Y 6 ≤ 181)
    (h0071 : 226 ≤ Y 10)
    (h0073 : X 9 ≤ 120)
    (h0076 : 119 ≤ X 9)
    (h0080 : Y 8 ≤ 201)
    (h0083 : X 5 ≤ 3)
    (h0085 : Y 10 ≤ 228)
    (h0086 : 298 ≤ Y 9)
    (h0093 : 99 < (Y 8 - Y 5))
    : False := by
  have h0094 : Y 5 ≤ 102 := by
    linarith only [h0093, h0080]
  have h0108 : 19620 ≤ 101 * (X 2 - X 1) + (-144 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 20) (b := 81) (c := (-100 : ℝ)) (d := (-44 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0005, h0006, h0007, h0008, h0057, h0010, h0049])
      (by linarith only [h0004, h0005, h0006, h0007, h0008, h0057, h0010, h0049])
      (by linarith only [h0004, h0005, h0006, h0007, h0008, h0057, h0010, h0049])
      (by linarith only [h0004, h0005, h0006, h0007, h0008, h0057, h0010, h0049])
    linarith only [step]
  have h0109 : 24020 ≤ 219 * (X 3 - X 1) + 24 * (Y 3 - Y 1) := by
    have step := scaled_secant (a := 79) (b := 140) (c := (-16 : ℝ)) (d := 40)
      (dp 1 3 (by decide))
      (by linarith only [h0004, h0005, h0006, h0007, h0058, h0013, h0050, h0015])
      (by linarith only [h0004, h0005, h0006, h0007, h0058, h0013, h0050, h0015])
      (by linarith only [h0004, h0005, h0006, h0007, h0058, h0013, h0050, h0015])
      (by linarith only [h0004, h0005, h0006, h0007, h0058, h0013, h0050, h0015])
    linarith only [step]
  have h0111 : 27180 ≤ (-237 : ℝ) * (X 5 - X 1) + 42 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-140 : ℝ)) (b := (-97 : ℝ)) (c := 0) (d := 42)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0005, h0006, h0007, h0020, h0083, h0022, h0094])
      (by linarith only [h0004, h0005, h0006, h0007, h0020, h0083, h0022, h0094])
      (by linarith only [h0004, h0005, h0006, h0007, h0020, h0083, h0022, h0094])
      (by linarith only [h0004, h0005, h0006, h0007, h0020, h0083, h0022, h0094])
    linarith only [step]
  have h0118 : 23440 ≤ 118 * (X 3 - X 2) + 168 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 38) (b := 80) (c := 68) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0008, h0057, h0010, h0049, h0058, h0013, h0050, h0015])
      (by linarith only [h0008, h0057, h0010, h0049, h0058, h0013, h0050, h0015])
      (by linarith only [h0008, h0057, h0010, h0049, h0058, h0013, h0050, h0015])
      (by linarith only [h0008, h0057, h0010, h0049, h0058, h0013, h0050, h0015])
    linarith only [step]
  have h0129 : 24149 ≤ 131 * (X 6 - X 3) + 164 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := 50) (b := 81) (c := 67) (d := 97)
      (dp 3 6 (by decide))
      (by linarith only [h0058, h0013, h0050, h0015, h0063, h0025, h0060, h0070])
      (by linarith only [h0058, h0013, h0050, h0015, h0063, h0025, h0060, h0070])
      (by linarith only [h0058, h0013, h0050, h0015, h0063, h0025, h0060, h0070])
      (by linarith only [h0058, h0013, h0050, h0015, h0063, h0025, h0060, h0070])
    linarith only [step]
  have h0151 : 24345 ≤ (-180 : ℝ) * (X 10 - X 6) + 106 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-80 : ℝ)) (c := 45) (d := 61)
      (dp 6 10 (by decide))
      (by linarith only [h0063, h0025, h0060, h0070, h0040, h0062, h0071, h0085])
      (by linarith only [h0063, h0025, h0060, h0070, h0040, h0062, h0071, h0085])
      (by linarith only [h0063, h0025, h0060, h0070, h0040, h0062, h0071, h0085])
      (by linarith only [h0063, h0025, h0060, h0070, h0040, h0062, h0071, h0085])
    linarith only [step]
  have h0160 : 26060 ≤ 171 * (X 10 - X 9) + (-144 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 80) (b := 91) (c := (-74 : ℝ)) (d := (-70 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0076, h0073, h0086, h0039, h0040, h0062, h0071, h0085])
      (by linarith only [h0076, h0073, h0086, h0039, h0040, h0062, h0071, h0085])
      (by linarith only [h0076, h0073, h0086, h0039, h0040, h0062, h0071, h0085])
      (by linarith only [h0076, h0073, h0086, h0039, h0040, h0062, h0071, h0085])
    linarith only [step]
  have h0163 : False := by
    have contradiction : (1 : ℝ) ≤ 0 := by
      linear_combination (((1253830889943550615198531591459160405684618606193505430063585880 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0008
        + (((1912979418460425369064414104275119095243169215371836060278898620 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0010
        + (((480431506808324079132744137876489527460185330039588835377199445 : ℝ) / 114476582938073391262527822349315018993746001906880681994276054106) : ℝ) * h0020
        + (((42569880350104665239610240065005401167358193800976225919498685 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0094
        + (((4670213783456955969428401770598286829254512626374328266412796725 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0025
        + (((3176167140209083595075740207512114552028349908574942880054416268 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0076
        + (((2674667065439228290590097016852306991181768344063109793730034752 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0039
        + (((804257527314316558496335990870228656419809915175729467448219790 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0071
        + (((444286862792612740827872762909616183212196558229503272471310 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0108
        + (((891976164855161344648384638131760628330269494648597380497565 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0109
        + (((2027137159528793582838582860238352436540866371475058377118985 : ℝ) / 114476582938073391262527822349315018993746001906880681994276054106) : ℝ) * h0111
        + (((11005964941403427983238531699262980001602122530293942886298205 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0118
        + (((11404936207770554071548225143538162600536591758027695281877834 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0129
        + (((17645373001235233495468792261539901374977567887037735854176000 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0151
        + (((18574076843327974240209007061474354105428946833771595789791908 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0160
        + (((317655636529521368267035903242663586621143521680061355 : ℝ) / 114476582938073391262527822349315018993746001906880681994276054106) : ℝ) * h0005
        + (((64492302831957793521182925864728357287494091815571605 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0006
        + (((62513233201127100939953724591456325897405184144931540 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0049
        + (((29057746872674517539612082876914042398899995013841329 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0058
        + (((37928905721725633251084228861082004644406715802075224 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0015
        + (((16671356871201669717605281088256886405907730735120471 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0063
        + (((56563882785783056182970879259621147709457974314691224 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0060
        + (((13258434108642399565067695467612311091849573697263732 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0040
        + (((6023018425930953741151210985663767138619674260841038 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0085
    linarith only [contradiction]
  exact h0163

private theorem case_133101312 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 0, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0042 : 200 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 240 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  obtain ⟨h0049, h0050, h0054, h0055, h0057, h0058, h0060⟩ :=
    cut_133101312_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0040 h0041 h0042 h0043
  obtain ⟨h0062, h0063, h0067, h0068, h0070, h0071, h0073⟩ :=
    cut_133101312_02 X Y dp
      h0025 h0027 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0042
      h0043 h0054 h0055 h0060
  obtain ⟨h0076, h0080, h0083, h0085, h0086, h0093⟩ :=
    cut_133101312_03 X Y dp
      h0020 h0021 h0022 h0023 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0036
      h0039 h0040 h0043 h0062 h0067 h0068 h0071 h0073
  have h0163 :=
    cut_133101312_04 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0013 h0015 h0020 h0022 h0025 h0039
      h0040 h0049 h0050 h0057 h0058 h0060 h0062 h0063 h0070 h0071 h0073 h0076
      h0080 h0083 h0085 h0086 h0093
  exact h0163

/-- Closed corner boxes for `133 / 101 / 312` force a six-point strip. -/
theorem grid_pattern_133101312 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 0, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133101312 x y fit sep).elim

private theorem cut_133110212_01 (X Y : Fin 12 → ℝ)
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
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : 83 ≤ Y 1 ∧ X 6 ≤ 177 ∧ 170 ≤ Y 6 := by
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
  have h0060 : 63 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 98) (dp 6 10 (by decide))
    · linarith only [h0025, h0040]
    · linarith only [h0059, h0027, h0042, h0043]
    · linarith only [h0059, h0027, h0042, h0043]
    · norm_num
  have h0061 : X 6 ≤ 177 := by
    linarith only [h0060, h0041]
  have h0062 : 87 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 77) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0059]
    · linarith only [h0004, h0005, h0024, h0061]
    · linarith only [h0004, h0005, h0024, h0061]
    · norm_num
  have h0063 : 170 ≤ Y 6 := by
    linarith only [h0062, h0057]
  exact ⟨h0057, h0061, h0063⟩

private theorem cut_133110212_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0024 : 100 ≤ X 6)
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
    (h0061 : X 6 ≤ 177)
    (h0063 : 170 ≤ Y 6)
    : X 8 ≤ 72 := by
  have h0064 : 93 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 70) (dp 6 10 (by decide))
    · linarith only [h0061, h0040]
    · linarith only [h0063, h0027, h0042, h0043]
    · linarith only [h0063, h0027, h0042, h0043]
    · norm_num
  have h0065 : X 6 ≤ 147 := by
    linarith only [h0064, h0041]
  have h0066 : 59 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0065, h0036, h0037]
    · linarith only [h0024, h0065, h0036, h0037]
    · norm_num
  have h0067 : 229 ≤ Y 9 := by
    linarith only [h0066, h0063]
  have h0068 : 92 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 71) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0067, h0039]
    · linarith only [h0034, h0035, h0067, h0039]
    · norm_num
  have h0069 : 152 ≤ X 9 := by
    linarith only [h0068, h0032]
  have h0070 : 76 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 88) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0067]
    · linarith only [h0040, h0041, h0069, h0037]
    · linarith only [h0040, h0041, h0069, h0037]
    · norm_num
  have h0071 : Y 10 ≤ 224 := by
    linarith only [h0070, h0039]
  have h0072 : 276 ≤ Y 9 := by
    linarith only [h0070, h0042]
  have h0073 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0072, h0039, h0042, h0071]
    · linarith only [h0072, h0039, h0042, h0071]
    · norm_num
  have h0074 : X 9 ≤ 181 := by
    linarith only [h0073, h0041]
  have h0076 : 109 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 40) (dp 8 9 (by decide))
    · linarith only [h0033, h0069]
    · linarith only [h0034, h0035, h0072, h0039]
    · linarith only [h0034, h0035, h0072, h0039]
    · norm_num
  have h0077 : X 8 ≤ 72 := by
    linarith only [h0076, h0074]
  exact h0077

private theorem cut_133110212_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0007 : Y 1 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0030 : 200 ≤ Y 7)
    (h0031 : Y 7 ≤ 240)
    (h0032 : 60 ≤ X 8)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0057 : 83 ≤ Y 1)
    (h0077 : X 8 ≤ 72)
    : False := by
  have h0079 : 91 < (Y 8 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 8 - X 7)) (b := 72) (by simpa only [add_comm] using dp 7 8 (by decide : (7 : Fin 12) ≠ 8))
    · linarith only [h0031, h0034]
    · linarith only [h0028, h0029, h0032, h0077]
    · linarith only [h0028, h0029, h0032, h0077]
    · norm_num
  have h0080 : Y 7 ≤ 209 := by
    linarith only [h0079, h0035]
  have h0082 : 59 < (Y 7 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 7 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0030]
    · linarith only [h0020, h0021, h0028, h0029]
    · linarith only [h0020, h0021, h0028, h0029]
    · norm_num
  have h0083 : Y 5 ≤ 150 := by
    linarith only [h0082, h0080]
  have h0084 : 95 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 67) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0022, h0083, h0057, h0007]
    · linarith only [h0022, h0083, h0057, h0007]
    · norm_num
  have h0085 : X 5 ≤ 45 := by
    linarith only [h0084, h0005]
  have h0086 : 41 < (X 5 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 7)) (b := 109) (dp 7 5 (by decide))
    · linarith only [h0029, h0020]
    · linarith only [h0030, h0080, h0022, h0083]
    · linarith only [h0030, h0080, h0022, h0083]
    · norm_num
  have h0087 : X 7 ≤ 4 := by
    linarith only [h0086, h0085]
  have h0088 : 41 ≤ X 5 := by
    linarith only [h0086, h0028]
  have h0089 : 107 < (Y 7 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 7 - X 5)) (b := 45) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0083, h0030]
    · linarith only [h0088, h0085, h0028, h0087]
    · linarith only [h0088, h0085, h0028, h0087]
    · norm_num
  have h0090 : Y 5 ≤ 102 := by
    linarith only [h0089, h0080]
  have h0092 : False := by
    apply box_conflict (a := 99) (b := 19) (dp 1 5 (by decide))
    · linarith only [h0004, h0005, h0057, h0007, h0088, h0085, h0022, h0090]
    · linarith only [h0004, h0005, h0057, h0007, h0088, h0085, h0022, h0090]
    · linarith only [h0004, h0005, h0057, h0007, h0088, h0085, h0022, h0090]
    · linarith only [h0004, h0005, h0057, h0007, h0088, h0085, h0022, h0090]
    · norm_num
  exact h0092

private theorem case_133110212 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 0, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p7 : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12 := by
    have h := fit 7
    change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((12 : ℕ) : ℝ) at h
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
  obtain ⟨h0057, h0061, h0063⟩ :=
    cut_133110212_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0024 h0025 h0026 h0027 h0040 h0041 h0042 h0043
  have h0077 :=
    cut_133110212_02 X Y dp
      h0024 h0027 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041
      h0042 h0043 h0061 h0063
  have h0092 :=
    cut_133110212_03 X Y dp
      h0004 h0005 h0007 h0020 h0021 h0022 h0023 h0028 h0029 h0030 h0031 h0032
      h0034 h0035 h0057 h0077
  exact h0092

/-- Closed corner boxes for `133 / 110 / 212` force a six-point strip. -/
theorem grid_pattern_133110212 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 1, 0, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133110212 x y fit sep).elim

private theorem cut_133210202_01 (X Y : Fin 12 → ℝ)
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
  have h0060 : 188 ≤ X 7 := by
    linarith only [h0058, h0050]
  have h0061 : False := by
    apply box_conflict (a := 52) (b := 92) (dp 7 10 (by decide))
    · linarith only [h0060, h0029, h0057, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0060, h0029, h0057, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0060, h0029, h0057, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0060, h0029, h0057, h0031, h0040, h0041, h0042, h0043]
    · norm_num
  exact h0061

private theorem case_133210202 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 1, 0, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0061 :=
    cut_133210202_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0040 h0041 h0042 h0043
  exact h0061

/-- Closed corner boxes for `133 / 210 / 202` force a six-point strip. -/
theorem grid_pattern_133210202 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 1, 0, 2, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133210202 x y fit sep).elim

private theorem cut_212002331_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212002331 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 0, 2, 3, 3, 1] x y) (sep : SeparatedAt 1 x y)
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
    cut_212002331_01 X Y dp
      h0016 h0017 h0018 h0019 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  exact h0062

/-- Closed corner boxes for `212 / 002 / 331` force a six-point strip. -/
theorem grid_pattern_212002331 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 0, 2, 3, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212002331 x y fit sep).elim

private theorem cut_212011221_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0005 : X 1 ≤ 500)
    (h0006 : 300 ≤ Y 1)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 500 ≤ X 2)
    (h0009 : X 2 ≤ 1000)
    (h0011 : Y 2 ≤ 500)
    (h0020 : 500 ≤ X 5)
    (h0021 : X 5 ≤ 1000)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 1000)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0037 : X 9 ≤ 700)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1200)
    : Y 9 ≤ 1076 ∧ 1424 ≤ Y 8 ∧ X 8 ≤ 401 ∧ 599 ≤ X 9 ∧ 635 ≤ X 5 ∧ Y 5 ≤ 653 ∧ 299 < (Y 5 - Y 2) := by
  have h0048 : 424 < (Y 8 - Y 9) := by
    apply directed_gap (s := 100) (v := (X 8 - X 9)) (b := 400) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0034]
    · linarith only [h0036, h0037, h0032, h0033]
    · linarith only [h0036, h0037, h0032, h0033]
    · norm_num
  have h0049 : Y 9 ≤ 1076 := by
    linarith only [h0048, h0035]
  have h0050 : 1424 ≤ Y 8 := by
    linarith only [h0048, h0038]
  have h0051 : 299 < (Y 9 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 9 - X 5)) (b := 500) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0021, h0036, h0037]
    · linarith only [h0020, h0021, h0036, h0037]
    · norm_num
  have h0052 : Y 5 ≤ 777 := by
    linarith only [h0051, h0049]
  have h0053 : 299 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 500) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0050, h0035, h0038, h0049]
    · linarith only [h0050, h0035, h0038, h0049]
    · norm_num
  have h0054 : X 8 ≤ 401 := by
    linarith only [h0053, h0037]
  have h0055 : 599 ≤ X 9 := by
    linarith only [h0053, h0032]
  have h0056 : 335 < (X 5 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 5 - Y 1)) (b := 477) (dp 1 5 (by decide))
    · linarith only [h0005, h0020]
    · linarith only [h0006, h0007, h0022, h0052]
    · linarith only [h0006, h0007, h0022, h0052]
    · norm_num
  have h0057 : 635 ≤ X 5 := by
    linarith only [h0056, h0004]
  have h0058 : 423 < (Y 9 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 9 - X 5)) (b := 401) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0052, h0038]
    · linarith only [h0057, h0021, h0055, h0037]
    · linarith only [h0057, h0021, h0055, h0037]
    · norm_num
  have h0059 : Y 5 ≤ 653 := by
    linarith only [h0058, h0049]
  have h0060 : 299 < (Y 5 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 5 - X 2)) (b := 500) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0022]
    · linarith only [h0008, h0009, h0057, h0021]
    · linarith only [h0008, h0009, h0057, h0021]
    · norm_num
  exact ⟨h0049, h0050, h0054, h0055, h0057, h0059, h0060⟩

private theorem cut_212011221_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0005 : X 1 ≤ 500)
    (h0006 : 300 ≤ Y 1)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 500 ≤ X 2)
    (h0009 : X 2 ≤ 1000)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 200)
    (h0021 : X 5 ≤ 1000)
    (h0022 : 500 ≤ Y 5)
    (h0057 : 635 ≤ X 5)
    (h0059 : Y 5 ≤ 653)
    (h0060 : 299 < (Y 5 - Y 2))
    : Y 2 ≤ 114 ∧ 386 ≤ Y 1 ∧ 818 ≤ X 5 ∧ X 1 ≤ 438 ∧ 599 ≤ X 2 ∧ 547 < (X 3 - X 2) := by
  have h0061 : Y 2 ≤ 354 := by
    linarith only [h0060, h0059]
  have h0062 : 463 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 354) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0061, h0014, h0015]
    · linarith only [h0010, h0061, h0014, h0015]
    · norm_num
  have h0063 : X 2 ≤ 737 := by
    linarith only [h0062, h0013]
  have h0064 : 386 < (Y 1 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 1 - X 2)) (b := 437) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0061, h0006]
    · linarith only [h0008, h0063, h0004, h0005]
    · linarith only [h0008, h0063, h0004, h0005]
    · norm_num
  have h0065 : Y 2 ≤ 114 := by
    linarith only [h0064, h0007]
  have h0066 : 386 ≤ Y 1 := by
    linarith only [h0064, h0010]
  have h0067 : 518 < (X 5 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 5 - Y 1)) (b := 267) (dp 1 5 (by decide))
    · linarith only [h0005, h0057]
    · linarith only [h0066, h0007, h0022, h0059]
    · linarith only [h0066, h0007, h0022, h0059]
    · norm_num
  have h0068 : X 1 ≤ 482 := by
    linarith only [h0067, h0021]
  have h0069 : 818 ≤ X 5 := by
    linarith only [h0067, h0004]
  have h0070 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0068, h0008]
    · linarith only [h0066, h0007, h0010, h0065]
    · linarith only [h0066, h0007, h0010, h0065]
    · norm_num
  have h0071 : X 1 ≤ 438 := by
    linarith only [h0070, h0063]
  have h0072 : 599 ≤ X 2 := by
    linarith only [h0070, h0004]
  have h0073 : 547 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 200) (dp 2 3 (by decide))
    · linarith only [h0063, h0012]
    · linarith only [h0010, h0065, h0014, h0015]
    · linarith only [h0010, h0065, h0014, h0015]
    · norm_num
  exact ⟨h0065, h0066, h0069, h0071, h0072, h0073⟩

private theorem cut_212011221_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 200)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 300 ≤ Y 4)
    (h0019 : Y 4 ≤ 500)
    (h0024 : 1000 ≤ X 6)
    (h0025 : X 6 ≤ 1500)
    (h0026 : 500 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0065 : Y 2 ≤ 114)
    (h0066 : 386 ≤ Y 1)
    (h0071 : X 1 ≤ 438)
    (h0072 : 599 ≤ X 2)
    (h0073 : 547 < (X 3 - X 2))
    : X 2 ≤ 653 ∧ 1146 ≤ X 3 ∧ Y 3 ≤ 37 ∧ 463 ≤ Y 4 ∧ 762 ≤ Y 6 ∧ X 6 ≤ 1273 ∧ Y 2 ≤ 36 ∧ 464 ≤ Y 1 ∧ 299 < (X 4 - X 3) := by
  have h0074 : X 2 ≤ 653 := by
    linarith only [h0073, h0013]
  have h0075 : 1146 ≤ X 3 := by
    linarith only [h0073, h0072]
  have h0076 : 463 < (Y 4 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 4 - X 3)) (b := 354) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0015, h0018]
    · linarith only [h0075, h0013, h0016, h0017]
    · linarith only [h0075, h0013, h0016, h0017]
    · norm_num
  have h0077 : Y 3 ≤ 37 := by
    linarith only [h0076, h0019]
  have h0078 : 463 ≤ Y 4 := by
    linarith only [h0076, h0014]
  have h0079 : 299 < (Y 6 - Y 4) := by
    apply directed_gap (s := 100) (v := (X 6 - X 4)) (b := 500) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0016, h0017, h0024, h0025]
    · linarith only [h0016, h0017, h0024, h0025]
    · norm_num
  have h0080 : 762 ≤ Y 6 := by
    linarith only [h0079, h0078]
  have h0081 : 227 < (X 4 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 6)) (b := 537) (dp 6 4 (by decide))
    · linarith only [h0025, h0016]
    · linarith only [h0080, h0027, h0078, h0019]
    · linarith only [h0080, h0027, h0078, h0019]
    · norm_num
  have h0082 : X 6 ≤ 1273 := by
    linarith only [h0081, h0017]
  have h0083 : 464 < (Y 1 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 1 - X 2)) (b := 353) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0065, h0066]
    · linarith only [h0072, h0074, h0004, h0071]
    · linarith only [h0072, h0074, h0004, h0071]
    · norm_num
  have h0084 : Y 2 ≤ 36 := by
    linarith only [h0083, h0007]
  have h0085 : 464 ≤ Y 1 := by
    linarith only [h0083, h0010]
  have h0086 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0014, h0077, h0078, h0019]
    · linarith only [h0014, h0077, h0078, h0019]
    · norm_num
  exact ⟨h0074, h0075, h0077, h0078, h0080, h0082, h0084, h0085, h0086⟩

private theorem cut_212011221_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 200)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 200)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0021 : X 5 ≤ 1000)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 1000 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0040 : 800 ≤ X 10)
    (h0041 : X 10 ≤ 1000)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    (h0044 : 1000 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0047 : Y 11 ≤ 1500)
    (h0059 : Y 5 ≤ 653)
    (h0069 : 818 ≤ X 5)
    (h0071 : X 1 ≤ 438)
    (h0072 : 599 ≤ X 2)
    (h0074 : X 2 ≤ 653)
    (h0075 : 1146 ≤ X 3)
    (h0078 : 463 ≤ Y 4)
    (h0080 : 762 ≤ Y 6)
    (h0082 : X 6 ≤ 1273)
    (h0084 : Y 2 ≤ 36)
    (h0085 : 464 ≤ Y 1)
    (h0086 : 299 < (X 4 - X 3))
    : 1445 ≤ X 4 ∧ X 5 ≤ 974 ∧ 1117 ≤ X 6 ∧ 1201 ≤ Y 11 ∧ 1300 ≤ X 11 ∧ 902 ≤ Y 6 ∧ 515800 ≤ 538 * (X 1 - X 0) + 764 * (Y 1 - Y 0) ∧ 593347 ≤ 1052 * (X 2 - X 0) + (-164 : ℝ) * (Y 2 - Y 0) ∧ 610833 ≤ 514 * (X 2 - X 1) + (-928 : ℝ) * (Y 2 - Y 1) := by
  have h0087 : 1445 ≤ X 4 := by
    linarith only [h0086, h0075]
  have h0088 : 299 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 500) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0022, h0059, h0080, h0027]
    · linarith only [h0022, h0059, h0080, h0027]
    · norm_num
  have h0089 : X 5 ≤ 974 := by
    linarith only [h0088, h0082]
  have h0090 : 1117 ≤ X 6 := by
    linarith only [h0088, h0069]
  have h0091 : 439 < (Y 11 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 11 - X 6)) (b := 383) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0027, h0046]
    · linarith only [h0090, h0082, h0044, h0045]
    · linarith only [h0090, h0082, h0044, h0045]
    · norm_num
  have h0092 : 1201 ≤ Y 11 := by
    linarith only [h0091, h0080]
  have h0093 : 500 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 299) (dp 10 11 (by decide))
    · linarith only [h0041, h0044]
    · linarith only [h0042, h0043, h0092, h0047]
    · linarith only [h0042, h0043, h0092, h0047]
    · norm_num
  have h0094 : 1300 ≤ X 11 := by
    linarith only [h0093, h0040]
  have h0095 : 439 < (Y 6 - Y 4) := by
    apply directed_gap (s := 100) (v := (X 6 - X 4)) (b := 383) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0080]
    · linarith only [h0087, h0017, h0090, h0082]
    · linarith only [h0087, h0017, h0090, h0082]
    · norm_num
  have h0096 : 902 ≤ Y 6 := by
    linarith only [h0095, h0078]
  have h0097 : 515800 ≤ 538 * (X 1 - X 0) + 764 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 100) (b := 438) (c := 264) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0071, h0085, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0071, h0085, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0071, h0085, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0071, h0085, h0007])
    linarith only [step]
  have h0098 : 593347 ≤ 1052 * (X 2 - X 0) + (-164 : ℝ) * (Y 2 - Y 0) := by
    have step := scaled_secant (a := 399) (b := 653) (c := (-200 : ℝ)) (d := 36)
      (dp 0 2 (by decide))
      (by linarith only [h0000, h0001, h0002, h0003, h0072, h0074, h0010, h0084])
      (by linarith only [h0000, h0001, h0002, h0003, h0072, h0074, h0010, h0084])
      (by linarith only [h0000, h0001, h0002, h0003, h0072, h0074, h0010, h0084])
      (by linarith only [h0000, h0001, h0002, h0003, h0072, h0074, h0010, h0084])
    linarith only [step]
  have h0108 : 610833 ≤ 514 * (X 2 - X 1) + (-928 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 161) (b := 353) (c := (-500 : ℝ)) (d := (-428 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0071, h0085, h0007, h0072, h0074, h0010, h0084])
      (by linarith only [h0004, h0071, h0085, h0007, h0072, h0074, h0010, h0084])
      (by linarith only [h0004, h0071, h0085, h0007, h0072, h0074, h0010, h0084])
      (by linarith only [h0004, h0071, h0085, h0007, h0072, h0074, h0010, h0084])
    linarith only [step]
  exact ⟨h0087, h0089, h0090, h0092, h0094, h0096, h0097, h0098, h0108⟩

private theorem cut_212011221_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0022 : 500 ≤ Y 5)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1000 ≤ Y 7)
    (h0031 : Y 7 ≤ 1200)
    (h0037 : X 9 ≤ 700)
    (h0038 : 1000 ≤ Y 9)
    (h0040 : 800 ≤ X 10)
    (h0041 : X 10 ≤ 1000)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0049 : Y 9 ≤ 1076)
    (h0055 : 599 ≤ X 9)
    (h0059 : Y 5 ≤ 653)
    (h0069 : 818 ≤ X 5)
    (h0071 : X 1 ≤ 438)
    (h0072 : 599 ≤ X 2)
    (h0074 : X 2 ≤ 653)
    (h0075 : 1146 ≤ X 3)
    (h0077 : Y 3 ≤ 37)
    (h0078 : 463 ≤ Y 4)
    (h0082 : X 6 ≤ 1273)
    (h0084 : Y 2 ≤ 36)
    (h0085 : 464 ≤ Y 1)
    (h0087 : 1445 ≤ X 4)
    (h0089 : X 5 ≤ 974)
    (h0090 : 1117 ≤ X 6)
    (h0092 : 1201 ≤ Y 11)
    (h0094 : 1300 ≤ X 11)
    (h0096 : 902 ≤ Y 6)
    : 596120 ≤ 1054 * (X 5 - X 1) + 189 * (Y 5 - Y 1) ∧ 751800 ≤ (-538 : ℝ) * (X 7 - X 1) + 1236 * (Y 7 - Y 1) ∧ 634961 ≤ 1094 * (X 3 - X 2) + 1 * (Y 3 - Y 2) ∧ 704867 ≤ 540 * (X 5 - X 2) + 1117 * (Y 5 - Y 2) ∧ 639730 ≤ 599 * (X 4 - X 3) + 926 * (Y 4 - Y 3) ∧ 708043 ≤ (-554 : ℝ) * (X 5 - X 3) + 1116 * (Y 5 - Y 3) ∧ 661222 ≤ (-1153 : ℝ) * (X 5 - X 4) + 190 * (Y 5 - Y 4) ∧ 621750 ≤ (-555 : ℝ) * (X 6 - X 4) + 939 * (Y 6 - Y 4) ∧ 529565 ≤ 598 * (X 6 - X 5) + 749 * (Y 6 - Y 5) ∧ 584122 ≤ (-493 : ℝ) * (X 9 - X 5) + 923 * (Y 9 - Y 5) ∧ 621058 ≤ (-1091 : ℝ) * (X 9 - X 6) + 174 * (Y 9 - Y 6) ∧ 574741 ≤ (-590 : ℝ) * (X 10 - X 6) + 898 * (Y 10 - Y 6) ∧ 470539 ≤ 410 * (X 11 - X 6) + 799 * (Y 11 - Y 6) := by
  have h0111 : 596120 ≤ 1054 * (X 5 - X 1) + 189 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 380) (b := 674) (c := 0) (d := 189)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0071, h0085, h0007, h0069, h0089, h0022, h0059])
      (by linarith only [h0004, h0071, h0085, h0007, h0069, h0089, h0022, h0059])
      (by linarith only [h0004, h0071, h0085, h0007, h0069, h0089, h0022, h0059])
      (by linarith only [h0004, h0071, h0085, h0007, h0069, h0089, h0022, h0059])
    linarith only [step]
  have h0113 : 751800 ≤ (-538 : ℝ) * (X 7 - X 1) + 1236 * (Y 7 - Y 1) := by
    have step := scaled_secant (a := (-438 : ℝ)) (b := (-100 : ℝ)) (c := 500) (d := 736)
      (dp 1 7 (by decide))
      (by linarith only [h0004, h0071, h0085, h0007, h0028, h0029, h0030, h0031])
      (by linarith only [h0004, h0071, h0085, h0007, h0028, h0029, h0030, h0031])
      (by linarith only [h0004, h0071, h0085, h0007, h0028, h0029, h0030, h0031])
      (by linarith only [h0004, h0071, h0085, h0007, h0028, h0029, h0030, h0031])
    linarith only [step]
  have h0118 : 634961 ≤ 1094 * (X 3 - X 2) + 1 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 493) (b := 601) (c := (-36 : ℝ)) (d := 37)
      (dp 2 3 (by decide))
      (by linarith only [h0072, h0074, h0010, h0084, h0075, h0013, h0014, h0077])
      (by linarith only [h0072, h0074, h0010, h0084, h0075, h0013, h0014, h0077])
      (by linarith only [h0072, h0074, h0010, h0084, h0075, h0013, h0014, h0077])
      (by linarith only [h0072, h0074, h0010, h0084, h0075, h0013, h0014, h0077])
    linarith only [step]
  have h0120 : 704867 ≤ 540 * (X 5 - X 2) + 1117 * (Y 5 - Y 2) := by
    have step := scaled_secant (a := 165) (b := 375) (c := 464) (d := 653)
      (dp 2 5 (by decide))
      (by linarith only [h0072, h0074, h0010, h0084, h0069, h0089, h0022, h0059])
      (by linarith only [h0072, h0074, h0010, h0084, h0069, h0089, h0022, h0059])
      (by linarith only [h0072, h0074, h0010, h0084, h0069, h0089, h0022, h0059])
      (by linarith only [h0072, h0074, h0010, h0084, h0069, h0089, h0022, h0059])
    linarith only [step]
  have h0127 : 639730 ≤ 599 * (X 4 - X 3) + 926 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 245) (b := 354) (c := 426) (d := 500)
      (dp 3 4 (by decide))
      (by linarith only [h0075, h0013, h0014, h0077, h0087, h0017, h0078, h0019])
      (by linarith only [h0075, h0013, h0014, h0077, h0087, h0017, h0078, h0019])
      (by linarith only [h0075, h0013, h0014, h0077, h0087, h0017, h0078, h0019])
      (by linarith only [h0075, h0013, h0014, h0077, h0087, h0017, h0078, h0019])
    linarith only [step]
  have h0128 : 708043 ≤ (-554 : ℝ) * (X 5 - X 3) + 1116 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-382 : ℝ)) (b := (-172 : ℝ)) (c := 463) (d := 653)
      (dp 3 5 (by decide))
      (by linarith only [h0075, h0013, h0014, h0077, h0069, h0089, h0022, h0059])
      (by linarith only [h0075, h0013, h0014, h0077, h0069, h0089, h0022, h0059])
      (by linarith only [h0075, h0013, h0014, h0077, h0069, h0089, h0022, h0059])
      (by linarith only [h0075, h0013, h0014, h0077, h0069, h0089, h0022, h0059])
    linarith only [step]
  have h0135 : 661222 ≤ (-1153 : ℝ) * (X 5 - X 4) + 190 * (Y 5 - Y 4) := by
    have step := scaled_secant (a := (-682 : ℝ)) (b := (-471 : ℝ)) (c := 0) (d := 190)
      (dp 4 5 (by decide))
      (by linarith only [h0087, h0017, h0078, h0019, h0069, h0089, h0022, h0059])
      (by linarith only [h0087, h0017, h0078, h0019, h0069, h0089, h0022, h0059])
      (by linarith only [h0087, h0017, h0078, h0019, h0069, h0089, h0022, h0059])
      (by linarith only [h0087, h0017, h0078, h0019, h0069, h0089, h0022, h0059])
    linarith only [step]
  have h0136 : 621750 ≤ (-555 : ℝ) * (X 6 - X 4) + 939 * (Y 6 - Y 4) := by
    have step := scaled_secant (a := (-383 : ℝ)) (b := (-172 : ℝ)) (c := 402) (d := 537)
      (dp 4 6 (by decide))
      (by linarith only [h0087, h0017, h0078, h0019, h0090, h0082, h0096, h0027])
      (by linarith only [h0087, h0017, h0078, h0019, h0090, h0082, h0096, h0027])
      (by linarith only [h0087, h0017, h0078, h0019, h0090, h0082, h0096, h0027])
      (by linarith only [h0087, h0017, h0078, h0019, h0090, h0082, h0096, h0027])
    linarith only [step]
  have h0142 : 529565 ≤ 598 * (X 6 - X 5) + 749 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 143) (b := 455) (c := 249) (d := 500)
      (dp 5 6 (by decide))
      (by linarith only [h0069, h0089, h0022, h0059, h0090, h0082, h0096, h0027])
      (by linarith only [h0069, h0089, h0022, h0059, h0090, h0082, h0096, h0027])
      (by linarith only [h0069, h0089, h0022, h0059, h0090, h0082, h0096, h0027])
      (by linarith only [h0069, h0089, h0022, h0059, h0090, h0082, h0096, h0027])
    linarith only [step]
  have h0145 : 584122 ≤ (-493 : ℝ) * (X 9 - X 5) + 923 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := (-375 : ℝ)) (b := (-118 : ℝ)) (c := 347) (d := 576)
      (dp 5 9 (by decide))
      (by linarith only [h0069, h0089, h0022, h0059, h0055, h0037, h0038, h0049])
      (by linarith only [h0069, h0089, h0022, h0059, h0055, h0037, h0038, h0049])
      (by linarith only [h0069, h0089, h0022, h0059, h0055, h0037, h0038, h0049])
      (by linarith only [h0069, h0089, h0022, h0059, h0055, h0037, h0038, h0049])
    linarith only [step]
  have h0150 : 621058 ≤ (-1091 : ℝ) * (X 9 - X 6) + 174 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-674 : ℝ)) (b := (-417 : ℝ)) (c := 0) (d := 174)
      (dp 6 9 (by decide))
      (by linarith only [h0090, h0082, h0096, h0027, h0055, h0037, h0038, h0049])
      (by linarith only [h0090, h0082, h0096, h0027, h0055, h0037, h0038, h0049])
      (by linarith only [h0090, h0082, h0096, h0027, h0055, h0037, h0038, h0049])
      (by linarith only [h0090, h0082, h0096, h0027, h0055, h0037, h0038, h0049])
    linarith only [step]
  have h0151 : 574741 ≤ (-590 : ℝ) * (X 10 - X 6) + 898 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-473 : ℝ)) (b := (-117 : ℝ)) (c := 300) (d := 598)
      (dp 6 10 (by decide))
      (by linarith only [h0090, h0082, h0096, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0090, h0082, h0096, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0090, h0082, h0096, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0090, h0082, h0096, h0027, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0152 : 470539 ≤ 410 * (X 11 - X 6) + 799 * (Y 11 - Y 6) := by
    have step := scaled_secant (a := 27) (b := 383) (c := 201) (d := 598)
      (dp 6 11 (by decide))
      (by linarith only [h0090, h0082, h0096, h0027, h0094, h0045, h0092, h0047])
      (by linarith only [h0090, h0082, h0096, h0027, h0094, h0045, h0092, h0047])
      (by linarith only [h0090, h0082, h0096, h0027, h0094, h0045, h0092, h0047])
      (by linarith only [h0090, h0082, h0096, h0027, h0094, h0045, h0092, h0047])
    linarith only [step]
  exact ⟨h0111, h0113, h0118, h0120, h0127, h0128, h0135, h0136, h0142, h0145, h0150, h0151, h0152⟩

private theorem cut_212011221_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1000 ≤ Y 7)
    (h0031 : Y 7 ≤ 1200)
    (h0032 : 300 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0037 : X 9 ≤ 700)
    (h0038 : 1000 ≤ Y 9)
    (h0040 : 800 ≤ X 10)
    (h0041 : X 10 ≤ 1000)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0049 : Y 9 ≤ 1076)
    (h0050 : 1424 ≤ Y 8)
    (h0054 : X 8 ≤ 401)
    (h0055 : 599 ≤ X 9)
    (h0072 : 599 ≤ X 2)
    (h0092 : 1201 ≤ Y 11)
    (h0094 : 1300 ≤ X 11)
    (h0097 : 515800 ≤ 538 * (X 1 - X 0) + 764 * (Y 1 - Y 0))
    (h0098 : 593347 ≤ 1052 * (X 2 - X 0) + (-164 : ℝ) * (Y 2 - Y 0))
    (h0108 : 610833 ≤ 514 * (X 2 - X 1) + (-928 : ℝ) * (Y 2 - Y 1))
    (h0118 : 634961 ≤ 1094 * (X 3 - X 2) + 1 * (Y 3 - Y 2))
    (h0127 : 639730 ≤ 599 * (X 4 - X 3) + 926 * (Y 4 - Y 3))
    : 492100 ≤ 501 * (X 8 - X 7) + 724 * (Y 8 - Y 7) ∧ 593200 ≤ 598 * (X 9 - X 8) + (-848 : ℝ) * (Y 9 - Y 8) ∧ 492100 ≤ 501 * (X 10 - X 9) + 724 * (Y 10 - Y 9) ∧ 490200 ≤ 1000 * (X 11 - X 10) + (-99 : ℝ) * (Y 11 - Y 10) ∧ X 0 ≤ 59 ∧ Y 0 ≤ 61 ∧ X 1 ≤ 334 ∧ 481 ≤ Y 1 ∧ X 2 ≤ 620 ∧ Y 2 ≤ 19 ∧ 1179 ≤ X 3 ∧ Y 3 ≤ 17 ∧ 1474 ≤ X 4 := by
  have h0153 : 492100 ≤ 501 * (X 8 - X 7) + 724 * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 401) (c := 224) (d := 500)
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0054, h0050, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0054, h0050, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0054, h0050, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0054, h0050, h0035])
    linarith only [step]
  have h0157 : 593200 ≤ 598 * (X 9 - X 8) + (-848 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 198) (b := 400) (c := (-500 : ℝ)) (d := (-348 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0054, h0050, h0035, h0055, h0037, h0038, h0049])
      (by linarith only [h0032, h0054, h0050, h0035, h0055, h0037, h0038, h0049])
      (by linarith only [h0032, h0054, h0050, h0035, h0055, h0037, h0038, h0049])
      (by linarith only [h0032, h0054, h0050, h0035, h0055, h0037, h0038, h0049])
    linarith only [step]
  have h0160 : 492100 ≤ 501 * (X 10 - X 9) + 724 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 100) (b := 401) (c := 224) (d := 500)
      (dp 9 10 (by decide))
      (by linarith only [h0055, h0037, h0038, h0049, h0040, h0041, h0042, h0043])
      (by linarith only [h0055, h0037, h0038, h0049, h0040, h0041, h0042, h0043])
      (by linarith only [h0055, h0037, h0038, h0049, h0040, h0041, h0042, h0043])
      (by linarith only [h0055, h0037, h0038, h0049, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0162 : 490200 ≤ 1000 * (X 11 - X 10) + (-99 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 300) (b := 700) (c := (-299 : ℝ)) (d := 200)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0094, h0045, h0092, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0094, h0045, h0092, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0094, h0045, h0092, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0094, h0045, h0092, h0047])
    linarith only [step]
  have h0163 : X 0 ≤ 59 := by
    linarith only [h0007, h0010, h0013, h0017, h0019, h0097, h0098, h0108, h0118, h0127]
  have h0164 : Y 0 ≤ 61 := by
    linarith only [h0000, h0007, h0010, h0013, h0017, h0019, h0097, h0108, h0118, h0127]
  have h0165 : X 1 ≤ 334 := by
    linarith only [h0007, h0010, h0013, h0017, h0019, h0108, h0118, h0127]
  have h0166 : 481 ≤ Y 1 := by
    linarith only [h0004, h0010, h0013, h0017, h0019, h0108, h0118, h0127]
  have h0167 : X 2 ≤ 620 := by
    linarith only [h0010, h0013, h0017, h0019, h0118, h0127]
  have h0168 : Y 2 ≤ 19 := by
    linarith only [h0004, h0007, h0013, h0017, h0019, h0108, h0118, h0127]
  have h0169 : 1179 ≤ X 3 := by
    linarith only [h0072, h0010, h0017, h0019, h0118, h0127]
  have h0170 : Y 3 ≤ 17 := by
    linarith only [h0072, h0010, h0017, h0019, h0118, h0127]
  have h0171 : 1474 ≤ X 4 := by
    linarith only [h0072, h0010, h0014, h0019, h0118, h0127]
  exact ⟨h0153, h0157, h0160, h0162, h0163, h0164, h0165, h0166, h0167, h0168, h0169, h0170, h0171⟩

private theorem cut_212011221_07 (X Y : Fin 12 → ℝ)
    (h0004 : 300 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0030 : 1000 ≤ Y 7)
    (h0032 : 300 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0041 : X 10 ≤ 1000)
    (h0043 : Y 10 ≤ 1500)
    (h0055 : 599 ≤ X 9)
    (h0072 : 599 ≤ X 2)
    (h0108 : 610833 ≤ 514 * (X 2 - X 1) + (-928 : ℝ) * (Y 2 - Y 1))
    (h0111 : 596120 ≤ 1054 * (X 5 - X 1) + 189 * (Y 5 - Y 1))
    (h0113 : 751800 ≤ (-538 : ℝ) * (X 7 - X 1) + 1236 * (Y 7 - Y 1))
    (h0118 : 634961 ≤ 1094 * (X 3 - X 2) + 1 * (Y 3 - Y 2))
    (h0120 : 704867 ≤ 540 * (X 5 - X 2) + 1117 * (Y 5 - Y 2))
    (h0127 : 639730 ≤ 599 * (X 4 - X 3) + 926 * (Y 4 - Y 3))
    (h0128 : 708043 ≤ (-554 : ℝ) * (X 5 - X 3) + 1116 * (Y 5 - Y 3))
    (h0135 : 661222 ≤ (-1153 : ℝ) * (X 5 - X 4) + 190 * (Y 5 - Y 4))
    (h0136 : 621750 ≤ (-555 : ℝ) * (X 6 - X 4) + 939 * (Y 6 - Y 4))
    (h0142 : 529565 ≤ 598 * (X 6 - X 5) + 749 * (Y 6 - Y 5))
    (h0145 : 584122 ≤ (-493 : ℝ) * (X 9 - X 5) + 923 * (Y 9 - Y 5))
    (h0150 : 621058 ≤ (-1091 : ℝ) * (X 9 - X 6) + 174 * (Y 9 - Y 6))
    (h0153 : 492100 ≤ 501 * (X 8 - X 7) + 724 * (Y 8 - Y 7))
    (h0157 : 593200 ≤ 598 * (X 9 - X 8) + (-848 : ℝ) * (Y 9 - Y 8))
    (h0160 : 492100 ≤ 501 * (X 10 - X 9) + 724 * (Y 10 - Y 9))
    : 483 ≤ Y 4 ∧ 857 ≤ X 5 ∧ X 5 ≤ 937 ∧ Y 5 ≤ 561 ∧ 1161 ≤ X 6 ∧ X 6 ≤ 1254 ∧ 956 ≤ Y 6 ∧ X 7 ≤ 112 ∧ Y 7 ≤ 1090 ∧ X 8 ≤ 389 ∧ 1454 ≤ Y 8 ∧ X 9 ≤ 690 ∧ Y 9 ≤ 1055 := by
  have h0172 : 483 ≤ Y 4 := by
    linarith only [h0072, h0010, h0014, h0017, h0118, h0127]
  have h0173 : 857 ≤ X 5 := by
    linarith only [h0004, h0010, h0013, h0017, h0019, h0032, h0035, h0041, h0043, h0108, h0111, h0118, h0127, h0145, h0157, h0160]
  have h0174 : X 5 ≤ 937 := by
    linarith only [h0072, h0010, h0014, h0017, h0027, h0118, h0127, h0135, h0136, h0142]
  have h0175 : Y 5 ≤ 561 := by
    linarith only [h0072, h0010, h0014, h0017, h0027, h0032, h0035, h0041, h0043, h0118, h0127, h0136, h0142, h0145, h0157, h0160]
  have h0176 : 1161 ≤ X 6 := by
    linarith only [h0004, h0072, h0010, h0032, h0035, h0055, h0108, h0111, h0120, h0142, h0150, h0157]
  have h0177 : X 6 ≤ 1254 := by
    linarith only [h0072, h0010, h0014, h0017, h0027, h0118, h0127, h0136]
  have h0178 : 956 ≤ Y 6 := by
    linarith only [h0004, h0072, h0010, h0014, h0017, h0108, h0111, h0118, h0120, h0127, h0136, h0142]
  have h0179 : X 7 ≤ 112 := by
    linarith only [h0004, h0010, h0014, h0017, h0027, h0035, h0038, h0108, h0113, h0118, h0127, h0128, h0135, h0136, h0145, h0150, h0153, h0157]
  have h0180 : Y 7 ≤ 1090 := by
    linarith only [h0014, h0017, h0027, h0028, h0035, h0038, h0127, h0128, h0135, h0136, h0145, h0150, h0153, h0157]
  have h0181 : X 8 ≤ 389 := by
    linarith only [h0014, h0017, h0027, h0035, h0038, h0127, h0128, h0135, h0136, h0145, h0150, h0157]
  have h0182 : 1454 ≤ Y 8 := by
    linarith only [h0014, h0017, h0027, h0028, h0030, h0038, h0127, h0128, h0135, h0136, h0145, h0150, h0153, h0157]
  have h0183 : X 9 ≤ 690 := by
    linarith only [h0072, h0010, h0014, h0017, h0027, h0041, h0043, h0118, h0127, h0136, h0150, h0160]
  have h0184 : Y 9 ≤ 1055 := by
    linarith only [h0032, h0035, h0041, h0043, h0157, h0160]
  exact ⟨h0172, h0173, h0174, h0175, h0176, h0177, h0178, h0179, h0180, h0181, h0182, h0183, h0184⟩

private theorem cut_212011221_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0027 : Y 6 ≤ 1000)
    (h0038 : 1000 ≤ Y 9)
    (h0041 : X 10 ≤ 1000)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0055 : 599 ≤ X 9)
    (h0072 : 599 ≤ X 2)
    (h0108 : 610833 ≤ 514 * (X 2 - X 1) + (-928 : ℝ) * (Y 2 - Y 1))
    (h0111 : 596120 ≤ 1054 * (X 5 - X 1) + 189 * (Y 5 - Y 1))
    (h0118 : 634961 ≤ 1094 * (X 3 - X 2) + 1 * (Y 3 - Y 2))
    (h0120 : 704867 ≤ 540 * (X 5 - X 2) + 1117 * (Y 5 - Y 2))
    (h0127 : 639730 ≤ 599 * (X 4 - X 3) + 926 * (Y 4 - Y 3))
    (h0136 : 621750 ≤ (-555 : ℝ) * (X 6 - X 4) + 939 * (Y 6 - Y 4))
    (h0142 : 529565 ≤ 598 * (X 6 - X 5) + 749 * (Y 6 - Y 5))
    (h0151 : 574741 ≤ (-590 : ℝ) * (X 10 - X 6) + 898 * (Y 10 - Y 6))
    (h0152 : 470539 ≤ 410 * (X 11 - X 6) + 799 * (Y 11 - Y 6))
    (h0160 : 492100 ≤ 501 * (X 10 - X 9) + 724 * (Y 10 - Y 9))
    (h0162 : 490200 ≤ 1000 * (X 11 - X 10) + (-99 : ℝ) * (Y 11 - Y 10))
    (h0183 : X 9 ≤ 690)
    (h0184 : Y 9 ≤ 1055)
    : 1382 ≤ Y 11 ∧ X 10 ≤ 929 ∧ 1429 ≤ X 11 ∧ X 9 ≤ 630 ∧ 898 ≤ X 10 ∧ Y 9 ≤ 1020 ∧ 1480 ≤ Y 10 := by
  have h0185 : 858 ≤ X 10 := by
    linarith only [h0055, h0038, h0043, h0160]
  have h0186 : 1438 ≤ Y 10 := by
    linarith only [h0072, h0010, h0014, h0017, h0027, h0055, h0038, h0118, h0127, h0136, h0151, h0160]
  have h0187 : 1345 ≤ X 11 := by
    linarith only [h0004, h0072, h0010, h0014, h0017, h0055, h0038, h0043, h0108, h0111, h0118, h0120, h0127, h0136, h0142, h0152, h0160, h0162]
  have h0188 : 1382 ≤ Y 11 := by
    linarith only [h0004, h0072, h0010, h0014, h0017, h0045, h0108, h0111, h0118, h0120, h0127, h0136, h0142, h0152]
  have h0189 : 571 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 118) (dp 10 11 (by decide))
    · linarith only [h0041, h0187]
    · linarith only [h0186, h0043, h0188, h0047]
    · linarith only [h0186, h0043, h0188, h0047]
    · norm_num
  have h0190 : X 10 ≤ 929 := by
    linarith only [h0189, h0045]
  have h0191 : 1429 ≤ X 11 := by
    linarith only [h0189, h0185]
  have h0192 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0183, h0185]
    · linarith only [h0038, h0184, h0186, h0043]
    · linarith only [h0038, h0184, h0186, h0043]
    · norm_num
  have h0193 : X 9 ≤ 630 := by
    linarith only [h0192, h0190]
  have h0194 : 898 ≤ X 10 := by
    linarith only [h0192, h0055]
  have h0195 : 480 < (Y 10 - Y 9) := by
    apply directed_gap (s := 100) (v := (X 10 - X 9)) (b := 330) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0184, h0186]
    · linarith only [h0055, h0193, h0194, h0190]
    · linarith only [h0055, h0193, h0194, h0190]
    · norm_num
  have h0196 : Y 9 ≤ 1020 := by
    linarith only [h0195, h0043]
  have h0197 : 1480 ≤ Y 10 := by
    linarith only [h0195, h0038]
  exact ⟨h0188, h0190, h0191, h0193, h0194, h0196, h0197⟩

private theorem cut_212011221_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0004 : 300 ≤ X 1)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0030 : 1000 ≤ Y 7)
    (h0032 : 300 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0055 : 599 ≤ X 9)
    (h0163 : X 0 ≤ 59)
    (h0164 : Y 0 ≤ 61)
    (h0165 : X 1 ≤ 334)
    (h0166 : 481 ≤ Y 1)
    (h0176 : 1161 ≤ X 6)
    (h0177 : X 6 ≤ 1254)
    (h0178 : 956 ≤ Y 6)
    (h0179 : X 7 ≤ 112)
    (h0180 : Y 7 ≤ 1090)
    (h0181 : X 8 ≤ 389)
    (h0182 : 1454 ≤ Y 8)
    (h0188 : 1382 ≤ Y 11)
    (h0190 : X 10 ≤ 929)
    (h0191 : 1429 ≤ X 11)
    (h0193 : X 9 ≤ 630)
    (h0194 : 898 ≤ X 10)
    (h0196 : Y 9 ≤ 1020)
    (h0197 : 1480 ≤ Y 10)
    : X 8 ≤ 331 ∧ Y 7 ≤ 1020 ∧ 1480 ≤ Y 8 ∧ X 7 ≤ 32 ∧ 1430 ≤ Y 11 ∧ X 10 ≤ 922 ∧ 1476 ≤ X 11 ∧ 477 < (Y 1 - Y 0) := by
  have h0198 : 299 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 500) (dp 8 9 (by decide))
    · linarith only [h0181, h0055]
    · linarith only [h0182, h0035, h0038, h0196]
    · linarith only [h0182, h0035, h0038, h0196]
    · norm_num
  have h0199 : X 8 ≤ 331 := by
    linarith only [h0198, h0193]
  have h0200 : 480 < (Y 8 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 8 - X 7)) (b := 331) (by simpa only [add_comm] using dp 7 8 (by decide : (7 : Fin 12) ≠ 8))
    · linarith only [h0180, h0182]
    · linarith only [h0028, h0179, h0032, h0199]
    · linarith only [h0028, h0179, h0032, h0199]
    · norm_num
  have h0201 : Y 7 ≤ 1020 := by
    linarith only [h0200, h0035]
  have h0202 : 1480 ≤ Y 8 := by
    linarith only [h0200, h0030]
  have h0203 : 299 < (X 8 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 7)) (b := 500) (dp 7 8 (by decide))
    · linarith only [h0179, h0032]
    · linarith only [h0030, h0201, h0202, h0035]
    · linarith only [h0030, h0201, h0202, h0035]
    · norm_num
  have h0204 : X 7 ≤ 32 := by
    linarith only [h0203, h0199]
  have h0205 : 474 < (Y 11 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 11 - X 6)) (b := 339) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0027, h0188]
    · linarith only [h0176, h0177, h0191, h0045]
    · linarith only [h0176, h0177, h0191, h0045]
    · norm_num
  have h0206 : 1430 ≤ Y 11 := by
    linarith only [h0205, h0178]
  have h0207 : 578 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 70) (dp 10 11 (by decide))
    · linarith only [h0190, h0191]
    · linarith only [h0197, h0043, h0206, h0047]
    · linarith only [h0197, h0043, h0206, h0047]
    · norm_num
  have h0208 : X 10 ≤ 922 := by
    linarith only [h0207, h0045]
  have h0209 : 1476 ≤ X 11 := by
    linarith only [h0207, h0194]
  have h0210 : 477 < (Y 1 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 1 - X 0)) (b := 334) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0164, h0166]
    · linarith only [h0000, h0163, h0004, h0165]
    · linarith only [h0000, h0163, h0004, h0165]
    · norm_num
  exact ⟨h0199, h0201, h0202, h0204, h0206, h0208, h0209, h0210⟩

private theorem cut_212011221_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0022 : 500 ≤ Y 5)
    (h0027 : Y 6 ≤ 1000)
    (h0163 : X 0 ≤ 59)
    (h0165 : X 1 ≤ 334)
    (h0166 : 481 ≤ Y 1)
    (h0171 : 1474 ≤ X 4)
    (h0172 : 483 ≤ Y 4)
    (h0173 : 857 ≤ X 5)
    (h0174 : X 5 ≤ 937)
    (h0175 : Y 5 ≤ 561)
    (h0176 : 1161 ≤ X 6)
    (h0177 : X 6 ≤ 1254)
    (h0178 : 956 ≤ Y 6)
    (h0210 : 477 < (Y 1 - Y 0))
    : Y 0 ≤ 23 ∧ X 0 ≤ 35 ∧ X 6 ≤ 1231 ∧ 877 ≤ X 5 ∧ Y 5 ≤ 537 ∧ 963 ≤ Y 6 ∧ X 5 ≤ 932 ∧ 1176 ≤ X 6 := by
  have h0211 : Y 0 ≤ 23 := by
    linarith only [h0210, h0007]
  have h0212 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0163, h0004]
    · linarith only [h0002, h0211, h0166, h0007]
    · linarith only [h0002, h0211, h0166, h0007]
    · norm_num
  have h0213 : X 0 ≤ 35 := by
    linarith only [h0212, h0165]
  have h0214 : 269 < (X 4 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 6)) (b := 517) (dp 6 4 (by decide))
    · linarith only [h0177, h0171]
    · linarith only [h0178, h0027, h0172, h0019]
    · linarith only [h0178, h0027, h0172, h0019]
    · norm_num
  have h0215 : X 6 ≤ 1231 := by
    linarith only [h0214, h0017]
  have h0216 : 577 < (X 5 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 5 - Y 1)) (b := 80) (dp 1 5 (by decide))
    · linarith only [h0165, h0173]
    · linarith only [h0166, h0007, h0022, h0175]
    · linarith only [h0166, h0007, h0022, h0175]
    · norm_num
  have h0217 : 877 ≤ X 5 := by
    linarith only [h0216, h0004]
  have h0218 : 463 < (Y 6 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 6 - X 5)) (b := 354) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0175, h0178]
    · linarith only [h0217, h0174, h0176, h0215]
    · linarith only [h0217, h0174, h0176, h0215]
    · norm_num
  have h0219 : Y 5 ≤ 537 := by
    linarith only [h0218, h0027]
  have h0220 : 963 ≤ Y 6 := by
    linarith only [h0218, h0022]
  have h0221 : 299 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 500) (dp 5 6 (by decide))
    · linarith only [h0174, h0176]
    · linarith only [h0022, h0219, h0220, h0027]
    · linarith only [h0022, h0219, h0220, h0027]
    · norm_num
  have h0222 : X 5 ≤ 932 := by
    linarith only [h0221, h0215]
  have h0223 : 1176 ≤ X 6 := by
    linarith only [h0221, h0217]
  exact ⟨h0211, h0213, h0215, h0217, h0219, h0220, h0222, h0223⟩

private theorem cut_212011221_11 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0022 : 500 ≤ Y 5)
    (h0027 : Y 6 ≤ 1000)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0055 : 599 ≤ X 9)
    (h0072 : 599 ≤ X 2)
    (h0165 : X 1 ≤ 334)
    (h0166 : 481 ≤ Y 1)
    (h0167 : X 2 ≤ 620)
    (h0168 : Y 2 ≤ 19)
    (h0171 : 1474 ≤ X 4)
    (h0172 : 483 ≤ Y 4)
    (h0193 : X 9 ≤ 630)
    (h0194 : 898 ≤ X 10)
    (h0196 : Y 9 ≤ 1020)
    (h0197 : 1480 ≤ Y 10)
    (h0206 : 1430 ≤ Y 11)
    (h0208 : X 10 ≤ 922)
    (h0209 : 1476 ≤ X 11)
    (h0211 : Y 0 ≤ 23)
    (h0213 : X 0 ≤ 35)
    (h0215 : X 6 ≤ 1231)
    (h0219 : Y 5 ≤ 537)
    (h0220 : 963 ≤ Y 6)
    (h0222 : X 5 ≤ 932)
    (h0223 : 1176 ≤ X 6)
    : 1447 ≤ Y 11 ∧ X 1 ≤ 321 ∧ Y 0 ≤ 14 ∧ 486 ≤ Y 1 ∧ X 0 ≤ 22 ∧ X 5 ≤ 920 ∧ 485 < (Y 10 - Y 9) ∧ Y 9 ≤ 1015 := by
  have h0224 : 484 < (Y 11 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 11 - X 6)) (b := 324) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0027, h0206]
    · linarith only [h0223, h0215, h0209, h0045]
    · linarith only [h0223, h0215, h0209, h0045]
    · norm_num
  have h0225 : 1447 ≤ Y 11 := by
    linarith only [h0224, h0220]
  have h0226 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0165, h0072]
    · linarith only [h0166, h0007, h0010, h0168]
    · linarith only [h0166, h0007, h0010, h0168]
    · norm_num
  have h0227 : X 1 ≤ 321 := by
    linarith only [h0226, h0167]
  have h0228 : 486 < (Y 1 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 1 - X 0)) (b := 321) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0211, h0166]
    · linarith only [h0000, h0213, h0004, h0227]
    · linarith only [h0000, h0213, h0004, h0227]
    · norm_num
  have h0229 : Y 0 ≤ 14 := by
    linarith only [h0228, h0007]
  have h0230 : 486 ≤ Y 1 := by
    linarith only [h0228, h0002]
  have h0231 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0213, h0004]
    · linarith only [h0002, h0229, h0230, h0007]
    · linarith only [h0002, h0229, h0230, h0007]
    · norm_num
  have h0232 : X 0 ≤ 22 := by
    linarith only [h0231, h0227]
  have h0233 : 580 < (X 4 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 5)) (b := 54) (dp 5 4 (by decide))
    · linarith only [h0222, h0171]
    · linarith only [h0022, h0219, h0172, h0019]
    · linarith only [h0022, h0219, h0172, h0019]
    · norm_num
  have h0234 : X 5 ≤ 920 := by
    linarith only [h0233, h0017]
  have h0235 : 485 < (Y 10 - Y 9) := by
    apply directed_gap (s := 100) (v := (X 10 - X 9)) (b := 323) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0196, h0197]
    · linarith only [h0055, h0193, h0194, h0208]
    · linarith only [h0055, h0193, h0194, h0208]
    · norm_num
  have h0236 : Y 9 ≤ 1015 := by
    linarith only [h0235, h0043]
  exact ⟨h0225, h0227, h0229, h0230, h0232, h0234, h0235, h0236⟩

private theorem cut_212011221_12 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0022 : 500 ≤ Y 5)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0030 : 1000 ≤ Y 7)
    (h0032 : 300 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0055 : 599 ≤ X 9)
    (h0072 : 599 ≤ X 2)
    (h0167 : X 2 ≤ 620)
    (h0168 : Y 2 ≤ 19)
    (h0169 : 1179 ≤ X 3)
    (h0170 : Y 3 ≤ 17)
    (h0171 : 1474 ≤ X 4)
    (h0172 : 483 ≤ Y 4)
    (h0193 : X 9 ≤ 630)
    (h0194 : 898 ≤ X 10)
    (h0199 : X 8 ≤ 331)
    (h0201 : Y 7 ≤ 1020)
    (h0202 : 1480 ≤ Y 8)
    (h0204 : X 7 ≤ 32)
    (h0208 : X 10 ≤ 922)
    (h0209 : 1476 ≤ X 11)
    (h0215 : X 6 ≤ 1231)
    (h0217 : 877 ≤ X 5)
    (h0219 : Y 5 ≤ 537)
    (h0220 : 963 ≤ Y 6)
    (h0223 : 1176 ≤ X 6)
    (h0225 : 1447 ≤ Y 11)
    (h0227 : X 1 ≤ 321)
    (h0229 : Y 0 ≤ 14)
    (h0230 : 486 ≤ Y 1)
    (h0232 : X 0 ≤ 22)
    (h0234 : X 5 ≤ 920)
    (h0235 : 485 < (Y 10 - Y 9))
    (h0236 : Y 9 ≤ 1015)
    : 1485 ≤ Y 10 ∧ 665238 ≤ 599 * (X 1 - X 0) + 972 * (Y 1 - Y 0) ∧ 662460 ≤ 598 * (X 2 - X 1) + (-967 : ℝ) * (Y 2 - Y 1) ∧ 675636 ≤ 1160 * (X 3 - X 2) + (-2 : ℝ) * (Y 3 - Y 2) ∧ 680794 ≤ 578 * (X 5 - X 2) + 1018 * (Y 5 - Y 2) ∧ 660954 ≤ 595 * (X 4 - X 3) + 966 * (Y 4 - Y 3) ∧ 683028 ≤ (-582 : ℝ) * (X 5 - X 3) + 1020 * (Y 5 - Y 3) ∧ 658103 ≤ (-567 : ℝ) * (X 6 - X 4) + 980 * (Y 6 - Y 4) ∧ 643624 ≤ 610 * (X 6 - X 5) + 926 * (Y 6 - Y 5) ∧ 657732 ≤ (-568 : ℝ) * (X 9 - X 5) + 978 * (Y 9 - Y 5) ∧ 685027 ≤ (-587 : ℝ) * (X 10 - X 6) + 1022 * (Y 10 - Y 6) ∧ 659419 ≤ 569 * (X 11 - X 6) + 984 * (Y 11 - Y 6) ∧ 658708 ≤ 599 * (X 8 - X 7) + 960 * (Y 8 - Y 7) := by
  have h0237 : 1485 ≤ Y 10 := by
    linarith only [h0235, h0038]
  have h0238 : 665238 ≤ 599 * (X 1 - X 0) + 972 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 278) (b := 321) (c := 472) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0232, h0002, h0229, h0004, h0227, h0230, h0007])
      (by linarith only [h0000, h0232, h0002, h0229, h0004, h0227, h0230, h0007])
      (by linarith only [h0000, h0232, h0002, h0229, h0004, h0227, h0230, h0007])
      (by linarith only [h0000, h0232, h0002, h0229, h0004, h0227, h0230, h0007])
    linarith only [step]
  have h0249 : 662460 ≤ 598 * (X 2 - X 1) + (-967 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 278) (b := 320) (c := (-500 : ℝ)) (d := (-467 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0227, h0230, h0007, h0072, h0167, h0010, h0168])
      (by linarith only [h0004, h0227, h0230, h0007, h0072, h0167, h0010, h0168])
      (by linarith only [h0004, h0227, h0230, h0007, h0072, h0167, h0010, h0168])
      (by linarith only [h0004, h0227, h0230, h0007, h0072, h0167, h0010, h0168])
    linarith only [step]
  have h0259 : 675636 ≤ 1160 * (X 3 - X 2) + (-2 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 559) (b := 601) (c := (-19 : ℝ)) (d := 17)
      (dp 2 3 (by decide))
      (by linarith only [h0072, h0167, h0010, h0168, h0169, h0013, h0014, h0170])
      (by linarith only [h0072, h0167, h0010, h0168, h0169, h0013, h0014, h0170])
      (by linarith only [h0072, h0167, h0010, h0168, h0169, h0013, h0014, h0170])
      (by linarith only [h0072, h0167, h0010, h0168, h0169, h0013, h0014, h0170])
    linarith only [step]
  have h0261 : 680794 ≤ 578 * (X 5 - X 2) + 1018 * (Y 5 - Y 2) := by
    have step := scaled_secant (a := 257) (b := 321) (c := 481) (d := 537)
      (dp 2 5 (by decide))
      (by linarith only [h0072, h0167, h0010, h0168, h0217, h0234, h0022, h0219])
      (by linarith only [h0072, h0167, h0010, h0168, h0217, h0234, h0022, h0219])
      (by linarith only [h0072, h0167, h0010, h0168, h0217, h0234, h0022, h0219])
      (by linarith only [h0072, h0167, h0010, h0168, h0217, h0234, h0022, h0219])
    linarith only [step]
  have h0268 : 660954 ≤ 595 * (X 4 - X 3) + 966 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 274) (b := 321) (c := 466) (d := 500)
      (dp 3 4 (by decide))
      (by linarith only [h0169, h0013, h0014, h0170, h0171, h0017, h0172, h0019])
      (by linarith only [h0169, h0013, h0014, h0170, h0171, h0017, h0172, h0019])
      (by linarith only [h0169, h0013, h0014, h0170, h0171, h0017, h0172, h0019])
      (by linarith only [h0169, h0013, h0014, h0170, h0171, h0017, h0172, h0019])
    linarith only [step]
  have h0269 : 683028 ≤ (-582 : ℝ) * (X 5 - X 3) + 1020 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-323 : ℝ)) (b := (-259 : ℝ)) (c := 483) (d := 537)
      (dp 3 5 (by decide))
      (by linarith only [h0169, h0013, h0014, h0170, h0217, h0234, h0022, h0219])
      (by linarith only [h0169, h0013, h0014, h0170, h0217, h0234, h0022, h0219])
      (by linarith only [h0169, h0013, h0014, h0170, h0217, h0234, h0022, h0219])
      (by linarith only [h0169, h0013, h0014, h0170, h0217, h0234, h0022, h0219])
    linarith only [step]
  have h0277 : 658103 ≤ (-567 : ℝ) * (X 6 - X 4) + 980 * (Y 6 - Y 4) := by
    have step := scaled_secant (a := (-324 : ℝ)) (b := (-243 : ℝ)) (c := 463) (d := 517)
      (dp 4 6 (by decide))
      (by linarith only [h0171, h0017, h0172, h0019, h0223, h0215, h0220, h0027])
      (by linarith only [h0171, h0017, h0172, h0019, h0223, h0215, h0220, h0027])
      (by linarith only [h0171, h0017, h0172, h0019, h0223, h0215, h0220, h0027])
      (by linarith only [h0171, h0017, h0172, h0019, h0223, h0215, h0220, h0027])
    linarith only [step]
  have h0283 : 643624 ≤ 610 * (X 6 - X 5) + 926 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 256) (b := 354) (c := 426) (d := 500)
      (dp 5 6 (by decide))
      (by linarith only [h0217, h0234, h0022, h0219, h0223, h0215, h0220, h0027])
      (by linarith only [h0217, h0234, h0022, h0219, h0223, h0215, h0220, h0027])
      (by linarith only [h0217, h0234, h0022, h0219, h0223, h0215, h0220, h0027])
      (by linarith only [h0217, h0234, h0022, h0219, h0223, h0215, h0220, h0027])
    linarith only [step]
  have h0286 : 657732 ≤ (-568 : ℝ) * (X 9 - X 5) + 978 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := (-321 : ℝ)) (b := (-247 : ℝ)) (c := 463) (d := 515)
      (dp 5 9 (by decide))
      (by linarith only [h0217, h0234, h0022, h0219, h0055, h0193, h0038, h0236])
      (by linarith only [h0217, h0234, h0022, h0219, h0055, h0193, h0038, h0236])
      (by linarith only [h0217, h0234, h0022, h0219, h0055, h0193, h0038, h0236])
      (by linarith only [h0217, h0234, h0022, h0219, h0055, h0193, h0038, h0236])
    linarith only [step]
  have h0292 : 685027 ≤ (-587 : ℝ) * (X 10 - X 6) + 1022 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-333 : ℝ)) (b := (-254 : ℝ)) (c := 485) (d := 537)
      (dp 6 10 (by decide))
      (by linarith only [h0223, h0215, h0220, h0027, h0194, h0208, h0237, h0043])
      (by linarith only [h0223, h0215, h0220, h0027, h0194, h0208, h0237, h0043])
      (by linarith only [h0223, h0215, h0220, h0027, h0194, h0208, h0237, h0043])
      (by linarith only [h0223, h0215, h0220, h0027, h0194, h0208, h0237, h0043])
    linarith only [step]
  have h0293 : 659419 ≤ 569 * (X 11 - X 6) + 984 * (Y 11 - Y 6) := by
    have step := scaled_secant (a := 245) (b := 324) (c := 447) (d := 537)
      (dp 6 11 (by decide))
      (by linarith only [h0223, h0215, h0220, h0027, h0209, h0045, h0225, h0047])
      (by linarith only [h0223, h0215, h0220, h0027, h0209, h0045, h0225, h0047])
      (by linarith only [h0223, h0215, h0220, h0027, h0209, h0045, h0225, h0047])
      (by linarith only [h0223, h0215, h0220, h0027, h0209, h0045, h0225, h0047])
    linarith only [step]
  have h0294 : 658708 ≤ 599 * (X 8 - X 7) + 960 * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 268) (b := 331) (c := 460) (d := 500)
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0204, h0030, h0201, h0032, h0199, h0202, h0035])
      (by linarith only [h0028, h0204, h0030, h0201, h0032, h0199, h0202, h0035])
      (by linarith only [h0028, h0204, h0030, h0201, h0032, h0199, h0202, h0035])
      (by linarith only [h0028, h0204, h0030, h0201, h0032, h0199, h0202, h0035])
    linarith only [step]
  exact ⟨h0237, h0238, h0249, h0259, h0261, h0268, h0269, h0277, h0283, h0286, h0292, h0293, h0294⟩

private theorem cut_212011221_13 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 300 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0055 : 599 ≤ X 9)
    (h0193 : X 9 ≤ 630)
    (h0194 : 898 ≤ X 10)
    (h0199 : X 8 ≤ 331)
    (h0202 : 1480 ≤ Y 8)
    (h0208 : X 10 ≤ 922)
    (h0209 : 1476 ≤ X 11)
    (h0225 : 1447 ≤ Y 11)
    (h0236 : Y 9 ≤ 1015)
    (h0237 : 1485 ≤ Y 10)
    (h0238 : 665238 ≤ 599 * (X 1 - X 0) + 972 * (Y 1 - Y 0))
    (h0249 : 662460 ≤ 598 * (X 2 - X 1) + (-967 : ℝ) * (Y 2 - Y 1))
    (h0259 : 675636 ≤ 1160 * (X 3 - X 2) + (-2 : ℝ) * (Y 3 - Y 2))
    (h0261 : 680794 ≤ 578 * (X 5 - X 2) + 1018 * (Y 5 - Y 2))
    (h0268 : 660954 ≤ 595 * (X 4 - X 3) + 966 * (Y 4 - Y 3))
    (h0269 : 683028 ≤ (-582 : ℝ) * (X 5 - X 3) + 1020 * (Y 5 - Y 3))
    (h0277 : 658103 ≤ (-567 : ℝ) * (X 6 - X 4) + 980 * (Y 6 - Y 4))
    (h0283 : 643624 ≤ 610 * (X 6 - X 5) + 926 * (Y 6 - Y 5))
    (h0286 : 657732 ≤ (-568 : ℝ) * (X 9 - X 5) + 978 * (Y 9 - Y 5))
    (h0292 : 685027 ≤ (-587 : ℝ) * (X 10 - X 6) + 1022 * (Y 10 - Y 6))
    (h0293 : 659419 ≤ 569 * (X 11 - X 6) + 984 * (Y 11 - Y 6))
    : 660940 ≤ 598 * (X 9 - X 8) + (-965 : ℝ) * (Y 9 - Y 8) ∧ 661564 ≤ 591 * (X 10 - X 9) + 970 * (Y 10 - Y 9) ∧ 672713 ≤ 1156 * (X 11 - X 10) + (-38 : ℝ) * (Y 11 - Y 10) ∧ X 0 ≤ 16 ∧ Y 0 ≤ 10 ∧ X 1 ≤ 315 ∧ 495 ≤ Y 1 ∧ X 2 ≤ 614 ∧ Y 2 ≤ 5 ∧ 1191 ≤ X 3 ∧ Y 3 ≤ 3 ∧ 1491 ≤ X 4 ∧ 494 ≤ Y 4 := by
  have h0298 : 660940 ≤ 598 * (X 9 - X 8) + (-965 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 268) (b := 330) (c := (-500 : ℝ)) (d := (-465 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0199, h0202, h0035, h0055, h0193, h0038, h0236])
      (by linarith only [h0032, h0199, h0202, h0035, h0055, h0193, h0038, h0236])
      (by linarith only [h0032, h0199, h0202, h0035, h0055, h0193, h0038, h0236])
      (by linarith only [h0032, h0199, h0202, h0035, h0055, h0193, h0038, h0236])
    linarith only [step]
  have h0301 : 661564 ≤ 591 * (X 10 - X 9) + 970 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 268) (b := 323) (c := 470) (d := 500)
      (dp 9 10 (by decide))
      (by linarith only [h0055, h0193, h0038, h0236, h0194, h0208, h0237, h0043])
      (by linarith only [h0055, h0193, h0038, h0236, h0194, h0208, h0237, h0043])
      (by linarith only [h0055, h0193, h0038, h0236, h0194, h0208, h0237, h0043])
      (by linarith only [h0055, h0193, h0038, h0236, h0194, h0208, h0237, h0043])
    linarith only [step]
  have h0303 : 672713 ≤ 1156 * (X 11 - X 10) + (-38 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 554) (b := 602) (c := (-53 : ℝ)) (d := 15)
      (dp 10 11 (by decide))
      (by linarith only [h0194, h0208, h0237, h0043, h0209, h0045, h0225, h0047])
      (by linarith only [h0194, h0208, h0237, h0043, h0209, h0045, h0225, h0047])
      (by linarith only [h0194, h0208, h0237, h0043, h0209, h0045, h0225, h0047])
      (by linarith only [h0194, h0208, h0237, h0043, h0209, h0045, h0225, h0047])
    linarith only [step]
  have h0304 : X 0 ≤ 16 := by
    linarith only [h0002, h0007, h0010, h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0238, h0249, h0259, h0261, h0268, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0305 : Y 0 ≤ 10 := by
    linarith only [h0000, h0007, h0010, h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0238, h0249, h0259, h0261, h0268, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0306 : X 1 ≤ 315 := by
    linarith only [h0007, h0010, h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0249, h0259, h0261, h0268, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0307 : 495 ≤ Y 1 := by
    linarith only [h0000, h0002, h0010, h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0238, h0249, h0259, h0261, h0268, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0308 : X 2 ≤ 614 := by
    linarith only [h0010, h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0259, h0261, h0268, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0309 : Y 2 ≤ 5 := by
    linarith only [h0004, h0007, h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0249, h0261, h0268, h0269, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0310 : 1191 ≤ X 3 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0268, h0269, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0311 : Y 3 ≤ 3 := by
    linarith only [h0017, h0019, h0027, h0032, h0035, h0043, h0268, h0269, h0277, h0283, h0286, h0292, h0298, h0301]
  have h0312 : 1491 ≤ X 4 := by
    linarith only [h0014, h0019, h0027, h0032, h0035, h0043, h0268, h0269, h0277, h0283, h0286, h0292, h0298, h0301]
  have h0313 : 494 ≤ Y 4 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0268, h0269, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  exact ⟨h0298, h0301, h0303, h0304, h0305, h0306, h0307, h0308, h0309, h0310, h0311, h0312, h0313⟩

private theorem cut_212011221_14 (X Y : Fin 12 → ℝ)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0030 : 1000 ≤ Y 7)
    (h0032 : 300 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0055 : 599 ≤ X 9)
    (h0194 : 898 ≤ X 10)
    (h0249 : 662460 ≤ 598 * (X 2 - X 1) + (-967 : ℝ) * (Y 2 - Y 1))
    (h0261 : 680794 ≤ 578 * (X 5 - X 2) + 1018 * (Y 5 - Y 2))
    (h0268 : 660954 ≤ 595 * (X 4 - X 3) + 966 * (Y 4 - Y 3))
    (h0269 : 683028 ≤ (-582 : ℝ) * (X 5 - X 3) + 1020 * (Y 5 - Y 3))
    (h0277 : 658103 ≤ (-567 : ℝ) * (X 6 - X 4) + 980 * (Y 6 - Y 4))
    (h0283 : 643624 ≤ 610 * (X 6 - X 5) + 926 * (Y 6 - Y 5))
    (h0286 : 657732 ≤ (-568 : ℝ) * (X 9 - X 5) + 978 * (Y 9 - Y 5))
    (h0292 : 685027 ≤ (-587 : ℝ) * (X 10 - X 6) + 1022 * (Y 10 - Y 6))
    (h0293 : 659419 ≤ 569 * (X 11 - X 6) + 984 * (Y 11 - Y 6))
    (h0294 : 658708 ≤ 599 * (X 8 - X 7) + 960 * (Y 8 - Y 7))
    (h0298 : 660940 ≤ 598 * (X 9 - X 8) + (-965 : ℝ) * (Y 9 - Y 8))
    (h0301 : 661564 ≤ 591 * (X 10 - X 9) + 970 * (Y 10 - Y 9))
    : 895 ≤ X 5 ∧ X 5 ≤ 906 ∧ Y 5 ≤ 505 ∧ 1193 ≤ X 6 ∧ X 6 ≤ 1210 ∧ 993 ≤ Y 6 ∧ X 7 ≤ 10 ∧ Y 7 ≤ 1006 ∧ X 8 ≤ 308 ∧ 1497 ≤ Y 8 ∧ X 9 ≤ 609 ∧ Y 9 ≤ 1006 ∧ X 10 ≤ 917 := by
  have h0314 : 895 ≤ X 5 := by
    linarith only [h0004, h0007, h0010, h0014, h0017, h0032, h0035, h0043, h0249, h0261, h0268, h0269, h0277, h0283, h0286, h0292, h0298, h0301]
  have h0315 : X 5 ≤ 906 := by
    linarith only [h0014, h0017, h0027, h0045, h0047, h0268, h0269, h0277, h0283, h0293]
  have h0316 : Y 5 ≤ 505 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0268, h0269, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0317 : 1193 ≤ X 6 := by
    linarith only [h0004, h0007, h0010, h0055, h0194, h0043, h0249, h0261, h0283, h0286, h0292, h0301]
  have h0318 : X 6 ≤ 1210 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0268, h0269, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0319 : 993 ≤ Y 6 := by
    linarith only [h0004, h0007, h0010, h0014, h0017, h0032, h0035, h0043, h0249, h0261, h0268, h0269, h0277, h0283, h0286, h0292, h0298, h0301]
  have h0320 : X 7 ≤ 10 := by
    linarith only [h0013, h0014, h0017, h0027, h0030, h0035, h0043, h0268, h0269, h0277, h0283, h0286, h0292, h0294, h0298, h0301]
  have h0321 : Y 7 ≤ 1006 := by
    linarith only [h0013, h0014, h0017, h0027, h0028, h0035, h0043, h0268, h0269, h0277, h0283, h0286, h0292, h0294, h0298, h0301]
  have h0322 : X 8 ≤ 308 := by
    linarith only [h0013, h0014, h0017, h0027, h0035, h0043, h0268, h0269, h0277, h0283, h0286, h0292, h0298, h0301]
  have h0323 : 1497 ≤ Y 8 := by
    linarith only [h0013, h0014, h0017, h0027, h0028, h0030, h0043, h0268, h0269, h0277, h0283, h0286, h0292, h0294, h0298, h0301]
  have h0324 : X 9 ≤ 609 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0268, h0269, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0325 : Y 9 ≤ 1006 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0268, h0269, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0326 : X 10 ≤ 917 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0268, h0269, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  exact ⟨h0314, h0315, h0316, h0317, h0318, h0319, h0320, h0321, h0322, h0323, h0324, h0325, h0326⟩

private theorem cut_212011221_15 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0022 : 500 ≤ Y 5)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0030 : 1000 ≤ Y 7)
    (h0032 : 300 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0055 : 599 ≤ X 9)
    (h0072 : 599 ≤ X 2)
    (h0249 : 662460 ≤ 598 * (X 2 - X 1) + (-967 : ℝ) * (Y 2 - Y 1))
    (h0261 : 680794 ≤ 578 * (X 5 - X 2) + 1018 * (Y 5 - Y 2))
    (h0268 : 660954 ≤ 595 * (X 4 - X 3) + 966 * (Y 4 - Y 3))
    (h0269 : 683028 ≤ (-582 : ℝ) * (X 5 - X 3) + 1020 * (Y 5 - Y 3))
    (h0277 : 658103 ≤ (-567 : ℝ) * (X 6 - X 4) + 980 * (Y 6 - Y 4))
    (h0283 : 643624 ≤ 610 * (X 6 - X 5) + 926 * (Y 6 - Y 5))
    (h0286 : 657732 ≤ (-568 : ℝ) * (X 9 - X 5) + 978 * (Y 9 - Y 5))
    (h0292 : 685027 ≤ (-587 : ℝ) * (X 10 - X 6) + 1022 * (Y 10 - Y 6))
    (h0293 : 659419 ≤ 569 * (X 11 - X 6) + 984 * (Y 11 - Y 6))
    (h0298 : 660940 ≤ 598 * (X 9 - X 8) + (-965 : ℝ) * (Y 9 - Y 8))
    (h0301 : 661564 ≤ 591 * (X 10 - X 9) + 970 * (Y 10 - Y 9))
    (h0303 : 672713 ≤ 1156 * (X 11 - X 10) + (-38 : ℝ) * (Y 11 - Y 10))
    (h0304 : X 0 ≤ 16)
    (h0305 : Y 0 ≤ 10)
    (h0306 : X 1 ≤ 315)
    (h0307 : 495 ≤ Y 1)
    (h0308 : X 2 ≤ 614)
    (h0309 : Y 2 ≤ 5)
    (h0310 : 1191 ≤ X 3)
    (h0311 : Y 3 ≤ 3)
    (h0312 : 1491 ≤ X 4)
    (h0313 : 494 ≤ Y 4)
    (h0314 : 895 ≤ X 5)
    (h0315 : X 5 ≤ 906)
    (h0316 : Y 5 ≤ 505)
    (h0317 : 1193 ≤ X 6)
    (h0319 : 993 ≤ Y 6)
    (h0320 : X 7 ≤ 10)
    (h0321 : Y 7 ≤ 1006)
    (h0322 : X 8 ≤ 308)
    (h0323 : 1497 ≤ Y 8)
    : 1494 ≤ Y 10 ∧ 1485 ≤ X 11 ∧ 1491 ≤ Y 11 ∧ Y 7 ≤ 1005 ∧ X 7 ≤ 9 ∧ 1194 ≤ X 6 ∧ 671960 ≤ 599 * (X 1 - X 0) + 985 * (Y 1 - Y 0) ∧ 674176 ≤ 598 * (X 2 - X 1) + (-990 : ℝ) * (Y 2 - Y 1) ∧ 676242 ≤ 588 * (X 5 - X 2) + 1000 * (Y 5 - Y 2) ∧ 675419 ≤ 600 * (X 4 - X 3) + 991 * (Y 4 - Y 3) := by
  have h0327 : 1494 ≤ Y 10 := by
    linarith only [h0014, h0017, h0032, h0035, h0055, h0045, h0047, h0268, h0269, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0328 : 1485 ≤ X 11 := by
    linarith only [h0004, h0007, h0010, h0014, h0017, h0032, h0035, h0043, h0047, h0249, h0261, h0268, h0269, h0277, h0283, h0286, h0293, h0298, h0301, h0303]
  have h0329 : 1491 ≤ Y 11 := by
    linarith only [h0004, h0007, h0010, h0014, h0017, h0032, h0035, h0043, h0045, h0249, h0261, h0268, h0269, h0277, h0283, h0286, h0292, h0293, h0298, h0301]
  have h0330 : 495 < (Y 8 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 8 - X 7)) (b := 308) (by simpa only [add_comm] using dp 7 8 (by decide : (7 : Fin 12) ≠ 8))
    · linarith only [h0321, h0323]
    · linarith only [h0028, h0320, h0032, h0322]
    · linarith only [h0028, h0320, h0032, h0322]
    · norm_num
  have h0331 : Y 7 ≤ 1005 := by
    linarith only [h0330, h0035]
  have h0332 : 299 < (X 8 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 7)) (b := 500) (dp 7 8 (by decide))
    · linarith only [h0320, h0032]
    · linarith only [h0030, h0331, h0323, h0035]
    · linarith only [h0030, h0331, h0323, h0035]
    · norm_num
  have h0333 : X 7 ≤ 9 := by
    linarith only [h0332, h0322]
  have h0334 : 299 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 500) (dp 5 6 (by decide))
    · linarith only [h0315, h0317]
    · linarith only [h0022, h0316, h0319, h0027]
    · linarith only [h0022, h0316, h0319, h0027]
    · norm_num
  have h0335 : 1194 ≤ X 6 := by
    linarith only [h0334, h0314]
  have h0336 : 671960 ≤ 599 * (X 1 - X 0) + 985 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 284) (b := 315) (c := 485) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0304, h0002, h0305, h0004, h0306, h0307, h0007])
      (by linarith only [h0000, h0304, h0002, h0305, h0004, h0306, h0307, h0007])
      (by linarith only [h0000, h0304, h0002, h0305, h0004, h0306, h0307, h0007])
      (by linarith only [h0000, h0304, h0002, h0305, h0004, h0306, h0307, h0007])
    linarith only [step]
  have h0347 : 674176 ≤ 598 * (X 2 - X 1) + (-990 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 284) (b := 314) (c := (-500 : ℝ)) (d := (-490 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0306, h0307, h0007, h0072, h0308, h0010, h0309])
      (by linarith only [h0004, h0306, h0307, h0007, h0072, h0308, h0010, h0309])
      (by linarith only [h0004, h0306, h0307, h0007, h0072, h0308, h0010, h0309])
      (by linarith only [h0004, h0306, h0307, h0007, h0072, h0308, h0010, h0309])
    linarith only [step]
  have h0359 : 676242 ≤ 588 * (X 5 - X 2) + 1000 * (Y 5 - Y 2) := by
    have step := scaled_secant (a := 281) (b := 307) (c := 495) (d := 505)
      (dp 2 5 (by decide))
      (by linarith only [h0072, h0308, h0010, h0309, h0314, h0315, h0022, h0316])
      (by linarith only [h0072, h0308, h0010, h0309, h0314, h0315, h0022, h0316])
      (by linarith only [h0072, h0308, h0010, h0309, h0314, h0315, h0022, h0316])
      (by linarith only [h0072, h0308, h0010, h0309, h0314, h0315, h0022, h0316])
    linarith only [step]
  have h0366 : 675419 ≤ 600 * (X 4 - X 3) + 991 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 291) (b := 309) (c := 491) (d := 500)
      (dp 3 4 (by decide))
      (by linarith only [h0310, h0013, h0014, h0311, h0312, h0017, h0313, h0019])
      (by linarith only [h0310, h0013, h0014, h0311, h0312, h0017, h0313, h0019])
      (by linarith only [h0310, h0013, h0014, h0311, h0312, h0017, h0313, h0019])
      (by linarith only [h0310, h0013, h0014, h0311, h0312, h0017, h0313, h0019])
    linarith only [step]
  exact ⟨h0327, h0328, h0329, h0331, h0333, h0335, h0336, h0347, h0359, h0366⟩

private theorem cut_212011221_16 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0022 : 500 ≤ Y 5)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0030 : 1000 ≤ Y 7)
    (h0032 : 300 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0055 : 599 ≤ X 9)
    (h0194 : 898 ≤ X 10)
    (h0310 : 1191 ≤ X 3)
    (h0311 : Y 3 ≤ 3)
    (h0312 : 1491 ≤ X 4)
    (h0313 : 494 ≤ Y 4)
    (h0314 : 895 ≤ X 5)
    (h0315 : X 5 ≤ 906)
    (h0316 : Y 5 ≤ 505)
    (h0318 : X 6 ≤ 1210)
    (h0319 : 993 ≤ Y 6)
    (h0322 : X 8 ≤ 308)
    (h0323 : 1497 ≤ Y 8)
    (h0324 : X 9 ≤ 609)
    (h0325 : Y 9 ≤ 1006)
    (h0326 : X 10 ≤ 917)
    (h0327 : 1494 ≤ Y 10)
    (h0328 : 1485 ≤ X 11)
    (h0329 : 1491 ≤ Y 11)
    (h0331 : Y 7 ≤ 1005)
    (h0333 : X 7 ≤ 9)
    (h0335 : 1194 ≤ X 6)
    (h0336 : 671960 ≤ 599 * (X 1 - X 0) + 985 * (Y 1 - Y 0))
    (h0347 : 674176 ≤ 598 * (X 2 - X 1) + (-990 : ℝ) * (Y 2 - Y 1))
    (h0359 : 676242 ≤ 588 * (X 5 - X 2) + 1000 * (Y 5 - Y 2))
    (h0366 : 675419 ≤ 600 * (X 4 - X 3) + 991 * (Y 4 - Y 3))
    : 677910 ≤ (-590 : ℝ) * (X 5 - X 3) + 1002 * (Y 5 - Y 3) ∧ 675444 ≤ (-587 : ℝ) * (X 6 - X 4) + 999 * (Y 6 - Y 4) ∧ 674720 ≤ 603 * (X 6 - X 5) + 988 * (Y 6 - Y 5) ∧ 678272 ≤ (-593 : ℝ) * (X 9 - X 5) + 1001 * (Y 9 - Y 5) ∧ 676882 ≤ (-589 : ℝ) * (X 10 - X 6) + 1001 * (Y 10 - Y 6) ∧ 673087 ≤ 581 * (X 11 - X 6) + 998 * (Y 11 - Y 6) ∧ 675628 ≤ 599 * (X 8 - X 7) + 992 * (Y 8 - Y 7) ∧ 675419 ≤ 600 * (X 9 - X 8) + (-991 : ℝ) * (Y 9 - Y 8) ∧ 675902 ≤ 607 * (X 10 - X 9) + 988 * (Y 10 - Y 9) ∧ X 0 ≤ 2 ∧ Y 0 ≤ 2 ∧ X 1 ≤ 302 ∧ 499 ≤ Y 1 := by
  have h0367 : 677910 ≤ (-590 : ℝ) * (X 5 - X 3) + 1002 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-305 : ℝ)) (b := (-285 : ℝ)) (c := 497) (d := 505)
      (dp 3 5 (by decide))
      (by linarith only [h0310, h0013, h0014, h0311, h0314, h0315, h0022, h0316])
      (by linarith only [h0310, h0013, h0014, h0311, h0314, h0315, h0022, h0316])
      (by linarith only [h0310, h0013, h0014, h0311, h0314, h0315, h0022, h0316])
      (by linarith only [h0310, h0013, h0014, h0311, h0314, h0315, h0022, h0316])
    linarith only [step]
  have h0375 : 675444 ≤ (-587 : ℝ) * (X 6 - X 4) + 999 * (Y 6 - Y 4) := by
    have step := scaled_secant (a := (-306 : ℝ)) (b := (-281 : ℝ)) (c := 493) (d := 506)
      (dp 4 6 (by decide))
      (by linarith only [h0312, h0017, h0313, h0019, h0335, h0318, h0319, h0027])
      (by linarith only [h0312, h0017, h0313, h0019, h0335, h0318, h0319, h0027])
      (by linarith only [h0312, h0017, h0313, h0019, h0335, h0318, h0319, h0027])
      (by linarith only [h0312, h0017, h0313, h0019, h0335, h0318, h0319, h0027])
    linarith only [step]
  have h0381 : 674720 ≤ 603 * (X 6 - X 5) + 988 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 288) (b := 315) (c := 488) (d := 500)
      (dp 5 6 (by decide))
      (by linarith only [h0314, h0315, h0022, h0316, h0335, h0318, h0319, h0027])
      (by linarith only [h0314, h0315, h0022, h0316, h0335, h0318, h0319, h0027])
      (by linarith only [h0314, h0315, h0022, h0316, h0335, h0318, h0319, h0027])
      (by linarith only [h0314, h0315, h0022, h0316, h0335, h0318, h0319, h0027])
    linarith only [step]
  have h0384 : 678272 ≤ (-593 : ℝ) * (X 9 - X 5) + 1001 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := (-307 : ℝ)) (b := (-286 : ℝ)) (c := 495) (d := 506)
      (dp 5 9 (by decide))
      (by linarith only [h0314, h0315, h0022, h0316, h0055, h0324, h0038, h0325])
      (by linarith only [h0314, h0315, h0022, h0316, h0055, h0324, h0038, h0325])
      (by linarith only [h0314, h0315, h0022, h0316, h0055, h0324, h0038, h0325])
      (by linarith only [h0314, h0315, h0022, h0316, h0055, h0324, h0038, h0325])
    linarith only [step]
  have h0390 : 676882 ≤ (-589 : ℝ) * (X 10 - X 6) + 1001 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-312 : ℝ)) (b := (-277 : ℝ)) (c := 494) (d := 507)
      (dp 6 10 (by decide))
      (by linarith only [h0335, h0318, h0319, h0027, h0194, h0326, h0327, h0043])
      (by linarith only [h0335, h0318, h0319, h0027, h0194, h0326, h0327, h0043])
      (by linarith only [h0335, h0318, h0319, h0027, h0194, h0326, h0327, h0043])
      (by linarith only [h0335, h0318, h0319, h0027, h0194, h0326, h0327, h0043])
    linarith only [step]
  have h0391 : 673087 ≤ 581 * (X 11 - X 6) + 998 * (Y 11 - Y 6) := by
    have step := scaled_secant (a := 275) (b := 306) (c := 491) (d := 507)
      (dp 6 11 (by decide))
      (by linarith only [h0335, h0318, h0319, h0027, h0328, h0045, h0329, h0047])
      (by linarith only [h0335, h0318, h0319, h0027, h0328, h0045, h0329, h0047])
      (by linarith only [h0335, h0318, h0319, h0027, h0328, h0045, h0329, h0047])
      (by linarith only [h0335, h0318, h0319, h0027, h0328, h0045, h0329, h0047])
    linarith only [step]
  have h0392 : 675628 ≤ 599 * (X 8 - X 7) + 992 * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 291) (b := 308) (c := 492) (d := 500)
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0333, h0030, h0331, h0032, h0322, h0323, h0035])
      (by linarith only [h0028, h0333, h0030, h0331, h0032, h0322, h0323, h0035])
      (by linarith only [h0028, h0333, h0030, h0331, h0032, h0322, h0323, h0035])
      (by linarith only [h0028, h0333, h0030, h0331, h0032, h0322, h0323, h0035])
    linarith only [step]
  have h0396 : 675419 ≤ 600 * (X 9 - X 8) + (-991 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 291) (b := 309) (c := (-500 : ℝ)) (d := (-491 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0322, h0323, h0035, h0055, h0324, h0038, h0325])
      (by linarith only [h0032, h0322, h0323, h0035, h0055, h0324, h0038, h0325])
      (by linarith only [h0032, h0322, h0323, h0035, h0055, h0324, h0038, h0325])
      (by linarith only [h0032, h0322, h0323, h0035, h0055, h0324, h0038, h0325])
    linarith only [step]
  have h0399 : 675902 ≤ 607 * (X 10 - X 9) + 988 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 289) (b := 318) (c := 488) (d := 500)
      (dp 9 10 (by decide))
      (by linarith only [h0055, h0324, h0038, h0325, h0194, h0326, h0327, h0043])
      (by linarith only [h0055, h0324, h0038, h0325, h0194, h0326, h0327, h0043])
      (by linarith only [h0055, h0324, h0038, h0325, h0194, h0326, h0327, h0043])
      (by linarith only [h0055, h0324, h0038, h0325, h0194, h0326, h0327, h0043])
    linarith only [step]
  have h0402 : X 0 ≤ 2 := by
    linarith only [h0002, h0007, h0010, h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0336, h0347, h0359, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0403 : Y 0 ≤ 2 := by
    linarith only [h0000, h0007, h0010, h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0336, h0347, h0359, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0404 : X 1 ≤ 302 := by
    linarith only [h0007, h0010, h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0347, h0359, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0405 : 499 ≤ Y 1 := by
    linarith only [h0000, h0002, h0010, h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0336, h0347, h0359, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  exact ⟨h0367, h0375, h0381, h0384, h0390, h0391, h0392, h0396, h0399, h0402, h0403, h0404, h0405⟩

private theorem cut_212011221_17 (X Y : Fin 12 → ℝ)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0022 : 500 ≤ Y 5)
    (h0027 : Y 6 ≤ 1000)
    (h0030 : 1000 ≤ Y 7)
    (h0032 : 300 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0347 : 674176 ≤ 598 * (X 2 - X 1) + (-990 : ℝ) * (Y 2 - Y 1))
    (h0359 : 676242 ≤ 588 * (X 5 - X 2) + 1000 * (Y 5 - Y 2))
    (h0366 : 675419 ≤ 600 * (X 4 - X 3) + 991 * (Y 4 - Y 3))
    (h0367 : 677910 ≤ (-590 : ℝ) * (X 5 - X 3) + 1002 * (Y 5 - Y 3))
    (h0375 : 675444 ≤ (-587 : ℝ) * (X 6 - X 4) + 999 * (Y 6 - Y 4))
    (h0381 : 674720 ≤ 603 * (X 6 - X 5) + 988 * (Y 6 - Y 5))
    (h0384 : 678272 ≤ (-593 : ℝ) * (X 9 - X 5) + 1001 * (Y 9 - Y 5))
    (h0390 : 676882 ≤ (-589 : ℝ) * (X 10 - X 6) + 1001 * (Y 10 - Y 6))
    (h0391 : 673087 ≤ 581 * (X 11 - X 6) + 998 * (Y 11 - Y 6))
    (h0392 : 675628 ≤ 599 * (X 8 - X 7) + 992 * (Y 8 - Y 7))
    (h0396 : 675419 ≤ 600 * (X 9 - X 8) + (-991 : ℝ) * (Y 9 - Y 8))
    (h0399 : 675902 ≤ 607 * (X 10 - X 9) + 988 * (Y 10 - Y 9))
    : X 2 ≤ 601 ∧ Y 2 ≤ 1 ∧ 1199 ≤ X 3 ∧ Y 3 ≤ 1 ∧ 1499 ≤ X 4 ∧ 499 ≤ Y 4 ∧ 899 ≤ X 5 ∧ X 5 ≤ 901 ∧ Y 5 ≤ 501 ∧ 1199 ≤ X 6 ∧ X 6 ≤ 1201 ∧ 999 ≤ Y 6 ∧ X 7 ≤ 1 := by
  have h0406 : X 2 ≤ 601 := by
    linarith only [h0010, h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0359, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0407 : Y 2 ≤ 1 := by
    linarith only [h0004, h0007, h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0347, h0359, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0408 : 1199 ≤ X 3 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0409 : Y 3 ≤ 1 := by
    linarith only [h0017, h0019, h0027, h0032, h0035, h0043, h0366, h0367, h0375, h0381, h0384, h0390, h0396, h0399]
  have h0410 : 1499 ≤ X 4 := by
    linarith only [h0014, h0019, h0027, h0032, h0035, h0043, h0366, h0367, h0375, h0381, h0384, h0390, h0396, h0399]
  have h0411 : 499 ≤ Y 4 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0412 : 899 ≤ X 5 := by
    linarith only [h0014, h0017, h0022, h0032, h0035, h0043, h0045, h0047, h0366, h0367, h0375, h0384, h0390, h0391, h0396, h0399]
  have h0413 : X 5 ≤ 901 := by
    linarith only [h0013, h0014, h0017, h0045, h0047, h0366, h0367, h0375, h0381, h0391]
  have h0414 : Y 5 ≤ 501 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0415 : 1199 ≤ X 6 := by
    linarith only [h0022, h0027, h0032, h0035, h0043, h0381, h0384, h0390, h0396, h0399]
  have h0416 : X 6 ≤ 1201 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0417 : 999 ≤ Y 6 := by
    linarith only [h0014, h0017, h0022, h0032, h0035, h0043, h0366, h0367, h0375, h0381, h0384, h0390, h0396, h0399]
  have h0418 : X 7 ≤ 1 := by
    linarith only [h0013, h0014, h0017, h0030, h0035, h0043, h0045, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0392, h0396, h0399]
  exact ⟨h0406, h0407, h0408, h0409, h0410, h0411, h0412, h0413, h0414, h0415, h0416, h0417, h0418⟩

private theorem cut_212011221_18 (X Y : Fin 12 → ℝ)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0022 : 500 ≤ Y 5)
    (h0028 : 0 ≤ X 7)
    (h0030 : 1000 ≤ Y 7)
    (h0032 : 300 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0366 : 675419 ≤ 600 * (X 4 - X 3) + 991 * (Y 4 - Y 3))
    (h0367 : 677910 ≤ (-590 : ℝ) * (X 5 - X 3) + 1002 * (Y 5 - Y 3))
    (h0375 : 675444 ≤ (-587 : ℝ) * (X 6 - X 4) + 999 * (Y 6 - Y 4))
    (h0381 : 674720 ≤ 603 * (X 6 - X 5) + 988 * (Y 6 - Y 5))
    (h0384 : 678272 ≤ (-593 : ℝ) * (X 9 - X 5) + 1001 * (Y 9 - Y 5))
    (h0390 : 676882 ≤ (-589 : ℝ) * (X 10 - X 6) + 1001 * (Y 10 - Y 6))
    (h0391 : 673087 ≤ 581 * (X 11 - X 6) + 998 * (Y 11 - Y 6))
    (h0392 : 675628 ≤ 599 * (X 8 - X 7) + 992 * (Y 8 - Y 7))
    (h0396 : 675419 ≤ 600 * (X 9 - X 8) + (-991 : ℝ) * (Y 9 - Y 8))
    (h0399 : 675902 ≤ 607 * (X 10 - X 9) + 988 * (Y 10 - Y 9))
    : Y 7 ≤ 1001 ∧ X 8 ≤ 301 ∧ 1499 ≤ Y 8 ∧ X 9 ≤ 601 ∧ Y 9 ≤ 1001 ∧ 899 ≤ X 10 ∧ X 10 ≤ 902 ∧ 1499 ≤ Y 10 ∧ 1498 ≤ X 11 ∧ 1499 ≤ Y 11 := by
  have h0419 : Y 7 ≤ 1001 := by
    linarith only [h0013, h0014, h0017, h0028, h0035, h0043, h0045, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0392, h0396, h0399]
  have h0420 : X 8 ≤ 301 := by
    linarith only [h0013, h0014, h0017, h0035, h0043, h0045, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0421 : 1499 ≤ Y 8 := by
    linarith only [h0013, h0014, h0017, h0028, h0030, h0043, h0045, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0392, h0396, h0399]
  have h0422 : X 9 ≤ 601 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0423 : Y 9 ≤ 1001 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0424 : 899 ≤ X 10 := by
    linarith only [h0032, h0035, h0038, h0043, h0396, h0399]
  have h0425 : X 10 ≤ 902 := by
    linarith only [h0014, h0017, h0032, h0035, h0043, h0045, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0426 : 1499 ≤ Y 10 := by
    linarith only [h0014, h0017, h0032, h0035, h0038, h0045, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0427 : 1498 ≤ X 11 := by
    linarith only [h0014, h0017, h0022, h0032, h0035, h0043, h0047, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  have h0428 : 1499 ≤ Y 11 := by
    linarith only [h0014, h0017, h0022, h0032, h0035, h0043, h0045, h0366, h0367, h0375, h0381, h0384, h0390, h0391, h0396, h0399]
  exact ⟨h0419, h0420, h0421, h0422, h0423, h0424, h0425, h0426, h0427, h0428⟩

private theorem case_212011221 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 2, 2, 1] x y) (sep : SeparatedAt 1 x y)
    : HasSixInStrip x ∨ HasSixInStrip y := by
  let X (i : Fin 12) := (100 : ℝ) * x i
  let Y (i : Fin 12) := (100 : ℝ) * y i
  have dp : SeparatedAt 100 X Y := scale_sep 100 sep
  have walls := fits_walls fit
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
  have p7 : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 2 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 12 := by
    have h := fit 7
    change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((12 : ℕ) : ℝ) at h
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
  have p10 : (8 : ℝ) ≤ x 10 ∧ x 10 ≤ 10 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((8 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((10 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0009 : X 2 ≤ 1000 := by
    dsimp only [X]
    linarith only [p2.2.1]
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
  have h0030 : 1000 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 1200 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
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
  have h0037 : X 9 ≤ 700 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 1000 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 1200 := by
    dsimp only [Y]
    linarith only [p9.2.2.2]
  have h0040 : 800 ≤ X 10 := by
    dsimp only [X]
    linarith only [p10.1]
  have h0041 : X 10 ≤ 1000 := by
    dsimp only [X]
    linarith only [p10.2.1]
  have h0042 : 1300 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 1500 := by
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
    cut_212011221_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0011 h0020 h0021 h0022 h0023 h0032
      h0033 h0034 h0035 h0036 h0037 h0038 h0039
  obtain ⟨h0065, h0066, h0069, h0071, h0072, h0073⟩ :=
    cut_212011221_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0012 h0013 h0014 h0015 h0021
      h0022 h0057 h0059 h0060
  obtain ⟨h0074, h0075, h0077, h0078, h0080, h0082, h0084, h0085, h0086⟩ :=
    cut_212011221_03 X Y dp
      h0004 h0007 h0010 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0024 h0025
      h0026 h0027 h0065 h0066 h0071 h0072 h0073
  obtain ⟨h0087, h0089, h0090, h0092, h0094, h0096, h0097, h0098, h0108⟩ :=
    cut_212011221_04 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0007 h0010 h0017 h0019 h0021 h0022 h0024
      h0027 h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047 h0059 h0069 h0071
      h0072 h0074 h0075 h0078 h0080 h0082 h0084 h0085 h0086
  obtain ⟨h0111, h0113, h0118, h0120, h0127, h0128, h0135, h0136, h0142, h0145, h0150, h0151, h0152⟩ :=
    cut_212011221_05 X Y dp
      h0004 h0007 h0010 h0013 h0014 h0017 h0019 h0022 h0027 h0028 h0029 h0030
      h0031 h0037 h0038 h0040 h0041 h0042 h0043 h0045 h0047 h0049 h0055 h0059
      h0069 h0071 h0072 h0074 h0075 h0077 h0078 h0082 h0084 h0085 h0087 h0089
      h0090 h0092 h0094 h0096
  obtain ⟨h0153, h0157, h0160, h0162, h0163, h0164, h0165, h0166, h0167, h0168, h0169, h0170, h0171⟩ :=
    cut_212011221_06 X Y dp
      h0000 h0004 h0007 h0010 h0013 h0014 h0017 h0019 h0028 h0029 h0030 h0031
      h0032 h0035 h0037 h0038 h0040 h0041 h0042 h0043 h0045 h0047 h0049 h0050
      h0054 h0055 h0072 h0092 h0094 h0097 h0098 h0108 h0118 h0127
  obtain ⟨h0172, h0173, h0174, h0175, h0176, h0177, h0178, h0179, h0180, h0181, h0182, h0183, h0184⟩ :=
    cut_212011221_07 X Y
      h0004 h0010 h0013 h0014 h0017 h0019 h0027 h0028 h0030 h0032 h0035 h0038
      h0041 h0043 h0055 h0072 h0108 h0111 h0113 h0118 h0120 h0127 h0128 h0135
      h0136 h0142 h0145 h0150 h0153 h0157 h0160
  obtain ⟨h0188, h0190, h0191, h0193, h0194, h0196, h0197⟩ :=
    cut_212011221_08 X Y dp
      h0004 h0010 h0014 h0017 h0027 h0038 h0041 h0043 h0045 h0047 h0055 h0072
      h0108 h0111 h0118 h0120 h0127 h0136 h0142 h0151 h0152 h0160 h0162 h0183
      h0184
  obtain ⟨h0199, h0201, h0202, h0204, h0206, h0208, h0209, h0210⟩ :=
    cut_212011221_09 X Y dp
      h0000 h0004 h0027 h0028 h0030 h0032 h0035 h0038 h0043 h0045 h0047 h0055
      h0163 h0164 h0165 h0166 h0176 h0177 h0178 h0179 h0180 h0181 h0182 h0188
      h0190 h0191 h0193 h0194 h0196 h0197
  obtain ⟨h0211, h0213, h0215, h0217, h0219, h0220, h0222, h0223⟩ :=
    cut_212011221_10 X Y dp
      h0002 h0004 h0007 h0017 h0019 h0022 h0027 h0163 h0165 h0166 h0171 h0172
      h0173 h0174 h0175 h0176 h0177 h0178 h0210
  obtain ⟨h0225, h0227, h0229, h0230, h0232, h0234, h0235, h0236⟩ :=
    cut_212011221_11 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0017 h0019 h0022 h0027 h0043 h0045 h0055
      h0072 h0165 h0166 h0167 h0168 h0171 h0172 h0193 h0194 h0196 h0197 h0206
      h0208 h0209 h0211 h0213 h0215 h0219 h0220 h0222 h0223
  obtain ⟨h0237, h0238, h0249, h0259, h0261, h0268, h0269, h0277, h0283, h0286, h0292, h0293, h0294⟩ :=
    cut_212011221_12 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0013 h0014 h0017 h0019 h0022 h0027 h0028
      h0030 h0032 h0035 h0038 h0043 h0045 h0047 h0055 h0072 h0167 h0168 h0169
      h0170 h0171 h0172 h0193 h0194 h0199 h0201 h0202 h0204 h0208 h0209 h0215
      h0217 h0219 h0220 h0223 h0225 h0227 h0229 h0230 h0232 h0234 h0235 h0236
  obtain ⟨h0298, h0301, h0303, h0304, h0305, h0306, h0307, h0308, h0309, h0310, h0311, h0312, h0313⟩ :=
    cut_212011221_13 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0014 h0017 h0019 h0027 h0032 h0035 h0038
      h0043 h0045 h0047 h0055 h0193 h0194 h0199 h0202 h0208 h0209 h0225 h0236
      h0237 h0238 h0249 h0259 h0261 h0268 h0269 h0277 h0283 h0286 h0292 h0293
  obtain ⟨h0314, h0315, h0316, h0317, h0318, h0319, h0320, h0321, h0322, h0323, h0324, h0325, h0326⟩ :=
    cut_212011221_14 X Y
      h0004 h0007 h0010 h0013 h0014 h0017 h0027 h0028 h0030 h0032 h0035 h0043
      h0045 h0047 h0055 h0194 h0249 h0261 h0268 h0269 h0277 h0283 h0286 h0292
      h0293 h0294 h0298 h0301
  obtain ⟨h0327, h0328, h0329, h0331, h0333, h0335, h0336, h0347, h0359, h0366⟩ :=
    cut_212011221_15 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0013 h0014 h0017 h0019 h0022 h0027 h0028
      h0030 h0032 h0035 h0043 h0045 h0047 h0055 h0072 h0249 h0261 h0268 h0269
      h0277 h0283 h0286 h0292 h0293 h0298 h0301 h0303 h0304 h0305 h0306 h0307
      h0308 h0309 h0310 h0311 h0312 h0313 h0314 h0315 h0316 h0317 h0319 h0320
      h0321 h0322 h0323
  obtain ⟨h0367, h0375, h0381, h0384, h0390, h0391, h0392, h0396, h0399, h0402, h0403, h0404, h0405⟩ :=
    cut_212011221_16 X Y dp
      h0000 h0002 h0007 h0010 h0013 h0014 h0017 h0019 h0022 h0027 h0028 h0030
      h0032 h0035 h0038 h0043 h0045 h0047 h0055 h0194 h0310 h0311 h0312 h0313
      h0314 h0315 h0316 h0318 h0319 h0322 h0323 h0324 h0325 h0326 h0327 h0328
      h0329 h0331 h0333 h0335 h0336 h0347 h0359 h0366
  obtain ⟨h0406, h0407, h0408, h0409, h0410, h0411, h0412, h0413, h0414, h0415, h0416, h0417, h0418⟩ :=
    cut_212011221_17 X Y
      h0004 h0007 h0010 h0013 h0014 h0017 h0019 h0022 h0027 h0030 h0032 h0035
      h0043 h0045 h0047 h0347 h0359 h0366 h0367 h0375 h0381 h0384 h0390 h0391
      h0392 h0396 h0399
  obtain ⟨h0419, h0420, h0421, h0422, h0423, h0424, h0425, h0426, h0427, h0428⟩ :=
    cut_212011221_18 X Y
      h0013 h0014 h0017 h0022 h0028 h0030 h0032 h0035 h0038 h0043 h0045 h0047
      h0366 h0367 h0375 h0381 h0384 h0390 h0391 h0392 h0396 h0399
  let order : Fin 12 → Fin 12 := ![0, 7, 1, 8, 2, 9, 5, 10, 3, 6, 4, 11]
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
      dsimp only [X, Y] at h0000 h0402 h0002 h0403
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0000, h0402, h0002, h0403]
    · change |y 7 - (node 1).1| < 1 / 20 ∧ |x 7 - (node 1).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0028 h0418 h0030 h0419
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0028, h0418, h0030, h0419]
    · change |y 1 - (node 2).1| < 1 / 20 ∧ |x 1 - (node 2).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0004 h0404 h0405 h0007
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0004, h0404, h0405, h0007]
    · change |y 8 - (node 3).1| < 1 / 20 ∧ |x 8 - (node 3).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0032 h0420 h0421 h0035
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0032, h0420, h0421, h0035]
    · change |y 2 - (node 4).1| < 1 / 20 ∧ |x 2 - (node 4).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0072 h0406 h0010 h0407
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0072, h0406, h0010, h0407]
    · change |y 9 - (node 5).1| < 1 / 20 ∧ |x 9 - (node 5).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0055 h0422 h0038 h0423
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0055, h0422, h0038, h0423]
    · change |y 5 - (node 6).1| < 1 / 20 ∧ |x 5 - (node 6).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0412 h0413 h0022 h0414
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0412, h0413, h0022, h0414]
    · change |y 10 - (node 7).1| < 1 / 20 ∧ |x 10 - (node 7).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0424 h0425 h0426 h0043
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0424, h0425, h0426, h0043]
    · change |y 3 - (node 8).1| < 1 / 20 ∧ |x 3 - (node 8).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0408 h0013 h0014 h0409
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0408, h0013, h0014, h0409]
    · change |y 6 - (node 9).1| < 1 / 20 ∧ |x 6 - (node 9).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0415 h0416 h0417 h0027
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0415, h0416, h0417, h0027]
    · change |y 4 - (node 10).1| < 1 / 20 ∧ |x 4 - (node 10).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0410 h0017 h0411 h0019
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0410, h0017, h0411, h0019]
    · change |y 11 - (node 11).1| < 1 / 20 ∧ |x 11 - (node 11).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0427 h0045 h0428 h0047
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0427, h0045, h0428, h0047]
  have hpin := local_unique u v hw hsep hnear
  refine Or.inr ⟨{0, 1, 2, 5, 3, 4}, 0, by decide, ?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · have hc : y 0 = (node 0).1 := (hpin 0).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : y 1 = (node 2).1 := (hpin 2).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : y 2 = (node 4).1 := (hpin 4).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : y 5 = (node 6).1 := (hpin 6).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : y 3 = (node 8).1 := (hpin 8).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : y 4 = (node 10).1 := (hpin 10).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]

/-- Closed corner boxes for `212 / 011 / 221` force a six-point strip. -/
theorem grid_pattern_212011221 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 2, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact case_212011221 x y fit sep

private theorem cut_212030213_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 140)
    (h0022 : 160 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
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
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    : False := by
  have h0048 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0049 : X 9 ≤ 181 := by
    linarith only [h0048, h0041]
  have h0050 : 83 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0021, h0036, h0049]
    · linarith only [h0020, h0021, h0036, h0049]
    · norm_num
  have h0051 : 243 ≤ Y 9 := by
    linarith only [h0050, h0022]
  have h0052 : 101 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 57) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0051, h0039]
    · linarith only [h0034, h0035, h0051, h0039]
    · norm_num
  have h0054 : 161 ≤ X 9 := by
    linarith only [h0052, h0032]
  have h0055 : False := by
    apply box_conflict (a := 79) (b := 57) (dp 9 10 (by decide))
    · linarith only [h0054, h0049, h0051, h0039, h0040, h0041, h0042, h0043]
    · linarith only [h0054, h0049, h0051, h0039, h0040, h0041, h0042, h0043]
    · linarith only [h0054, h0049, h0051, h0039, h0040, h0041, h0042, h0043]
    · linarith only [h0054, h0049, h0051, h0039, h0040, h0041, h0042, h0043]
    · norm_num
  exact h0055

private theorem case_212030213 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 3, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p5 : (5 : ℝ) ≤ x 5 ∧ x 5 ≤ 7 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((5 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((7 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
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
  have h0020 : 100 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 140 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 160 ≤ Y 5 := by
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
  have h0055 :=
    cut_212030213_01 X Y dp
      h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043
  exact h0055

/-- Closed corner boxes for `212 / 030 / 213` force a six-point strip. -/
theorem grid_pattern_212030213 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 3, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212030213 x y fit sep).elim

private theorem cut_212102330_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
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
    : Y 9 ≤ 216 ∧ X 6 ≤ 216 ∧ 284 ≤ X 4 ∧ Y 5 ≤ 157 ∧ X 5 ≤ 36 ∧ 64 ≤ X 1 ∧ X 9 ≤ 81 := by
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
  have h0051 : 84 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 80) (dp 6 4 (by decide))
    · linarith only [h0025, h0016]
    · linarith only [h0026, h0027, h0018, h0019]
    · linarith only [h0026, h0027, h0018, h0019]
    · norm_num
  have h0052 : X 6 ≤ 216 := by
    linarith only [h0051, h0017]
  have h0053 : 284 ≤ X 4 := by
    linarith only [h0051, h0024]
  have h0054 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0021, h0036, h0037]
    · linarith only [h0020, h0021, h0036, h0037]
    · norm_num
  have h0055 : Y 5 ≤ 157 := by
    linarith only [h0054, h0049]
  have h0056 : 64 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 97) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0022, h0055, h0006, h0007]
    · linarith only [h0022, h0055, h0006, h0007]
    · norm_num
  have h0057 : X 5 ≤ 36 := by
    linarith only [h0056, h0005]
  have h0058 : 64 ≤ X 1 := by
    linarith only [h0056, h0020]
  have h0059 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0049, h0050, h0043]
    · linarith only [h0038, h0049, h0050, h0043]
    · norm_num
  have h0060 : X 9 ≤ 81 := by
    linarith only [h0059, h0041]
  exact ⟨h0049, h0052, h0053, h0055, h0057, h0058, h0060⟩

private theorem cut_212102330_02 (X Y : Fin 12 → ℝ)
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
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0022 : 100 ≤ Y 5)
    (h0024 : 200 ≤ X 6)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    (h0036 : 60 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0049 : Y 9 ≤ 216)
    (h0052 : X 6 ≤ 216)
    (h0053 : 284 ≤ X 4)
    (h0055 : Y 5 ≤ 157)
    (h0057 : X 5 ≤ 36)
    (h0058 : 64 ≤ X 1)
    (h0060 : X 9 ≤ 81)
    : False := by
  have h0062 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0053, h0017, h0024, h0052]
    · linarith only [h0053, h0017, h0024, h0052]
    · norm_num
  have h0064 : 119 ≤ Y 6 := by
    linarith only [h0062, h0018]
  have h0065 : 83 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0055, h0038]
    · linarith only [h0020, h0057, h0036, h0060]
    · linarith only [h0020, h0057, h0036, h0060]
    · norm_num
  have h0066 : Y 5 ≤ 133 := by
    linarith only [h0065, h0049]
  have h0067 : 90 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 73) (dp 5 1 (by decide))
    · linarith only [h0057, h0058]
    · linarith only [h0022, h0066, h0006, h0007]
    · linarith only [h0022, h0066, h0006, h0007]
    · norm_num
  have h0069 : 90 ≤ X 1 := by
    linarith only [h0067, h0020]
  have h0070 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0007, h0010, h0011]
    · linarith only [h0006, h0007, h0010, h0011]
    · norm_num
  have h0071 : 149 ≤ X 2 := by
    linarith only [h0070, h0069]
  have h0072 : 72 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0071, h0009]
    · linarith only [h0012, h0013, h0071, h0009]
    · norm_num
  have h0074 : 72 ≤ Y 2 := by
    linarith only [h0072, h0014]
  have h0075 : False := by
    apply box_conflict (a := 67) (b := 68) (dp 2 6 (by decide))
    · linarith only [h0071, h0009, h0074, h0011, h0024, h0052, h0064, h0027]
    · linarith only [h0071, h0009, h0074, h0011, h0024, h0052, h0064, h0027]
    · linarith only [h0071, h0009, h0074, h0011, h0024, h0052, h0064, h0027]
    · linarith only [h0071, h0009, h0074, h0011, h0024, h0052, h0064, h0027]
    · norm_num
  exact h0075

private theorem case_212102330 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 2, 3, 3, 0] x y) (sep : SeparatedAt 1 x y)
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
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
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
  obtain ⟨h0049, h0052, h0053, h0055, h0057, h0058, h0060⟩ :=
    cut_212102330_01 X Y dp
      h0004 h0005 h0006 h0007 h0016 h0017 h0018 h0019 h0020 h0021 h0022 h0023
      h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0075 :=
    cut_212102330_02 X Y dp
      h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0017
      h0018 h0019 h0020 h0022 h0024 h0026 h0027 h0036 h0038 h0049 h0052 h0053
      h0055 h0057 h0058 h0060
  exact h0075

/-- Closed corner boxes for `212 / 102 / 330` force a six-point strip. -/
theorem grid_pattern_212102330 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 2, 3, 3, 0] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212102330 x y fit sep).elim

private theorem cut_212110212l_01 (X Y : Fin 12 → ℝ)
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
  have h0066 : 59 < (Y 7 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 7 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0030]
    · linarith only [h0061, h0021, h0028, h0060]
    · linarith only [h0061, h0021, h0028, h0060]
    · norm_num
  exact ⟨h0051, h0057, h0058, h0061, h0066⟩

private theorem cut_212110212l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0021 : X 5 ≤ 100)
    (h0031 : Y 7 ≤ 240)
    (h0051 : 74 ≤ Y 1)
    (h0057 : Y 1 ≤ 97)
    (h0058 : 177 ≤ Y 5)
    (h0061 : 98 ≤ X 5)
    (h0066 : 59 < (Y 7 - Y 5))
    : False := by
  have h0067 : Y 5 ≤ 181 := by
    linarith only [h0066, h0031]
  have h0069 : False := by
    apply box_conflict (a := 40) (b := 107) (dp 1 5 (by decide))
    · linarith only [h0004, h0005, h0051, h0057, h0061, h0021, h0058, h0067]
    · linarith only [h0004, h0005, h0051, h0057, h0061, h0021, h0058, h0067]
    · linarith only [h0004, h0005, h0051, h0057, h0061, h0021, h0058, h0067]
    · linarith only [h0004, h0005, h0051, h0057, h0061, h0021, h0058, h0067]
    · norm_num
  exact h0069

private theorem case_212110212l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0051, h0057, h0058, h0061, h0066⟩ :=
    cut_212110212l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0028
      h0029 h0030 h0031 h0048
  have h0069 :=
    cut_212110212l_02 X Y dp
      h0004 h0005 h0021 h0031 h0051 h0057 h0058 h0061 h0066
  exact h0069

private theorem cut_212110212r_01 (X Y : Fin 12 → ℝ)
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
    apply box_conflict (a := 100) (b := 58) (dp 5 7 (by decide))
    · linarith only [h0020, h0021, h0064, h0023, h0028, h0029, h0030, h0031]
    · linarith only [h0020, h0021, h0064, h0023, h0028, h0029, h0030, h0031]
    · linarith only [h0020, h0021, h0064, h0023, h0028, h0029, h0030, h0031]
    · linarith only [h0020, h0021, h0064, h0023, h0028, h0029, h0030, h0031]
    · norm_num
  exact h0065

private theorem case_212110212r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0065 :=
    cut_212110212r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0028 h0029 h0030 h0031 h0048
  exact h0065

/-- Closed corner boxes for `212 / 110 / 212` force a six-point strip. -/
theorem grid_pattern_212110212 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212110212l x y fit sep h0).elim
  · exact (case_212110212r x y fit sep h0).elim

private theorem cut_213011312l_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 200)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 200)
    (h0004 : 300 ≤ X 1)
    (h0005 : X 1 ≤ 500)
    (h0006 : 300 ≤ Y 1)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 500 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 500)
    (h0020 : 500 ≤ X 5)
    (h0021 : X 5 ≤ 1000)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 1000)
    (h0048 : X 2 ≤ 750)
    : Y 2 ≤ 130 ∧ X 1 ≤ 451 ∧ 599 ≤ X 2 ∧ Y 0 ≤ 131 ∧ X 0 ≤ 152 ∧ 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0) ∧ 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1) ∧ 374300 ≤ 749 * (X 5 - X 1) + 630 * (Y 5 - Y 1) := by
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
  exact ⟨h0050, h0053, h0054, h0064, h0066, h0067, h0078, h0081⟩

private theorem cut_213011312l_02 (X Y : Fin 12 → ℝ)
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
    (h0053 : X 1 ≤ 451)
    (h0054 : 599 ≤ X 2)
    (h0064 : Y 0 ≤ 131)
    (h0066 : X 0 ≤ 152)
    (h0067 : 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0))
    (h0078 : 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1))
    (h0081 : 374300 ≤ 749 * (X 5 - X 1) + 630 * (Y 5 - Y 1))
    : 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0) ∧ 388300 ≤ 769 * (X 5 - X 1) + 592 * (Y 5 - Y 1) ∧ 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) ∧ 340000 ≤ (-680 : ℝ) * (X 5 - X 3) + 700 * (Y 5 - Y 3) ∧ 412 ≤ Y 1 ∧ 542 ≤ X 5 := by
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
  exact ⟨h0135, h0149, h0165, h0166, h0201, h0202⟩

private theorem cut_213011312l_03 (X Y : Fin 12 → ℝ)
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
    (h0050 : Y 2 ≤ 130)
    (h0053 : X 1 ≤ 451)
    (h0054 : 599 ≤ X 2)
    (h0064 : Y 0 ≤ 131)
    (h0066 : X 0 ≤ 152)
    (h0135 : 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0))
    (h0149 : 388300 ≤ 769 * (X 5 - X 1) + 592 * (Y 5 - Y 1))
    (h0165 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3))
    (h0166 : 340000 ≤ (-680 : ℝ) * (X 5 - X 3) + 700 * (Y 5 - Y 3))
    (h0201 : 412 ≤ Y 1)
    (h0202 : 542 ≤ X 5)
    : 413 ≤ Y 1 ∧ 558 ≤ X 5 ∧ 518 ≤ Y 5 ∧ 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 425466 ≤ 807 * (X 5 - X 1) + 605 * (Y 5 - Y 1) := by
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
  exact ⟨h0270, h0271, h0272, h0273, h0287⟩

private theorem cut_213011312l_04 (X Y : Fin 12 → ℝ)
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
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1300 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0053 : X 1 ≤ 451)
    (h0064 : Y 0 ≤ 131)
    (h0066 : X 0 ≤ 152)
    (h0270 : 413 ≤ Y 1)
    (h0271 : 558 ≤ X 5)
    (h0272 : 518 ≤ Y 5)
    (h0273 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0287 : 425466 ≤ 807 * (X 5 - X 1) + 605 * (Y 5 - Y 1))
    : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 444658 ≤ 821 * (X 5 - X 1) + 621 * (Y 5 - Y 1) ∧ 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) ∧ 363800 ≤ (-628 : ℝ) * (X 5 - X 3) + 734 * (Y 5 - Y 3) ∧ 390400 ≤ (-772 : ℝ) * (X 8 - X 5) + 666 * (Y 8 - Y 5) ∧ 340000 ≤ 628 * (X 10 - X 5) + 666 * (Y 10 - Y 5) ∧ 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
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
  have h0390 : 340000 ≤ 628 * (X 10 - X 5) + 666 * (Y 10 - Y 5) := by
    have step := scaled_secant (a := 0) (b := 628) (c := 0) (d := 666)
      (dp 5 10 (by decide))
      (by linarith only [h0339, h0021, h0340, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0339, h0021, h0340, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0339, h0021, h0340, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0339, h0021, h0340, h0023, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0397 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  exact ⟨h0341, h0355, h0371, h0372, h0388, h0390, h0397⟩

private theorem cut_213011312l_05 (X Y : Fin 12 → ℝ)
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
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1300 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1300 ≤ Y 11)
    (h0047 : Y 11 ≤ 1500)
    (h0053 : X 1 ≤ 451)
    (h0064 : Y 0 ≤ 131)
    (h0066 : X 0 ≤ 152)
    (h0270 : 413 ≤ Y 1)
    (h0341 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0355 : 444658 ≤ 821 * (X 5 - X 1) + 621 * (Y 5 - Y 1))
    (h0371 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3))
    (h0372 : 363800 ≤ (-628 : ℝ) * (X 5 - X 3) + 734 * (Y 5 - Y 3))
    (h0388 : 390400 ≤ (-772 : ℝ) * (X 8 - X 5) + 666 * (Y 8 - Y 5))
    (h0390 : 340000 ≤ 628 * (X 10 - X 5) + 666 * (Y 10 - Y 5))
    (h0397 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7))
    : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 462782 ≤ 833 * (X 5 - X 1) + 633 * (Y 5 - Y 1) ∧ 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) ∧ 375445 ≤ (-616 : ℝ) * (X 5 - X 3) + 746 * (Y 5 - Y 3) ∧ 402045 ≤ (-784 : ℝ) * (X 8 - X 5) + 654 * (Y 8 - Y 5) ∧ 343245 ≤ 616 * (X 10 - X 5) + 654 * (Y 10 - Y 5) ∧ 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) ∧ 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) ∧ 598 ≤ X 5 := by
  have h0406 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := 100) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0407 : 584 ≤ X 5 := by
    linarith only [h0000, h0002, h0004, h0028, h0031, h0032, h0341, h0355, h0388, h0397]
  have h0408 : 551 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0341, h0355, h0371, h0372]
  have h0409 : Y 5 ≤ 995 := by
    linarith only [h0028, h0031, h0032, h0043, h0045, h0047, h0388, h0390, h0397, h0406]
  have h0412 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
    linarith only [step]
  have h0426 : 462782 ≤ 833 * (X 5 - X 1) + 633 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 133) (b := 700) (c := 51) (d := 582)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0053, h0270, h0007, h0407, h0021, h0408, h0409])
      (by linarith only [h0004, h0053, h0270, h0007, h0407, h0021, h0408, h0409])
      (by linarith only [h0004, h0053, h0270, h0007, h0407, h0021, h0408, h0409])
      (by linarith only [h0004, h0053, h0270, h0007, h0407, h0021, h0408, h0409])
    linarith only [step]
  have h0442 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0443 : 375445 ≤ (-616 : ℝ) * (X 5 - X 3) + 746 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-616 : ℝ)) (b := 0) (c := 51) (d := 695)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0407, h0021, h0408, h0409])
      (by linarith only [h0012, h0013, h0014, h0015, h0407, h0021, h0408, h0409])
      (by linarith only [h0012, h0013, h0014, h0015, h0407, h0021, h0408, h0409])
      (by linarith only [h0012, h0013, h0014, h0015, h0407, h0021, h0408, h0409])
    linarith only [step]
  have h0459 : 402045 ≤ (-784 : ℝ) * (X 8 - X 5) + 654 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-700 : ℝ)) (b := (-84 : ℝ)) (c := 5) (d := 649)
      (dp 5 8 (by decide))
      (by linarith only [h0407, h0021, h0408, h0409, h0032, h0033, h0034, h0035])
      (by linarith only [h0407, h0021, h0408, h0409, h0032, h0033, h0034, h0035])
      (by linarith only [h0407, h0021, h0408, h0409, h0032, h0033, h0034, h0035])
      (by linarith only [h0407, h0021, h0408, h0409, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0461 : 343245 ≤ 616 * (X 10 - X 5) + 654 * (Y 10 - Y 5) := by
    have step := scaled_secant (a := 0) (b := 616) (c := 5) (d := 649)
      (dp 5 10 (by decide))
      (by linarith only [h0407, h0021, h0408, h0409, h0040, h0041, h0042, h0043])
      (by linarith only [h0407, h0021, h0408, h0409, h0040, h0041, h0042, h0043])
      (by linarith only [h0407, h0021, h0408, h0409, h0040, h0041, h0042, h0043])
      (by linarith only [h0407, h0021, h0408, h0409, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0468 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0477 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := 100) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0478 : 598 ≤ X 5 := by
    linarith only [h0000, h0002, h0004, h0028, h0031, h0032, h0412, h0426, h0459, h0468]
  exact ⟨h0412, h0426, h0442, h0443, h0459, h0461, h0468, h0477, h0478⟩

private theorem cut_213011312l_06 (X Y : Fin 12 → ℝ)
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
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1300 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1300 ≤ Y 11)
    (h0047 : Y 11 ≤ 1500)
    (h0053 : X 1 ≤ 451)
    (h0064 : Y 0 ≤ 131)
    (h0066 : X 0 ≤ 152)
    (h0270 : 413 ≤ Y 1)
    (h0412 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0426 : 462782 ≤ 833 * (X 5 - X 1) + 633 * (Y 5 - Y 1))
    (h0442 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3))
    (h0443 : 375445 ≤ (-616 : ℝ) * (X 5 - X 3) + 746 * (Y 5 - Y 3))
    (h0459 : 402045 ≤ (-784 : ℝ) * (X 8 - X 5) + 654 * (Y 8 - Y 5))
    (h0461 : 343245 ≤ 616 * (X 10 - X 5) + 654 * (Y 10 - Y 5))
    (h0468 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7))
    (h0477 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10))
    (h0478 : 598 ≤ X 5)
    : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 480288 ≤ 842 * (X 5 - X 1) + 636 * (Y 5 - Y 1) ∧ 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) ∧ 388704 ≤ (-607 : ℝ) * (X 5 - X 3) + 749 * (Y 5 - Y 3) ∧ 419504 ≤ (-793 : ℝ) * (X 8 - X 5) + 651 * (Y 8 - Y 5) ∧ 354404 ≤ 607 * (X 10 - X 5) + 651 * (Y 10 - Y 5) ∧ 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) ∧ 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) ∧ 616 ≤ X 5 ∧ X 5 ≤ 973 := by
  have h0479 : X 5 ≤ 995 := by
    linarith only [h0014, h0017, h0018, h0043, h0045, h0047, h0442, h0443, h0461, h0477]
  have h0480 : 567 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0412, h0426, h0442, h0443]
  have h0481 : Y 5 ≤ 982 := by
    linarith only [h0028, h0031, h0032, h0043, h0045, h0047, h0459, h0461, h0468, h0477]
  have h0484 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
    linarith only [step]
  have h0498 : 480288 ≤ 842 * (X 5 - X 1) + 636 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 147) (b := 695) (c := 67) (d := 569)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0053, h0270, h0007, h0478, h0479, h0480, h0481])
      (by linarith only [h0004, h0053, h0270, h0007, h0478, h0479, h0480, h0481])
      (by linarith only [h0004, h0053, h0270, h0007, h0478, h0479, h0480, h0481])
      (by linarith only [h0004, h0053, h0270, h0007, h0478, h0479, h0480, h0481])
    linarith only [step]
  have h0514 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0515 : 388704 ≤ (-607 : ℝ) * (X 5 - X 3) + 749 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-602 : ℝ)) (b := (-5 : ℝ)) (c := 67) (d := 682)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0478, h0479, h0480, h0481])
      (by linarith only [h0012, h0013, h0014, h0015, h0478, h0479, h0480, h0481])
      (by linarith only [h0012, h0013, h0014, h0015, h0478, h0479, h0480, h0481])
      (by linarith only [h0012, h0013, h0014, h0015, h0478, h0479, h0480, h0481])
    linarith only [step]
  have h0531 : 419504 ≤ (-793 : ℝ) * (X 8 - X 5) + 651 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-695 : ℝ)) (b := (-98 : ℝ)) (c := 18) (d := 633)
      (dp 5 8 (by decide))
      (by linarith only [h0478, h0479, h0480, h0481, h0032, h0033, h0034, h0035])
      (by linarith only [h0478, h0479, h0480, h0481, h0032, h0033, h0034, h0035])
      (by linarith only [h0478, h0479, h0480, h0481, h0032, h0033, h0034, h0035])
      (by linarith only [h0478, h0479, h0480, h0481, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0533 : 354404 ≤ 607 * (X 10 - X 5) + 651 * (Y 10 - Y 5) := by
    have step := scaled_secant (a := 5) (b := 602) (c := 18) (d := 633)
      (dp 5 10 (by decide))
      (by linarith only [h0478, h0479, h0480, h0481, h0040, h0041, h0042, h0043])
      (by linarith only [h0478, h0479, h0480, h0481, h0040, h0041, h0042, h0043])
      (by linarith only [h0478, h0479, h0480, h0481, h0040, h0041, h0042, h0043])
      (by linarith only [h0478, h0479, h0480, h0481, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0540 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0549 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := 100) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0550 : 616 ≤ X 5 := by
    linarith only [h0000, h0002, h0004, h0028, h0031, h0032, h0484, h0498, h0531, h0540]
  have h0551 : X 5 ≤ 973 := by
    linarith only [h0014, h0017, h0018, h0043, h0045, h0047, h0514, h0515, h0533, h0549]
  exact ⟨h0484, h0498, h0514, h0515, h0531, h0533, h0540, h0549, h0550, h0551⟩

private theorem cut_213011312l_07 (X Y : Fin 12 → ℝ)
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
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1300 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1300 ≤ Y 11)
    (h0047 : Y 11 ≤ 1500)
    (h0053 : X 1 ≤ 451)
    (h0064 : Y 0 ≤ 131)
    (h0066 : X 0 ≤ 152)
    (h0270 : 413 ≤ Y 1)
    (h0484 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0498 : 480288 ≤ 842 * (X 5 - X 1) + 636 * (Y 5 - Y 1))
    (h0514 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3))
    (h0515 : 388704 ≤ (-607 : ℝ) * (X 5 - X 3) + 749 * (Y 5 - Y 3))
    (h0531 : 419504 ≤ (-793 : ℝ) * (X 8 - X 5) + 651 * (Y 8 - Y 5))
    (h0533 : 354404 ≤ 607 * (X 10 - X 5) + 651 * (Y 10 - Y 5))
    (h0540 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7))
    (h0549 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10))
    (h0550 : 616 ≤ X 5)
    (h0551 : X 5 ≤ 973)
    : 442548 ≤ (-789 : ℝ) * (X 8 - X 5) + 652 * (Y 8 - Y 5) ∧ 380248 ≤ 611 * (X 10 - X 5) + 652 * (Y 10 - Y 5) ∧ 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) ∧ 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) ∧ 643 ≤ X 5 ∧ X 5 ≤ 932 ∧ 620 ≤ Y 5 := by
  have h0552 : 588 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0484, h0498, h0514, h0515]
  have h0553 : Y 5 ≤ 960 := by
    linarith only [h0028, h0031, h0032, h0043, h0045, h0047, h0531, h0533, h0540, h0549]
  have h0558 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
    linarith only [step]
  have h0572 : 499181 ≤ 838 * (X 5 - X 1) + 635 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 165) (b := 673) (c := 88) (d := 547)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0053, h0270, h0007, h0550, h0551, h0552, h0553])
      (by linarith only [h0004, h0053, h0270, h0007, h0550, h0551, h0552, h0553])
      (by linarith only [h0004, h0053, h0270, h0007, h0550, h0551, h0552, h0553])
      (by linarith only [h0004, h0053, h0270, h0007, h0550, h0551, h0552, h0553])
    linarith only [step]
  have h0588 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0589 : 413848 ≤ (-611 : ℝ) * (X 5 - X 3) + 748 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-584 : ℝ)) (b := (-27 : ℝ)) (c := 88) (d := 660)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0550, h0551, h0552, h0553])
      (by linarith only [h0012, h0013, h0014, h0015, h0550, h0551, h0552, h0553])
      (by linarith only [h0012, h0013, h0014, h0015, h0550, h0551, h0552, h0553])
      (by linarith only [h0012, h0013, h0014, h0015, h0550, h0551, h0552, h0553])
    linarith only [step]
  have h0605 : 442548 ≤ (-789 : ℝ) * (X 8 - X 5) + 652 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-673 : ℝ)) (b := (-116 : ℝ)) (c := 40) (d := 612)
      (dp 5 8 (by decide))
      (by linarith only [h0550, h0551, h0552, h0553, h0032, h0033, h0034, h0035])
      (by linarith only [h0550, h0551, h0552, h0553, h0032, h0033, h0034, h0035])
      (by linarith only [h0550, h0551, h0552, h0553, h0032, h0033, h0034, h0035])
      (by linarith only [h0550, h0551, h0552, h0553, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0607 : 380248 ≤ 611 * (X 10 - X 5) + 652 * (Y 10 - Y 5) := by
    have step := scaled_secant (a := 27) (b := 584) (c := 40) (d := 612)
      (dp 5 10 (by decide))
      (by linarith only [h0550, h0551, h0552, h0553, h0040, h0041, h0042, h0043])
      (by linarith only [h0550, h0551, h0552, h0553, h0040, h0041, h0042, h0043])
      (by linarith only [h0550, h0551, h0552, h0553, h0040, h0041, h0042, h0043])
      (by linarith only [h0550, h0551, h0552, h0553, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0614 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0623 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := 100) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0624 : 643 ≤ X 5 := by
    linarith only [h0000, h0002, h0004, h0028, h0031, h0032, h0558, h0572, h0605, h0614]
  have h0625 : X 5 ≤ 932 := by
    linarith only [h0014, h0017, h0018, h0043, h0045, h0047, h0588, h0589, h0607, h0623]
  have h0626 : 620 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0558, h0572, h0588, h0589]
  exact ⟨h0605, h0607, h0614, h0623, h0624, h0625, h0626⟩

private theorem cut_213011312l_08 (X Y : Fin 12 → ℝ)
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
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1300 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1300 ≤ Y 11)
    (h0047 : Y 11 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0050 : Y 2 ≤ 130)
    (h0053 : X 1 ≤ 451)
    (h0054 : 599 ≤ X 2)
    (h0064 : Y 0 ≤ 131)
    (h0066 : X 0 ≤ 152)
    (h0270 : 413 ≤ Y 1)
    (h0605 : 442548 ≤ (-789 : ℝ) * (X 8 - X 5) + 652 * (Y 8 - Y 5))
    (h0607 : 380248 ≤ 611 * (X 10 - X 5) + 652 * (Y 10 - Y 5))
    (h0614 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7))
    (h0623 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10))
    (h0624 : 643 ≤ X 5)
    (h0625 : X 5 ≤ 932)
    (h0626 : 620 ≤ Y 5)
    : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 522424 ≤ 824 * (X 5 - X 1) + 629 * (Y 5 - Y 1) ∧ 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) ∧ 452516 ≤ (-625 : ℝ) * (X 5 - X 3) + 742 * (Y 5 - Y 3) ∧ 475616 ≤ (-775 : ℝ) * (X 8 - X 5) + 658 * (Y 8 - Y 5) ∧ 423116 ≤ 625 * (X 10 - X 5) + 658 * (Y 10 - Y 5) ∧ 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) ∧ 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) ∧ Y 0 ≤ 123 ∧ X 1 ≤ 446 := by
  have h0627 : Y 5 ≤ 922 := by
    linarith only [h0028, h0031, h0032, h0043, h0045, h0047, h0605, h0607, h0614, h0623]
  have h0633 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
      (by linarith only [h0000, h0066, h0002, h0064, h0004, h0053, h0270, h0007])
    linarith only [step]
  have h0644 : 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-283 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0053, h0270, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0053, h0270, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0053, h0270, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0053, h0270, h0007, h0054, h0048, h0010, h0050])
    linarith only [step]
  have h0647 : 522424 ≤ 824 * (X 5 - X 1) + 629 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 192) (b := 632) (c := 120) (d := 509)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0053, h0270, h0007, h0624, h0625, h0626, h0627])
      (by linarith only [h0004, h0053, h0270, h0007, h0624, h0625, h0626, h0627])
      (by linarith only [h0004, h0053, h0270, h0007, h0624, h0625, h0626, h0627])
      (by linarith only [h0004, h0053, h0270, h0007, h0624, h0625, h0626, h0627])
    linarith only [step]
  have h0654 : 575250 ≤ 851 * (X 3 - X 2) + 670 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 601) (c := 170) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0054, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0054, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0054, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0054, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
    linarith only [step]
  have h0663 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0664 : 452516 ≤ (-625 : ℝ) * (X 5 - X 3) + 742 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-557 : ℝ)) (b := (-68 : ℝ)) (c := 120) (d := 622)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0624, h0625, h0626, h0627])
      (by linarith only [h0012, h0013, h0014, h0015, h0624, h0625, h0626, h0627])
      (by linarith only [h0012, h0013, h0014, h0015, h0624, h0625, h0626, h0627])
      (by linarith only [h0012, h0013, h0014, h0015, h0624, h0625, h0626, h0627])
    linarith only [step]
  have h0680 : 475616 ≤ (-775 : ℝ) * (X 8 - X 5) + 658 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-632 : ℝ)) (b := (-143 : ℝ)) (c := 78) (d := 580)
      (dp 5 8 (by decide))
      (by linarith only [h0624, h0625, h0626, h0627, h0032, h0033, h0034, h0035])
      (by linarith only [h0624, h0625, h0626, h0627, h0032, h0033, h0034, h0035])
      (by linarith only [h0624, h0625, h0626, h0627, h0032, h0033, h0034, h0035])
      (by linarith only [h0624, h0625, h0626, h0627, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0682 : 423116 ≤ 625 * (X 10 - X 5) + 658 * (Y 10 - Y 5) := by
    have step := scaled_secant (a := 68) (b := 557) (c := 78) (d := 580)
      (dp 5 10 (by decide))
      (by linarith only [h0624, h0625, h0626, h0627, h0040, h0041, h0042, h0043])
      (by linarith only [h0624, h0625, h0626, h0627, h0040, h0041, h0042, h0043])
      (by linarith only [h0624, h0625, h0626, h0627, h0040, h0041, h0042, h0043])
      (by linarith only [h0624, h0625, h0626, h0627, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0689 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0698 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := 100) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0699 : Y 0 ≤ 123 := by
    linarith only [h0000, h0007, h0010, h0017, h0018, h0043, h0045, h0047, h0633, h0644, h0647, h0654, h0663, h0664, h0682, h0698]
  have h0700 : X 1 ≤ 446 := by
    linarith only [h0048, h0010, h0017, h0018, h0043, h0045, h0047, h0644, h0647, h0654, h0663, h0664, h0682, h0698]
  exact ⟨h0633, h0647, h0663, h0664, h0680, h0682, h0689, h0698, h0699, h0700⟩

private theorem cut_213011312l_09 (X Y : Fin 12 → ℝ)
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
    (h0028 : 0 ≤ X 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1200)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0050 : Y 2 ≤ 130)
    (h0054 : 599 ≤ X 2)
    (h0066 : X 0 ≤ 152)
    (h0270 : 413 ≤ Y 1)
    (h0633 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0647 : 522424 ≤ 824 * (X 5 - X 1) + 629 * (Y 5 - Y 1))
    (h0663 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3))
    (h0664 : 452516 ≤ (-625 : ℝ) * (X 5 - X 3) + 742 * (Y 5 - Y 3))
    (h0680 : 475616 ≤ (-775 : ℝ) * (X 8 - X 5) + 658 * (Y 8 - Y 5))
    (h0682 : 423116 ≤ 625 * (X 10 - X 5) + 658 * (Y 10 - Y 5))
    (h0689 : 440000 ≤ 600 * (X 8 - X 7) + (-600 : ℝ) * (Y 8 - Y 7))
    (h0698 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10))
    (h0699 : Y 0 ≤ 123)
    (h0700 : X 1 ≤ 446)
    : 684 ≤ X 5 ∧ X 5 ≤ 870 ∧ 669 ≤ Y 5 ∧ Y 5 ≤ 865 ∧ 1339 ≤ X 11 ∧ 1339 ≤ Y 11 ∧ 553238 ≤ 599 * (X 1 - X 0) + 790 * (Y 1 - Y 0) ∧ 550350 ≤ 603 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1) ∧ 552048 ≤ 808 * (X 5 - X 1) + 621 * (Y 5 - Y 1) ∧ 575250 ≤ 851 * (X 3 - X 2) + 670 * (Y 3 - Y 2) ∧ 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
  have h0701 : 684 ≤ X 5 := by
    linarith only [h0000, h0002, h0004, h0028, h0031, h0032, h0633, h0647, h0680, h0689]
  have h0702 : X 5 ≤ 870 := by
    linarith only [h0014, h0017, h0018, h0043, h0045, h0047, h0663, h0664, h0682, h0698]
  have h0703 : 669 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0633, h0647, h0663, h0664]
  have h0704 : Y 5 ≤ 865 := by
    linarith only [h0028, h0031, h0032, h0043, h0045, h0047, h0680, h0682, h0689, h0698]
  have h0706 : 1339 ≤ X 11 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0040, h0047, h0633, h0647, h0663, h0664, h0682, h0698]
  have h0707 : 1339 ≤ Y 11 := by
    linarith only [h0000, h0002, h0004, h0014, h0017, h0018, h0040, h0045, h0633, h0647, h0663, h0664, h0682, h0698]
  have h0712 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0066, h0004]
    · linarith only [h0002, h0699, h0270, h0007]
    · linarith only [h0002, h0699, h0270, h0007]
    · norm_num
  have h0713 : X 0 ≤ 147 := by
    linarith only [h0712, h0700]
  have h0714 : 553238 ≤ 599 * (X 1 - X 0) + 790 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 153) (b := 446) (c := 290) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0713, h0002, h0699, h0004, h0700, h0270, h0007])
      (by linarith only [h0000, h0713, h0002, h0699, h0004, h0700, h0270, h0007])
      (by linarith only [h0000, h0713, h0002, h0699, h0004, h0700, h0270, h0007])
      (by linarith only [h0000, h0713, h0002, h0699, h0004, h0700, h0270, h0007])
    linarith only [step]
  have h0725 : 550350 ≤ 603 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 153) (b := 450) (c := (-500 : ℝ)) (d := (-283 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0700, h0270, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0700, h0270, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0700, h0270, h0007, h0054, h0048, h0010, h0050])
      (by linarith only [h0004, h0700, h0270, h0007, h0054, h0048, h0010, h0050])
    linarith only [step]
  have h0728 : 552048 ≤ 808 * (X 5 - X 1) + 621 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 238) (b := 570) (c := 169) (d := 452)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0700, h0270, h0007, h0701, h0702, h0703, h0704])
      (by linarith only [h0004, h0700, h0270, h0007, h0701, h0702, h0703, h0704])
      (by linarith only [h0004, h0700, h0270, h0007, h0701, h0702, h0703, h0704])
      (by linarith only [h0004, h0700, h0270, h0007, h0701, h0702, h0703, h0704])
    linarith only [step]
  have h0735 : 575250 ≤ 851 * (X 3 - X 2) + 670 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 601) (c := 170) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0054, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0054, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0054, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
      (by linarith only [h0054, h0048, h0010, h0050, h0012, h0013, h0014, h0015])
    linarith only [step]
  have h0744 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  exact ⟨h0701, h0702, h0703, h0704, h0706, h0707, h0714, h0725, h0728, h0735, h0744⟩

private theorem cut_213011312l_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0701 : 684 ≤ X 5)
    (h0702 : X 5 ≤ 870)
    (h0703 : 669 ≤ Y 5)
    (h0704 : Y 5 ≤ 865)
    (h0706 : 1339 ≤ X 11)
    (h0707 : 1339 ≤ Y 11)
    (h0714 : 553238 ≤ 599 * (X 1 - X 0) + 790 * (Y 1 - Y 0))
    (h0725 : 550350 ≤ 603 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1))
    (h0728 : 552048 ≤ 808 * (X 5 - X 1) + 621 * (Y 5 - Y 1))
    (h0735 : 575250 ≤ 851 * (X 3 - X 2) + 670 * (Y 3 - Y 2))
    (h0744 : 440000 ≤ 600 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3))
    : False := by
  have h0745 : 502565 ≤ (-646 : ℝ) * (X 5 - X 3) + 734 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-516 : ℝ)) (b := (-130 : ℝ)) (c := 169) (d := 565)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0701, h0702, h0703, h0704])
      (by linarith only [h0012, h0013, h0014, h0015, h0701, h0702, h0703, h0704])
      (by linarith only [h0012, h0013, h0014, h0015, h0701, h0702, h0703, h0704])
      (by linarith only [h0012, h0013, h0014, h0015, h0701, h0702, h0703, h0704])
    linarith only [step]
  have h0763 : 478765 ≤ 646 * (X 10 - X 5) + 666 * (Y 10 - Y 5) := by
    have step := scaled_secant (a := 130) (b := 516) (c := 135) (d := 531)
      (dp 5 10 (by decide))
      (by linarith only [h0701, h0702, h0703, h0704, h0040, h0041, h0042, h0043])
      (by linarith only [h0701, h0702, h0703, h0704, h0040, h0041, h0042, h0043])
      (by linarith only [h0701, h0702, h0703, h0704, h0040, h0041, h0042, h0043])
      (by linarith only [h0701, h0702, h0703, h0704, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0779 : 479000 ≤ 639 * (X 11 - X 10) + 639 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 139) (b := 500) (c := 139) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0706, h0045, h0707, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0706, h0045, h0707, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0706, h0045, h0707, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0706, h0045, h0707, h0047])
    linarith only [step]
  have h0780 : X 0 ≤ 11 := by
    linarith only [h0002, h0004, h0014, h0017, h0018, h0043, h0045, h0047, h0714, h0728, h0744, h0745, h0763, h0779]
  have h0781 : Y 0 ≤ 9 := by
    linarith only [h0000, h0004, h0014, h0017, h0018, h0043, h0045, h0047, h0714, h0728, h0744, h0745, h0763, h0779]
  have h0782 : X 1 ≤ 315 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0043, h0045, h0047, h0714, h0725, h0728, h0735, h0744, h0745, h0763, h0779]
  have h0783 : 461 ≤ Y 1 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0043, h0045, h0047, h0714, h0725, h0728, h0735, h0744, h0745, h0763, h0779]
  have h0784 : Y 1 ≤ 481 := by
    linarith only [h0004, h0014, h0017, h0018, h0043, h0045, h0047, h0728, h0744, h0745, h0763, h0779]
  have h0803 : False := by
    apply box_conflict (a := 315) (b := 481) (dp 0 1 (by decide))
    · linarith only [h0000, h0780, h0002, h0781, h0004, h0782, h0783, h0784]
    · linarith only [h0000, h0780, h0002, h0781, h0004, h0782, h0783, h0784]
    · linarith only [h0000, h0780, h0002, h0781, h0004, h0782, h0783, h0784]
    · linarith only [h0000, h0780, h0002, h0781, h0004, h0782, h0783, h0784]
    · norm_num
  exact h0803

private theorem case_213011312l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0048 : X 2 ≤ 750 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0050, h0053, h0054, h0064, h0066, h0067, h0078, h0081⟩ :=
    cut_213011312l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020
      h0021 h0022 h0023 h0048
  obtain ⟨h0135, h0149, h0165, h0166, h0201, h0202⟩ :=
    cut_213011312l_02 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018
      h0019 h0020 h0021 h0022 h0023 h0028 h0029 h0030 h0031 h0032 h0033 h0034
      h0035 h0048 h0050 h0053 h0054 h0064 h0066 h0067 h0078 h0081
  obtain ⟨h0270, h0271, h0272, h0273, h0287⟩ :=
    cut_213011312l_03 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018
      h0019 h0021 h0023 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0048
      h0050 h0053 h0054 h0064 h0066 h0135 h0149 h0165 h0166 h0201 h0202
  obtain ⟨h0341, h0355, h0371, h0372, h0388, h0390, h0397⟩ :=
    cut_213011312l_04 X Y dp
      h0000 h0002 h0004 h0007 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0021 h0023 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0040 h0041
      h0042 h0043 h0053 h0064 h0066 h0270 h0271 h0272 h0273 h0287
  obtain ⟨h0412, h0426, h0442, h0443, h0459, h0461, h0468, h0477, h0478⟩ :=
    cut_213011312l_05 X Y dp
      h0000 h0002 h0004 h0007 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0021 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0040 h0041 h0042
      h0043 h0044 h0045 h0046 h0047 h0053 h0064 h0066 h0270 h0341 h0355 h0371
      h0372 h0388 h0390 h0397
  obtain ⟨h0484, h0498, h0514, h0515, h0531, h0533, h0540, h0549, h0550, h0551⟩ :=
    cut_213011312l_06 X Y dp
      h0000 h0002 h0004 h0007 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0040 h0041 h0042 h0043
      h0044 h0045 h0046 h0047 h0053 h0064 h0066 h0270 h0412 h0426 h0442 h0443
      h0459 h0461 h0468 h0477 h0478
  obtain ⟨h0605, h0607, h0614, h0623, h0624, h0625, h0626⟩ :=
    cut_213011312l_07 X Y dp
      h0000 h0002 h0004 h0007 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0040 h0041 h0042 h0043
      h0044 h0045 h0046 h0047 h0053 h0064 h0066 h0270 h0484 h0498 h0514 h0515
      h0531 h0533 h0540 h0549 h0550 h0551
  obtain ⟨h0633, h0647, h0663, h0664, h0680, h0682, h0689, h0698, h0699, h0700⟩ :=
    cut_213011312l_08 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018
      h0019 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0040 h0041 h0042
      h0043 h0044 h0045 h0046 h0047 h0048 h0050 h0053 h0054 h0064 h0066 h0270
      h0605 h0607 h0614 h0623 h0624 h0625 h0626
  obtain ⟨h0701, h0702, h0703, h0704, h0706, h0707, h0714, h0725, h0728, h0735, h0744⟩ :=
    cut_213011312l_09 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018
      h0019 h0028 h0031 h0032 h0040 h0043 h0045 h0047 h0048 h0050 h0054 h0066
      h0270 h0633 h0647 h0663 h0664 h0680 h0682 h0689 h0698 h0699 h0700
  have h0803 :=
    cut_213011312l_10 X Y dp
      h0000 h0002 h0004 h0010 h0012 h0013 h0014 h0015 h0017 h0018 h0040 h0041
      h0042 h0043 h0045 h0047 h0701 h0702 h0703 h0704 h0706 h0707 h0714 h0725
      h0728 h0735 h0744
  exact h0803

private theorem cut_213011312r_01 (X Y : Fin 12 → ℝ)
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
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : Y 2 ≤ 26 ∧ 74 ≤ Y 3 ∧ 133 ≤ Y 6 ∧ 246 ≤ X 6 ∧ X 2 ≤ 181 ∧ 209 ≤ X 3 ∧ X 9 ≤ 181 ∧ 59 < (X 9 - X 8) := by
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
  have h0052 : 59 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0013, h0024, h0025]
    · linarith only [h0012, h0013, h0024, h0025]
    · norm_num
  have h0053 : 133 ≤ Y 6 := by
    linarith only [h0052, h0051]
  have h0054 : 46 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 107) (dp 10 6 (by decide))
    · linarith only [h0041, h0024]
    · linarith only [h0042, h0043, h0053, h0027]
    · linarith only [h0042, h0043, h0053, h0027]
    · norm_num
  have h0055 : 246 ≤ X 6 := by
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
  have h0059 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0060 : X 9 ≤ 181 := by
    linarith only [h0059, h0041]
  have h0061 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  exact ⟨h0050, h0051, h0053, h0055, h0057, h0058, h0060, h0061⟩

private theorem cut_213011312r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
    (h0025 : X 6 ≤ 300)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0051 : 74 ≤ Y 3)
    (h0053 : 133 ≤ Y 6)
    (h0055 : 246 ≤ X 6)
    (h0058 : 209 ≤ X 3)
    (h0060 : X 9 ≤ 181)
    (h0061 : 59 < (X 9 - X 8))
    : 119 ≤ X 9 ∧ Y 6 ≤ 181 ∧ 146 ≤ Y 6 ∧ X 10 ≤ 231 ∧ 269 ≤ X 6 ∧ Y 4 ≤ 28 ∧ X 9 ≤ 172 ∧ 59 < (X 4 - X 3) := by
  have h0062 : 119 ≤ X 9 := by
    linarith only [h0061, h0032]
  have h0063 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0055, h0025, h0040, h0041]
    · linarith only [h0055, h0025, h0040, h0041]
    · norm_num
  have h0064 : Y 6 ≤ 181 := by
    linarith only [h0063, h0043]
  have h0065 : 72 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0053]
    · linarith only [h0058, h0013, h0055, h0025]
    · linarith only [h0058, h0013, h0055, h0025]
    · norm_num
  have h0066 : 146 ≤ Y 6 := by
    linarith only [h0065, h0051]
  have h0067 : 69 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 94) (dp 10 6 (by decide))
    · linarith only [h0041, h0055]
    · linarith only [h0042, h0043, h0066, h0064]
    · linarith only [h0042, h0043, h0066, h0064]
    · norm_num
  have h0068 : X 10 ≤ 231 := by
    linarith only [h0067, h0025]
  have h0069 : 269 ≤ X 6 := by
    linarith only [h0067, h0040]
  have h0070 : 72 < (Y 3 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 3 - X 4)) (b := 91) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0019, h0051]
    · linarith only [h0016, h0017, h0058, h0013]
    · linarith only [h0016, h0017, h0058, h0013]
    · norm_num
  have h0071 : Y 4 ≤ 28 := by
    linarith only [h0070, h0015]
  have h0072 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0060, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0073 : X 9 ≤ 172 := by
    linarith only [h0072, h0068]
  have h0074 : 59 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 100) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0051, h0015, h0018, h0071]
    · linarith only [h0051, h0015, h0018, h0071]
    · norm_num
  exact ⟨h0062, h0064, h0066, h0068, h0069, h0071, h0073, h0074⟩

private theorem cut_213011312r_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0025 : X 6 ≤ 300)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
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
    (h0062 : 119 ≤ X 9)
    (h0064 : Y 6 ≤ 181)
    (h0066 : 146 ≤ Y 6)
    (h0068 : X 10 ≤ 231)
    (h0069 : 269 ≤ X 6)
    (h0071 : Y 4 ≤ 28)
    (h0073 : X 9 ≤ 172)
    (h0074 : 59 < (X 4 - X 3))
    : 205 ≤ Y 10 ∧ X 9 ≤ 164 ∧ 252 ≤ Y 9 ∧ 267 ≤ X 11 ∧ 264 ≤ Y 11 ∧ 20920 ≤ 118 * (X 3 - X 2) + 148 * (Y 3 - Y 2) ∧ 20748 ≤ 119 * (X 4 - X 3) + (-146 : ℝ) * (Y 4 - Y 3) := by
  have h0075 : 268 ≤ X 4 := by
    linarith only [h0074, h0058]
  have h0076 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0064, h0042]
    · linarith only [h0069, h0025, h0040, h0068]
    · linarith only [h0069, h0025, h0040, h0068]
    · norm_num
  have h0077 : 205 ≤ Y 10 := by
    linarith only [h0076, h0066]
  have h0078 : 67 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 95) (dp 9 10 (by decide))
    · linarith only [h0073, h0040]
    · linarith only [h0038, h0039, h0077, h0043]
    · linarith only [h0038, h0039, h0077, h0043]
    · norm_num
  have h0079 : X 9 ≤ 164 := by
    linarith only [h0078, h0068]
  have h0080 : 52 < (Y 9 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 9 - X 8)) (b := 104) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0035, h0038]
    · linarith only [h0032, h0033, h0062, h0079]
    · linarith only [h0032, h0033, h0062, h0079]
    · norm_num
  have h0081 : 252 ≤ Y 9 := by
    linarith only [h0080, h0034]
  have h0082 : 67 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 95) (dp 10 11 (by decide))
    · linarith only [h0068, h0044]
    · linarith only [h0077, h0043, h0046, h0047]
    · linarith only [h0077, h0043, h0046, h0047]
    · norm_num
  have h0083 : 267 ≤ X 11 := by
    linarith only [h0082, h0040]
  have h0084 : 59 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 100) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0046]
    · linarith only [h0040, h0068, h0083, h0045]
    · linarith only [h0040, h0068, h0083, h0045]
    · norm_num
  have h0085 : 264 ≤ Y 11 := by
    linarith only [h0084, h0077]
  have h0107 : 20920 ≤ 118 * (X 3 - X 2) + 148 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 28) (b := 90) (c := 48) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0048, h0057, h0010, h0050, h0058, h0013, h0051, h0015])
      (by linarith only [h0048, h0057, h0010, h0050, h0058, h0013, h0051, h0015])
      (by linarith only [h0048, h0057, h0010, h0050, h0058, h0013, h0051, h0015])
      (by linarith only [h0048, h0057, h0010, h0050, h0058, h0013, h0051, h0015])
    linarith only [step]
  have h0116 : 20748 ≤ 119 * (X 4 - X 3) + (-146 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 28) (b := 91) (c := (-100 : ℝ)) (d := (-46 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0058, h0013, h0051, h0015, h0075, h0017, h0018, h0071])
      (by linarith only [h0058, h0013, h0051, h0015, h0075, h0017, h0018, h0071])
      (by linarith only [h0058, h0013, h0051, h0015, h0075, h0017, h0018, h0071])
      (by linarith only [h0058, h0013, h0051, h0015, h0075, h0017, h0018, h0071])
    linarith only [step]
  exact ⟨h0077, h0079, h0081, h0083, h0085, h0107, h0116⟩

private theorem cut_213011312r_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0025 : X 6 ≤ 300)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0030 : 260 ≤ Y 7)
    (h0031 : Y 7 ≤ 300)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0051 : 74 ≤ Y 3)
    (h0058 : 209 ≤ X 3)
    (h0062 : 119 ≤ X 9)
    (h0064 : Y 6 ≤ 181)
    (h0066 : 146 ≤ Y 6)
    (h0068 : X 10 ≤ 231)
    (h0069 : 269 ≤ X 6)
    (h0077 : 205 ≤ Y 10)
    (h0079 : X 9 ≤ 164)
    (h0081 : 252 ≤ Y 9)
    (h0083 : 267 ≤ X 11)
    (h0085 : 264 ≤ Y 11)
    (h0107 : 20920 ≤ 118 * (X 3 - X 2) + 148 * (Y 3 - Y 2))
    (h0116 : 20748 ≤ 119 * (X 4 - X 3) + (-146 : ℝ) * (Y 4 - Y 3))
    : 21161 ≤ 120 * (X 6 - X 3) + 153 * (Y 6 - Y 3) ∧ 19656 ≤ (-138 : ℝ) * (X 10 - X 6) + 118 * (Y 10 - Y 6) ∧ 25359 ≤ (-2 : ℝ) * (X 11 - X 6) + 237 * (Y 11 - Y 6) ∧ 19480 ≤ 136 * (X 11 - X 10) + 119 * (Y 11 - Y 10) ∧ 286 ≤ X 6 ∧ 161 ≤ Y 6 ∧ X 8 ≤ 96 ∧ Y 8 ≤ 226 ∧ X 9 ≤ 141 ∧ 278 ≤ Y 9 := by
  have h0118 : 21161 ≤ 120 * (X 6 - X 3) + 153 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := 29) (b := 91) (c := 46) (d := 107)
      (dp 3 6 (by decide))
      (by linarith only [h0058, h0013, h0051, h0015, h0069, h0025, h0066, h0064])
      (by linarith only [h0058, h0013, h0051, h0015, h0069, h0025, h0066, h0064])
      (by linarith only [h0058, h0013, h0051, h0015, h0069, h0025, h0066, h0064])
      (by linarith only [h0058, h0013, h0051, h0015, h0069, h0025, h0066, h0064])
    linarith only [step]
  have h0140 : 19656 ≤ (-138 : ℝ) * (X 10 - X 6) + 118 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-38 : ℝ)) (c := 24) (d := 94)
      (dp 6 10 (by decide))
      (by linarith only [h0069, h0025, h0066, h0064, h0040, h0068, h0077, h0043])
      (by linarith only [h0069, h0025, h0066, h0064, h0040, h0068, h0077, h0043])
      (by linarith only [h0069, h0025, h0066, h0064, h0040, h0068, h0077, h0043])
      (by linarith only [h0069, h0025, h0066, h0064, h0040, h0068, h0077, h0043])
    linarith only [step]
  have h0141 : 25359 ≤ (-2 : ℝ) * (X 11 - X 6) + 237 * (Y 11 - Y 6) := by
    have step := scaled_secant (a := (-33 : ℝ)) (b := 31) (c := 83) (d := 154)
      (dp 6 11 (by decide))
      (by linarith only [h0069, h0025, h0066, h0064, h0083, h0045, h0085, h0047])
      (by linarith only [h0069, h0025, h0066, h0064, h0083, h0045, h0085, h0047])
      (by linarith only [h0069, h0025, h0066, h0064, h0083, h0045, h0085, h0047])
      (by linarith only [h0069, h0025, h0066, h0064, h0083, h0045, h0085, h0047])
    linarith only [step]
  have h0142 : 17600 ≤ 120 * (X 8 - X 7) + (-120 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 20) (b := 100) (c := (-100 : ℝ)) (d := (-20 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0146 : 16776 ≤ 123 * (X 9 - X 8) + 112 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 19) (b := 104) (c := 12) (d := 100)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0062, h0079, h0081, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0062, h0079, h0081, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0062, h0079, h0081, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0062, h0079, h0081, h0039])
    linarith only [step]
  have h0149 : 18772 ≤ 148 * (X 10 - X 9) + (-107 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 36) (b := 112) (c := (-95 : ℝ)) (d := (-12 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0062, h0079, h0081, h0039, h0040, h0068, h0077, h0043])
      (by linarith only [h0062, h0079, h0081, h0039, h0040, h0068, h0077, h0043])
      (by linarith only [h0062, h0079, h0081, h0039, h0040, h0068, h0077, h0043])
      (by linarith only [h0062, h0079, h0081, h0039, h0040, h0068, h0077, h0043])
    linarith only [step]
  have h0151 : 19480 ≤ 136 * (X 11 - X 10) + 119 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 36) (b := 100) (c := 24) (d := 95)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0068, h0077, h0043, h0083, h0045, h0085, h0047])
      (by linarith only [h0040, h0068, h0077, h0043, h0083, h0045, h0085, h0047])
      (by linarith only [h0040, h0068, h0077, h0043, h0083, h0045, h0085, h0047])
      (by linarith only [h0040, h0068, h0077, h0043, h0083, h0045, h0085, h0047])
    linarith only [step]
  have h0157 : 286 ≤ X 6 := by
    linarith only [h0048, h0010, h0017, h0018, h0062, h0039, h0043, h0107, h0116, h0118, h0140, h0149]
  have h0158 : 161 ≤ Y 6 := by
    linarith only [h0048, h0010, h0017, h0018, h0025, h0107, h0116, h0118]
  have h0159 : X 8 ≤ 96 := by
    linarith only [h0048, h0010, h0017, h0018, h0025, h0034, h0039, h0045, h0047, h0107, h0116, h0118, h0140, h0146, h0149, h0151]
  have h0160 : Y 8 ≤ 226 := by
    linarith only [h0048, h0010, h0017, h0018, h0025, h0028, h0031, h0039, h0045, h0047, h0107, h0116, h0118, h0140, h0142, h0146, h0149, h0151]
  have h0161 : X 9 ≤ 141 := by
    linarith only [h0048, h0010, h0017, h0018, h0025, h0039, h0045, h0047, h0107, h0116, h0118, h0140, h0149, h0151]
  have h0162 : 278 ≤ Y 9 := by
    linarith only [h0048, h0010, h0017, h0018, h0025, h0032, h0034, h0045, h0047, h0107, h0116, h0118, h0140, h0146, h0149, h0151]
  exact ⟨h0118, h0140, h0141, h0151, h0157, h0158, h0159, h0160, h0161, h0162⟩

private theorem cut_213011312r_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0025 : X 6 ≤ 300)
    (h0032 : 60 ≤ X 8)
    (h0034 : 200 ≤ Y 8)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0062 : 119 ≤ X 9)
    (h0064 : Y 6 ≤ 181)
    (h0083 : 267 ≤ X 11)
    (h0107 : 20920 ≤ 118 * (X 3 - X 2) + 148 * (Y 3 - Y 2))
    (h0116 : 20748 ≤ 119 * (X 4 - X 3) + (-146 : ℝ) * (Y 4 - Y 3))
    (h0118 : 21161 ≤ 120 * (X 6 - X 3) + 153 * (Y 6 - Y 3))
    (h0140 : 19656 ≤ (-138 : ℝ) * (X 10 - X 6) + 118 * (Y 10 - Y 6))
    (h0141 : 25359 ≤ (-2 : ℝ) * (X 11 - X 6) + 237 * (Y 11 - Y 6))
    (h0151 : 19480 ≤ 136 * (X 11 - X 10) + 119 * (Y 11 - Y 10))
    (h0157 : 286 ≤ X 6)
    (h0158 : 161 ≤ Y 6)
    (h0159 : X 8 ≤ 96)
    (h0160 : Y 8 ≤ 226)
    (h0161 : X 9 ≤ 141)
    (h0162 : 278 ≤ Y 9)
    : 267 ≤ Y 11 ∧ Y 8 ≤ 217 ∧ 283 ≤ Y 9 ∧ X 8 ≤ 82 ∧ 220 ≤ Y 10 ∧ X 10 ≤ 216 ∧ 284 ≤ X 11 := by
  have h0163 : X 10 ≤ 218 := by
    linarith only [h0048, h0010, h0017, h0018, h0025, h0045, h0047, h0107, h0116, h0118, h0140, h0151]
  have h0164 : 210 ≤ Y 10 := by
    linarith only [h0048, h0010, h0017, h0018, h0025, h0040, h0107, h0116, h0118, h0140]
  have h0165 : 267 ≤ Y 11 := by
    linarith only [h0048, h0010, h0017, h0018, h0025, h0040, h0107, h0116, h0118, h0140, h0141, h0151]
  have h0166 : 83 < (Y 9 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 9 - X 8)) (b := 81) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0160, h0162]
    · linarith only [h0032, h0159, h0062, h0161]
    · linarith only [h0032, h0159, h0062, h0161]
    · norm_num
  have h0167 : Y 8 ≤ 217 := by
    linarith only [h0166, h0039]
  have h0168 : 283 ≤ Y 9 := by
    linarith only [h0166, h0034]
  have h0169 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0159, h0062]
    · linarith only [h0034, h0167, h0168, h0039]
    · linarith only [h0034, h0167, h0168, h0039]
    · norm_num
  have h0170 : X 8 ≤ 82 := by
    linarith only [h0169, h0161]
  have h0175 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0064, h0164]
    · linarith only [h0157, h0025, h0040, h0163]
    · linarith only [h0157, h0025, h0040, h0163]
    · norm_num
  have h0176 : 220 ≤ Y 10 := by
    linarith only [h0175, h0158]
  have h0177 : 84 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 80) (dp 10 11 (by decide))
    · linarith only [h0163, h0083]
    · linarith only [h0176, h0043, h0165, h0047]
    · linarith only [h0176, h0043, h0165, h0047]
    · norm_num
  have h0178 : X 10 ≤ 216 := by
    linarith only [h0177, h0045]
  have h0179 : 284 ≤ X 11 := by
    linarith only [h0177, h0040]
  exact ⟨h0165, h0167, h0168, h0170, h0176, h0178, h0179⟩

private theorem cut_213011312r_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0025 : X 6 ≤ 300)
    (h0032 : 60 ≤ X 8)
    (h0034 : 200 ≤ Y 8)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0062 : 119 ≤ X 9)
    (h0064 : Y 6 ≤ 181)
    (h0157 : 286 ≤ X 6)
    (h0158 : 161 ≤ Y 6)
    (h0161 : X 9 ≤ 141)
    (h0165 : 267 ≤ Y 11)
    (h0167 : Y 8 ≤ 217)
    (h0168 : 283 ≤ Y 9)
    (h0170 : X 8 ≤ 82)
    (h0176 : 220 ≤ Y 10)
    (h0178 : X 10 ≤ 216)
    (h0179 : 284 ≤ X 11)
    : X 9 ≤ 132 ∧ 203 ≤ X 10 ∧ 291 ≤ Y 9 ∧ Y 6 ≤ 176 ∧ 225 ≤ Y 10 ∧ Y 10 ≤ 236 ∧ 289 ≤ Y 11 := by
  have h0180 : 59 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 100) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0165]
    · linarith only [h0040, h0178, h0179, h0045]
    · linarith only [h0040, h0178, h0179, h0045]
    · norm_num
  have h0181 : 279 ≤ Y 11 := by
    linarith only [h0180, h0176]
  have h0182 : 84 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 80) (dp 9 10 (by decide))
    · linarith only [h0161, h0040]
    · linarith only [h0168, h0039, h0176, h0043]
    · linarith only [h0168, h0039, h0176, h0043]
    · norm_num
  have h0183 : X 9 ≤ 132 := by
    linarith only [h0182, h0178]
  have h0184 : 203 ≤ X 10 := by
    linarith only [h0182, h0062]
  have h0185 : 91 < (Y 9 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 9 - X 8)) (b := 72) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0167, h0168]
    · linarith only [h0032, h0170, h0062, h0183]
    · linarith only [h0032, h0170, h0062, h0183]
    · norm_num
  have h0187 : 291 ≤ Y 9 := by
    linarith only [h0185, h0034]
  have h0188 : 64 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 97) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0064, h0176]
    · linarith only [h0157, h0025, h0184, h0178]
    · linarith only [h0157, h0025, h0184, h0178]
    · norm_num
  have h0189 : Y 6 ≤ 176 := by
    linarith only [h0188, h0043]
  have h0190 : 225 ≤ Y 10 := by
    linarith only [h0188, h0158]
  have h0191 : 64 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 97) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0181]
    · linarith only [h0184, h0178, h0179, h0045]
    · linarith only [h0184, h0178, h0179, h0045]
    · norm_num
  have h0192 : Y 10 ≤ 236 := by
    linarith only [h0191, h0047]
  have h0193 : 289 ≤ Y 11 := by
    linarith only [h0191, h0190]
  exact ⟨h0183, h0184, h0187, h0189, h0190, h0192, h0193⟩

private theorem cut_213011312r_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0025 : X 6 ≤ 300)
    (h0039 : Y 9 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0062 : 119 ≤ X 9)
    (h0157 : 286 ≤ X 6)
    (h0158 : 161 ≤ Y 6)
    (h0178 : X 10 ≤ 216)
    (h0179 : 284 ≤ X 11)
    (h0183 : X 9 ≤ 132)
    (h0184 : 203 ≤ X 10)
    (h0187 : 291 ≤ Y 9)
    (h0189 : Y 6 ≤ 176)
    (h0190 : 225 ≤ Y 10)
    (h0192 : Y 10 ≤ 236)
    (h0193 : 289 ≤ Y 11)
    : False := by
  have h0194 : 89 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 75) (dp 10 11 (by decide))
    · linarith only [h0178, h0179]
    · linarith only [h0190, h0192, h0193, h0047]
    · linarith only [h0190, h0192, h0193, h0047]
    · norm_num
  have h0195 : X 10 ≤ 211 := by
    linarith only [h0194, h0045]
  have h0197 : 89 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 75) (dp 9 10 (by decide))
    · linarith only [h0183, h0184]
    · linarith only [h0187, h0039, h0190, h0192]
    · linarith only [h0187, h0039, h0190, h0192]
    · norm_num
  have h0198 : X 9 ≤ 122 := by
    linarith only [h0197, h0195]
  have h0199 : 208 ≤ X 10 := by
    linarith only [h0197, h0062]
  have h0207 : 71 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 92) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0189, h0190]
    · linarith only [h0157, h0025, h0199, h0195]
    · linarith only [h0157, h0025, h0199, h0195]
    · norm_num
  have h0209 : 232 ≤ Y 10 := by
    linarith only [h0207, h0158]
  have h0210 : False := by
    apply box_conflict (a := 92) (b := 68) (dp 9 10 (by decide))
    · linarith only [h0062, h0198, h0187, h0039, h0199, h0195, h0209, h0192]
    · linarith only [h0062, h0198, h0187, h0039, h0199, h0195, h0209, h0192]
    · linarith only [h0062, h0198, h0187, h0039, h0199, h0195, h0209, h0192]
    · linarith only [h0062, h0198, h0187, h0039, h0199, h0195, h0209, h0192]
    · norm_num
  exact h0210

private theorem case_213011312r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p4 : (13 : ℝ) ≤ x 4 ∧ x 4 ≤ 15 ∧ (0 : ℝ) ≤ y 4 ∧ y 4 ≤ 2 := by
    have h := fit 4
    change ((13 : ℕ) : ℝ) ≤ x 4 ∧ x 4 ≤ ((15 : ℕ) : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ y 4 ∧ y 4 ≤ ((2 : ℕ) : ℝ) at h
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
    cut_213011312r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027 h0033
      h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0048
  obtain ⟨h0062, h0064, h0066, h0068, h0069, h0071, h0073, h0074⟩ :=
    cut_213011312r_02 X Y dp
      h0013 h0015 h0016 h0017 h0018 h0019 h0025 h0027 h0032 h0038 h0039 h0040
      h0041 h0042 h0043 h0051 h0053 h0055 h0058 h0060 h0061
  obtain ⟨h0077, h0079, h0081, h0083, h0085, h0107, h0116⟩ :=
    cut_213011312r_03 X Y dp
      h0010 h0013 h0015 h0017 h0018 h0025 h0032 h0033 h0034 h0035 h0038 h0039
      h0040 h0042 h0043 h0044 h0045 h0046 h0047 h0048 h0050 h0051 h0057 h0058
      h0062 h0064 h0066 h0068 h0069 h0071 h0073 h0074
  obtain ⟨h0118, h0140, h0141, h0151, h0157, h0158, h0159, h0160, h0161, h0162⟩ :=
    cut_213011312r_04 X Y dp
      h0010 h0013 h0015 h0017 h0018 h0025 h0028 h0029 h0030 h0031 h0032 h0033
      h0034 h0035 h0039 h0040 h0043 h0045 h0047 h0048 h0051 h0058 h0062 h0064
      h0066 h0068 h0069 h0077 h0079 h0081 h0083 h0085 h0107 h0116
  obtain ⟨h0165, h0167, h0168, h0170, h0176, h0178, h0179⟩ :=
    cut_213011312r_05 X Y dp
      h0010 h0017 h0018 h0025 h0032 h0034 h0039 h0040 h0043 h0045 h0047 h0048
      h0062 h0064 h0083 h0107 h0116 h0118 h0140 h0141 h0151 h0157 h0158 h0159
      h0160 h0161 h0162
  obtain ⟨h0183, h0184, h0187, h0189, h0190, h0192, h0193⟩ :=
    cut_213011312r_06 X Y dp
      h0025 h0032 h0034 h0039 h0040 h0043 h0045 h0047 h0062 h0064 h0157 h0158
      h0161 h0165 h0167 h0168 h0170 h0176 h0178 h0179
  have h0210 :=
    cut_213011312r_07 X Y dp
      h0025 h0039 h0045 h0047 h0062 h0157 h0158 h0178 h0179 h0183 h0184 h0187
      h0189 h0190 h0192 h0193
  exact h0210

/-- Closed corner boxes for `213 / 011 / 312` force a six-point strip. -/
theorem grid_pattern_213011312 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_213011312l x y fit sep h0).elim
  · exact (case_213011312r x y fit sep h0).elim

private theorem cut_213011331_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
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
    : Y 10 ≤ 217 ∧ Y 5 ≤ 158 ∧ X 5 ≤ 177 ∧ 123 ≤ X 5 := by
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
  have h0060 : 63 < (X 3 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 5)) (b := 98) (dp 5 3 (by decide))
    · linarith only [h0021, h0012]
    · linarith only [h0022, h0057, h0014, h0015]
    · linarith only [h0022, h0057, h0014, h0015]
    · norm_num
  have h0061 : X 5 ≤ 177 := by
    linarith only [h0060, h0013]
  have h0062 : 63 < (X 5 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 1)) (b := 98) (dp 1 5 (by decide))
    · linarith only [h0005, h0020]
    · linarith only [h0006, h0007, h0022, h0057]
    · linarith only [h0006, h0007, h0022, h0057]
    · norm_num
  have h0063 : 123 ≤ X 5 := by
    linarith only [h0062, h0004]
  exact ⟨h0055, h0057, h0061, h0063⟩

private theorem cut_213011331_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0055 : Y 10 ≤ 217)
    (h0057 : Y 5 ≤ 158)
    (h0061 : X 5 ≤ 177)
    (h0063 : 123 ≤ X 5)
    : False := by
  have h0066 : 87 < (Y 10 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 10 - X 5)) (b := 77) (by simpa only [add_comm] using dp 5 10 (by decide : (5 : Fin 12) ≠ 10))
    · linarith only [h0057, h0042]
    · linarith only [h0063, h0061, h0040, h0041]
    · linarith only [h0063, h0061, h0040, h0041]
    · norm_num
  have h0067 : Y 5 ≤ 130 := by
    linarith only [h0066, h0055]
  have h0068 : 93 < (X 3 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 5)) (b := 70) (dp 5 3 (by decide))
    · linarith only [h0061, h0012]
    · linarith only [h0022, h0067, h0014, h0015]
    · linarith only [h0022, h0067, h0014, h0015]
    · norm_num
  have h0069 : X 5 ≤ 147 := by
    linarith only [h0068, h0013]
  have h0071 : False := by
    apply box_conflict (a := 87) (b := 70) (dp 1 5 (by decide))
    · linarith only [h0004, h0005, h0006, h0007, h0063, h0069, h0022, h0067]
    · linarith only [h0004, h0005, h0006, h0007, h0063, h0069, h0022, h0067]
    · linarith only [h0004, h0005, h0006, h0007, h0063, h0069, h0022, h0067]
    · linarith only [h0004, h0005, h0006, h0007, h0063, h0069, h0022, h0067]
    · norm_num
  exact h0071

private theorem case_213011331 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 3, 3, 1] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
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
  have h0006 : 60 ≤ Y 1 := by
    dsimp only [Y]
    linarith only [p1.2.2.1]
  have h0007 : Y 1 ≤ 100 := by
    dsimp only [Y]
    linarith only [p1.2.2.2]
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
  obtain ⟨h0055, h0057, h0061, h0063⟩ :=
    cut_213011331_01 X Y dp
      h0004 h0005 h0006 h0007 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023
      h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0071 :=
    cut_213011331_02 X Y dp
      h0004 h0005 h0006 h0007 h0012 h0013 h0014 h0015 h0022 h0040 h0041 h0042
      h0055 h0057 h0061 h0063
  exact h0071

/-- Closed corner boxes for `213 / 011 / 331` force a six-point strip. -/
theorem grid_pattern_213011331 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 3, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_213011331 x y fit sep).elim

private theorem cut_213101212l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_213101212l_02 (X Y : Fin 12 → ℝ)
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

private theorem case_213101212l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_213101212l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0028
      h0029 h0030 h0031 h0048
  have h0065 :=
    cut_213101212l_02 X Y dp
      h0004 h0005 h0021 h0031 h0051 h0057 h0058 h0061 h0062
  exact h0065

private theorem cut_213101212r_01 (X Y : Fin 12 → ℝ)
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
    (h0048 : 150 ≤ X 2)
    : 74 ≤ Y 3 ∧ 133 ≤ Y 6 ∧ 246 ≤ X 6 ∧ 209 ≤ X 3 ∧ X 9 ≤ 181 ∧ 119 ≤ X 9 := by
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
  have h0052 : 59 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0013, h0024, h0025]
    · linarith only [h0012, h0013, h0024, h0025]
    · norm_num
  have h0053 : 133 ≤ Y 6 := by
    linarith only [h0052, h0051]
  have h0054 : 46 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 107) (dp 10 6 (by decide))
    · linarith only [h0041, h0024]
    · linarith only [h0042, h0043, h0053, h0027]
    · linarith only [h0042, h0043, h0053, h0027]
    · norm_num
  have h0055 : 246 ≤ X 6 := by
    linarith only [h0054, h0040]
  have h0056 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0050, h0051, h0015]
    · linarith only [h0010, h0050, h0051, h0015]
    · norm_num
  have h0058 : 209 ≤ X 3 := by
    linarith only [h0056, h0048]
  have h0059 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0060 : X 9 ≤ 181 := by
    linarith only [h0059, h0041]
  have h0061 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0062 : 119 ≤ X 9 := by
    linarith only [h0061, h0032]
  exact ⟨h0051, h0053, h0055, h0058, h0060, h0062⟩

private theorem cut_213101212r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0025 : X 6 ≤ 300)
    (h0027 : Y 6 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0051 : 74 ≤ Y 3)
    (h0053 : 133 ≤ Y 6)
    (h0055 : 246 ≤ X 6)
    (h0058 : 209 ≤ X 3)
    (h0060 : X 9 ≤ 181)
    : Y 6 ≤ 181 ∧ 146 ≤ Y 6 ∧ X 10 ≤ 231 ∧ 269 ≤ X 6 ∧ 205 ≤ Y 10 ∧ X 9 ≤ 164 := by
  have h0063 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0055, h0025, h0040, h0041]
    · linarith only [h0055, h0025, h0040, h0041]
    · norm_num
  have h0064 : Y 6 ≤ 181 := by
    linarith only [h0063, h0043]
  have h0069 : 72 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0053]
    · linarith only [h0058, h0013, h0055, h0025]
    · linarith only [h0058, h0013, h0055, h0025]
    · norm_num
  have h0070 : 146 ≤ Y 6 := by
    linarith only [h0069, h0051]
  have h0071 : 69 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 94) (dp 10 6 (by decide))
    · linarith only [h0041, h0055]
    · linarith only [h0042, h0043, h0070, h0064]
    · linarith only [h0042, h0043, h0070, h0064]
    · norm_num
  have h0072 : X 10 ≤ 231 := by
    linarith only [h0071, h0025]
  have h0073 : 269 ≤ X 6 := by
    linarith only [h0071, h0040]
  have h0076 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0060, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0077 : X 9 ≤ 172 := by
    linarith only [h0076, h0072]
  have h0080 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0064, h0042]
    · linarith only [h0073, h0025, h0040, h0072]
    · linarith only [h0073, h0025, h0040, h0072]
    · norm_num
  have h0081 : 205 ≤ Y 10 := by
    linarith only [h0080, h0070]
  have h0082 : 67 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 95) (dp 9 10 (by decide))
    · linarith only [h0077, h0040]
    · linarith only [h0038, h0039, h0081, h0043]
    · linarith only [h0038, h0039, h0081, h0043]
    · norm_num
  have h0083 : X 9 ≤ 164 := by
    linarith only [h0082, h0072]
  exact ⟨h0064, h0070, h0072, h0073, h0081, h0083⟩

private theorem cut_213101212r_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0025 : X 6 ≤ 300)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 260 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0062 : 119 ≤ X 9)
    (h0064 : Y 6 ≤ 181)
    (h0070 : 146 ≤ Y 6)
    (h0072 : X 10 ≤ 231)
    (h0073 : 269 ≤ X 6)
    (h0081 : 205 ≤ Y 10)
    (h0083 : X 9 ≤ 164)
    : False := by
  have h0084 : 52 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 104) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0034]
    · linarith only [h0062, h0083, h0032, h0033]
    · linarith only [h0062, h0083, h0032, h0033]
    · norm_num
  have h0085 : Y 9 ≤ 248 := by
    linarith only [h0084, h0035]
  have h0086 : 108 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 43) (dp 9 10 (by decide))
    · linarith only [h0083, h0040]
    · linarith only [h0038, h0085, h0081, h0043]
    · linarith only [h0038, h0085, h0081, h0043]
    · norm_num
  have h0088 : 227 ≤ X 10 := by
    linarith only [h0086, h0062]
  have h0092 : 90 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 73) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0046]
    · linarith only [h0088, h0072, h0044, h0045]
    · linarith only [h0088, h0072, h0044, h0045]
    · norm_num
  have h0093 : Y 10 ≤ 210 := by
    linarith only [h0092, h0047]
  have h0095 : False := by
    apply box_conflict (a := 73) (b := 64) (dp 6 10 (by decide))
    · linarith only [h0073, h0025, h0070, h0064, h0088, h0072, h0081, h0093]
    · linarith only [h0073, h0025, h0070, h0064, h0088, h0072, h0081, h0093]
    · linarith only [h0073, h0025, h0070, h0064, h0088, h0072, h0081, h0093]
    · linarith only [h0073, h0025, h0070, h0064, h0088, h0072, h0081, h0093]
    · norm_num
  exact h0095

private theorem case_213101212r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0051, h0053, h0055, h0058, h0060, h0062⟩ :=
    cut_213101212r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027 h0032
      h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0048
  obtain ⟨h0064, h0070, h0072, h0073, h0081, h0083⟩ :=
    cut_213101212r_02 X Y dp
      h0013 h0015 h0025 h0027 h0038 h0039 h0040 h0041 h0042 h0043 h0051 h0053
      h0055 h0058 h0060
  have h0095 :=
    cut_213101212r_03 X Y dp
      h0025 h0032 h0033 h0034 h0035 h0038 h0039 h0040 h0043 h0044 h0045 h0046
      h0047 h0062 h0064 h0070 h0072 h0073 h0081 h0083
  exact h0095

/-- Closed corner boxes for `213 / 101 / 212` force a six-point strip. -/
theorem grid_pattern_213101212 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_213101212l x y fit sep h0).elim
  · exact (case_213101212r x y fit sep h0).elim

private theorem cut_312101122_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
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
    (h0036 : 160 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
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
  have h0051 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0024, h0025, h0040, h0041]
    · linarith only [h0024, h0025, h0040, h0041]
    · norm_num
  have h0052 : Y 6 ≤ 157 := by
    linarith only [h0051, h0049]
  have h0053 : 64 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 97) (dp 6 4 (by decide))
    · linarith only [h0025, h0016]
    · linarith only [h0026, h0052, h0018, h0019]
    · linarith only [h0026, h0052, h0018, h0019]
    · norm_num
  have h0054 : X 6 ≤ 236 := by
    linarith only [h0053, h0017]
  have h0056 : 109 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 40) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0052, h0042]
    · linarith only [h0024, h0054, h0040, h0041]
    · linarith only [h0024, h0054, h0040, h0041]
    · norm_num
  have h0057 : Y 6 ≤ 107 := by
    linarith only [h0056, h0049]
  have h0059 : False := by
    apply box_conflict (a := 40) (b := 107) (dp 3 6 (by decide))
    · linarith only [h0012, h0013, h0014, h0015, h0024, h0054, h0026, h0057]
    · linarith only [h0012, h0013, h0014, h0015, h0024, h0054, h0026, h0057]
    · linarith only [h0012, h0013, h0014, h0015, h0024, h0054, h0026, h0057]
    · linarith only [h0012, h0013, h0014, h0015, h0024, h0054, h0026, h0057]
    · norm_num
  exact h0059

private theorem case_312101122 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 1, 1, 2, 2] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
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
  have p9 : (8 : ℝ) ≤ x 9 ∧ x 9 ≤ 10 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((8 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((10 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (10 : ℝ) ≤ y 10 ∧ y 10 ≤ 12 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((12 : ℕ) : ℝ) at h
    norm_num at h
    exact h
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
  have h0036 : 160 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 200 := by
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
  have h0059 :=
    cut_312101122_01 X Y dp
      h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  exact h0059

/-- Closed corner boxes for `312 / 101 / 122` force a six-point strip. -/
theorem grid_pattern_312101122 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 1, 1, 2, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312101122 x y fit sep).elim

private theorem cut_312102220_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 100 ≤ X 10)
    (h0041 : X 10 ≤ 140)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : Y 10 ≤ 216 ∧ 119 ≤ X 10 ∧ Y 5 ≤ 158 ∧ X 0 ≤ 37 ∧ 63 ≤ X 5 := by
  have h0048 : 84 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 80) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0038]
    · linarith only [h0040, h0041, h0036, h0037]
    · linarith only [h0040, h0041, h0036, h0037]
    · norm_num
  have h0049 : Y 10 ≤ 216 := by
    linarith only [h0048, h0039]
  have h0050 : 284 ≤ Y 9 := by
    linarith only [h0048, h0042]
  have h0054 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0050, h0039, h0042, h0049]
    · linarith only [h0050, h0039, h0042, h0049]
    · norm_num
  have h0055 : X 9 ≤ 81 := by
    linarith only [h0054, h0041]
  have h0056 : 119 ≤ X 10 := by
    linarith only [h0054, h0036]
  have h0062 : 83 < (Y 9 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 9 - X 8)) (b := 81) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0035, h0050]
    · linarith only [h0032, h0033, h0036, h0055]
    · linarith only [h0032, h0033, h0036, h0055]
    · norm_num
  have h0063 : Y 8 ≤ 217 := by
    linarith only [h0062, h0039]
  have h0064 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0033]
    · linarith only [h0020, h0021, h0032, h0033]
    · norm_num
  have h0065 : Y 5 ≤ 158 := by
    linarith only [h0064, h0063]
  have h0066 : 63 < (X 5 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 0)) (b := 98) (dp 0 5 (by decide))
    · linarith only [h0001, h0020]
    · linarith only [h0002, h0003, h0022, h0065]
    · linarith only [h0002, h0003, h0022, h0065]
    · norm_num
  have h0067 : X 0 ≤ 37 := by
    linarith only [h0066, h0021]
  have h0068 : 63 ≤ X 5 := by
    linarith only [h0066, h0000]
  exact ⟨h0049, h0056, h0065, h0067, h0068⟩

private theorem cut_312102220_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0041 : X 10 ≤ 140)
    (h0042 : 200 ≤ Y 10)
    (h0049 : Y 10 ≤ 216)
    (h0056 : 119 ≤ X 10)
    (h0065 : Y 5 ≤ 158)
    (h0067 : X 0 ≤ 37)
    (h0068 : 63 ≤ X 5)
    : False := by
  have h0069 : 87 < (Y 10 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 10 - X 5)) (b := 77) (by simpa only [add_comm] using dp 5 10 (by decide : (5 : Fin 12) ≠ 10))
    · linarith only [h0065, h0042]
    · linarith only [h0068, h0021, h0056, h0041]
    · linarith only [h0068, h0021, h0056, h0041]
    · norm_num
  have h0070 : Y 5 ≤ 129 := by
    linarith only [h0069, h0049]
  have h0071 : 94 < (X 5 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 0)) (b := 69) (dp 0 5 (by decide))
    · linarith only [h0067, h0068]
    · linarith only [h0002, h0003, h0022, h0070]
    · linarith only [h0002, h0003, h0022, h0070]
    · norm_num
  have h0072 : X 0 ≤ 6 := by
    linarith only [h0071, h0021]
  have h0073 : 94 ≤ X 5 := by
    linarith only [h0071, h0000]
  have h0074 : 59 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 100) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0022]
    · linarith only [h0000, h0072, h0073, h0021]
    · linarith only [h0000, h0072, h0073, h0021]
    · norm_num
  have h0076 : 119 ≤ Y 5 := by
    linarith only [h0074, h0002]
  have h0077 : False := by
    apply box_conflict (a := 46) (b := 97) (dp 5 10 (by decide))
    · linarith only [h0073, h0021, h0076, h0070, h0056, h0041, h0042, h0049]
    · linarith only [h0073, h0021, h0076, h0070, h0056, h0041, h0042, h0049]
    · linarith only [h0073, h0021, h0076, h0070, h0056, h0041, h0042, h0049]
    · linarith only [h0073, h0021, h0076, h0070, h0056, h0041, h0042, h0049]
    · norm_num
  exact h0077

private theorem case_312102220 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 2, 2, 2, 0] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p0 : (0 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ (3 : ℝ) ≤ y 0 ∧ y 0 ≤ 5 := by
    have h := fit 0
    change ((0 : ℕ) : ℝ) ≤ x 0 ∧ x 0 ≤ ((2 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((5 : ℕ) : ℝ) at h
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
  obtain ⟨h0049, h0056, h0065, h0067, h0068⟩ :=
    cut_312102220_01 X Y dp
      h0000 h0001 h0002 h0003 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0077 :=
    cut_312102220_02 X Y dp
      h0000 h0002 h0003 h0021 h0022 h0041 h0042 h0049 h0056 h0065 h0067 h0068
  exact h0077

/-- Closed corner boxes for `312 / 102 / 220` force a six-point strip. -/
theorem grid_pattern_312102220 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 2, 2, 2, 0] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312102220 x y fit sep).elim

private theorem cut_312111121_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 200 ≤ X 11)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    : 219 ≤ X 11 ∧ Y 6 ≤ 181 ∧ 119 ≤ Y 7 ∧ 119 ≤ X 2 ∧ Y 2 ≤ 98 ∧ 63 < (X 3 - X 2) := by
  have h0048 : 59 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 100) (dp 10 11 (by decide))
    · linarith only [h0041, h0044]
    · linarith only [h0042, h0043, h0046, h0047]
    · linarith only [h0042, h0043, h0046, h0047]
    · norm_num
  have h0049 : 219 ≤ X 11 := by
    linarith only [h0048, h0040]
  have h0052 : 59 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0025, h0036, h0037]
    · linarith only [h0024, h0025, h0036, h0037]
    · norm_num
  have h0053 : Y 6 ≤ 181 := by
    linarith only [h0052, h0039]
  have h0054 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0055 : 119 ≤ Y 7 := by
    linarith only [h0054, h0018]
  have h0056 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0057 : X 2 ≤ 181 := by
    linarith only [h0056, h0013]
  have h0058 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0007, h0010, h0011]
    · linarith only [h0006, h0007, h0010, h0011]
    · norm_num
  have h0059 : 119 ≤ X 2 := by
    linarith only [h0058, h0004]
  have h0062 : 83 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0026]
    · linarith only [h0059, h0057, h0024, h0025]
    · linarith only [h0059, h0057, h0024, h0025]
    · norm_num
  have h0063 : Y 2 ≤ 98 := by
    linarith only [h0062, h0053]
  have h0064 : 63 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 98) (dp 2 3 (by decide))
    · linarith only [h0057, h0012]
    · linarith only [h0010, h0063, h0014, h0015]
    · linarith only [h0010, h0063, h0014, h0015]
    · norm_num
  exact ⟨h0049, h0053, h0055, h0059, h0063, h0064⟩

private theorem cut_312111121_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0053 : Y 6 ≤ 181)
    (h0059 : 119 ≤ X 2)
    (h0063 : Y 2 ≤ 98)
    (h0064 : 63 < (X 3 - X 2))
    : 129 ≤ X 2 ∧ Y 2 ≤ 89 ∧ 75 < (X 3 - X 2) ∧ X 2 ≤ 165 := by
  have h0065 : X 2 ≤ 177 := by
    linarith only [h0064, h0013]
  have h0066 : 63 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 98) (dp 1 2 (by decide))
    · linarith only [h0005, h0059]
    · linarith only [h0006, h0007, h0010, h0063]
    · linarith only [h0006, h0007, h0010, h0063]
    · norm_num
  have h0067 : 123 ≤ X 2 := by
    linarith only [h0066, h0004]
  have h0068 : 87 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 77) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0063, h0026]
    · linarith only [h0067, h0065, h0024, h0025]
    · linarith only [h0067, h0065, h0024, h0025]
    · norm_num
  have h0069 : Y 2 ≤ 94 := by
    linarith only [h0068, h0053]
  have h0070 : 69 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 94) (dp 2 3 (by decide))
    · linarith only [h0065, h0012]
    · linarith only [h0010, h0069, h0014, h0015]
    · linarith only [h0010, h0069, h0014, h0015]
    · norm_num
  have h0071 : X 2 ≤ 171 := by
    linarith only [h0070, h0013]
  have h0072 : 69 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 94) (dp 1 2 (by decide))
    · linarith only [h0005, h0067]
    · linarith only [h0006, h0007, h0010, h0069]
    · linarith only [h0006, h0007, h0010, h0069]
    · norm_num
  have h0073 : 129 ≤ X 2 := by
    linarith only [h0072, h0004]
  have h0074 : 92 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 71) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0069, h0026]
    · linarith only [h0073, h0071, h0024, h0025]
    · linarith only [h0073, h0071, h0024, h0025]
    · norm_num
  have h0075 : Y 2 ≤ 89 := by
    linarith only [h0074, h0053]
  have h0076 : 75 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 89) (dp 2 3 (by decide))
    · linarith only [h0071, h0012]
    · linarith only [h0010, h0075, h0014, h0015]
    · linarith only [h0010, h0075, h0014, h0015]
    · norm_num
  have h0077 : X 2 ≤ 165 := by
    linarith only [h0076, h0013]
  exact ⟨h0073, h0075, h0076, h0077⟩

private theorem cut_312111121_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0010 : 0 ≤ Y 2)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0053 : Y 6 ≤ 181)
    (h0055 : 119 ≤ Y 7)
    (h0073 : 129 ≤ X 2)
    (h0075 : Y 2 ≤ 89)
    (h0076 : 75 < (X 3 - X 2))
    (h0077 : X 2 ≤ 165)
    : 204 ≤ X 3 ∧ Y 1 ≤ 39 ∧ 50 ≤ Y 2 ∧ 142 ≤ Y 6 ∧ X 9 ≤ 137 ∧ 163 ≤ X 6 ∧ 261 ≤ X 7 ∧ 109 < (Y 7 - Y 4) ∧ Y 4 ≤ 91 := by
  have h0078 : 204 ≤ X 3 := by
    linarith only [h0076, h0073]
  have h0079 : 50 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 105) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0073, h0077]
    · linarith only [h0004, h0005, h0073, h0077]
    · norm_num
  have h0080 : Y 1 ≤ 39 := by
    linarith only [h0079, h0075]
  have h0081 : 50 ≤ Y 2 := by
    linarith only [h0079, h0006]
  have h0082 : 92 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 71) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0075, h0026]
    · linarith only [h0073, h0077, h0024, h0025]
    · linarith only [h0073, h0077, h0024, h0025]
    · norm_num
  have h0083 : 142 ≤ Y 6 := by
    linarith only [h0082, h0081]
  have h0084 : 63 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 98) (dp 9 6 (by decide))
    · linarith only [h0037, h0024]
    · linarith only [h0038, h0039, h0083, h0053]
    · linarith only [h0038, h0039, h0083, h0053]
    · norm_num
  have h0085 : X 9 ≤ 137 := by
    linarith only [h0084, h0025]
  have h0086 : 163 ≤ X 6 := by
    linarith only [h0084, h0036]
  have h0087 : 98 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 62) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0083, h0053, h0055, h0031]
    · linarith only [h0083, h0053, h0055, h0031]
    · norm_num
  have h0088 : 261 ≤ X 7 := by
    linarith only [h0087, h0086]
  have h0089 : 109 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 40) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0055]
    · linarith only [h0016, h0017, h0088, h0029]
    · linarith only [h0016, h0017, h0088, h0029]
    · norm_num
  have h0090 : Y 4 ≤ 91 := by
    linarith only [h0089, h0031]
  exact ⟨h0078, h0080, h0081, h0083, h0085, h0086, h0088, h0089, h0090⟩

private theorem cut_312111121_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0025 : X 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0036 : 100 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0049 : 219 ≤ X 11)
    (h0053 : Y 6 ≤ 181)
    (h0073 : 129 ≤ X 2)
    (h0075 : Y 2 ≤ 89)
    (h0077 : X 2 ≤ 165)
    (h0078 : 204 ≤ X 3)
    (h0080 : Y 1 ≤ 39)
    (h0081 : 50 ≤ Y 2)
    (h0083 : 142 ≤ Y 6)
    (h0085 : X 9 ≤ 137)
    (h0086 : 163 ≤ X 6)
    (h0088 : 261 ≤ X 7)
    (h0089 : 109 < (Y 7 - Y 4))
    (h0090 : Y 4 ≤ 91)
    : 169 ≤ Y 7 ∧ 17700 ≤ 120 * (X 1 - X 0) + (-121 : ℝ) * (Y 1 - Y 0) ∧ 17624 ≤ 134 * (X 2 - X 1) + 100 * (Y 2 - Y 1) ∧ 18819 ≤ 150 * (X 3 - X 2) + (-99 : ℝ) * (Y 3 - Y 2) ∧ 20401 ≤ 69 * (X 6 - X 2) + 184 * (Y 6 - Y 2) ∧ 17340 ≤ 116 * (X 4 - X 3) + 111 * (Y 4 - Y 3) ∧ 22960 ≤ 1 * (X 7 - X 4) + 218 * (Y 7 - Y 4) ∧ 21261 ≤ 198 * (X 7 - X 6) + 46 * (Y 7 - Y 6) ∧ 18062 ≤ (-126 : ℝ) * (X 9 - X 6) + 117 * (Y 9 - Y 6) ∧ 19205 ≤ 156 * (X 11 - X 6) + 177 * (Y 11 - Y 6) ∧ 10441 ≤ (-42 : ℝ) * (X 11 - X 7) + 131 * (Y 11 - Y 7) ∧ 17900 ≤ 123 * (X 10 - X 9) + 120 * (Y 10 - Y 9) ∧ 12260 ≤ 159 * (X 11 - X 10) + (-60 : ℝ) * (Y 11 - Y 10) := by
  have h0091 : 169 ≤ Y 7 := by
    linarith only [h0089, h0018]
  have h0092 : 17700 ≤ 120 * (X 1 - X 0) + (-121 : ℝ) * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 20) (b := 100) (c := (-100 : ℝ)) (d := (-21 : ℝ))
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0006, h0080])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0006, h0080])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0006, h0080])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0006, h0080])
    linarith only [step]
  have h0103 : 17624 ≤ 134 * (X 2 - X 1) + 100 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 29) (b := 105) (c := 11) (d := 89)
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0005, h0006, h0080, h0073, h0077, h0081, h0075])
      (by linarith only [h0004, h0005, h0006, h0080, h0073, h0077, h0081, h0075])
      (by linarith only [h0004, h0005, h0006, h0080, h0073, h0077, h0081, h0075])
      (by linarith only [h0004, h0005, h0006, h0080, h0073, h0077, h0081, h0075])
    linarith only [step]
  have h0113 : 18819 ≤ 150 * (X 3 - X 2) + (-99 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 39) (b := 111) (c := (-89 : ℝ)) (d := (-10 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0073, h0077, h0081, h0075, h0078, h0013, h0014, h0015])
      (by linarith only [h0073, h0077, h0081, h0075, h0078, h0013, h0014, h0015])
      (by linarith only [h0073, h0077, h0081, h0075, h0078, h0013, h0014, h0015])
      (by linarith only [h0073, h0077, h0081, h0075, h0078, h0013, h0014, h0015])
    linarith only [step]
  have h0116 : 20401 ≤ 69 * (X 6 - X 2) + 184 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := (-2 : ℝ)) (b := 71) (c := 53) (d := 131)
      (dp 2 6 (by decide))
      (by linarith only [h0073, h0077, h0081, h0075, h0086, h0025, h0083, h0053])
      (by linarith only [h0073, h0077, h0081, h0075, h0086, h0025, h0083, h0053])
      (by linarith only [h0073, h0077, h0081, h0075, h0086, h0025, h0083, h0053])
      (by linarith only [h0073, h0077, h0081, h0075, h0086, h0025, h0083, h0053])
    linarith only [step]
  have h0122 : 17340 ≤ 116 * (X 4 - X 3) + 111 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 96) (c := 20) (d := 91)
      (dp 3 4 (by decide))
      (by linarith only [h0078, h0013, h0014, h0015, h0016, h0017, h0018, h0090])
      (by linarith only [h0078, h0013, h0014, h0015, h0016, h0017, h0018, h0090])
      (by linarith only [h0078, h0013, h0014, h0015, h0016, h0017, h0018, h0090])
      (by linarith only [h0078, h0013, h0014, h0015, h0016, h0017, h0018, h0090])
    linarith only [step]
  have h0132 : 22960 ≤ 1 * (X 7 - X 4) + 218 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-39 : ℝ)) (b := 40) (c := 78) (d := 140)
      (dp 4 7 (by decide))
      (by linarith only [h0016, h0017, h0018, h0090, h0088, h0029, h0091, h0031])
      (by linarith only [h0016, h0017, h0018, h0090, h0088, h0029, h0091, h0031])
      (by linarith only [h0016, h0017, h0018, h0090, h0088, h0029, h0091, h0031])
      (by linarith only [h0016, h0017, h0018, h0090, h0088, h0029, h0091, h0031])
    linarith only [step]
  have h0143 : 21261 ≤ 198 * (X 7 - X 6) + 46 * (Y 7 - Y 6) := by
    have step := scaled_secant (a := 61) (b := 137) (c := (-12 : ℝ)) (d := 58)
      (dp 6 7 (by decide))
      (by linarith only [h0086, h0025, h0083, h0053, h0088, h0029, h0091, h0031])
      (by linarith only [h0086, h0025, h0083, h0053, h0088, h0029, h0091, h0031])
      (by linarith only [h0086, h0025, h0083, h0053, h0088, h0029, h0091, h0031])
      (by linarith only [h0086, h0025, h0083, h0053, h0088, h0029, h0091, h0031])
    linarith only [step]
  have h0145 : 18062 ≤ (-126 : ℝ) * (X 9 - X 6) + 117 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-26 : ℝ)) (c := 19) (d := 98)
      (dp 6 9 (by decide))
      (by linarith only [h0086, h0025, h0083, h0053, h0036, h0085, h0038, h0039])
      (by linarith only [h0086, h0025, h0083, h0053, h0036, h0085, h0038, h0039])
      (by linarith only [h0086, h0025, h0083, h0053, h0036, h0085, h0038, h0039])
      (by linarith only [h0086, h0025, h0083, h0053, h0036, h0085, h0038, h0039])
    linarith only [step]
  have h0147 : 19205 ≤ 156 * (X 11 - X 6) + 177 * (Y 11 - Y 6) := by
    have step := scaled_secant (a := 19) (b := 137) (c := 19) (d := 158)
      (dp 6 11 (by decide))
      (by linarith only [h0086, h0025, h0083, h0053, h0049, h0045, h0046, h0047])
      (by linarith only [h0086, h0025, h0083, h0053, h0049, h0045, h0046, h0047])
      (by linarith only [h0086, h0025, h0083, h0053, h0049, h0045, h0046, h0047])
      (by linarith only [h0086, h0025, h0083, h0053, h0049, h0045, h0046, h0047])
    linarith only [step]
  have h0151 : 10441 ≤ (-42 : ℝ) * (X 11 - X 7) + 131 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-81 : ℝ)) (b := 39) (c := 0) (d := 131)
      (dp 7 11 (by decide))
      (by linarith only [h0088, h0029, h0091, h0031, h0049, h0045, h0046, h0047])
      (by linarith only [h0088, h0029, h0091, h0031, h0049, h0045, h0046, h0047])
      (by linarith only [h0088, h0029, h0091, h0031, h0049, h0045, h0046, h0047])
      (by linarith only [h0088, h0029, h0091, h0031, h0049, h0045, h0046, h0047])
    linarith only [step]
  have h0155 : 17900 ≤ 123 * (X 10 - X 9) + 120 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 23) (b := 100) (c := 20) (d := 100)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0085, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0085, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0085, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0085, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0157 : 12260 ≤ 159 * (X 11 - X 10) + (-60 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 19) (b := 140) (c := (-100 : ℝ)) (d := 40)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0049, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0049, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0049, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0049, h0045, h0046, h0047])
    linarith only [step]
  exact ⟨h0091, h0092, h0103, h0113, h0116, h0122, h0132, h0143, h0145, h0147, h0151, h0155, h0157⟩

private theorem cut_312111121_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 60 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 300)
    (h0025 : X 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0049 : 219 ≤ X 11)
    (h0053 : Y 6 ≤ 181)
    (h0073 : 129 ≤ X 2)
    (h0075 : Y 2 ≤ 89)
    (h0077 : X 2 ≤ 165)
    (h0090 : Y 4 ≤ 91)
    (h0091 : 169 ≤ Y 7)
    (h0092 : 17700 ≤ 120 * (X 1 - X 0) + (-121 : ℝ) * (Y 1 - Y 0))
    (h0103 : 17624 ≤ 134 * (X 2 - X 1) + 100 * (Y 2 - Y 1))
    (h0113 : 18819 ≤ 150 * (X 3 - X 2) + (-99 : ℝ) * (Y 3 - Y 2))
    (h0116 : 20401 ≤ 69 * (X 6 - X 2) + 184 * (Y 6 - Y 2))
    (h0122 : 17340 ≤ 116 * (X 4 - X 3) + 111 * (Y 4 - Y 3))
    (h0132 : 22960 ≤ 1 * (X 7 - X 4) + 218 * (Y 7 - Y 4))
    (h0143 : 21261 ≤ 198 * (X 7 - X 6) + 46 * (Y 7 - Y 6))
    (h0145 : 18062 ≤ (-126 : ℝ) * (X 9 - X 6) + 117 * (Y 9 - Y 6))
    (h0147 : 19205 ≤ 156 * (X 11 - X 6) + 177 * (Y 11 - Y 6))
    (h0151 : 10441 ≤ (-42 : ℝ) * (X 11 - X 7) + 131 * (Y 11 - Y 7))
    (h0155 : 17900 ≤ 123 * (X 10 - X 9) + 120 * (Y 10 - Y 9))
    (h0157 : 12260 ≤ 159 * (X 11 - X 10) + (-60 : ℝ) * (Y 11 - Y 10))
    : X 1 ≤ 95 ∧ Y 1 ≤ 28 ∧ 56 ≤ Y 2 ∧ X 3 ≤ 238 ∧ Y 3 ≤ 26 ∧ 169 ≤ X 6 ∧ 148 ≤ Y 6 ∧ 267 ≤ X 7 ∧ X 9 ≤ 128 ∧ 251 ≤ X 11 ∧ 105 < (Y 11 - Y 7) := by
  have h0158 : X 1 ≤ 95 := by
    linarith only [h0006, h0077, h0053, h0029, h0031, h0103, h0116, h0143]
  have h0159 : Y 1 ≤ 28 := by
    linarith only [h0000, h0003, h0077, h0053, h0029, h0031, h0092, h0103, h0116, h0143]
  have h0160 : 56 ≤ Y 2 := by
    linarith only [h0004, h0006, h0014, h0017, h0090, h0103, h0113, h0122]
  have h0161 : X 3 ≤ 238 := by
    linarith only [h0014, h0017, h0090, h0122]
  have h0162 : Y 3 ≤ 26 := by
    linarith only [h0073, h0075, h0017, h0090, h0113, h0122]
  have h0164 : 169 ≤ X 6 := by
    linarith only [h0004, h0006, h0014, h0017, h0090, h0036, h0039, h0103, h0113, h0116, h0122, h0145]
  have h0165 : 148 ≤ Y 6 := by
    linarith only [h0004, h0006, h0014, h0017, h0090, h0025, h0103, h0113, h0116, h0122]
  have h0166 : 267 ≤ X 7 := by
    linarith only [h0004, h0006, h0014, h0017, h0090, h0031, h0036, h0039, h0103, h0113, h0116, h0122, h0143, h0145]
  have h0168 : X 9 ≤ 128 := by
    linarith only [h0004, h0006, h0014, h0017, h0090, h0025, h0041, h0043, h0103, h0113, h0116, h0122, h0145, h0155]
  have h0169 : 228 ≤ Y 11 := by
    linarith only [h0004, h0006, h0014, h0017, h0029, h0091, h0036, h0043, h0103, h0113, h0116, h0122, h0132, h0145, h0147, h0151, h0155, h0157]
  have h0170 : 91 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 72) (dp 10 11 (by decide))
    · linarith only [h0041, h0049]
    · linarith only [h0042, h0043, h0169, h0047]
    · linarith only [h0042, h0043, h0169, h0047]
    · norm_num
  have h0171 : 251 ≤ X 11 := by
    linarith only [h0170, h0040]
  have h0172 : 105 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 49) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0169]
    · linarith only [h0166, h0029, h0171, h0045]
    · linarith only [h0166, h0029, h0171, h0045]
    · norm_num
  exact ⟨h0158, h0159, h0160, h0161, h0162, h0164, h0165, h0166, h0168, h0171, h0172⟩

private theorem cut_312111121_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0025 : X 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0053 : Y 6 ≤ 181)
    (h0091 : 169 ≤ Y 7)
    (h0164 : 169 ≤ X 6)
    (h0165 : 148 ≤ Y 6)
    (h0166 : 267 ≤ X 7)
    (h0168 : X 9 ≤ 128)
    (h0171 : 251 ≤ X 11)
    (h0172 : 105 < (Y 11 - Y 7))
    : 184 ≤ X 6 ∧ X 6 ≤ 194 ∧ Y 6 ≤ 159 := by
  have h0173 : Y 7 ≤ 195 := by
    linarith only [h0172, h0047]
  have h0174 : 274 ≤ Y 11 := by
    linarith only [h0172, h0091]
  have h0175 : 109 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 40) (dp 10 11 (by decide))
    · linarith only [h0041, h0171]
    · linarith only [h0042, h0043, h0174, h0047]
    · linarith only [h0042, h0043, h0174, h0047]
    · norm_num
  have h0176 : X 10 ≤ 191 := by
    linarith only [h0175, h0045]
  have h0178 : 72 < (Y 10 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 10 - X 9)) (b := 91) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0039, h0042]
    · linarith only [h0036, h0168, h0040, h0176]
    · linarith only [h0036, h0168, h0040, h0176]
    · norm_num
  have h0179 : Y 9 ≤ 228 := by
    linarith only [h0178, h0043]
  have h0181 : 84 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 80) (dp 9 6 (by decide))
    · linarith only [h0168, h0164]
    · linarith only [h0038, h0179, h0165, h0053]
    · linarith only [h0038, h0179, h0165, h0053]
    · norm_num
  have h0182 : X 9 ≤ 116 := by
    linarith only [h0181, h0025]
  have h0183 : 184 ≤ X 6 := by
    linarith only [h0181, h0036]
  have h0184 : 106 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 47) (dp 6 7 (by decide))
    · linarith only [h0025, h0166]
    · linarith only [h0165, h0053, h0091, h0173]
    · linarith only [h0165, h0053, h0091, h0173]
    · norm_num
  have h0185 : X 6 ≤ 194 := by
    linarith only [h0184, h0029]
  have h0187 : 69 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 94) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0053, h0038]
    · linarith only [h0183, h0185, h0036, h0182]
    · linarith only [h0183, h0185, h0036, h0182]
    · norm_num
  have h0188 : Y 6 ≤ 159 := by
    linarith only [h0187, h0179]
  exact ⟨h0183, h0185, h0188⟩

private theorem cut_312111121_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0014 : 0 ≤ Y 3)
    (h0073 : 129 ≤ X 2)
    (h0075 : Y 2 ≤ 89)
    (h0077 : X 2 ≤ 165)
    (h0078 : 204 ≤ X 3)
    (h0158 : X 1 ≤ 95)
    (h0159 : Y 1 ≤ 28)
    (h0160 : 56 ≤ Y 2)
    (h0161 : X 3 ≤ 238)
    (h0162 : Y 3 ≤ 26)
    (h0165 : 148 ≤ Y 6)
    (h0183 : 184 ≤ X 6)
    (h0185 : X 6 ≤ 194)
    (h0188 : Y 6 ≤ 159)
    : False := by
  have h0192 : 96 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 65) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0075, h0165]
    · linarith only [h0073, h0077, h0183, h0185]
    · linarith only [h0073, h0077, h0183, h0185]
    · norm_num
  have h0193 : Y 2 ≤ 63 := by
    linarith only [h0192, h0188]
  have h0195 : 98 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 63) (dp 1 2 (by decide))
    · linarith only [h0158, h0073]
    · linarith only [h0006, h0159, h0160, h0193]
    · linarith only [h0006, h0159, h0160, h0193]
    · norm_num
  have h0197 : 158 ≤ X 2 := by
    linarith only [h0195, h0004]
  have h0198 : False := by
    apply box_conflict (a := 80) (b := 63) (dp 2 3 (by decide))
    · linarith only [h0197, h0077, h0160, h0193, h0078, h0161, h0014, h0162]
    · linarith only [h0197, h0077, h0160, h0193, h0078, h0161, h0014, h0162]
    · linarith only [h0197, h0077, h0160, h0193, h0078, h0161, h0014, h0162]
    · linarith only [h0197, h0077, h0160, h0193, h0078, h0161, h0014, h0162]
    · norm_num
  exact h0198

private theorem case_312111121 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 1, 2, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0049, h0053, h0055, h0059, h0063, h0064⟩ :=
    cut_312111121_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0036
      h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0044 h0046 h0047
  obtain ⟨h0073, h0075, h0076, h0077⟩ :=
    cut_312111121_02 X Y dp
      h0004 h0005 h0006 h0007 h0010 h0012 h0013 h0014 h0015 h0024 h0025 h0026
      h0053 h0059 h0063 h0064
  obtain ⟨h0078, h0080, h0081, h0083, h0085, h0086, h0088, h0089, h0090⟩ :=
    cut_312111121_03 X Y dp
      h0004 h0005 h0006 h0007 h0010 h0016 h0017 h0019 h0024 h0025 h0026 h0028
      h0029 h0031 h0036 h0037 h0038 h0039 h0053 h0055 h0073 h0075 h0076 h0077
  obtain ⟨h0091, h0092, h0103, h0113, h0116, h0122, h0132, h0143, h0145, h0147, h0151, h0155, h0157⟩ :=
    cut_312111121_04 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0013 h0014 h0015 h0016 h0017
      h0018 h0025 h0029 h0031 h0036 h0038 h0039 h0040 h0041 h0042 h0043 h0045
      h0046 h0047 h0049 h0053 h0073 h0075 h0077 h0078 h0080 h0081 h0083 h0085
      h0086 h0088 h0089 h0090
  obtain ⟨h0158, h0159, h0160, h0161, h0162, h0164, h0165, h0166, h0168, h0171, h0172⟩ :=
    cut_312111121_05 X Y dp
      h0000 h0003 h0004 h0006 h0014 h0017 h0025 h0029 h0031 h0036 h0039 h0040
      h0041 h0042 h0043 h0045 h0047 h0049 h0053 h0073 h0075 h0077 h0090 h0091
      h0092 h0103 h0113 h0116 h0122 h0132 h0143 h0145 h0147 h0151 h0155 h0157
  obtain ⟨h0183, h0185, h0188⟩ :=
    cut_312111121_06 X Y dp
      h0025 h0029 h0036 h0038 h0039 h0040 h0041 h0042 h0043 h0045 h0047 h0053
      h0091 h0164 h0165 h0166 h0168 h0171 h0172
  have h0198 :=
    cut_312111121_07 X Y dp
      h0004 h0006 h0014 h0073 h0075 h0077 h0078 h0158 h0159 h0160 h0161 h0162
      h0165 h0183 h0185 h0188
  exact h0198

/-- Closed corner boxes for `312 / 111 / 121` force a six-point strip. -/
theorem grid_pattern_312111121 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 1, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312111121 x y fit sep).elim

def gridPatterns10 : List Pattern := [
  ![1, 2, 2, 1, 0, 1, 3, 1, 3],
  ![1, 2, 2, 2, 0, 0, 2, 1, 2],
  ![1, 3, 3, 1, 0, 1, 2, 1, 2],
  ![1, 3, 3, 1, 0, 1, 2, 1, 3],
  ![1, 3, 3, 1, 0, 1, 3, 1, 2],
  ![1, 3, 3, 1, 1, 0, 2, 1, 2],
  ![1, 3, 3, 2, 1, 0, 2, 0, 2],
  ![2, 1, 2, 0, 0, 2, 3, 3, 1],
  ![2, 1, 2, 0, 1, 1, 2, 2, 1],
  ![2, 1, 2, 0, 3, 0, 2, 1, 3],
  ![2, 1, 2, 1, 0, 2, 3, 3, 0],
  ![2, 1, 2, 1, 1, 0, 2, 1, 2],
  ![2, 1, 3, 0, 1, 1, 3, 1, 2],
  ![2, 1, 3, 0, 1, 1, 3, 3, 1],
  ![2, 1, 3, 1, 0, 1, 2, 1, 2],
  ![3, 1, 2, 1, 0, 1, 1, 2, 2],
  ![3, 1, 2, 1, 0, 2, 2, 2, 0],
  ![3, 1, 2, 1, 1, 1, 1, 2, 1]
]

theorem gridPatterns10_forces_strip {p : Pattern} (hp : p ∈ gridPatterns10)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  simp only [gridPatterns10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_pattern_122101313 x y fit sep
  · exact grid_pattern_122200212 x y fit sep
  · exact grid_pattern_133101212 x y fit sep
  · exact grid_pattern_133101213 x y fit sep
  · exact grid_pattern_133101312 x y fit sep
  · exact grid_pattern_133110212 x y fit sep
  · exact grid_pattern_133210202 x y fit sep
  · exact grid_pattern_212002331 x y fit sep
  · exact grid_pattern_212011221 x y fit sep
  · exact grid_pattern_212030213 x y fit sep
  · exact grid_pattern_212102330 x y fit sep
  · exact grid_pattern_212110212 x y fit sep
  · exact grid_pattern_213011312 x y fit sep
  · exact grid_pattern_213011331 x y fit sep
  · exact grid_pattern_213101212 x y fit sep
  · exact grid_pattern_312101122 x y fit sep
  · exact grid_pattern_312102220 x y fit sep
  · exact grid_pattern_312111121 x y fit sep

end PackingResearch.Twelve.BottomGrid

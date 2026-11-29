import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

private theorem cut_122101212_01 (X Y : Fin 12 → ℝ)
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
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : 83 ≤ Y 4 ∧ X 10 ≤ 237 ∧ 263 ≤ X 6 ∧ 109 < (Y 6 - Y 4) := by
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
  have h0056 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0016, h0017, h0024, h0025]
    · linarith only [h0016, h0017, h0024, h0025]
    · norm_num
  have h0057 : 142 ≤ Y 6 := by
    linarith only [h0056, h0055]
  have h0058 : 63 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 98) (dp 10 6 (by decide))
    · linarith only [h0041, h0024]
    · linarith only [h0042, h0043, h0057, h0027]
    · linarith only [h0042, h0043, h0057, h0027]
    · norm_num
  have h0059 : X 10 ≤ 237 := by
    linarith only [h0058, h0025]
  have h0060 : 263 ≤ X 6 := by
    linarith only [h0058, h0040]
  have h0061 : 109 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 40) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0057]
    · linarith only [h0016, h0017, h0060, h0025]
    · linarith only [h0016, h0017, h0060, h0025]
    · norm_num
  exact ⟨h0055, h0059, h0060, h0061⟩

private theorem cut_122101212_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0025 : X 6 ≤ 300)
    (h0027 : Y 6 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0055 : 83 ≤ Y 4)
    (h0059 : X 10 ≤ 237)
    (h0060 : 263 ≤ X 6)
    (h0061 : 109 < (Y 6 - Y 4))
    : False := by
  have h0063 : 192 ≤ Y 6 := by
    linarith only [h0061, h0055]
  have h0064 : False := by
    apply box_conflict (a := 100) (b := 48) (dp 6 10 (by decide))
    · linarith only [h0060, h0025, h0063, h0027, h0040, h0059, h0042, h0043]
    · linarith only [h0060, h0025, h0063, h0027, h0040, h0059, h0042, h0043]
    · linarith only [h0060, h0025, h0063, h0027, h0040, h0059, h0042, h0043]
    · linarith only [h0060, h0025, h0063, h0027, h0040, h0059, h0042, h0043]
    · norm_num
  exact h0064

private theorem case_122101212 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0055, h0059, h0060, h0061⟩ :=
    cut_122101212_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0024 h0025 h0026 h0027 h0040 h0041 h0042 h0043
  have h0064 :=
    cut_122101212_02 X Y dp
      h0025 h0027 h0040 h0042 h0043 h0055 h0059 h0060 h0061
  exact h0064

/-- Closed corner boxes for `122 / 101 / 212` force a six-point strip. -/
theorem grid_pattern_122101212 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122101212 x y fit sep).elim

private theorem cut_122111203_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    : 84 ≤ Y 2 ∧ X 2 ≤ 181 ∧ 167 ≤ Y 6 ∧ 83 ≤ Y 4 ∧ 59 < (Y 7 - Y 4) := by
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
  have h0056 : 83 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0052]
    · linarith only [h0008, h0054, h0024, h0025]
    · linarith only [h0008, h0054, h0024, h0025]
    · norm_num
  have h0057 : 167 ≤ Y 6 := by
    linarith only [h0056, h0050]
  have h0058 : 83 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0049, h0018]
    · linarith only [h0055, h0013, h0016, h0017]
    · linarith only [h0055, h0013, h0016, h0017]
    · norm_num
  have h0059 : 83 ≤ Y 4 := by
    linarith only [h0058, h0014]
  have h0060 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  exact ⟨h0050, h0054, h0057, h0059, h0060⟩

private theorem cut_122111203_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0050 : 84 ≤ Y 2)
    (h0054 : X 2 ≤ 181)
    (h0057 : 167 ≤ Y 6)
    (h0059 : 83 ≤ Y 4)
    (h0060 : 59 < (Y 7 - Y 4))
    : False := by
  have h0061 : 142 ≤ Y 7 := by
    linarith only [h0060, h0059]
  have h0062 : 63 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 98) (dp 7 11 (by decide))
    · linarith only [h0029, h0044]
    · linarith only [h0061, h0031, h0046, h0047]
    · linarith only [h0061, h0031, h0046, h0047]
    · norm_num
  have h0063 : X 7 ≤ 237 := by
    linarith only [h0062, h0045]
  have h0064 : 263 ≤ X 11 := by
    linarith only [h0062, h0028]
  have h0065 : 101 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 58) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0057, h0027, h0061, h0031]
    · linarith only [h0057, h0027, h0061, h0031]
    · norm_num
  have h0066 : X 6 ≤ 136 := by
    linarith only [h0065, h0063]
  have h0067 : 201 ≤ X 7 := by
    linarith only [h0065, h0024]
  have h0068 : 87 < (Y 7 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 7 - X 2)) (b := 77) (by simpa only [add_comm] using dp 2 7 (by decide : (2 : Fin 12) ≠ 7))
    · linarith only [h0011, h0061]
    · linarith only [h0008, h0054, h0067, h0063]
    · linarith only [h0008, h0054, h0067, h0063]
    · norm_num
  have h0069 : 171 ≤ Y 7 := by
    linarith only [h0068, h0050]
  have h0070 : 94 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 69) (dp 7 11 (by decide))
    · linarith only [h0063, h0064]
    · linarith only [h0069, h0031, h0046, h0047]
    · linarith only [h0069, h0031, h0046, h0047]
    · norm_num
  have h0071 : X 7 ≤ 206 := by
    linarith only [h0070, h0045]
  have h0073 : False := by
    apply box_conflict (a := 106) (b := 33) (dp 6 7 (by decide))
    · linarith only [h0024, h0066, h0057, h0027, h0067, h0071, h0069, h0031]
    · linarith only [h0024, h0066, h0057, h0027, h0067, h0071, h0069, h0031]
    · linarith only [h0024, h0066, h0057, h0027, h0067, h0071, h0069, h0031]
    · linarith only [h0024, h0066, h0057, h0027, h0067, h0071, h0069, h0031]
    · norm_num
  exact h0073

private theorem case_122111203 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0054, h0057, h0059, h0060⟩ :=
    cut_122111203_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0024 h0025 h0026 h0028 h0029 h0030
  have h0073 :=
    cut_122111203_02 X Y dp
      h0008 h0011 h0024 h0025 h0027 h0028 h0029 h0031 h0044 h0045 h0046 h0047
      h0050 h0054 h0057 h0059 h0060
  exact h0073

/-- Closed corner boxes for `122 / 111 / 203` force a six-point strip. -/
theorem grid_pattern_122111203 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122111203 x y fit sep).elim

private theorem cut_122300312_01 (X Y : Fin 12 → ℝ)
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
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    : False := by
  have h0048 : 84 < (X 8 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 8 - Y 5)) (b := 80) (dp 5 8 (by decide))
    · linarith only [h0021, h0032]
    · linarith only [h0022, h0023, h0034, h0035]
    · linarith only [h0022, h0023, h0034, h0035]
    · norm_num
  have h0049 : X 5 ≤ 16 := by
    linarith only [h0048, h0033]
  have h0050 : 84 ≤ X 8 := by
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
  have h0059 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0049, h0050, h0033]
    · linarith only [h0020, h0049, h0050, h0033]
    · norm_num
  have h0060 : Y 5 ≤ 181 := by
    linarith only [h0059, h0035]
  have h0062 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0053, h0011, h0014, h0052]
    · linarith only [h0053, h0011, h0014, h0052]
    · norm_num
  have h0063 : X 2 ≤ 181 := by
    linarith only [h0062, h0013]
  have h0079 : 102 < (X 2 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 6)) (b := 56) (dp 6 2 (by decide))
    · linarith only [h0025, h0008]
    · linarith only [h0026, h0027, h0053, h0011]
    · linarith only [h0026, h0027, h0053, h0011]
    · norm_num
  have h0080 : X 6 ≤ 79 := by
    linarith only [h0079, h0063]
  have h0082 : False := by
    apply box_conflict (a := 79) (b := 81) (dp 5 6 (by decide))
    · linarith only [h0020, h0049, h0022, h0060, h0024, h0080, h0026, h0027]
    · linarith only [h0020, h0049, h0022, h0060, h0024, h0080, h0026, h0027]
    · linarith only [h0020, h0049, h0022, h0060, h0024, h0080, h0026, h0027]
    · linarith only [h0020, h0049, h0022, h0060, h0024, h0080, h0026, h0027]
    · norm_num
  exact h0082

private theorem case_122300312 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 0, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p8 : (3 : ℝ) ≤ x 8 ∧ x 8 ≤ 5 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((3 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0082 :=
    cut_122300312_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023
      h0024 h0025 h0026 h0027 h0032 h0033 h0034 h0035
  exact h0082

/-- Closed corner boxes for `122 / 300 / 312` force a six-point strip. -/
theorem grid_pattern_122300312 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 0, 3, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122300312 x y fit sep).elim

private theorem cut_122301113_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 100)
    (h0003 : Y 0 ≤ 100)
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
    : Y 3 ≤ 16 ∧ 84 ≤ Y 2 ∧ X 2 ≤ 181 ∧ 219 ≤ X 3 ∧ X 6 ≤ 79 ∧ 162 ≤ X 2 ∧ Y 6 ≤ 115 ∧ Y 0 ≤ 30 := by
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
  have h0054 : 102 < (X 2 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 6)) (b := 56) (dp 6 2 (by decide))
    · linarith only [h0025, h0008]
    · linarith only [h0026, h0027, h0050, h0011]
    · linarith only [h0026, h0027, h0050, h0011]
    · norm_num
  have h0055 : X 6 ≤ 79 := by
    linarith only [h0054, h0052]
  have h0056 : 162 ≤ X 2 := by
    linarith only [h0054, h0024]
  have h0057 : 85 < (Y 5 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 5 - X 6)) (b := 79) (by simpa only [add_comm] using dp 6 5 (by decide : (6 : Fin 12) ≠ 5))
    · linarith only [h0027, h0022]
    · linarith only [h0024, h0055, h0020, h0021]
    · linarith only [h0024, h0055, h0020, h0021]
    · norm_num
  have h0058 : Y 6 ≤ 115 := by
    linarith only [h0057, h0023]
  have h0060 : 85 < (Y 6 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 6 - X 0)) (b := 79) (by simpa only [add_comm] using dp 0 6 (by decide : (0 : Fin 12) ≠ 6))
    · linarith only [h0003, h0026]
    · linarith only [h0000, h0001, h0024, h0055]
    · linarith only [h0000, h0001, h0024, h0055]
    · norm_num
  have h0061 : Y 0 ≤ 30 := by
    linarith only [h0060, h0058]
  exact ⟨h0049, h0050, h0052, h0053, h0055, h0056, h0058, h0061⟩

private theorem cut_122301113_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 100)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0011 : Y 2 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 60 ≤ X 6)
    (h0026 : 100 ≤ Y 6)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0049 : Y 3 ≤ 16)
    (h0050 : 84 ≤ Y 2)
    (h0052 : X 2 ≤ 181)
    (h0053 : 219 ≤ X 3)
    (h0055 : X 6 ≤ 79)
    (h0056 : 162 ≤ X 2)
    (h0058 : Y 6 ≤ 115)
    (h0061 : Y 0 ≤ 30)
    : 91 ≤ Y 2 ∧ 174 ≤ X 2 ∧ 142 ≤ Y 7 ∧ X 7 ≤ 237 ∧ 263 ≤ X 11 := by
  have h0062 : 109 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 40) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0061, h0006, h0007]
    · linarith only [h0002, h0061, h0006, h0007]
    · norm_num
  have h0064 : 109 ≤ X 1 := by
    linarith only [h0062, h0000]
  have h0067 : 91 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 72) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0050]
    · linarith only [h0064, h0005, h0056, h0052]
    · linarith only [h0064, h0005, h0056, h0052]
    · norm_num
  have h0069 : 91 ≤ Y 2 := by
    linarith only [h0067, h0006]
  have h0070 : 114 < (X 2 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 6)) (b := 24) (dp 6 2 (by decide))
    · linarith only [h0055, h0056]
    · linarith only [h0026, h0058, h0069, h0011]
    · linarith only [h0026, h0058, h0069, h0011]
    · norm_num
  have h0072 : 174 ≤ X 2 := by
    linarith only [h0070, h0024]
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
  have h0079 : 63 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 98) (dp 7 11 (by decide))
    · linarith only [h0029, h0044]
    · linarith only [h0078, h0031, h0046, h0047]
    · linarith only [h0078, h0031, h0046, h0047]
    · norm_num
  have h0080 : X 7 ≤ 237 := by
    linarith only [h0079, h0045]
  have h0081 : 263 ≤ X 11 := by
    linarith only [h0079, h0028]
  exact ⟨h0069, h0072, h0078, h0080, h0081⟩

private theorem cut_122301113_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0028 : 200 ≤ X 7)
    (h0031 : Y 7 ≤ 200)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0052 : X 2 ≤ 181)
    (h0069 : 91 ≤ Y 2)
    (h0072 : 174 ≤ X 2)
    (h0078 : 142 ≤ Y 7)
    (h0080 : X 7 ≤ 237)
    (h0081 : 263 ≤ X 11)
    : False := by
  have h0082 : 98 < (Y 7 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 7 - X 2)) (b := 63) (by simpa only [add_comm] using dp 2 7 (by decide : (2 : Fin 12) ≠ 7))
    · linarith only [h0011, h0078]
    · linarith only [h0072, h0052, h0028, h0080]
    · linarith only [h0072, h0052, h0028, h0080]
    · norm_num
  have h0083 : 189 ≤ Y 7 := by
    linarith only [h0082, h0069]
  have h0084 : False := by
    apply box_conflict (a := 100) (b := 51) (dp 7 11 (by decide))
    · linarith only [h0028, h0080, h0083, h0031, h0081, h0045, h0046, h0047]
    · linarith only [h0028, h0080, h0083, h0031, h0081, h0045, h0046, h0047]
    · linarith only [h0028, h0080, h0083, h0031, h0081, h0045, h0046, h0047]
    · linarith only [h0028, h0080, h0083, h0031, h0081, h0045, h0046, h0047]
    · norm_num
  exact h0084

private theorem case_122301113 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0049, h0050, h0052, h0053, h0055, h0056, h0058, h0061⟩ :=
    cut_122301113_01 X Y dp
      h0000 h0001 h0003 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020
      h0021 h0022 h0023 h0024 h0025 h0026 h0027
  obtain ⟨h0069, h0072, h0078, h0080, h0081⟩ :=
    cut_122301113_02 X Y dp
      h0000 h0001 h0002 h0004 h0005 h0006 h0007 h0011 h0013 h0014 h0016 h0017
      h0018 h0019 h0024 h0026 h0028 h0029 h0030 h0031 h0044 h0045 h0046 h0047
      h0049 h0050 h0052 h0053 h0055 h0056 h0058 h0061
  have h0084 :=
    cut_122301113_03 X Y dp
      h0011 h0028 h0031 h0045 h0046 h0047 h0052 h0069 h0072 h0078 h0080 h0081
  exact h0084

/-- Closed corner boxes for `122 / 301 / 113` force a six-point strip. -/
theorem grid_pattern_122301113 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122301113 x y fit sep).elim

private theorem cut_133101313_01 (X Y : Fin 12 → ℝ)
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

private theorem case_133101313 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 0, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_133101313_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047
  exact h0059

/-- Closed corner boxes for `133 / 101 / 313` force a six-point strip. -/
theorem grid_pattern_133101313 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 0, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133101313 x y fit sep).elim

private theorem cut_133200213_01 (X Y : Fin 12 → ℝ)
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
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    : 84 ≤ X 6 ∧ Y 6 ≤ 181 ∧ 142 ≤ X 9 ∧ Y 9 ≤ 237 ∧ 263 ≤ Y 10 := by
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
  have h0055 : Y 6 ≤ 181 := by
    linarith only [h0054, h0031]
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
  have h0064 : 63 < (Y 10 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 10 - X 9)) (b := 98) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0039, h0042]
    · linarith only [h0063, h0037, h0040, h0041]
    · linarith only [h0063, h0037, h0040, h0041]
    · norm_num
  have h0065 : Y 9 ≤ 237 := by
    linarith only [h0064, h0043]
  have h0066 : 263 ≤ Y 10 := by
    linarith only [h0064, h0038]
  exact ⟨h0050, h0055, h0063, h0065, h0066⟩

private theorem cut_133200213_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0025 : X 6 ≤ 100)
    (h0026 : 160 ≤ Y 6)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0043 : Y 10 ≤ 300)
    (h0050 : 84 ≤ X 6)
    (h0055 : Y 6 ≤ 181)
    (h0063 : 142 ≤ X 9)
    (h0065 : Y 9 ≤ 237)
    (h0066 : 263 ≤ Y 10)
    : False := by
  have h0067 : 87 < (X 9 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 6)) (b := 77) (dp 6 9 (by decide))
    · linarith only [h0025, h0063]
    · linarith only [h0026, h0055, h0038, h0065]
    · linarith only [h0026, h0055, h0038, h0065]
    · norm_num
  have h0068 : 171 ≤ X 9 := by
    linarith only [h0067, h0050]
  have h0069 : 94 < (Y 10 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 10 - X 9)) (b := 69) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0065, h0066]
    · linarith only [h0068, h0037, h0040, h0041]
    · linarith only [h0068, h0037, h0040, h0041]
    · norm_num
  have h0070 : Y 9 ≤ 206 := by
    linarith only [h0069, h0043]
  have h0071 : 294 ≤ Y 10 := by
    linarith only [h0069, h0038]
  have h0072 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0070, h0071, h0043]
    · linarith only [h0038, h0070, h0071, h0043]
    · norm_num
  have h0073 : X 9 ≤ 181 := by
    linarith only [h0072, h0041]
  have h0075 : False := by
    apply box_conflict (a := 97) (b := 46) (dp 6 9 (by decide))
    · linarith only [h0050, h0025, h0026, h0055, h0068, h0073, h0038, h0070]
    · linarith only [h0050, h0025, h0026, h0055, h0068, h0073, h0038, h0070]
    · linarith only [h0050, h0025, h0026, h0055, h0068, h0073, h0038, h0070]
    · linarith only [h0050, h0025, h0026, h0055, h0068, h0073, h0038, h0070]
    · norm_num
  exact h0075

private theorem case_133200213 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  have p10 : (10 : ℝ) ≤ x 10 ∧ x 10 ≤ 12 ∧ (13 : ℝ) ≤ y 10 ∧ y 10 ≤ 15 := by
    have h := fit 10
    change ((10 : ℕ) : ℝ) ≤ x 10 ∧ x 10 ≤ ((12 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 10 ∧ y 10 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0042 : 260 ≤ Y 10 := by
    dsimp only [Y]
    linarith only [p10.2.2.1]
  have h0043 : Y 10 ≤ 300 := by
    dsimp only [Y]
    linarith only [p10.2.2.2]
  obtain ⟨h0050, h0055, h0063, h0065, h0066⟩ :=
    cut_133200213_01 X Y dp
      h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0075 :=
    cut_133200213_02 X Y dp
      h0025 h0026 h0037 h0038 h0040 h0041 h0043 h0050 h0055 h0063 h0065 h0066
  exact h0075

/-- Closed corner boxes for `133 / 200 / 213` force a six-point strip. -/
theorem grid_pattern_133200213 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133200213 x y fit sep).elim

private theorem cut_212011312l_01 (X Y : Fin 12 → ℝ)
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
    : 72 ≤ Y 4 ∧ 172 ≤ Y 6 ∧ 94 < (X 6 - X 10) := by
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
  exact ⟨h0065, h0071, h0072⟩

private theorem cut_212011312l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0025 : X 6 ≤ 300)
    (h0027 : Y 6 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0065 : 72 ≤ Y 4)
    (h0071 : 172 ≤ Y 6)
    (h0072 : 94 < (X 6 - X 10))
    : False := by
  have h0073 : X 10 ≤ 206 := by
    linarith only [h0072, h0025]
  have h0074 : 294 ≤ X 6 := by
    linarith only [h0072, h0040]
  have h0080 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0074, h0025, h0040, h0073]
    · linarith only [h0074, h0025, h0040, h0073]
    · norm_num
  have h0081 : Y 6 ≤ 181 := by
    linarith only [h0080, h0043]
  have h0083 : False := by
    apply box_conflict (a := 40) (b := 109) (dp 4 6 (by decide))
    · linarith only [h0016, h0017, h0065, h0019, h0074, h0025, h0071, h0081]
    · linarith only [h0016, h0017, h0065, h0019, h0074, h0025, h0071, h0081]
    · linarith only [h0016, h0017, h0065, h0019, h0074, h0025, h0071, h0081]
    · linarith only [h0016, h0017, h0065, h0019, h0074, h0025, h0071, h0081]
    · norm_num
  exact h0083

private theorem case_212011312l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0065, h0071, h0072⟩ :=
    cut_212011312l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012 h0013 h0014 h0015 h0016
      h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0040 h0041 h0042 h0043 h0048
  have h0083 :=
    cut_212011312l_02 X Y dp
      h0016 h0017 h0019 h0025 h0027 h0040 h0042 h0043 h0065 h0071 h0072
  exact h0083

private theorem cut_212011312r_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212011312r_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212011312r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_212011312r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0048
  have h0071 :=
    cut_212011312r_02 X Y dp
      h0004 h0007 h0011 h0013 h0014 h0020 h0021 h0023 h0032 h0033 h0034 h0035
      h0050 h0051 h0053 h0055 h0056 h0058 h0059 h0062
  exact h0071

/-- Closed corner boxes for `212 / 011 / 312` force a six-point strip. -/
theorem grid_pattern_212011312 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212011312l x y fit sep h0).elim
  · exact (case_212011312r x y fit sep h0).elim

private theorem cut_212102220_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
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
    : X 5 ≤ 37 ∧ Y 5 ≤ 108 := by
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
  have h0066 : 63 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 98) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0022, h0065, h0006, h0007]
    · linarith only [h0022, h0065, h0006, h0007]
    · norm_num
  have h0067 : X 5 ≤ 37 := by
    linarith only [h0066, h0005]
  have h0069 : 109 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 40) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0065, h0034]
    · linarith only [h0020, h0067, h0032, h0033]
    · linarith only [h0020, h0067, h0032, h0033]
    · norm_num
  have h0070 : Y 5 ≤ 108 := by
    linarith only [h0069, h0063]
  exact ⟨h0067, h0070⟩

private theorem cut_212102220_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0022 : 100 ≤ Y 5)
    (h0067 : X 5 ≤ 37)
    (h0070 : Y 5 ≤ 108)
    : False := by
  have h0072 : False := by
    apply box_conflict (a := 40) (b := 108) (dp 0 5 (by decide))
    · linarith only [h0000, h0001, h0002, h0003, h0020, h0067, h0022, h0070]
    · linarith only [h0000, h0001, h0002, h0003, h0020, h0067, h0022, h0070]
    · linarith only [h0000, h0001, h0002, h0003, h0020, h0067, h0022, h0070]
    · linarith only [h0000, h0001, h0002, h0003, h0020, h0067, h0022, h0070]
    · norm_num
  exact h0072

private theorem case_212102220 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 2, 2, 2, 0] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0067, h0070⟩ :=
    cut_212102220_01 X Y dp
      h0004 h0005 h0006 h0007 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0072 :=
    cut_212102220_02 X Y dp
      h0000 h0001 h0002 h0003 h0020 h0022 h0067 h0070
  exact h0072

/-- Closed corner boxes for `212 / 102 / 220` force a six-point strip. -/
theorem grid_pattern_212102220 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 2, 2, 2, 0] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212102220 x y fit sep).elim

private theorem cut_212110133_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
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
    : Y 9 ≤ 216 ∧ 284 ≤ Y 10 ∧ X 9 ≤ 181 ∧ 219 ≤ X 10 ∧ 109 < (Y 9 - Y 6) := by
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
  have h0051 : 59 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0025, h0036, h0037]
    · linarith only [h0024, h0025, h0036, h0037]
    · norm_num
  have h0052 : Y 6 ≤ 157 := by
    linarith only [h0051, h0049]
  have h0053 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0049, h0050, h0043]
    · linarith only [h0038, h0049, h0050, h0043]
    · norm_num
  have h0054 : X 9 ≤ 181 := by
    linarith only [h0053, h0041]
  have h0055 : 219 ≤ X 10 := by
    linarith only [h0053, h0036]
  have h0056 : 83 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 81) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0052, h0038]
    · linarith only [h0024, h0025, h0036, h0054]
    · linarith only [h0024, h0025, h0036, h0054]
    · norm_num
  have h0057 : Y 6 ≤ 133 := by
    linarith only [h0056, h0049]
  have h0058 : 90 < (X 6 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 1)) (b := 73) (dp 1 6 (by decide))
    · linarith only [h0005, h0024]
    · linarith only [h0006, h0007, h0026, h0057]
    · linarith only [h0006, h0007, h0026, h0057]
    · norm_num
  have h0059 : 150 ≤ X 6 := by
    linarith only [h0058, h0004]
  have h0060 : 109 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 40) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0057, h0038]
    · linarith only [h0059, h0025, h0036, h0054]
    · linarith only [h0059, h0025, h0036, h0054]
    · norm_num
  exact ⟨h0049, h0050, h0054, h0055, h0060⟩

private theorem cut_212110133_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0026 : 100 ≤ Y 6)
    (h0032 : 100 ≤ X 8)
    (h0033 : X 8 ≤ 140)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 160 ≤ X 9)
    (h0041 : X 10 ≤ 240)
    (h0043 : Y 10 ≤ 300)
    (h0049 : Y 9 ≤ 216)
    (h0050 : 284 ≤ Y 10)
    (h0054 : X 9 ≤ 181)
    (h0055 : 219 ≤ X 10)
    (h0060 : 109 < (Y 9 - Y 6))
    : False := by
  have h0062 : 209 ≤ Y 9 := by
    linarith only [h0060, h0026]
  have h0076 : 72 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 91) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0062, h0049]
    · linarith only [h0034, h0035, h0062, h0049]
    · norm_num
  have h0078 : 172 ≤ X 9 := by
    linarith only [h0076, h0032]
  have h0079 : False := by
    apply box_conflict (a := 68) (b := 91) (dp 9 10 (by decide))
    · linarith only [h0078, h0054, h0062, h0049, h0055, h0041, h0050, h0043]
    · linarith only [h0078, h0054, h0062, h0049, h0055, h0041, h0050, h0043]
    · linarith only [h0078, h0054, h0062, h0049, h0055, h0041, h0050, h0043]
    · linarith only [h0078, h0054, h0062, h0049, h0055, h0041, h0050, h0043]
    · norm_num
  exact h0079

private theorem case_212110133 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 1, 3, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p1 : (3 : ℝ) ≤ x 1 ∧ x 1 ≤ 5 ∧ (3 : ℝ) ≤ y 1 ∧ y 1 ≤ 5 := by
    have h := fit 1
    change ((3 : ℕ) : ℝ) ≤ x 1 ∧ x 1 ≤ ((5 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 1 ∧ y 1 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (5 : ℝ) ≤ x 8 ∧ x 8 ≤ 7 ∧ (13 : ℝ) ≤ y 8 ∧ y 8 ≤ 15 := by
    have h := fit 8
    change ((5 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((7 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0032 : 100 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 140 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 260 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 300 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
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
  obtain ⟨h0049, h0050, h0054, h0055, h0060⟩ :=
    cut_212110133_01 X Y dp
      h0004 h0005 h0006 h0007 h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043
  have h0079 :=
    cut_212110133_02 X Y dp
      h0026 h0032 h0033 h0034 h0035 h0036 h0041 h0043 h0049 h0050 h0054 h0055
      h0060
  exact h0079

/-- Closed corner boxes for `212 / 110 / 133` force a six-point strip. -/
theorem grid_pattern_212110133 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 1, 3, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212110133 x y fit sep).elim

private theorem cut_212111302l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212111302l_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212111302l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_212111302l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0036 h0037 h0038 h0039 h0048
  have h0067 :=
    cut_212111302l_02 X Y dp
      h0004 h0007 h0020 h0023 h0036 h0037 h0038 h0039 h0053 h0055 h0060 h0064
  exact h0067

private theorem cut_212111302r_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212111302r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_212111302r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0036 h0037 h0038 h0039 h0048
  exact h0065

/-- Closed corner boxes for `212 / 111 / 302` force a six-point strip. -/
theorem grid_pattern_212111302 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212111302l x y fit sep h0).elim
  · exact (case_212111302r x y fit sep h0).elim

private theorem cut_212201131_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212201131 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 0, 1, 1, 3, 1] x y) (sep : SeparatedAt 1 x y)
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
    cut_212201131_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0020 h0021 h0022 h0023
  exact h0059

/-- Closed corner boxes for `212 / 201 / 131` force a six-point strip. -/
theorem grid_pattern_212201131 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 0, 1, 1, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212201131 x y fit sep).elim

private theorem cut_312011212l_01 (X Y : Fin 12 → ℝ)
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
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : X 5 ≤ 159 ∧ 179 ≤ Y 5 := by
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
  have h0059 : 81 < (X 10 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 5)) (b := 83) (dp 5 10 (by decide))
    · linarith only [h0021, h0040]
    · linarith only [h0058, h0023, h0042, h0043]
    · linarith only [h0058, h0023, h0042, h0043]
    · norm_num
  have h0060 : X 5 ≤ 159 := by
    linarith only [h0059, h0041]
  have h0061 : 105 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 50) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0058]
    · linarith only [h0056, h0048, h0020, h0060]
    · linarith only [h0056, h0048, h0020, h0060]
    · norm_num
  have h0063 : 179 ≤ Y 5 := by
    linarith only [h0061, h0051]
  exact ⟨h0060, h0063⟩

private theorem cut_312011212l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 100 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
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
    (h0060 : X 5 ≤ 159)
    (h0063 : 179 ≤ Y 5)
    : False := by
  have h0064 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0060, h0036, h0037]
    · linarith only [h0020, h0060, h0036, h0037]
    · norm_num
  have h0065 : 238 ≤ Y 9 := by
    linarith only [h0064, h0063]
  have h0066 : 98 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 62) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0065, h0039]
    · linarith only [h0034, h0035, h0065, h0039]
    · norm_num
  have h0067 : 158 ≤ X 9 := by
    linarith only [h0066, h0032]
  have h0068 : 82 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 82) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0065]
    · linarith only [h0040, h0041, h0067, h0037]
    · linarith only [h0040, h0041, h0067, h0037]
    · norm_num
  have h0069 : Y 10 ≤ 218 := by
    linarith only [h0068, h0039]
  have h0071 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0024, h0025, h0040, h0041]
    · linarith only [h0024, h0025, h0040, h0041]
    · norm_num
  have h0072 : Y 6 ≤ 159 := by
    linarith only [h0071, h0069]
  have h0073 : 61 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 99) (dp 6 4 (by decide))
    · linarith only [h0025, h0016]
    · linarith only [h0026, h0072, h0018, h0019]
    · linarith only [h0026, h0072, h0018, h0019]
    · norm_num
  have h0074 : X 6 ≤ 239 := by
    linarith only [h0073, h0017]
  have h0076 : 109 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 40) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0072, h0042]
    · linarith only [h0024, h0074, h0040, h0041]
    · linarith only [h0024, h0074, h0040, h0041]
    · norm_num
  have h0077 : Y 6 ≤ 109 := by
    linarith only [h0076, h0069]
  have h0079 : False := by
    apply box_conflict (a := 40) (b := 109) (dp 3 6 (by decide))
    · linarith only [h0012, h0013, h0014, h0015, h0024, h0074, h0026, h0077]
    · linarith only [h0012, h0013, h0014, h0015, h0024, h0074, h0026, h0077]
    · linarith only [h0012, h0013, h0014, h0015, h0024, h0074, h0026, h0077]
    · linarith only [h0012, h0013, h0014, h0015, h0024, h0074, h0026, h0077]
    · norm_num
  exact h0079

private theorem case_312011212l (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0060, h0063⟩ :=
    cut_312011212l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0040
      h0041 h0042 h0043 h0048
  have h0079 :=
    cut_312011212l_02 X Y dp
      h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0020 h0023 h0024 h0025
      h0026 h0027 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041
      h0042 h0043 h0060 h0063
  exact h0079

private theorem cut_312011212r_01 (X Y : Fin 12 → ℝ)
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
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : 74 ≤ Y 2 ∧ X 2 ≤ 181 ∧ 157 ≤ Y 5 ∧ X 5 ≤ 159 ∧ X 9 ≤ 181 := by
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
  have h0059 : 81 < (X 10 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 5)) (b := 83) (dp 5 10 (by decide))
    · linarith only [h0021, h0040]
    · linarith only [h0058, h0023, h0042, h0043]
    · linarith only [h0058, h0023, h0042, h0043]
    · norm_num
  have h0060 : X 5 ≤ 159 := by
    linarith only [h0059, h0041]
  have h0061 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0062 : X 9 ≤ 181 := by
    linarith only [h0061, h0041]
  exact ⟨h0051, h0055, h0058, h0060, h0062⟩

private theorem cut_312011212r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 100 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    (h0051 : 74 ≤ Y 2)
    (h0055 : X 2 ≤ 181)
    (h0058 : 157 ≤ Y 5)
    (h0060 : X 5 ≤ 159)
    (h0062 : X 9 ≤ 181)
    : False := by
  have h0063 : 83 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0060, h0036, h0062]
    · linarith only [h0020, h0060, h0036, h0062]
    · norm_num
  have h0064 : 240 ≤ Y 9 := by
    linarith only [h0063, h0058]
  have h0065 : 99 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 60) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0064, h0039]
    · linarith only [h0034, h0035, h0064, h0039]
    · norm_num
  have h0067 : 159 ≤ X 9 := by
    linarith only [h0065, h0032]
  have h0068 : 83 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 81) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0064]
    · linarith only [h0040, h0041, h0067, h0062]
    · linarith only [h0040, h0041, h0067, h0062]
    · norm_num
  have h0069 : Y 10 ≤ 217 := by
    linarith only [h0068, h0039]
  have h0074 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0024, h0025, h0040, h0041]
    · linarith only [h0024, h0025, h0040, h0041]
    · norm_num
  have h0075 : Y 6 ≤ 158 := by
    linarith only [h0074, h0069]
  have h0076 : 63 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 98) (dp 6 4 (by decide))
    · linarith only [h0025, h0016]
    · linarith only [h0026, h0075, h0018, h0019]
    · linarith only [h0026, h0075, h0018, h0019]
    · norm_num
  have h0077 : X 6 ≤ 237 := by
    linarith only [h0076, h0017]
  have h0079 : 77 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 87) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0026]
    · linarith only [h0048, h0055, h0024, h0077]
    · linarith only [h0048, h0055, h0024, h0077]
    · norm_num
  have h0081 : 151 ≤ Y 6 := by
    linarith only [h0079, h0051]
  have h0082 : False := by
    apply box_conflict (a := 40) (b := 66) (dp 6 10 (by decide))
    · linarith only [h0024, h0077, h0081, h0075, h0040, h0041, h0042, h0069]
    · linarith only [h0024, h0077, h0081, h0075, h0040, h0041, h0042, h0069]
    · linarith only [h0024, h0077, h0081, h0075, h0040, h0041, h0042, h0069]
    · linarith only [h0024, h0077, h0081, h0075, h0040, h0041, h0042, h0069]
    · norm_num
  exact h0082

private theorem case_312011212r (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0051, h0055, h0058, h0060, h0062⟩ :=
    cut_312011212r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0037
      h0038 h0039 h0040 h0041 h0042 h0043 h0048
  have h0082 :=
    cut_312011212r_02 X Y dp
      h0011 h0016 h0017 h0018 h0019 h0020 h0023 h0024 h0025 h0026 h0027 h0032
      h0033 h0034 h0035 h0036 h0038 h0039 h0040 h0041 h0042 h0043 h0048 h0051
      h0055 h0058 h0060 h0062
  exact h0082

/-- Closed corner boxes for `312 / 011 / 212` force a six-point strip. -/
theorem grid_pattern_312011212 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_312011212l x y fit sep h0).elim
  · exact (case_312011212r x y fit sep h0).elim

private theorem cut_312020213_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0024 : 160 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 160 ≤ Y 6)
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
  have h0057 : False := by
    apply box_conflict (a := 79) (b := 57) (dp 8 9 (by decide))
    · linarith only [h0032, h0033, h0034, h0035, h0051, h0055, h0053, h0039]
    · linarith only [h0032, h0033, h0034, h0035, h0051, h0055, h0053, h0039]
    · linarith only [h0032, h0033, h0034, h0035, h0051, h0055, h0053, h0039]
    · linarith only [h0032, h0033, h0034, h0035, h0051, h0055, h0053, h0039]
    · norm_num
  exact h0057

private theorem case_312020213 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 2, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p6 : (8 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (8 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((8 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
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
  have h0057 :=
    cut_312020213_01 X Y dp
      h0024 h0025 h0026 h0027 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043
  exact h0057

/-- Closed corner boxes for `312 / 020 / 213` force a six-point strip. -/
theorem grid_pattern_312020213 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 2, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312020213 x y fit sep).elim

private theorem cut_312102131_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_312102131_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 40)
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
    : X 6 ≤ 209 ∧ Y 6 ≤ 126 ∧ X 2 ≤ 158 ∧ 63 < (Y 2 - Y 1) := by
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
  have h0081 : 63 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 98) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0008, h0080]
    · linarith only [h0004, h0005, h0008, h0080]
    · norm_num
  exact ⟨h0068, h0071, h0080, h0081⟩

private theorem cut_312102131_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0008 : 100 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0053 : 119 ≤ Y 6)
    (h0068 : X 6 ≤ 209)
    (h0071 : Y 6 ≤ 126)
    (h0080 : X 2 ≤ 158)
    (h0081 : 63 < (Y 2 - Y 1))
    : False := by
  have h0082 : Y 1 ≤ 37 := by
    linarith only [h0081, h0011]
  have h0083 : 63 ≤ Y 2 := by
    linarith only [h0081, h0006]
  have h0084 : 98 < (X 6 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 2)) (b := 63) (dp 2 6 (by decide))
    · linarith only [h0080, h0024]
    · linarith only [h0083, h0011, h0053, h0071]
    · linarith only [h0083, h0011, h0053, h0071]
    · norm_num
  have h0085 : X 2 ≤ 111 := by
    linarith only [h0084, h0068]
  have h0086 : False := by
    apply box_conflict (a := 51) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0004, h0005, h0006, h0082, h0008, h0085, h0083, h0011]
    · linarith only [h0004, h0005, h0006, h0082, h0008, h0085, h0083, h0011]
    · linarith only [h0004, h0005, h0006, h0082, h0008, h0085, h0083, h0011]
    · linarith only [h0004, h0005, h0006, h0082, h0008, h0085, h0083, h0011]
    · norm_num
  exact h0086

private theorem case_312102131 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 2, 1, 3, 1] x y) (sep : SeparatedAt 1 x y)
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
    cut_312102131_01 X Y dp
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043 h0044 h0046 h0047
  obtain ⟨h0068, h0071, h0080, h0081⟩ :=
    cut_312102131_02 X Y dp
      h0004 h0005 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0017
      h0018 h0024 h0028 h0029 h0030 h0031 h0041 h0043 h0045 h0046 h0047 h0049
      h0050 h0052 h0053 h0055 h0056 h0059 h0061
  have h0086 :=
    cut_312102131_03 X Y dp
      h0004 h0005 h0006 h0008 h0011 h0024 h0053 h0068 h0071 h0080 h0081
  exact h0086

/-- Closed corner boxes for `312 / 102 / 131` force a six-point strip. -/
theorem grid_pattern_312102131 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 2, 1, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312102131 x y fit sep).elim

private theorem cut_312102311_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_312102311_02 (X Y : Fin 12 → ℝ)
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

private theorem case_312102311 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 2, 3, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
    cut_312102311_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027
  have h0071 :=
    cut_312102311_02 X Y dp
      h0004 h0005 h0006 h0008 h0011 h0024 h0027 h0049 h0053 h0059 h0061 h0062
  exact h0071

/-- Closed corner boxes for `312 / 102 / 311` force a six-point strip. -/
theorem grid_pattern_312102311 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 2, 3, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312102311 x y fit sep).elim

private theorem cut_312111112l_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : Y 1 ≤ 26 ∧ 74 ≤ Y 2 ∧ X 1 ≤ 91 ∧ 119 ≤ X 2 ∧ X 6 ≤ 159 ∧ 105 < (Y 6 - Y 2) := by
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
  have h0059 : 81 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 83) (dp 6 10 (by decide))
    · linarith only [h0025, h0040]
    · linarith only [h0058, h0027, h0042, h0043]
    · linarith only [h0058, h0027, h0042, h0043]
    · norm_num
  have h0060 : X 6 ≤ 159 := by
    linarith only [h0059, h0041]
  have h0061 : 105 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 50) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0058]
    · linarith only [h0056, h0048, h0024, h0060]
    · linarith only [h0056, h0048, h0024, h0060]
    · norm_num
  exact ⟨h0050, h0051, h0055, h0056, h0060, h0061⟩

private theorem cut_312111112l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0003 : Y 0 ≤ 100)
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
    (h0031 : Y 7 ≤ 200)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0051 : 74 ≤ Y 2)
    (h0060 : X 6 ≤ 159)
    (h0061 : 105 < (Y 6 - Y 2))
    : Y 2 ≤ 95 ∧ 179 ≤ Y 6 ∧ X 9 ≤ 181 ∧ 262 ≤ Y 9 ∧ Y 7 ≤ 181 ∧ 119 ≤ Y 7 ∧ 59 < (Y 5 - Y 0) := by
  have h0062 : Y 2 ≤ 95 := by
    linarith only [h0061, h0027]
  have h0063 : 179 ≤ Y 6 := by
    linarith only [h0061, h0051]
  have h0064 : 59 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0060, h0036, h0037]
    · linarith only [h0024, h0060, h0036, h0037]
    · norm_num
  have h0065 : 238 ≤ Y 9 := by
    linarith only [h0064, h0063]
  have h0066 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0065, h0039, h0042, h0043]
    · linarith only [h0065, h0039, h0042, h0043]
    · norm_num
  have h0067 : X 9 ≤ 181 := by
    linarith only [h0066, h0041]
  have h0068 : 83 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 81) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0065]
    · linarith only [h0024, h0060, h0036, h0067]
    · linarith only [h0024, h0060, h0036, h0067]
    · norm_num
  have h0069 : 262 ≤ Y 9 := by
    linarith only [h0068, h0063]
  have h0070 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0028, h0029, h0040, h0041]
    · linarith only [h0028, h0029, h0040, h0041]
    · norm_num
  have h0071 : Y 7 ≤ 181 := by
    linarith only [h0070, h0043]
  have h0072 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0073 : 119 ≤ Y 7 := by
    linarith only [h0072, h0018]
  have h0074 : 59 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 100) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0022]
    · linarith only [h0000, h0001, h0020, h0021]
    · linarith only [h0000, h0001, h0020, h0021]
    · norm_num
  exact ⟨h0062, h0063, h0067, h0069, h0071, h0073, h0074⟩

private theorem cut_312111112l_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0060 : X 6 ≤ 159)
    (h0063 : 179 ≤ Y 6)
    (h0074 : 59 < (Y 5 - Y 0))
    : 148 ≤ Y 5 ∧ 104 ≤ X 6 ∧ X 6 ≤ 141 ∧ 203 ≤ X 10 ∧ X 5 ≤ 37 := by
  have h0075 : 119 ≤ Y 5 := by
    linarith only [h0074, h0002]
  have h0076 : 83 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 81) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0075, h0023, h0063, h0027]
    · linarith only [h0075, h0023, h0063, h0027]
    · norm_num
  have h0077 : X 5 ≤ 76 := by
    linarith only [h0076, h0060]
  have h0078 : 88 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 76) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0075]
    · linarith only [h0000, h0001, h0020, h0077]
    · linarith only [h0000, h0001, h0020, h0077]
    · norm_num
  have h0079 : 148 ≤ Y 5 := by
    linarith only [h0078, h0002]
  have h0080 : 104 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 52) (dp 5 6 (by decide))
    · linarith only [h0077, h0024]
    · linarith only [h0079, h0023, h0063, h0027]
    · linarith only [h0079, h0023, h0063, h0027]
    · norm_num
  have h0081 : X 5 ≤ 55 := by
    linarith only [h0080, h0060]
  have h0082 : 104 ≤ X 6 := by
    linarith only [h0080, h0020]
  have h0083 : 99 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 61) (dp 6 10 (by decide))
    · linarith only [h0060, h0040]
    · linarith only [h0063, h0027, h0042, h0043]
    · linarith only [h0063, h0027, h0042, h0043]
    · norm_num
  have h0084 : X 6 ≤ 141 := by
    linarith only [h0083, h0041]
  have h0085 : 203 ≤ X 10 := by
    linarith only [h0083, h0082]
  have h0086 : 104 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 52) (dp 5 6 (by decide))
    · linarith only [h0081, h0082]
    · linarith only [h0079, h0023, h0063, h0027]
    · linarith only [h0079, h0023, h0063, h0027]
    · norm_num
  have h0087 : X 5 ≤ 37 := by
    linarith only [h0086, h0084]
  exact ⟨h0079, h0082, h0084, h0085, h0087⟩

private theorem cut_312111112l_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 60 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0048 : X 2 ≤ 150)
    (h0050 : Y 1 ≤ 26)
    (h0051 : 74 ≤ Y 2)
    (h0055 : X 1 ≤ 91)
    (h0056 : 119 ≤ X 2)
    (h0062 : Y 2 ≤ 95)
    (h0079 : 148 ≤ Y 5)
    (h0087 : X 5 ≤ 37)
    : Y 0 ≤ 91 ∧ 169 ≤ Y 5 ∧ X 0 ≤ 19 ∧ 72 ≤ X 1 ∧ Y 1 ≤ 9 ∧ 86 ≤ Y 2 ∧ X 1 ≤ 83 ∧ 139 ≤ X 2 ∧ 81 < (Y 0 - Y 1) := by
  have h0088 : 109 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 40) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0079]
    · linarith only [h0000, h0001, h0020, h0087]
    · linarith only [h0000, h0001, h0020, h0087]
    · norm_num
  have h0089 : Y 0 ≤ 91 := by
    linarith only [h0088, h0023]
  have h0090 : 169 ≤ Y 5 := by
    linarith only [h0088, h0002]
  have h0091 : 72 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 91) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0089, h0006, h0050]
    · linarith only [h0002, h0089, h0006, h0050]
    · norm_num
  have h0092 : X 0 ≤ 19 := by
    linarith only [h0091, h0055]
  have h0093 : 72 ≤ X 1 := by
    linarith only [h0091, h0000]
  have h0094 : 86 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 78) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0050, h0051]
    · linarith only [h0093, h0055, h0056, h0048]
    · linarith only [h0093, h0055, h0056, h0048]
    · norm_num
  have h0095 : Y 1 ≤ 9 := by
    linarith only [h0094, h0062]
  have h0096 : 86 ≤ Y 2 := by
    linarith only [h0094, h0006]
  have h0099 : 67 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 95) (dp 1 2 (by decide))
    · linarith only [h0055, h0056]
    · linarith only [h0006, h0095, h0096, h0062]
    · linarith only [h0006, h0095, h0096, h0062]
    · norm_num
  have h0100 : X 1 ≤ 83 := by
    linarith only [h0099, h0048]
  have h0101 : 139 ≤ X 2 := by
    linarith only [h0099, h0093]
  have h0102 : 81 < (Y 0 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 0 - X 1)) (b := 83) (by simpa only [add_comm] using dp 1 0 (by decide : (1 : Fin 12) ≠ 0))
    · linarith only [h0095, h0002]
    · linarith only [h0093, h0100, h0000, h0092]
    · linarith only [h0093, h0100, h0000, h0092]
    · norm_num
  exact ⟨h0089, h0090, h0092, h0093, h0095, h0096, h0100, h0101, h0102⟩

private theorem cut_312111112l_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0006 : 0 ≤ Y 1)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0062 : Y 2 ≤ 95)
    (h0063 : 179 ≤ Y 6)
    (h0071 : Y 7 ≤ 181)
    (h0073 : 119 ≤ Y 7)
    (h0082 : 104 ≤ X 6)
    (h0084 : X 6 ≤ 141)
    (h0087 : X 5 ≤ 37)
    (h0089 : Y 0 ≤ 91)
    (h0090 : 169 ≤ Y 5)
    (h0092 : X 0 ≤ 19)
    (h0093 : 72 ≤ X 1)
    (h0095 : Y 1 ≤ 9)
    (h0096 : 86 ≤ Y 2)
    (h0100 : X 1 ≤ 83)
    (h0101 : 139 ≤ X 2)
    (h0102 : 81 < (Y 0 - Y 1))
    : 24479 ≤ 136 * (X 1 - X 0) + (-162 : ℝ) * (Y 1 - Y 0) ∧ 24916 ≤ 18 * (X 5 - X 0) + 220 * (Y 5 - Y 0) ∧ 25283 ≤ 134 * (X 2 - X 1) + 172 * (Y 2 - Y 1) ∧ 23020 ≤ 151 * (X 3 - X 2) + (-141 : ℝ) * (Y 3 - Y 2) ∧ 23084 ≤ (-44 : ℝ) * (X 6 - X 2) + 198 * (Y 6 - Y 2) ∧ 23930 ≤ 211 * (X 7 - X 2) + 119 * (Y 7 - Y 2) ∧ 17600 ≤ 120 * (X 4 - X 3) + 120 * (Y 4 - Y 3) ∧ 11899 ≤ (-60 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4) ∧ 22858 ≤ 208 * (X 6 - X 5) + (-12 : ℝ) * (Y 6 - Y 5) := by
  have h0103 : 81 ≤ Y 0 := by
    linarith only [h0102, h0006]
  have h0104 : 110 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 37) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0089, h0090]
    · linarith only [h0000, h0092, h0020, h0087]
    · linarith only [h0000, h0092, h0020, h0087]
    · norm_num
  have h0105 : Y 0 ≤ 90 := by
    linarith only [h0104, h0023]
  have h0106 : 191 ≤ Y 5 := by
    linarith only [h0104, h0103]
  have h0107 : 24479 ≤ 136 * (X 1 - X 0) + (-162 : ℝ) * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 53) (b := 83) (c := (-90 : ℝ)) (d := (-72 : ℝ))
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0092, h0103, h0105, h0093, h0100, h0006, h0095])
      (by linarith only [h0000, h0092, h0103, h0105, h0093, h0100, h0006, h0095])
      (by linarith only [h0000, h0092, h0103, h0105, h0093, h0100, h0006, h0095])
      (by linarith only [h0000, h0092, h0103, h0105, h0093, h0100, h0006, h0095])
    linarith only [step]
  have h0111 : 24916 ≤ 18 * (X 5 - X 0) + 220 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-19 : ℝ)) (b := 37) (c := 101) (d := 119)
      (dp 0 5 (by decide))
      (by linarith only [h0000, h0092, h0103, h0105, h0020, h0087, h0106, h0023])
      (by linarith only [h0000, h0092, h0103, h0105, h0020, h0087, h0106, h0023])
      (by linarith only [h0000, h0092, h0103, h0105, h0020, h0087, h0106, h0023])
      (by linarith only [h0000, h0092, h0103, h0105, h0020, h0087, h0106, h0023])
    linarith only [step]
  have h0118 : 25283 ≤ 134 * (X 2 - X 1) + 172 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 56) (b := 78) (c := 77) (d := 95)
      (dp 1 2 (by decide))
      (by linarith only [h0093, h0100, h0006, h0095, h0101, h0048, h0096, h0062])
      (by linarith only [h0093, h0100, h0006, h0095, h0101, h0048, h0096, h0062])
      (by linarith only [h0093, h0100, h0006, h0095, h0101, h0048, h0096, h0062])
      (by linarith only [h0093, h0100, h0006, h0095, h0101, h0048, h0096, h0062])
    linarith only [step]
  have h0128 : 23020 ≤ 151 * (X 3 - X 2) + (-141 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 50) (b := 101) (c := (-95 : ℝ)) (d := (-46 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0101, h0048, h0096, h0062, h0012, h0013, h0014, h0015])
      (by linarith only [h0101, h0048, h0096, h0062, h0012, h0013, h0014, h0015])
      (by linarith only [h0101, h0048, h0096, h0062, h0012, h0013, h0014, h0015])
      (by linarith only [h0101, h0048, h0096, h0062, h0012, h0013, h0014, h0015])
    linarith only [step]
  have h0131 : 23084 ≤ (-44 : ℝ) * (X 6 - X 2) + 198 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := (-46 : ℝ)) (b := 2) (c := 84) (d := 114)
      (dp 2 6 (by decide))
      (by linarith only [h0101, h0048, h0096, h0062, h0082, h0084, h0063, h0027])
      (by linarith only [h0101, h0048, h0096, h0062, h0082, h0084, h0063, h0027])
      (by linarith only [h0101, h0048, h0096, h0062, h0082, h0084, h0063, h0027])
      (by linarith only [h0101, h0048, h0096, h0062, h0082, h0084, h0063, h0027])
    linarith only [step]
  have h0132 : 23930 ≤ 211 * (X 7 - X 2) + 119 * (Y 7 - Y 2) := by
    have step := scaled_secant (a := 50) (b := 161) (c := 24) (d := 95)
      (dp 2 7 (by decide))
      (by linarith only [h0101, h0048, h0096, h0062, h0028, h0029, h0073, h0071])
      (by linarith only [h0101, h0048, h0096, h0062, h0028, h0029, h0073, h0071])
      (by linarith only [h0101, h0048, h0096, h0062, h0028, h0029, h0073, h0071])
      (by linarith only [h0101, h0048, h0096, h0062, h0028, h0029, h0073, h0071])
    linarith only [step]
  have h0137 : 17600 ≤ 120 * (X 4 - X 3) + 120 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0147 : 11899 ≤ (-60 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 40) (c := 19) (d := 121)
      (dp 4 7 (by decide))
      (by linarith only [h0016, h0017, h0018, h0019, h0028, h0029, h0073, h0071])
      (by linarith only [h0016, h0017, h0018, h0019, h0028, h0029, h0073, h0071])
      (by linarith only [h0016, h0017, h0018, h0019, h0028, h0029, h0073, h0071])
      (by linarith only [h0016, h0017, h0018, h0019, h0028, h0029, h0073, h0071])
    linarith only [step]
  have h0152 : 22858 ≤ 208 * (X 6 - X 5) + (-12 : ℝ) * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 67) (b := 141) (c := (-21 : ℝ)) (d := 9)
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0087, h0106, h0023, h0082, h0084, h0063, h0027])
      (by linarith only [h0020, h0087, h0106, h0023, h0082, h0084, h0063, h0027])
      (by linarith only [h0020, h0087, h0106, h0023, h0082, h0084, h0063, h0027])
      (by linarith only [h0020, h0087, h0106, h0023, h0082, h0084, h0063, h0027])
    linarith only [step]
  exact ⟨h0107, h0111, h0118, h0128, h0131, h0132, h0137, h0147, h0152⟩

private theorem cut_312111112l_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0006 : 0 ≤ Y 1)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0063 : 179 ≤ Y 6)
    (h0067 : X 9 ≤ 181)
    (h0069 : 262 ≤ Y 9)
    (h0071 : Y 7 ≤ 181)
    (h0073 : 119 ≤ Y 7)
    (h0082 : 104 ≤ X 6)
    (h0084 : X 6 ≤ 141)
    (h0085 : 203 ≤ X 10)
    (h0107 : 24479 ≤ 136 * (X 1 - X 0) + (-162 : ℝ) * (Y 1 - Y 0))
    (h0111 : 24916 ≤ 18 * (X 5 - X 0) + 220 * (Y 5 - Y 0))
    (h0118 : 25283 ≤ 134 * (X 2 - X 1) + 172 * (Y 2 - Y 1))
    (h0128 : 23020 ≤ 151 * (X 3 - X 2) + (-141 : ℝ) * (Y 3 - Y 2))
    (h0131 : 23084 ≤ (-44 : ℝ) * (X 6 - X 2) + 198 * (Y 6 - Y 2))
    (h0132 : 23930 ≤ 211 * (X 7 - X 2) + 119 * (Y 7 - Y 2))
    (h0137 : 17600 ≤ 120 * (X 4 - X 3) + 120 * (Y 4 - Y 3))
    (h0147 : 11899 ≤ (-60 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4))
    (h0152 : 22858 ≤ 208 * (X 6 - X 5) + (-12 : ℝ) * (Y 6 - Y 5))
    : 22032 ≤ 198 * (X 10 - X 6) + 61 * (Y 10 - Y 6) ∧ 214 ≤ X 3 ∧ Y 3 ≤ 21 ∧ 267 ≤ X 4 ∧ 109 ≤ X 6 ∧ X 6 ≤ 127 ∧ 197 ≤ Y 6 ∧ 222 ≤ X 7 ∧ 121 ≤ Y 7 ∧ 282 ≤ Y 9 := by
  have h0160 : 17945 ≤ 36 * (X 9 - X 6) + 183 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-41 : ℝ)) (b := 77) (c := 62) (d := 121)
      (dp 6 9 (by decide))
      (by linarith only [h0082, h0084, h0063, h0027, h0036, h0067, h0069, h0039])
      (by linarith only [h0082, h0084, h0063, h0027, h0036, h0067, h0069, h0039])
      (by linarith only [h0082, h0084, h0063, h0027, h0036, h0067, h0069, h0039])
      (by linarith only [h0082, h0084, h0063, h0027, h0036, h0067, h0069, h0039])
    linarith only [step]
  have h0161 : 22032 ≤ 198 * (X 10 - X 6) + 61 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 62) (b := 136) (c := 0) (d := 61)
      (dp 6 10 (by decide))
      (by linarith only [h0082, h0084, h0063, h0027, h0085, h0041, h0042, h0043])
      (by linarith only [h0082, h0084, h0063, h0027, h0085, h0041, h0042, h0043])
      (by linarith only [h0082, h0084, h0063, h0027, h0085, h0041, h0042, h0043])
      (by linarith only [h0082, h0084, h0063, h0027, h0085, h0041, h0042, h0043])
    linarith only [step]
  have h0165 : 12019 ≤ (-57 : ℝ) * (X 10 - X 7) + 140 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := (-97 : ℝ)) (b := 40) (c := 19) (d := 121)
      (dp 7 10 (by decide))
      (by linarith only [h0028, h0029, h0073, h0071, h0085, h0041, h0042, h0043])
      (by linarith only [h0028, h0029, h0073, h0071, h0085, h0041, h0042, h0043])
      (by linarith only [h0028, h0029, h0073, h0071, h0085, h0041, h0042, h0043])
      (by linarith only [h0028, h0029, h0073, h0071, h0085, h0041, h0042, h0043])
    linarith only [step]
  have h0170 : 18880 ≤ 162 * (X 10 - X 9) + (-122 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 22) (b := 140) (c := (-100 : ℝ)) (d := (-22 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0067, h0069, h0039, h0085, h0041, h0042, h0043])
      (by linarith only [h0036, h0067, h0069, h0039, h0085, h0041, h0042, h0043])
      (by linarith only [h0036, h0067, h0069, h0039, h0085, h0041, h0042, h0043])
      (by linarith only [h0036, h0067, h0069, h0039, h0085, h0041, h0042, h0043])
    linarith only [step]
  have h0182 : 214 ≤ X 3 := by
    linarith only [h0000, h0006, h0014, h0020, h0023, h0027, h0107, h0111, h0118, h0128, h0131, h0152]
  have h0183 : Y 3 ≤ 21 := by
    linarith only [h0000, h0006, h0017, h0019, h0020, h0023, h0027, h0107, h0111, h0118, h0128, h0131, h0137, h0152]
  have h0184 : 267 ≤ X 4 := by
    linarith only [h0000, h0006, h0014, h0020, h0023, h0027, h0043, h0107, h0111, h0118, h0128, h0131, h0132, h0137, h0147, h0152, h0161, h0165]
  have h0187 : 109 ≤ X 6 := by
    linarith only [h0000, h0006, h0048, h0020, h0023, h0107, h0111, h0118, h0131, h0152]
  have h0188 : X 6 ≤ 127 := by
    linarith only [h0000, h0006, h0048, h0023, h0027, h0107, h0111, h0118, h0131, h0152]
  have h0189 : 197 ≤ Y 6 := by
    linarith only [h0000, h0006, h0048, h0020, h0023, h0107, h0111, h0118, h0131, h0152]
  have h0190 : 222 ≤ X 7 := by
    linarith only [h0000, h0006, h0020, h0023, h0027, h0043, h0107, h0111, h0118, h0131, h0132, h0152, h0161, h0165]
  have h0191 : 121 ≤ Y 7 := by
    linarith only [h0000, h0006, h0014, h0017, h0020, h0023, h0027, h0107, h0111, h0118, h0128, h0131, h0132, h0137, h0147, h0152]
  have h0193 : 282 ≤ Y 9 := by
    linarith only [h0000, h0006, h0048, h0014, h0017, h0020, h0023, h0041, h0107, h0111, h0118, h0128, h0131, h0132, h0137, h0147, h0152, h0160, h0165, h0170]
  exact ⟨h0161, h0182, h0183, h0184, h0187, h0188, h0189, h0190, h0191, h0193⟩

private theorem cut_312111112l_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0006 : 0 ≤ Y 1)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0067 : X 9 ≤ 181)
    (h0071 : Y 7 ≤ 181)
    (h0107 : 24479 ≤ 136 * (X 1 - X 0) + (-162 : ℝ) * (Y 1 - Y 0))
    (h0111 : 24916 ≤ 18 * (X 5 - X 0) + 220 * (Y 5 - Y 0))
    (h0118 : 25283 ≤ 134 * (X 2 - X 1) + 172 * (Y 2 - Y 1))
    (h0131 : 23084 ≤ (-44 : ℝ) * (X 6 - X 2) + 198 * (Y 6 - Y 2))
    (h0152 : 22858 ≤ 208 * (X 6 - X 5) + (-12 : ℝ) * (Y 6 - Y 5))
    (h0161 : 22032 ≤ 198 * (X 10 - X 6) + 61 * (Y 10 - Y 6))
    (h0182 : 214 ≤ X 3)
    (h0183 : Y 3 ≤ 21)
    (h0184 : 267 ≤ X 4)
    (h0187 : 109 ≤ X 6)
    (h0188 : X 6 ≤ 127)
    (h0189 : 197 ≤ Y 6)
    (h0190 : 222 ≤ X 7)
    (h0191 : 121 ≤ Y 7)
    (h0193 : 282 ≤ Y 9)
    : False := by
  have h0194 : 207 ≤ X 10 := by
    linarith only [h0000, h0006, h0048, h0020, h0023, h0043, h0107, h0111, h0118, h0131, h0152, h0161]
  have h0197 : 54 < (X 9 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 6)) (b := 103) (dp 6 9 (by decide))
    · linarith only [h0188, h0036]
    · linarith only [h0189, h0027, h0193, h0039]
    · linarith only [h0189, h0027, h0193, h0039]
    · norm_num
  have h0198 : 163 ≤ X 9 := by
    linarith only [h0197, h0187]
  have h0201 : 87 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 77) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0193]
    · linarith only [h0194, h0041, h0198, h0067]
    · linarith only [h0194, h0041, h0198, h0067]
    · norm_num
  have h0202 : Y 10 ≤ 213 := by
    linarith only [h0201, h0039]
  have h0204 : 71 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 92) (dp 10 7 (by decide))
    · linarith only [h0041, h0190]
    · linarith only [h0042, h0202, h0191, h0071]
    · linarith only [h0042, h0202, h0191, h0071]
    · norm_num
  have h0206 : 278 ≤ X 7 := by
    linarith only [h0204, h0194]
  have h0207 : 111 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 33) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0191]
    · linarith only [h0184, h0017, h0206, h0029]
    · linarith only [h0184, h0017, h0206, h0029]
    · norm_num
  have h0208 : Y 4 ≤ 70 := by
    linarith only [h0207, h0071]
  have h0210 : False := by
    apply box_conflict (a := 86) (b := 70) (dp 3 4 (by decide))
    · linarith only [h0182, h0013, h0014, h0183, h0184, h0017, h0018, h0208]
    · linarith only [h0182, h0013, h0014, h0183, h0184, h0017, h0018, h0208]
    · linarith only [h0182, h0013, h0014, h0183, h0184, h0017, h0018, h0208]
    · linarith only [h0182, h0013, h0014, h0183, h0184, h0017, h0018, h0208]
    · norm_num
  exact h0210

private theorem case_312111112l (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0051, h0055, h0056, h0060, h0061⟩ :=
    cut_312111112l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0024 h0025 h0026 h0027 h0040
      h0041 h0042 h0043 h0048
  obtain ⟨h0062, h0063, h0067, h0069, h0071, h0073, h0074⟩ :=
    cut_312111112l_02 X Y dp
      h0000 h0001 h0003 h0016 h0017 h0018 h0019 h0020 h0021 h0022 h0024 h0027
      h0028 h0029 h0030 h0031 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
      h0051 h0060 h0061
  obtain ⟨h0079, h0082, h0084, h0085, h0087⟩ :=
    cut_312111112l_03 X Y dp
      h0000 h0001 h0002 h0003 h0020 h0021 h0023 h0024 h0027 h0040 h0041 h0042
      h0043 h0060 h0063 h0074
  obtain ⟨h0089, h0090, h0092, h0093, h0095, h0096, h0100, h0101, h0102⟩ :=
    cut_312111112l_04 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0006 h0020 h0023 h0048 h0050 h0051 h0055
      h0056 h0062 h0079 h0087
  obtain ⟨h0107, h0111, h0118, h0128, h0131, h0132, h0137, h0147, h0152⟩ :=
    cut_312111112l_05 X Y dp
      h0000 h0006 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0020 h0023
      h0027 h0028 h0029 h0048 h0062 h0063 h0071 h0073 h0082 h0084 h0087 h0089
      h0090 h0092 h0093 h0095 h0096 h0100 h0101 h0102
  obtain ⟨h0161, h0182, h0183, h0184, h0187, h0188, h0189, h0190, h0191, h0193⟩ :=
    cut_312111112l_06 X Y dp
      h0000 h0006 h0014 h0017 h0019 h0020 h0023 h0027 h0028 h0029 h0036 h0039
      h0041 h0042 h0043 h0048 h0063 h0067 h0069 h0071 h0073 h0082 h0084 h0085
      h0107 h0111 h0118 h0128 h0131 h0132 h0137 h0147 h0152
  have h0210 :=
    cut_312111112l_07 X Y dp
      h0000 h0006 h0013 h0014 h0017 h0018 h0019 h0020 h0023 h0027 h0029 h0036
      h0039 h0041 h0042 h0043 h0048 h0067 h0071 h0107 h0111 h0118 h0131 h0152
      h0161 h0182 h0183 h0184 h0187 h0188 h0189 h0190 h0191 h0193
  exact h0210

private theorem cut_312111112r_01 (X Y : Fin 12 → ℝ)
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
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : 74 ≤ Y 2 ∧ X 2 ≤ 181 ∧ Y 7 ≤ 181 ∧ 119 ≤ Y 7 ∧ 72 ≤ Y 4 ∧ 41 < (X 4 - X 7) := by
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
  have h0056 : 209 ≤ X 3 := by
    linarith only [h0054, h0048]
  have h0065 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0028, h0029, h0040, h0041]
    · linarith only [h0028, h0029, h0040, h0041]
    · norm_num
  have h0066 : Y 7 ≤ 181 := by
    linarith only [h0065, h0043]
  have h0067 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0068 : 119 ≤ Y 7 := by
    linarith only [h0067, h0018]
  have h0083 : 72 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0050, h0018]
    · linarith only [h0056, h0013, h0016, h0017]
    · linarith only [h0056, h0013, h0016, h0017]
    · norm_num
  have h0084 : 72 ≤ Y 4 := by
    linarith only [h0083, h0014]
  have h0085 : 41 < (X 4 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 7)) (b := 109) (dp 7 4 (by decide))
    · linarith only [h0029, h0016]
    · linarith only [h0068, h0066, h0084, h0019]
    · linarith only [h0068, h0066, h0084, h0019]
    · norm_num
  exact ⟨h0051, h0055, h0066, h0068, h0084, h0085⟩

private theorem cut_312111112r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0028 : 200 ≤ X 7)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    (h0051 : 74 ≤ Y 2)
    (h0055 : X 2 ≤ 181)
    (h0066 : Y 7 ≤ 181)
    (h0068 : 119 ≤ Y 7)
    (h0084 : 72 ≤ Y 4)
    (h0085 : 41 < (X 4 - X 7))
    : False := by
  have h0086 : X 7 ≤ 259 := by
    linarith only [h0085, h0017]
  have h0087 : 100 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 59) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0066, h0042]
    · linarith only [h0028, h0086, h0040, h0041]
    · linarith only [h0028, h0086, h0040, h0041]
    · norm_num
  have h0088 : Y 7 ≤ 140 := by
    linarith only [h0087, h0043]
  have h0090 : 94 < (X 4 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 7)) (b := 68) (dp 7 4 (by decide))
    · linarith only [h0086, h0016]
    · linarith only [h0068, h0088, h0084, h0019]
    · linarith only [h0068, h0088, h0084, h0019]
    · norm_num
  have h0091 : X 7 ≤ 206 := by
    linarith only [h0090, h0017]
  have h0093 : False := by
    apply box_conflict (a := 56) (b := 66) (dp 2 7 (by decide))
    · linarith only [h0048, h0055, h0051, h0011, h0028, h0091, h0068, h0088]
    · linarith only [h0048, h0055, h0051, h0011, h0028, h0091, h0068, h0088]
    · linarith only [h0048, h0055, h0051, h0011, h0028, h0091, h0068, h0088]
    · linarith only [h0048, h0055, h0051, h0011, h0028, h0091, h0068, h0088]
    · norm_num
  exact h0093

private theorem case_312111112r (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0051, h0055, h0066, h0068, h0084, h0085⟩ :=
    cut_312111112r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0028
      h0029 h0030 h0031 h0040 h0041 h0042 h0043 h0048
  have h0093 :=
    cut_312111112r_02 X Y dp
      h0011 h0016 h0017 h0019 h0028 h0040 h0041 h0042 h0043 h0048 h0051 h0055
      h0066 h0068 h0084 h0085
  exact h0093

/-- Closed corner boxes for `312 / 111 / 112` force a six-point strip. -/
theorem grid_pattern_312111112 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_312111112l x y fit sep h0).elim
  · exact (case_312111112r x y fit sep h0).elim

private theorem cut_312111113ll_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0016 : 260 ≤ X 4)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0049 : X 4 ≤ 280)
    : False := by
  have h0050 : 74 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 90) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0008, h0048]
    · linarith only [h0004, h0005, h0008, h0048]
    · norm_num
  have h0052 : 74 ≤ Y 2 := by
    linarith only [h0050, h0006]
  have h0053 : 84 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 80) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0015, h0018]
    · linarith only [h0012, h0013, h0016, h0049]
    · linarith only [h0012, h0013, h0016, h0049]
    · norm_num
  have h0055 : 84 ≤ Y 4 := by
    linarith only [h0053, h0014]
  have h0056 : 84 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 80) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0049, h0028, h0029]
    · linarith only [h0016, h0049, h0028, h0029]
    · norm_num
  have h0057 : 168 ≤ Y 7 := by
    linarith only [h0056, h0055]
  have h0058 : 91 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 72) (dp 7 11 (by decide))
    · linarith only [h0029, h0044]
    · linarith only [h0057, h0031, h0046, h0047]
    · linarith only [h0057, h0031, h0046, h0047]
    · norm_num
  have h0059 : X 7 ≤ 209 := by
    linarith only [h0058, h0045]
  have h0061 : 59 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 100) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0057, h0031]
    · linarith only [h0026, h0027, h0057, h0031]
    · norm_num
  have h0062 : X 6 ≤ 150 := by
    linarith only [h0061, h0059]
  have h0063 : 105 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 50) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0026]
    · linarith only [h0008, h0048, h0024, h0062]
    · linarith only [h0008, h0048, h0024, h0062]
    · norm_num
  have h0065 : 179 ≤ Y 6 := by
    linarith only [h0063, h0052]
  have h0066 : False := by
    apply box_conflict (a := 109) (b := 32) (dp 6 7 (by decide))
    · linarith only [h0024, h0062, h0065, h0027, h0028, h0059, h0057, h0031]
    · linarith only [h0024, h0062, h0065, h0027, h0028, h0059, h0057, h0031]
    · linarith only [h0024, h0062, h0065, h0027, h0028, h0059, h0057, h0031]
    · linarith only [h0024, h0062, h0065, h0027, h0028, h0059, h0057, h0031]
    · norm_num
  exact h0066

private theorem case_312111113ll (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : x 2 ≤ ((15 : ℝ) / 2))
    (outside1 : x 4 ≤ 14)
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
  have h0049 : X 4 ≤ 280 := by
    dsimp only [X]
    linarith only [outside1]
  have h0066 :=
    cut_312111113ll_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012 h0013 h0014 h0015 h0016
      h0018 h0019 h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031 h0044 h0045
      h0046 h0047 h0048 h0049
  exact h0066

private theorem cut_312111113lr_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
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
    (h0048 : X 2 ≤ 150)
    : Y 1 ≤ 26 ∧ 74 ≤ Y 2 ∧ X 1 ≤ 91 ∧ 119 ≤ X 2 ∧ 157 ≤ Y 6 ∧ X 9 ≤ 181 ∧ 59 < (Y 11 - Y 7) := by
  have h0050 : 74 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 90) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0008, h0048]
    · linarith only [h0004, h0005, h0008, h0048]
    · norm_num
  have h0051 : Y 1 ≤ 26 := by
    linarith only [h0050, h0011]
  have h0052 : 74 ≤ Y 2 := by
    linarith only [h0050, h0006]
  have h0053 : 59 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0026]
    · linarith only [h0008, h0048, h0024, h0025]
    · linarith only [h0008, h0048, h0024, h0025]
    · norm_num
  have h0054 : 133 ≤ Y 6 := by
    linarith only [h0053, h0052]
  have h0055 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0051, h0052, h0011]
    · linarith only [h0006, h0051, h0052, h0011]
    · norm_num
  have h0056 : X 1 ≤ 91 := by
    linarith only [h0055, h0048]
  have h0057 : 119 ≤ X 2 := by
    linarith only [h0055, h0004]
  have h0058 : 83 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0054]
    · linarith only [h0057, h0048, h0024, h0025]
    · linarith only [h0057, h0048, h0024, h0025]
    · norm_num
  have h0059 : 157 ≤ Y 6 := by
    linarith only [h0058, h0052]
  have h0060 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0061 : X 9 ≤ 181 := by
    linarith only [h0060, h0041]
  have h0062 : 59 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0046]
    · linarith only [h0028, h0029, h0044, h0045]
    · linarith only [h0028, h0029, h0044, h0045]
    · norm_num
  exact ⟨h0051, h0052, h0056, h0057, h0059, h0061, h0062⟩

private theorem cut_312111113lr_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 60 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0036 : 100 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0047 : Y 11 ≤ 240)
    (h0049 : 280 ≤ X 4)
    (h0051 : Y 1 ≤ 26)
    (h0056 : X 1 ≤ 91)
    (h0059 : 157 ≤ Y 6)
    (h0061 : X 9 ≤ 181)
    (h0062 : 59 < (Y 11 - Y 7))
    : Y 7 ≤ 181 ∧ 119 ≤ Y 7 ∧ 216 ≤ Y 9 ∧ X 9 ≤ 160 ∧ 72 ≤ Y 0 ∧ 131 ≤ Y 5 := by
  have h0063 : Y 7 ≤ 181 := by
    linarith only [h0062, h0047]
  have h0064 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0049, h0017, h0028, h0029]
    · linarith only [h0049, h0017, h0028, h0029]
    · norm_num
  have h0065 : 119 ≤ Y 7 := by
    linarith only [h0064, h0018]
  have h0066 : 59 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 100) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0022]
    · linarith only [h0000, h0001, h0020, h0021]
    · linarith only [h0000, h0001, h0020, h0021]
    · norm_num
  have h0067 : 119 ≤ Y 5 := by
    linarith only [h0066, h0002]
  have h0068 : 59 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0025, h0036, h0061]
    · linarith only [h0024, h0025, h0036, h0061]
    · norm_num
  have h0069 : 216 ≤ Y 9 := by
    linarith only [h0068, h0059]
  have h0070 : 80 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 84) (dp 9 10 (by decide))
    · linarith only [h0061, h0040]
    · linarith only [h0069, h0039, h0042, h0043]
    · linarith only [h0069, h0039, h0042, h0043]
    · norm_num
  have h0071 : X 9 ≤ 160 := by
    linarith only [h0070, h0041]
  have h0072 : 72 < (Y 0 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 0 - X 1)) (b := 91) (by simpa only [add_comm] using dp 1 0 (by decide : (1 : Fin 12) ≠ 0))
    · linarith only [h0051, h0002]
    · linarith only [h0004, h0056, h0000, h0001]
    · linarith only [h0004, h0056, h0000, h0001]
    · norm_num
  have h0073 : 72 ≤ Y 0 := by
    linarith only [h0072, h0006]
  have h0074 : 59 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 100) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0067]
    · linarith only [h0000, h0001, h0020, h0021]
    · linarith only [h0000, h0001, h0020, h0021]
    · norm_num
  have h0075 : 131 ≤ Y 5 := by
    linarith only [h0074, h0073]
  exact ⟨h0063, h0065, h0069, h0071, h0073, h0075⟩

private theorem cut_312111113lr_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 60 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0023 : Y 5 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0049 : 280 ≤ X 4)
    (h0051 : Y 1 ≤ 26)
    (h0052 : 74 ≤ Y 2)
    (h0056 : X 1 ≤ 91)
    (h0057 : 119 ≤ X 2)
    (h0063 : Y 7 ≤ 181)
    (h0065 : 119 ≤ Y 7)
    (h0073 : 72 ≤ Y 0)
    (h0075 : 131 ≤ Y 5)
    : X 0 ≤ 32 ∧ Y 1 ≤ 19 ∧ 132 ≤ Y 5 ∧ X 7 ≤ 296 ∧ 21448 ≤ 119 * (X 1 - X 0) + (-153 : ℝ) * (Y 1 - Y 0) ∧ 14496 ≤ 68 * (X 5 - X 0) + 160 * (Y 5 - Y 0) := by
  have h0076 : 59 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 100) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0073, h0003, h0006, h0051]
    · linarith only [h0073, h0003, h0006, h0051]
    · norm_num
  have h0077 : X 0 ≤ 32 := by
    linarith only [h0076, h0056]
  have h0078 : 20748 ≤ 119 * (X 1 - X 0) + (-146 : ℝ) * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 28) (b := 91) (c := (-100 : ℝ)) (d := (-46 : ℝ))
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0056, h0006, h0051])
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0056, h0006, h0051])
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0056, h0006, h0051])
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0056, h0006, h0051])
    linarith only [step]
  have h0082 : 14368 ≤ 68 * (X 5 - X 0) + 159 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-32 : ℝ)) (b := 100) (c := 31) (d := 128)
      (dp 0 5 (by decide))
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0021, h0075, h0023])
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0021, h0075, h0023])
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0021, h0075, h0023])
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0021, h0075, h0023])
    linarith only [step]
  have h0089 : 20920 ≤ 118 * (X 2 - X 1) + 148 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 90) (c := 48) (d := 100)
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0056, h0006, h0051, h0057, h0048, h0052, h0011])
      (by linarith only [h0004, h0056, h0006, h0051, h0057, h0048, h0052, h0011])
      (by linarith only [h0004, h0056, h0006, h0051, h0057, h0048, h0052, h0011])
      (by linarith only [h0004, h0056, h0006, h0051, h0057, h0048, h0052, h0011])
    linarith only [step]
  have h0101 : 20356 ≤ (-169 : ℝ) * (X 5 - X 2) + 157 * (Y 5 - Y 2) := by
    have step := scaled_secant (a := (-150 : ℝ)) (b := (-19 : ℝ)) (c := 31) (d := 126)
      (dp 2 5 (by decide))
      (by linarith only [h0057, h0048, h0052, h0011, h0020, h0021, h0075, h0023])
      (by linarith only [h0057, h0048, h0052, h0011, h0020, h0021, h0075, h0023])
      (by linarith only [h0057, h0048, h0052, h0011, h0020, h0021, h0075, h0023])
      (by linarith only [h0057, h0048, h0052, h0011, h0020, h0021, h0075, h0023])
    linarith only [step]
  have h0118 : 13899 ≤ (-80 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 20) (c := 19) (d := 121)
      (dp 4 7 (by decide))
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0029, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0029, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0029, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0029, h0065, h0063])
    linarith only [step]
  have h0137 : 11899 ≤ 60 * (X 11 - X 7) + 140 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-40 : ℝ)) (b := 100) (c := 19) (d := 121)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0029, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0029, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0029, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0029, h0065, h0063, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0144 : Y 1 ≤ 19 := by
    linarith only [h0000, h0003, h0048, h0011, h0078, h0089]
  have h0145 : 132 ≤ Y 5 := by
    linarith only [h0000, h0073, h0006, h0048, h0078, h0082, h0089, h0101]
  have h0146 : X 7 ≤ 296 := by
    linarith only [h0017, h0018, h0045, h0047, h0118, h0137]
  have h0147 : 21448 ≤ 119 * (X 1 - X 0) + (-153 : ℝ) * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 28) (b := 91) (c := (-100 : ℝ)) (d := (-53 : ℝ))
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0056, h0006, h0144])
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0056, h0006, h0144])
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0056, h0006, h0144])
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0056, h0006, h0144])
    linarith only [step]
  have h0151 : 14496 ≤ 68 * (X 5 - X 0) + 160 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-32 : ℝ)) (b := 100) (c := 32) (d := 128)
      (dp 0 5 (by decide))
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0021, h0145, h0023])
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0021, h0145, h0023])
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0021, h0145, h0023])
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0021, h0145, h0023])
    linarith only [step]
  exact ⟨h0077, h0144, h0145, h0146, h0147, h0151⟩

private theorem cut_312111113lr_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 60 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0023 : Y 5 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0049 : 280 ≤ X 4)
    (h0052 : 74 ≤ Y 2)
    (h0056 : X 1 ≤ 91)
    (h0057 : 119 ≤ X 2)
    (h0063 : Y 7 ≤ 181)
    (h0065 : 119 ≤ Y 7)
    (h0073 : 72 ≤ Y 0)
    (h0077 : X 0 ≤ 32)
    (h0144 : Y 1 ≤ 19)
    (h0145 : 132 ≤ Y 5)
    (h0146 : X 7 ≤ 296)
    (h0147 : 21448 ≤ 119 * (X 1 - X 0) + (-153 : ℝ) * (Y 1 - Y 0))
    (h0151 : 14496 ≤ 68 * (X 5 - X 0) + 160 * (Y 5 - Y 0))
    : Y 1 ≤ 18 ∧ 21548 ≤ 119 * (X 1 - X 0) + (-154 : ℝ) * (Y 1 - Y 0) ∧ 14624 ≤ 68 * (X 5 - X 0) + 161 * (Y 5 - Y 0) ∧ 21720 ≤ 118 * (X 2 - X 1) + 156 * (Y 2 - Y 1) ∧ 20608 ≤ (-169 : ℝ) * (X 5 - X 2) + 159 * (Y 5 - Y 2) ∧ 14799 ≤ (-89 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4) ∧ 12799 ≤ 69 * (X 11 - X 7) + 140 * (Y 11 - Y 7) := by
  have h0158 : 21620 ≤ 118 * (X 2 - X 1) + 155 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 90) (c := 55) (d := 100)
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0056, h0006, h0144, h0057, h0048, h0052, h0011])
      (by linarith only [h0004, h0056, h0006, h0144, h0057, h0048, h0052, h0011])
      (by linarith only [h0004, h0056, h0006, h0144, h0057, h0048, h0052, h0011])
      (by linarith only [h0004, h0056, h0006, h0144, h0057, h0048, h0052, h0011])
    linarith only [step]
  have h0170 : 20482 ≤ (-169 : ℝ) * (X 5 - X 2) + 158 * (Y 5 - Y 2) := by
    have step := scaled_secant (a := (-150 : ℝ)) (b := (-19 : ℝ)) (c := 32) (d := 126)
      (dp 2 5 (by decide))
      (by linarith only [h0057, h0048, h0052, h0011, h0020, h0021, h0145, h0023])
      (by linarith only [h0057, h0048, h0052, h0011, h0020, h0021, h0145, h0023])
      (by linarith only [h0057, h0048, h0052, h0011, h0020, h0021, h0145, h0023])
      (by linarith only [h0057, h0048, h0052, h0011, h0020, h0021, h0145, h0023])
    linarith only [step]
  have h0187 : 14299 ≤ (-84 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 16) (c := 19) (d := 121)
      (dp 4 7 (by decide))
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0146, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0146, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0146, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0146, h0065, h0063])
    linarith only [step]
  have h0206 : 12299 ≤ 64 * (X 11 - X 7) + 140 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-36 : ℝ)) (b := 100) (c := 19) (d := 121)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0146, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0146, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0146, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0146, h0065, h0063, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0213 : Y 1 ≤ 18 := by
    linarith only [h0000, h0003, h0048, h0011, h0147, h0158]
  have h0214 : 133 ≤ Y 5 := by
    linarith only [h0000, h0073, h0006, h0048, h0147, h0151, h0158, h0170]
  have h0215 : X 7 ≤ 291 := by
    linarith only [h0017, h0018, h0045, h0047, h0187, h0206]
  have h0216 : 21548 ≤ 119 * (X 1 - X 0) + (-154 : ℝ) * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 28) (b := 91) (c := (-100 : ℝ)) (d := (-54 : ℝ))
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0056, h0006, h0213])
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0056, h0006, h0213])
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0056, h0006, h0213])
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0056, h0006, h0213])
    linarith only [step]
  have h0220 : 14624 ≤ 68 * (X 5 - X 0) + 161 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-32 : ℝ)) (b := 100) (c := 33) (d := 128)
      (dp 0 5 (by decide))
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0021, h0214, h0023])
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0021, h0214, h0023])
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0021, h0214, h0023])
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0021, h0214, h0023])
    linarith only [step]
  have h0227 : 21720 ≤ 118 * (X 2 - X 1) + 156 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 90) (c := 56) (d := 100)
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0056, h0006, h0213, h0057, h0048, h0052, h0011])
      (by linarith only [h0004, h0056, h0006, h0213, h0057, h0048, h0052, h0011])
      (by linarith only [h0004, h0056, h0006, h0213, h0057, h0048, h0052, h0011])
      (by linarith only [h0004, h0056, h0006, h0213, h0057, h0048, h0052, h0011])
    linarith only [step]
  have h0239 : 20608 ≤ (-169 : ℝ) * (X 5 - X 2) + 159 * (Y 5 - Y 2) := by
    have step := scaled_secant (a := (-150 : ℝ)) (b := (-19 : ℝ)) (c := 33) (d := 126)
      (dp 2 5 (by decide))
      (by linarith only [h0057, h0048, h0052, h0011, h0020, h0021, h0214, h0023])
      (by linarith only [h0057, h0048, h0052, h0011, h0020, h0021, h0214, h0023])
      (by linarith only [h0057, h0048, h0052, h0011, h0020, h0021, h0214, h0023])
      (by linarith only [h0057, h0048, h0052, h0011, h0020, h0021, h0214, h0023])
    linarith only [step]
  have h0256 : 14799 ≤ (-89 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 11) (c := 19) (d := 121)
      (dp 4 7 (by decide))
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0215, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0215, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0215, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0215, h0065, h0063])
    linarith only [step]
  have h0275 : 12799 ≤ 69 * (X 11 - X 7) + 140 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-31 : ℝ)) (b := 100) (c := 19) (d := 121)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0215, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0215, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0215, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0215, h0065, h0063, h0044, h0045, h0046, h0047])
    linarith only [step]
  exact ⟨h0213, h0216, h0220, h0227, h0239, h0256, h0275⟩

private theorem cut_312111113lr_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0006 : 0 ≤ Y 1)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0049 : 280 ≤ X 4)
    (h0059 : 157 ≤ Y 6)
    (h0063 : Y 7 ≤ 181)
    (h0065 : 119 ≤ Y 7)
    (h0069 : 216 ≤ Y 9)
    (h0071 : X 9 ≤ 160)
    (h0073 : 72 ≤ Y 0)
    (h0216 : 21548 ≤ 119 * (X 1 - X 0) + (-154 : ℝ) * (Y 1 - Y 0))
    (h0220 : 14624 ≤ 68 * (X 5 - X 0) + 161 * (Y 5 - Y 0))
    (h0227 : 21720 ≤ 118 * (X 2 - X 1) + 156 * (Y 2 - Y 1))
    (h0239 : 20608 ≤ (-169 : ℝ) * (X 5 - X 2) + 159 * (Y 5 - Y 2))
    (h0256 : 14799 ≤ (-89 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4))
    (h0275 : 12799 ≤ 69 * (X 11 - X 7) + 140 * (Y 11 - Y 7))
    : 134 ≤ Y 5 ∧ X 7 ≤ 279 ∧ X 6 ≤ 196 ∧ 223 ≤ Y 9 ∧ X 9 ≤ 153 ∧ X 8 ≤ 94 := by
  have h0282 : 134 ≤ Y 5 := by
    linarith only [h0000, h0073, h0006, h0048, h0216, h0220, h0227, h0239]
  have h0283 : X 7 ≤ 285 := by
    linarith only [h0017, h0018, h0045, h0047, h0256, h0275]
  have h0324 : 15399 ≤ (-95 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 5) (c := 19) (d := 121)
      (dp 4 7 (by decide))
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0283, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0283, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0283, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0283, h0065, h0063])
    linarith only [step]
  have h0343 : 13399 ≤ 75 * (X 11 - X 7) + 140 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-25 : ℝ)) (b := 100) (c := 19) (d := 121)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0283, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0283, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0283, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0283, h0065, h0063, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0350 : X 7 ≤ 279 := by
    linarith only [h0017, h0018, h0045, h0047, h0324, h0343]
  have h0351 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0059, h0027, h0065, h0063]
    · linarith only [h0059, h0027, h0065, h0063]
    · norm_num
  have h0352 : X 6 ≤ 196 := by
    linarith only [h0351, h0350]
  have h0353 : 66 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 96) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0069]
    · linarith only [h0024, h0352, h0036, h0071]
    · linarith only [h0024, h0352, h0036, h0071]
    · norm_num
  have h0354 : 223 ≤ Y 9 := by
    linarith only [h0353, h0059]
  have h0355 : 87 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 77) (dp 9 10 (by decide))
    · linarith only [h0071, h0040]
    · linarith only [h0354, h0039, h0042, h0043]
    · linarith only [h0354, h0039, h0042, h0043]
    · norm_num
  have h0356 : X 9 ≤ 153 := by
    linarith only [h0355, h0041]
  have h0357 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0354, h0039]
    · linarith only [h0034, h0035, h0354, h0039]
    · norm_num
  have h0358 : X 8 ≤ 94 := by
    linarith only [h0357, h0356]
  exact ⟨h0282, h0350, h0352, h0354, h0356, h0358⟩

private theorem cut_312111113lr_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0048 : X 2 ≤ 150)
    (h0049 : 280 ≤ X 4)
    (h0052 : 74 ≤ Y 2)
    (h0057 : 119 ≤ X 2)
    (h0059 : 157 ≤ Y 6)
    (h0063 : Y 7 ≤ 181)
    (h0065 : 119 ≤ Y 7)
    (h0350 : X 7 ≤ 279)
    (h0352 : X 6 ≤ 196)
    (h0354 : 223 ≤ Y 9)
    (h0356 : X 9 ≤ 153)
    (h0358 : X 8 ≤ 94)
    : 161 ≤ Y 6 ∧ 227 ≤ Y 9 ∧ X 9 ≤ 150 ∧ X 8 ≤ 91 ∧ X 7 ≤ 274 ∧ X 6 ≤ 191 := by
  have h0359 : 87 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 77) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0059]
    · linarith only [h0057, h0048, h0024, h0352]
    · linarith only [h0057, h0048, h0024, h0352]
    · norm_num
  have h0360 : 161 ≤ Y 6 := by
    linarith only [h0359, h0052]
  have h0361 : 66 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 96) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0354]
    · linarith only [h0024, h0352, h0036, h0356]
    · linarith only [h0024, h0352, h0036, h0356]
    · norm_num
  have h0362 : 227 ≤ Y 9 := by
    linarith only [h0361, h0360]
  have h0363 : 90 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 73) (dp 9 10 (by decide))
    · linarith only [h0356, h0040]
    · linarith only [h0362, h0039, h0042, h0043]
    · linarith only [h0362, h0039, h0042, h0043]
    · norm_num
  have h0364 : X 9 ≤ 150 := by
    linarith only [h0363, h0041]
  have h0365 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0358, h0036]
    · linarith only [h0034, h0035, h0362, h0039]
    · linarith only [h0034, h0035, h0362, h0039]
    · norm_num
  have h0366 : X 8 ≤ 91 := by
    linarith only [h0365, h0364]
  have h0407 : 15999 ≤ (-101 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-1 : ℝ)) (c := 19) (d := 121)
      (dp 4 7 (by decide))
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0350, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0350, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0350, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0350, h0065, h0063])
    linarith only [step]
  have h0426 : 13999 ≤ 81 * (X 11 - X 7) + 140 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-19 : ℝ)) (b := 100) (c := 19) (d := 121)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0350, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0350, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0350, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0350, h0065, h0063, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0433 : X 7 ≤ 274 := by
    linarith only [h0017, h0018, h0045, h0047, h0407, h0426]
  have h0434 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0352, h0028]
    · linarith only [h0360, h0027, h0065, h0063]
    · linarith only [h0360, h0027, h0065, h0063]
    · norm_num
  have h0435 : X 6 ≤ 191 := by
    linarith only [h0434, h0433]
  exact ⟨h0360, h0362, h0364, h0366, h0433, h0435⟩

private theorem cut_312111113lr_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0003 : Y 0 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0073 : 72 ≤ Y 0)
    (h0077 : X 0 ≤ 32)
    (h0282 : 134 ≤ Y 5)
    (h0360 : 161 ≤ Y 6)
    (h0362 : 227 ≤ Y 9)
    (h0364 : X 9 ≤ 150)
    (h0366 : X 8 ≤ 91)
    (h0435 : X 6 ≤ 191)
    : 233 ≤ Y 9 ∧ X 9 ≤ 145 ∧ X 5 ≤ 95 ∧ 139 ≤ Y 5 ∧ 206 ≤ Y 8 ∧ 69 < (X 9 - X 8) := by
  have h0436 : 72 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 91) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0362]
    · linarith only [h0024, h0435, h0036, h0364]
    · linarith only [h0024, h0435, h0036, h0364]
    · norm_num
  have h0437 : 233 ≤ Y 9 := by
    linarith only [h0436, h0360]
  have h0438 : 95 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 67) (dp 9 10 (by decide))
    · linarith only [h0364, h0040]
    · linarith only [h0437, h0039, h0042, h0043]
    · linarith only [h0437, h0039, h0042, h0043]
    · norm_num
  have h0439 : X 9 ≤ 145 := by
    linarith only [h0438, h0041]
  have h0440 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0366, h0036]
    · linarith only [h0034, h0035, h0437, h0039]
    · linarith only [h0034, h0035, h0437, h0039]
    · norm_num
  have h0441 : X 8 ≤ 86 := by
    linarith only [h0440, h0439]
  have h0442 : 96 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 66) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0282, h0023, h0360, h0027]
    · linarith only [h0282, h0023, h0360, h0027]
    · norm_num
  have h0443 : X 5 ≤ 95 := by
    linarith only [h0442, h0435]
  have h0444 : 67 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 95) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0282]
    · linarith only [h0000, h0077, h0020, h0443]
    · linarith only [h0000, h0077, h0020, h0443]
    · norm_num
  have h0445 : 139 ≤ Y 5 := by
    linarith only [h0444, h0073]
  have h0446 : 67 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 95) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0443, h0032, h0441]
    · linarith only [h0020, h0443, h0032, h0441]
    · norm_num
  have h0447 : 206 ≤ Y 8 := by
    linarith only [h0446, h0445]
  have h0448 : 69 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 94) (dp 8 9 (by decide))
    · linarith only [h0441, h0036]
    · linarith only [h0447, h0035, h0437, h0039]
    · linarith only [h0447, h0035, h0437, h0039]
    · norm_num
  exact ⟨h0437, h0439, h0443, h0445, h0447, h0448⟩

private theorem cut_312111113lr_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0052 : 74 ≤ Y 2)
    (h0057 : 119 ≤ X 2)
    (h0360 : 161 ≤ Y 6)
    (h0435 : X 6 ≤ 191)
    (h0437 : 233 ≤ Y 9)
    (h0439 : X 9 ≤ 145)
    (h0443 : X 5 ≤ 95)
    (h0445 : 139 ≤ Y 5)
    (h0447 : 206 ≤ Y 8)
    (h0448 : 69 < (X 9 - X 8))
    : 165 ≤ Y 6 ∧ 237 ≤ Y 9 ∧ X 9 ≤ 142 ∧ X 8 ≤ 73 ∧ X 5 ≤ 92 ∧ 210 ≤ Y 8 := by
  have h0449 : X 8 ≤ 76 := by
    linarith only [h0448, h0439]
  have h0450 : 91 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 72) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0360]
    · linarith only [h0057, h0048, h0024, h0435]
    · linarith only [h0057, h0048, h0024, h0435]
    · norm_num
  have h0451 : 165 ≤ Y 6 := by
    linarith only [h0450, h0052]
  have h0452 : 72 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 91) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0437]
    · linarith only [h0024, h0435, h0036, h0439]
    · linarith only [h0024, h0435, h0036, h0439]
    · norm_num
  have h0453 : 237 ≤ Y 9 := by
    linarith only [h0452, h0451]
  have h0454 : 98 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 63) (dp 9 10 (by decide))
    · linarith only [h0439, h0040]
    · linarith only [h0453, h0039, h0042, h0043]
    · linarith only [h0453, h0039, h0042, h0043]
    · norm_num
  have h0455 : X 9 ≤ 142 := by
    linarith only [h0454, h0041]
  have h0456 : 69 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 94) (dp 8 9 (by decide))
    · linarith only [h0449, h0036]
    · linarith only [h0447, h0035, h0453, h0039]
    · linarith only [h0447, h0035, h0453, h0039]
    · norm_num
  have h0457 : X 8 ≤ 73 := by
    linarith only [h0456, h0455]
  have h0458 : 99 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 61) (dp 5 6 (by decide))
    · linarith only [h0443, h0024]
    · linarith only [h0445, h0023, h0451, h0027]
    · linarith only [h0445, h0023, h0451, h0027]
    · norm_num
  have h0459 : X 5 ≤ 92 := by
    linarith only [h0458, h0435]
  have h0460 : 71 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 92) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0447]
    · linarith only [h0020, h0459, h0032, h0457]
    · linarith only [h0020, h0459, h0032, h0457]
    · norm_num
  have h0461 : 210 ≤ Y 8 := by
    linarith only [h0460, h0445]
  exact ⟨h0451, h0453, h0455, h0457, h0459, h0461⟩

private theorem cut_312111113lr_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0003 : Y 0 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0073 : 72 ≤ Y 0)
    (h0077 : X 0 ≤ 32)
    (h0435 : X 6 ≤ 191)
    (h0445 : 139 ≤ Y 5)
    (h0451 : 165 ≤ Y 6)
    (h0453 : 237 ≤ Y 9)
    (h0455 : X 9 ≤ 142)
    (h0457 : X 8 ≤ 73)
    (h0459 : X 5 ≤ 92)
    (h0461 : 210 ≤ Y 8)
    : 143 ≤ Y 5 ∧ X 8 ≤ 64 ∧ X 5 ≤ 90 ∧ 101 ≤ X 6 ∧ 217 ≤ Y 8 := by
  have h0462 : 74 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 90) (dp 8 9 (by decide))
    · linarith only [h0457, h0036]
    · linarith only [h0461, h0035, h0453, h0039]
    · linarith only [h0461, h0035, h0453, h0039]
    · norm_num
  have h0463 : X 8 ≤ 68 := by
    linarith only [h0462, h0455]
  have h0464 : 71 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 92) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0445]
    · linarith only [h0000, h0077, h0020, h0459]
    · linarith only [h0000, h0077, h0020, h0459]
    · norm_num
  have h0465 : 143 ≤ Y 5 := by
    linarith only [h0464, h0073]
  have h0466 : 71 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 92) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0461]
    · linarith only [h0020, h0459, h0032, h0463]
    · linarith only [h0020, h0459, h0032, h0463]
    · norm_num
  have h0467 : 214 ≤ Y 8 := by
    linarith only [h0466, h0465]
  have h0468 : 78 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 86) (dp 8 9 (by decide))
    · linarith only [h0463, h0036]
    · linarith only [h0467, h0035, h0453, h0039]
    · linarith only [h0467, h0035, h0453, h0039]
    · norm_num
  have h0469 : X 8 ≤ 64 := by
    linarith only [h0468, h0455]
  have h0470 : 101 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 57) (dp 5 6 (by decide))
    · linarith only [h0459, h0024]
    · linarith only [h0465, h0023, h0451, h0027]
    · linarith only [h0465, h0023, h0451, h0027]
    · norm_num
  have h0471 : X 5 ≤ 90 := by
    linarith only [h0470, h0435]
  have h0472 : 101 ≤ X 6 := by
    linarith only [h0470, h0020]
  have h0473 : 74 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 90) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0467]
    · linarith only [h0020, h0471, h0032, h0469]
    · linarith only [h0020, h0471, h0032, h0469]
    · norm_num
  have h0474 : 217 ≤ Y 8 := by
    linarith only [h0473, h0465]
  exact ⟨h0465, h0469, h0471, h0472, h0474⟩

private theorem cut_312111113lr_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0003 : Y 0 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0049 : 280 ≤ X 4)
    (h0063 : Y 7 ≤ 181)
    (h0065 : 119 ≤ Y 7)
    (h0073 : 72 ≤ Y 0)
    (h0077 : X 0 ≤ 32)
    (h0433 : X 7 ≤ 274)
    (h0435 : X 6 ≤ 191)
    (h0451 : 165 ≤ Y 6)
    (h0453 : 237 ≤ Y 9)
    (h0455 : X 9 ≤ 142)
    (h0465 : 143 ≤ Y 5)
    (h0469 : X 8 ≤ 64)
    (h0471 : X 5 ≤ 90)
    (h0472 : 101 ≤ X 6)
    (h0474 : 217 ≤ Y 8)
    : 146 ≤ Y 5 ∧ X 5 ≤ 88 ∧ 103 ≤ X 6 ∧ 222 ≤ Y 8 ∧ X 7 ≤ 270 ∧ 86 < (X 9 - X 8) := by
  have h0475 : 81 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 83) (dp 8 9 (by decide))
    · linarith only [h0469, h0036]
    · linarith only [h0474, h0035, h0453, h0039]
    · linarith only [h0474, h0035, h0453, h0039]
    · norm_num
  have h0476 : X 8 ≤ 61 := by
    linarith only [h0475, h0455]
  have h0477 : 74 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 90) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0465]
    · linarith only [h0000, h0077, h0020, h0471]
    · linarith only [h0000, h0077, h0020, h0471]
    · norm_num
  have h0478 : 146 ≤ Y 5 := by
    linarith only [h0477, h0073]
  have h0479 : 103 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 54) (dp 5 6 (by decide))
    · linarith only [h0471, h0472]
    · linarith only [h0478, h0023, h0451, h0027]
    · linarith only [h0478, h0023, h0451, h0027]
    · norm_num
  have h0480 : X 5 ≤ 88 := by
    linarith only [h0479, h0435]
  have h0481 : 103 ≤ X 6 := by
    linarith only [h0479, h0020]
  have h0482 : 76 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 88) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0474]
    · linarith only [h0020, h0480, h0032, h0476]
    · linarith only [h0020, h0480, h0032, h0476]
    · norm_num
  have h0483 : 222 ≤ Y 8 := by
    linarith only [h0482, h0478]
  have h0524 : 16499 ≤ (-106 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-6 : ℝ)) (c := 19) (d := 121)
      (dp 4 7 (by decide))
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0433, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0433, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0433, h0065, h0063])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0433, h0065, h0063])
    linarith only [step]
  have h0543 : 14499 ≤ 86 * (X 11 - X 7) + 140 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-14 : ℝ)) (b := 100) (c := 19) (d := 121)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0433, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0433, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0433, h0065, h0063, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0433, h0065, h0063, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0550 : X 7 ≤ 270 := by
    linarith only [h0017, h0018, h0045, h0047, h0524, h0543]
  have h0551 : 86 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 78) (dp 8 9 (by decide))
    · linarith only [h0476, h0036]
    · linarith only [h0483, h0035, h0453, h0039]
    · linarith only [h0483, h0035, h0453, h0039]
    · norm_num
  exact ⟨h0478, h0480, h0481, h0483, h0550, h0551⟩

private theorem cut_312111113lr_11 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0003 : Y 0 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0032 : 0 ≤ X 8)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0063 : Y 7 ≤ 181)
    (h0065 : 119 ≤ Y 7)
    (h0073 : 72 ≤ Y 0)
    (h0077 : X 0 ≤ 32)
    (h0435 : X 6 ≤ 191)
    (h0451 : 165 ≤ Y 6)
    (h0453 : 237 ≤ Y 9)
    (h0455 : X 9 ≤ 142)
    (h0478 : 146 ≤ Y 5)
    (h0480 : X 5 ≤ 88)
    (h0481 : 103 ≤ X 6)
    (h0483 : 222 ≤ Y 8)
    (h0550 : X 7 ≤ 270)
    (h0551 : 86 < (X 9 - X 8))
    : X 8 ≤ 56 ∧ X 6 ≤ 187 ∧ 242 ≤ Y 9 ∧ X 9 ≤ 139 ∧ 201 ≤ X 10 ∧ X 5 ≤ 84 ∧ 152 ≤ Y 5 ∧ 80 < (Y 8 - Y 5) := by
  have h0552 : X 8 ≤ 56 := by
    linarith only [h0551, h0455]
  have h0553 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0435, h0028]
    · linarith only [h0451, h0027, h0065, h0063]
    · linarith only [h0451, h0027, h0065, h0063]
    · norm_num
  have h0554 : X 6 ≤ 187 := by
    linarith only [h0553, h0550]
  have h0555 : 77 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 87) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0453]
    · linarith only [h0481, h0554, h0036, h0455]
    · linarith only [h0481, h0554, h0036, h0455]
    · norm_num
  have h0556 : 242 ≤ Y 9 := by
    linarith only [h0555, h0451]
  have h0557 : 101 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 58) (dp 9 10 (by decide))
    · linarith only [h0455, h0040]
    · linarith only [h0556, h0039, h0042, h0043]
    · linarith only [h0556, h0039, h0042, h0043]
    · norm_num
  have h0558 : X 9 ≤ 139 := by
    linarith only [h0557, h0041]
  have h0559 : 201 ≤ X 10 := by
    linarith only [h0557, h0036]
  have h0560 : 103 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 54) (dp 5 6 (by decide))
    · linarith only [h0480, h0481]
    · linarith only [h0478, h0023, h0451, h0027]
    · linarith only [h0478, h0023, h0451, h0027]
    · norm_num
  have h0561 : X 5 ≤ 84 := by
    linarith only [h0560, h0554]
  have h0562 : 80 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 84) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0478]
    · linarith only [h0000, h0077, h0020, h0561]
    · linarith only [h0000, h0077, h0020, h0561]
    · norm_num
  have h0563 : 152 ≤ Y 5 := by
    linarith only [h0562, h0073]
  have h0564 : 80 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 84) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0483]
    · linarith only [h0020, h0561, h0032, h0552]
    · linarith only [h0020, h0561, h0032, h0552]
    · norm_num
  exact ⟨h0552, h0554, h0556, h0558, h0559, h0561, h0563, h0564⟩

private theorem cut_312111113lr_12 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0003 : Y 0 ≤ 100)
    (h0011 : Y 2 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0052 : 74 ≤ Y 2)
    (h0057 : 119 ≤ X 2)
    (h0077 : X 0 ≤ 32)
    (h0451 : 165 ≤ Y 6)
    (h0481 : 103 ≤ X 6)
    (h0552 : X 8 ≤ 56)
    (h0554 : X 6 ≤ 187)
    (h0556 : 242 ≤ Y 9)
    (h0558 : X 9 ≤ 139)
    (h0561 : X 5 ≤ 84)
    (h0563 : 152 ≤ Y 5)
    (h0564 : 80 < (Y 8 - Y 5))
    : X 8 ≤ 45 ∧ X 5 ≤ 81 ∧ 106 ≤ X 6 ∧ 235 ≤ Y 8 ∧ 168 ≤ Y 6 ∧ 245 ≤ Y 9 ∧ 83 < (Y 5 - Y 0) := by
  have h0565 : 232 ≤ Y 8 := by
    linarith only [h0564, h0563]
  have h0566 : 94 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 68) (dp 8 9 (by decide))
    · linarith only [h0552, h0036]
    · linarith only [h0565, h0035, h0556, h0039]
    · linarith only [h0565, h0035, h0556, h0039]
    · norm_num
  have h0567 : X 8 ≤ 45 := by
    linarith only [h0566, h0558]
  have h0568 : 106 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 48) (dp 5 6 (by decide))
    · linarith only [h0561, h0481]
    · linarith only [h0563, h0023, h0451, h0027]
    · linarith only [h0563, h0023, h0451, h0027]
    · norm_num
  have h0569 : X 5 ≤ 81 := by
    linarith only [h0568, h0554]
  have h0570 : 106 ≤ X 6 := by
    linarith only [h0568, h0020]
  have h0571 : 83 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0565]
    · linarith only [h0020, h0569, h0032, h0567]
    · linarith only [h0020, h0569, h0032, h0567]
    · norm_num
  have h0572 : 235 ≤ Y 8 := by
    linarith only [h0571, h0563]
  have h0573 : 94 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 68) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0451]
    · linarith only [h0057, h0048, h0570, h0554]
    · linarith only [h0057, h0048, h0570, h0554]
    · norm_num
  have h0574 : 168 ≤ Y 6 := by
    linarith only [h0573, h0052]
  have h0575 : 77 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 87) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0556]
    · linarith only [h0570, h0554, h0036, h0558]
    · linarith only [h0570, h0554, h0036, h0558]
    · norm_num
  have h0576 : 245 ≤ Y 9 := by
    linarith only [h0575, h0574]
  have h0577 : 83 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 81) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0563]
    · linarith only [h0000, h0077, h0020, h0569]
    · linarith only [h0000, h0077, h0020, h0569]
    · norm_num
  exact ⟨h0567, h0569, h0570, h0572, h0574, h0576, h0577⟩

private theorem cut_312111113lr_13 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0073 : 72 ≤ Y 0)
    (h0558 : X 9 ≤ 139)
    (h0559 : 201 ≤ X 10)
    (h0567 : X 8 ≤ 45)
    (h0569 : X 5 ≤ 81)
    (h0572 : 235 ≤ Y 8)
    (h0576 : 245 ≤ Y 9)
    (h0577 : 83 < (Y 5 - Y 0))
    : 155 ≤ Y 5 ∧ 238 ≤ Y 8 ∧ X 8 ≤ 41 ∧ X 9 ≤ 138 ∧ 202 ≤ X 10 ∧ 63 < (Y 10 - Y 11) ∧ Y 11 ≤ 237 := by
  have h0578 : 155 ≤ Y 5 := by
    linarith only [h0577, h0073]
  have h0579 : 83 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0572]
    · linarith only [h0020, h0569, h0032, h0567]
    · linarith only [h0020, h0569, h0032, h0567]
    · norm_num
  have h0580 : 238 ≤ Y 8 := by
    linarith only [h0579, h0578]
  have h0581 : 98 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 62) (dp 8 9 (by decide))
    · linarith only [h0567, h0036]
    · linarith only [h0580, h0035, h0576, h0039]
    · linarith only [h0580, h0035, h0576, h0039]
    · norm_num
  have h0582 : X 8 ≤ 41 := by
    linarith only [h0581, h0558]
  have h0583 : 61 < (Y 10 - Y 11) := by
    apply directed_gap (s := 20) (v := (X 10 - X 11)) (b := 99) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0042]
    · linarith only [h0044, h0045, h0559, h0041]
    · linarith only [h0044, h0045, h0559, h0041]
    · norm_num
  have h0584 : Y 11 ≤ 239 := by
    linarith only [h0583, h0043]
  have h0585 : 261 ≤ Y 10 := by
    linarith only [h0583, h0046]
  have h0586 : 102 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 55) (dp 9 10 (by decide))
    · linarith only [h0558, h0559]
    · linarith only [h0576, h0039, h0585, h0043]
    · linarith only [h0576, h0039, h0585, h0043]
    · norm_num
  have h0587 : X 9 ≤ 138 := by
    linarith only [h0586, h0041]
  have h0588 : 202 ≤ X 10 := by
    linarith only [h0586, h0036]
  have h0589 : 63 < (Y 10 - Y 11) := by
    apply directed_gap (s := 20) (v := (X 10 - X 11)) (b := 98) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0584, h0585]
    · linarith only [h0044, h0045, h0588, h0041]
    · linarith only [h0044, h0045, h0588, h0041]
    · norm_num
  have h0590 : Y 11 ≤ 237 := by
    linarith only [h0589, h0043]
  exact ⟨h0578, h0580, h0582, h0587, h0588, h0589, h0590⟩

private theorem cut_312111113lr_14 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0063 : Y 7 ≤ 181)
    (h0550 : X 7 ≤ 270)
    (h0554 : X 6 ≤ 187)
    (h0569 : X 5 ≤ 81)
    (h0570 : 106 ≤ X 6)
    (h0574 : 168 ≤ Y 6)
    (h0576 : 245 ≤ Y 9)
    (h0578 : 155 ≤ Y 5)
    (h0580 : 238 ≤ Y 8)
    (h0582 : X 8 ≤ 41)
    (h0587 : X 9 ≤ 138)
    (h0588 : 202 ≤ X 10)
    (h0589 : 63 < (Y 10 - Y 11))
    (h0590 : Y 11 ≤ 237)
    : 263 ≤ Y 10 ∧ Y 7 ≤ 178 ∧ X 5 ≤ 80 ∧ 107 ≤ X 6 ∧ 261 ≤ X 11 ∧ 239 ≤ Y 8 ∧ 99 < (X 9 - X 8) := by
  have h0591 : 263 ≤ Y 10 := by
    linarith only [h0589, h0046]
  have h0592 : 59 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0063, h0046]
    · linarith only [h0028, h0550, h0044, h0045]
    · linarith only [h0028, h0550, h0044, h0045]
    · norm_num
  have h0593 : Y 7 ≤ 178 := by
    linarith only [h0592, h0590]
  have h0594 : 107 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 45) (dp 5 6 (by decide))
    · linarith only [h0569, h0570]
    · linarith only [h0578, h0023, h0574, h0027]
    · linarith only [h0578, h0023, h0574, h0027]
    · norm_num
  have h0595 : X 5 ≤ 80 := by
    linarith only [h0594, h0554]
  have h0596 : 107 ≤ X 6 := by
    linarith only [h0594, h0020]
  have h0597 : 59 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 100) (dp 10 11 (by decide))
    · linarith only [h0041, h0044]
    · linarith only [h0591, h0043, h0046, h0590]
    · linarith only [h0591, h0043, h0046, h0590]
    · norm_num
  have h0598 : 261 ≤ X 11 := by
    linarith only [h0597, h0588]
  have h0599 : 98 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 62) (dp 8 9 (by decide))
    · linarith only [h0582, h0036]
    · linarith only [h0580, h0035, h0576, h0039]
    · linarith only [h0580, h0035, h0576, h0039]
    · norm_num
  have h0600 : X 8 ≤ 40 := by
    linarith only [h0599, h0587]
  have h0601 : 84 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 80) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0580]
    · linarith only [h0020, h0595, h0032, h0600]
    · linarith only [h0020, h0595, h0032, h0600]
    · norm_num
  have h0602 : 239 ≤ Y 8 := by
    linarith only [h0601, h0578]
  have h0603 : 99 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 61) (dp 8 9 (by decide))
    · linarith only [h0600, h0036]
    · linarith only [h0602, h0035, h0576, h0039]
    · linarith only [h0602, h0035, h0576, h0039]
    · norm_num
  exact ⟨h0591, h0593, h0595, h0596, h0598, h0602, h0603⟩

private theorem cut_312111113lr_15 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0036 : 100 ≤ X 9)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0048 : X 2 ≤ 150)
    (h0049 : 280 ≤ X 4)
    (h0052 : 74 ≤ Y 2)
    (h0056 : X 1 ≤ 91)
    (h0057 : 119 ≤ X 2)
    (h0065 : 119 ≤ Y 7)
    (h0213 : Y 1 ≤ 18)
    (h0550 : X 7 ≤ 270)
    (h0554 : X 6 ≤ 187)
    (h0574 : 168 ≤ Y 6)
    (h0576 : 245 ≤ Y 9)
    (h0587 : X 9 ≤ 138)
    (h0590 : Y 11 ≤ 237)
    (h0593 : Y 7 ≤ 178)
    (h0596 : 107 ≤ X 6)
    (h0598 : 261 ≤ X 11)
    (h0603 : 99 < (X 9 - X 8))
    : X 8 ≤ 39 ∧ 169 ≤ Y 6 ∧ X 7 ≤ 263 ∧ X 6 ≤ 180 ∧ 84 < (Y 9 - Y 6) := by
  have h0604 : X 8 ≤ 39 := by
    linarith only [h0603, h0587]
  have h0616 : 21720 ≤ 118 * (X 2 - X 1) + 156 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 90) (c := 56) (d := 100)
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0056, h0006, h0213, h0057, h0048, h0052, h0011])
      (by linarith only [h0004, h0056, h0006, h0213, h0057, h0048, h0052, h0011])
      (by linarith only [h0004, h0056, h0006, h0213, h0057, h0048, h0052, h0011])
      (by linarith only [h0004, h0056, h0006, h0213, h0057, h0048, h0052, h0011])
    linarith only [step]
  have h0626 : 23050 ≤ 171 * (X 3 - X 2) + (-134 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 50) (b := 121) (c := (-100 : ℝ)) (d := (-34 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0057, h0048, h0052, h0011, h0012, h0013, h0014, h0015])
      (by linarith only [h0057, h0048, h0052, h0011, h0012, h0013, h0014, h0015])
      (by linarith only [h0057, h0048, h0052, h0011, h0012, h0013, h0014, h0015])
      (by linarith only [h0057, h0048, h0052, h0011, h0012, h0013, h0014, h0015])
    linarith only [step]
  have h0629 : 19244 ≤ 25 * (X 6 - X 2) + 194 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := (-43 : ℝ)) (b := 68) (c := 68) (d := 126)
      (dp 2 6 (by decide))
      (by linarith only [h0057, h0048, h0052, h0011, h0596, h0554, h0574, h0027])
      (by linarith only [h0057, h0048, h0052, h0011, h0596, h0554, h0574, h0027])
      (by linarith only [h0057, h0048, h0052, h0011, h0596, h0554, h0574, h0027])
      (by linarith only [h0057, h0048, h0052, h0011, h0596, h0554, h0574, h0027])
    linarith only [step]
  have h0635 : 19600 ≤ 140 * (X 4 - X 3) + 120 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 40) (b := 100) (c := 20) (d := 100)
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0049, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0049, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0049, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0049, h0017, h0018, h0019])
    linarith only [step]
  have h0645 : 16842 ≤ (-110 : ℝ) * (X 7 - X 4) + 137 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-10 : ℝ)) (c := 19) (d := 118)
      (dp 4 7 (by decide))
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0550, h0065, h0593])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0550, h0065, h0593])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0550, h0065, h0593])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0550, h0065, h0593])
    linarith only [step]
  have h0656 : 14909 ≤ 176 * (X 7 - X 6) + (-71 : ℝ) * (Y 7 - Y 6) := by
    have step := scaled_secant (a := 13) (b := 163) (c := (-81 : ℝ)) (d := 10)
      (dp 6 7 (by decide))
      (by linarith only [h0596, h0554, h0574, h0027, h0028, h0550, h0065, h0593])
      (by linarith only [h0596, h0554, h0574, h0027, h0028, h0550, h0065, h0593])
      (by linarith only [h0596, h0554, h0574, h0027, h0028, h0550, h0065, h0593])
      (by linarith only [h0596, h0554, h0574, h0027, h0028, h0550, h0065, h0593])
    linarith only [step]
  have h0664 : 15296 ≤ 91 * (X 11 - X 7) + 140 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-9 : ℝ)) (b := 100) (c := 22) (d := 118)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0550, h0065, h0593, h0598, h0045, h0046, h0590])
      (by linarith only [h0028, h0550, h0065, h0593, h0598, h0045, h0046, h0590])
      (by linarith only [h0028, h0550, h0065, h0593, h0598, h0045, h0046, h0590])
      (by linarith only [h0028, h0550, h0065, h0593, h0598, h0045, h0046, h0590])
    linarith only [step]
  have h0671 : 169 ≤ Y 6 := by
    linarith only [h0004, h0006, h0052, h0014, h0017, h0045, h0590, h0616, h0626, h0629, h0635, h0645, h0656, h0664]
  have h0672 : X 7 ≤ 263 := by
    linarith only [h0017, h0018, h0045, h0590, h0645, h0664]
  have h0673 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0554, h0028]
    · linarith only [h0671, h0027, h0065, h0593]
    · linarith only [h0671, h0027, h0065, h0593]
    · norm_num
  have h0674 : X 6 ≤ 180 := by
    linarith only [h0673, h0672]
  have h0675 : 84 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 80) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0576]
    · linarith only [h0596, h0674, h0036, h0587]
    · linarith only [h0596, h0674, h0036, h0587]
    · norm_num
  exact ⟨h0604, h0671, h0672, h0674, h0675⟩

private theorem cut_312111113lr_16 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0003 : Y 0 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0043 : Y 10 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0073 : 72 ≤ Y 0)
    (h0077 : X 0 ≤ 32)
    (h0578 : 155 ≤ Y 5)
    (h0587 : X 9 ≤ 138)
    (h0588 : 202 ≤ X 10)
    (h0590 : Y 11 ≤ 237)
    (h0591 : 263 ≤ Y 10)
    (h0595 : X 5 ≤ 80)
    (h0596 : 107 ≤ X 6)
    (h0598 : 261 ≤ X 11)
    (h0602 : 239 ≤ Y 8)
    (h0604 : X 8 ≤ 39)
    (h0671 : 169 ≤ Y 6)
    (h0674 : X 6 ≤ 180)
    (h0675 : 84 < (Y 9 - Y 6))
    : 253 ≤ Y 9 ∧ X 9 ≤ 134 ∧ 206 ≤ X 10 ∧ Y 11 ≤ 231 ∧ 269 ≤ Y 10 ∧ X 5 ≤ 73 ∧ 162 ≤ Y 5 ∧ 252 ≤ Y 8 := by
  have h0676 : 253 ≤ Y 9 := by
    linarith only [h0675, h0671]
  have h0677 : 106 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 47) (dp 9 10 (by decide))
    · linarith only [h0587, h0588]
    · linarith only [h0676, h0039, h0591, h0043]
    · linarith only [h0676, h0039, h0591, h0043]
    · norm_num
  have h0678 : X 9 ≤ 134 := by
    linarith only [h0677, h0041]
  have h0679 : 206 ≤ X 10 := by
    linarith only [h0677, h0036]
  have h0680 : 69 < (Y 10 - Y 11) := by
    apply directed_gap (s := 20) (v := (X 10 - X 11)) (b := 94) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0590, h0591]
    · linarith only [h0598, h0045, h0679, h0041]
    · linarith only [h0598, h0045, h0679, h0041]
    · norm_num
  have h0681 : Y 11 ≤ 231 := by
    linarith only [h0680, h0043]
  have h0682 : 269 ≤ Y 10 := by
    linarith only [h0680, h0046]
  have h0683 : 107 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 45) (dp 5 6 (by decide))
    · linarith only [h0595, h0596]
    · linarith only [h0578, h0023, h0671, h0027]
    · linarith only [h0578, h0023, h0671, h0027]
    · norm_num
  have h0684 : X 5 ≤ 73 := by
    linarith only [h0683, h0674]
  have h0685 : 90 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 73) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0578]
    · linarith only [h0000, h0077, h0020, h0684]
    · linarith only [h0000, h0077, h0020, h0684]
    · norm_num
  have h0686 : 162 ≤ Y 5 := by
    linarith only [h0685, h0073]
  have h0687 : 90 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 73) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0602]
    · linarith only [h0020, h0684, h0032, h0604]
    · linarith only [h0020, h0684, h0032, h0604]
    · norm_num
  have h0688 : 252 ≤ Y 8 := by
    linarith only [h0687, h0686]
  exact ⟨h0676, h0678, h0679, h0681, h0682, h0684, h0686, h0688⟩

private theorem cut_312111113lr_17 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0043 : Y 10 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0065 : 119 ≤ Y 7)
    (h0593 : Y 7 ≤ 178)
    (h0598 : 261 ≤ X 11)
    (h0604 : X 8 ≤ 39)
    (h0671 : 169 ≤ Y 6)
    (h0672 : X 7 ≤ 263)
    (h0674 : X 6 ≤ 180)
    (h0676 : 253 ≤ Y 9)
    (h0678 : X 9 ≤ 134)
    (h0679 : 206 ≤ X 10)
    (h0681 : Y 11 ≤ 231)
    (h0682 : 269 ≤ Y 10)
    (h0688 : 252 ≤ Y 8)
    : X 8 ≤ 28 ∧ 106 ≤ X 9 ∧ 212 ≤ X 10 ∧ Y 11 ≤ 224 ∧ 276 ≤ Y 10 ∧ Y 7 ≤ 165 ∧ X 7 ≤ 250 ∧ 83 < (X 7 - X 6) := by
  have h0689 : 106 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 48) (dp 8 9 (by decide))
    · linarith only [h0604, h0036]
    · linarith only [h0688, h0035, h0676, h0039]
    · linarith only [h0688, h0035, h0676, h0039]
    · norm_num
  have h0690 : X 8 ≤ 28 := by
    linarith only [h0689, h0678]
  have h0691 : 106 ≤ X 9 := by
    linarith only [h0689, h0032]
  have h0692 : 106 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 47) (dp 9 10 (by decide))
    · linarith only [h0678, h0679]
    · linarith only [h0676, h0039, h0682, h0043]
    · linarith only [h0676, h0039, h0682, h0043]
    · norm_num
  have h0693 : 212 ≤ X 10 := by
    linarith only [h0692, h0691]
  have h0694 : 76 < (Y 10 - Y 11) := by
    apply directed_gap (s := 20) (v := (X 10 - X 11)) (b := 88) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0681, h0682]
    · linarith only [h0598, h0045, h0693, h0041]
    · linarith only [h0598, h0045, h0693, h0041]
    · norm_num
  have h0695 : Y 11 ≤ 224 := by
    linarith only [h0694, h0043]
  have h0696 : 276 ≤ Y 10 := by
    linarith only [h0694, h0046]
  have h0697 : 59 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0593, h0046]
    · linarith only [h0028, h0672, h0598, h0045]
    · linarith only [h0028, h0672, h0598, h0045]
    · norm_num
  have h0698 : Y 7 ≤ 165 := by
    linarith only [h0697, h0695]
  have h0699 : 50 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 105) (dp 7 11 (by decide))
    · linarith only [h0672, h0598]
    · linarith only [h0065, h0698, h0046, h0695]
    · linarith only [h0065, h0698, h0046, h0695]
    · norm_num
  have h0700 : X 7 ≤ 250 := by
    linarith only [h0699, h0045]
  have h0701 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0674, h0028]
    · linarith only [h0671, h0027, h0065, h0698]
    · linarith only [h0671, h0027, h0065, h0698]
    · norm_num
  exact ⟨h0690, h0691, h0693, h0695, h0696, h0698, h0700, h0701⟩

private theorem cut_312111113lr_18 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0039 : Y 9 ≤ 300)
    (h0043 : Y 10 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0052 : 74 ≤ Y 2)
    (h0056 : X 1 ≤ 91)
    (h0057 : 119 ≤ X 2)
    (h0213 : Y 1 ≤ 18)
    (h0596 : 107 ≤ X 6)
    (h0671 : 169 ≤ Y 6)
    (h0676 : 253 ≤ Y 9)
    (h0678 : X 9 ≤ 134)
    (h0684 : X 5 ≤ 73)
    (h0686 : 162 ≤ Y 5)
    (h0691 : 106 ≤ X 9)
    (h0693 : 212 ≤ X 10)
    (h0696 : 276 ≤ Y 10)
    (h0700 : X 7 ≤ 250)
    (h0701 : 83 < (X 7 - X 6))
    : X 6 ≤ 167 ∧ X 5 ≤ 57 ∧ 110 ≤ X 6 ∧ Y 2 ≤ 94 ∧ 180 ≤ Y 6 ∧ 279 ≤ Y 9 ∧ X 1 ≤ 81 ∧ 129 ≤ X 2 ∧ 114 < (X 10 - X 9) := by
  have h0702 : X 6 ≤ 167 := by
    linarith only [h0701, h0700]
  have h0703 : 110 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 38) (dp 5 6 (by decide))
    · linarith only [h0684, h0596]
    · linarith only [h0686, h0023, h0671, h0027]
    · linarith only [h0686, h0023, h0671, h0027]
    · norm_num
  have h0704 : X 5 ≤ 57 := by
    linarith only [h0703, h0702]
  have h0705 : 110 ≤ X 6 := by
    linarith only [h0703, h0020]
  have h0706 : 106 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 48) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0671]
    · linarith only [h0057, h0048, h0705, h0702]
    · linarith only [h0057, h0048, h0705, h0702]
    · norm_num
  have h0707 : Y 2 ≤ 94 := by
    linarith only [h0706, h0027]
  have h0708 : 180 ≤ Y 6 := by
    linarith only [h0706, h0052]
  have h0709 : 99 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 61) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0676]
    · linarith only [h0705, h0702, h0691, h0678]
    · linarith only [h0705, h0702, h0691, h0678]
    · norm_num
  have h0710 : 279 ≤ Y 9 := by
    linarith only [h0709, h0708]
  have h0711 : 69 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 94) (dp 1 2 (by decide))
    · linarith only [h0056, h0057]
    · linarith only [h0006, h0213, h0052, h0707]
    · linarith only [h0006, h0213, h0052, h0707]
    · norm_num
  have h0712 : X 1 ≤ 81 := by
    linarith only [h0711, h0048]
  have h0713 : 129 ≤ X 2 := by
    linarith only [h0711, h0004]
  have h0714 : 114 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 24) (dp 9 10 (by decide))
    · linarith only [h0678, h0693]
    · linarith only [h0710, h0039, h0696, h0043]
    · linarith only [h0710, h0039, h0696, h0043]
    · norm_num
  exact ⟨h0702, h0704, h0705, h0707, h0708, h0710, h0712, h0713, h0714⟩

private theorem cut_312111113lr_19 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0032 : 0 ≤ X 8)
    (h0041 : X 10 ≤ 240)
    (h0043 : Y 10 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0065 : 119 ≤ Y 7)
    (h0598 : 261 ≤ X 11)
    (h0686 : 162 ≤ Y 5)
    (h0688 : 252 ≤ Y 8)
    (h0690 : X 8 ≤ 28)
    (h0691 : 106 ≤ X 9)
    (h0695 : Y 11 ≤ 224)
    (h0696 : 276 ≤ Y 10)
    (h0698 : Y 7 ≤ 165)
    (h0700 : X 7 ≤ 250)
    (h0702 : X 6 ≤ 167)
    (h0704 : X 5 ≤ 57)
    (h0705 : 110 ≤ X 6)
    (h0708 : 180 ≤ Y 6)
    (h0714 : 114 < (X 10 - X 9))
    : X 9 ≤ 126 ∧ 279 ≤ X 11 ∧ Y 11 ≤ 216 ∧ X 7 ≤ 236 ∧ X 6 ≤ 153 ∧ X 5 ≤ 43 ∧ 108 < (Y 8 - Y 5) := by
  have h0715 : X 9 ≤ 126 := by
    linarith only [h0714, h0041]
  have h0716 : 220 ≤ X 10 := by
    linarith only [h0714, h0691]
  have h0717 : 59 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 100) (dp 10 11 (by decide))
    · linarith only [h0041, h0598]
    · linarith only [h0696, h0043, h0046, h0695]
    · linarith only [h0696, h0043, h0046, h0695]
    · norm_num
  have h0718 : 279 ≤ X 11 := by
    linarith only [h0717, h0716]
  have h0719 : 84 < (Y 10 - Y 11) := by
    apply directed_gap (s := 20) (v := (X 10 - X 11)) (b := 80) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0695, h0696]
    · linarith only [h0718, h0045, h0716, h0041]
    · linarith only [h0718, h0045, h0716, h0041]
    · norm_num
  have h0720 : Y 11 ≤ 216 := by
    linarith only [h0719, h0043]
  have h0722 : 64 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 97) (dp 7 11 (by decide))
    · linarith only [h0700, h0718]
    · linarith only [h0065, h0698, h0046, h0720]
    · linarith only [h0065, h0698, h0046, h0720]
    · norm_num
  have h0723 : X 7 ≤ 236 := by
    linarith only [h0722, h0045]
  have h0724 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0702, h0028]
    · linarith only [h0708, h0027, h0065, h0698]
    · linarith only [h0708, h0027, h0065, h0698]
    · norm_num
  have h0725 : X 6 ≤ 153 := by
    linarith only [h0724, h0723]
  have h0726 : 110 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 38) (dp 5 6 (by decide))
    · linarith only [h0704, h0705]
    · linarith only [h0686, h0023, h0708, h0027]
    · linarith only [h0686, h0023, h0708, h0027]
    · norm_num
  have h0727 : X 5 ≤ 43 := by
    linarith only [h0726, h0725]
  have h0728 : 108 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 43) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0688]
    · linarith only [h0020, h0727, h0032, h0690]
    · linarith only [h0020, h0727, h0032, h0690]
    · norm_num
  exact ⟨h0715, h0718, h0720, h0723, h0725, h0727, h0728⟩

private theorem cut_312111113lr_20 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 60 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0039 : Y 9 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0048 : X 2 ≤ 150)
    (h0049 : 280 ≤ X 4)
    (h0052 : 74 ≤ Y 2)
    (h0065 : 119 ≤ Y 7)
    (h0073 : 72 ≤ Y 0)
    (h0077 : X 0 ≤ 32)
    (h0213 : Y 1 ≤ 18)
    (h0686 : 162 ≤ Y 5)
    (h0690 : X 8 ≤ 28)
    (h0691 : 106 ≤ X 9)
    (h0698 : Y 7 ≤ 165)
    (h0705 : 110 ≤ X 6)
    (h0707 : Y 2 ≤ 94)
    (h0708 : 180 ≤ Y 6)
    (h0710 : 279 ≤ Y 9)
    (h0712 : X 1 ≤ 81)
    (h0713 : 129 ≤ X 2)
    (h0715 : X 9 ≤ 126)
    (h0718 : 279 ≤ X 11)
    (h0720 : Y 11 ≤ 216)
    (h0723 : X 7 ≤ 236)
    (h0725 : X 6 ≤ 153)
    (h0727 : X 5 ≤ 43)
    (h0728 : 108 < (Y 8 - Y 5))
    : Y 5 ≤ 192 ∧ 270 ≤ Y 8 ∧ 21268 ≤ 109 * (X 1 - X 0) + (-154 : ℝ) * (Y 1 - Y 0) ∧ 19664 ≤ 11 * (X 5 - X 0) + 182 * (Y 5 - Y 0) ∧ 23184 ≤ 138 * (X 2 - X 1) + 150 * (Y 2 - Y 1) ∧ 23476 ≤ (-16 : ℝ) * (X 6 - X 2) + 212 * (Y 6 - Y 2) ∧ 21225 ≤ 157 * (X 7 - X 2) + 116 * (Y 7 - Y 2) ∧ 19995 ≤ (-144 : ℝ) * (X 7 - X 4) + 124 * (Y 7 - Y 4) ∧ 23395 ≤ 220 * (X 6 - X 5) + 26 * (Y 6 - Y 5) ∧ 23160 ≤ (-15 : ℝ) * (X 8 - X 5) + 216 * (Y 8 - Y 5) ∧ 20737 ≤ 173 * (X 7 - X 6) + (-96 : ℝ) * (Y 7 - Y 6) ∧ 22328 ≤ (-31 : ℝ) * (X 9 - X 6) + 199 * (Y 9 - Y 6) ∧ 21295 ≤ 143 * (X 11 - X 7) + 132 * (Y 11 - Y 7) := by
  have h0729 : Y 5 ≤ 192 := by
    linarith only [h0728, h0035]
  have h0730 : 270 ≤ Y 8 := by
    linarith only [h0728, h0686]
  have h0731 : 21268 ≤ 109 * (X 1 - X 0) + (-154 : ℝ) * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 28) (b := 81) (c := (-100 : ℝ)) (d := (-54 : ℝ))
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0712, h0006, h0213])
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0712, h0006, h0213])
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0712, h0006, h0213])
      (by linarith only [h0000, h0077, h0073, h0003, h0004, h0712, h0006, h0213])
    linarith only [step]
  have h0735 : 19664 ≤ 11 * (X 5 - X 0) + 182 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-32 : ℝ)) (b := 43) (c := 62) (d := 120)
      (dp 0 5 (by decide))
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0727, h0686, h0729])
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0727, h0686, h0729])
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0727, h0686, h0729])
      (by linarith only [h0000, h0077, h0073, h0003, h0020, h0727, h0686, h0729])
    linarith only [step]
  have h0742 : 23184 ≤ 138 * (X 2 - X 1) + 150 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 48) (b := 90) (c := 56) (d := 94)
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0712, h0006, h0213, h0713, h0048, h0052, h0707])
      (by linarith only [h0004, h0712, h0006, h0213, h0713, h0048, h0052, h0707])
      (by linarith only [h0004, h0712, h0006, h0213, h0713, h0048, h0052, h0707])
      (by linarith only [h0004, h0712, h0006, h0213, h0713, h0048, h0052, h0707])
    linarith only [step]
  have h0755 : 23476 ≤ (-16 : ℝ) * (X 6 - X 2) + 212 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := (-40 : ℝ)) (b := 24) (c := 86) (d := 126)
      (dp 2 6 (by decide))
      (by linarith only [h0713, h0048, h0052, h0707, h0705, h0725, h0708, h0027])
      (by linarith only [h0713, h0048, h0052, h0707, h0705, h0725, h0708, h0027])
      (by linarith only [h0713, h0048, h0052, h0707, h0705, h0725, h0708, h0027])
      (by linarith only [h0713, h0048, h0052, h0707, h0705, h0725, h0708, h0027])
    linarith only [step]
  have h0756 : 21225 ≤ 157 * (X 7 - X 2) + 116 * (Y 7 - Y 2) := by
    have step := scaled_secant (a := 50) (b := 107) (c := 25) (d := 91)
      (dp 2 7 (by decide))
      (by linarith only [h0713, h0048, h0052, h0707, h0028, h0723, h0065, h0698])
      (by linarith only [h0713, h0048, h0052, h0707, h0028, h0723, h0065, h0698])
      (by linarith only [h0713, h0048, h0052, h0707, h0028, h0723, h0065, h0698])
      (by linarith only [h0713, h0048, h0052, h0707, h0028, h0723, h0065, h0698])
    linarith only [step]
  have h0771 : 19995 ≤ (-144 : ℝ) * (X 7 - X 4) + 124 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-44 : ℝ)) (c := 19) (d := 105)
      (dp 4 7 (by decide))
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0723, h0065, h0698])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0723, h0065, h0698])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0723, h0065, h0698])
      (by linarith only [h0049, h0017, h0018, h0019, h0028, h0723, h0065, h0698])
    linarith only [step]
  have h0776 : 23395 ≤ 220 * (X 6 - X 5) + 26 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 67) (b := 153) (c := (-12 : ℝ)) (d := 38)
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0727, h0686, h0729, h0705, h0725, h0708, h0027])
      (by linarith only [h0020, h0727, h0686, h0729, h0705, h0725, h0708, h0027])
      (by linarith only [h0020, h0727, h0686, h0729, h0705, h0725, h0708, h0027])
      (by linarith only [h0020, h0727, h0686, h0729, h0705, h0725, h0708, h0027])
    linarith only [step]
  have h0778 : 23160 ≤ (-15 : ℝ) * (X 8 - X 5) + 216 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-43 : ℝ)) (b := 28) (c := 78) (d := 138)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0727, h0686, h0729, h0032, h0690, h0730, h0035])
      (by linarith only [h0020, h0727, h0686, h0729, h0032, h0690, h0730, h0035])
      (by linarith only [h0020, h0727, h0686, h0729, h0032, h0690, h0730, h0035])
      (by linarith only [h0020, h0727, h0686, h0729, h0032, h0690, h0730, h0035])
    linarith only [step]
  have h0782 : 20737 ≤ 173 * (X 7 - X 6) + (-96 : ℝ) * (Y 7 - Y 6) := by
    have step := scaled_secant (a := 47) (b := 126) (c := (-81 : ℝ)) (d := (-15 : ℝ))
      (dp 6 7 (by decide))
      (by linarith only [h0705, h0725, h0708, h0027, h0028, h0723, h0065, h0698])
      (by linarith only [h0705, h0725, h0708, h0027, h0028, h0723, h0065, h0698])
      (by linarith only [h0705, h0725, h0708, h0027, h0028, h0723, h0065, h0698])
      (by linarith only [h0705, h0725, h0708, h0027, h0028, h0723, h0065, h0698])
    linarith only [step]
  have h0784 : 22328 ≤ (-31 : ℝ) * (X 9 - X 6) + 199 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-47 : ℝ)) (b := 16) (c := 79) (d := 120)
      (dp 6 9 (by decide))
      (by linarith only [h0705, h0725, h0708, h0027, h0691, h0715, h0710, h0039])
      (by linarith only [h0705, h0725, h0708, h0027, h0691, h0715, h0710, h0039])
      (by linarith only [h0705, h0725, h0708, h0027, h0691, h0715, h0710, h0039])
      (by linarith only [h0705, h0725, h0708, h0027, h0691, h0715, h0710, h0039])
    linarith only [step]
  have h0790 : 21295 ≤ 143 * (X 11 - X 7) + 132 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := 43) (b := 100) (c := 35) (d := 97)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0723, h0065, h0698, h0718, h0045, h0046, h0720])
      (by linarith only [h0028, h0723, h0065, h0698, h0718, h0045, h0046, h0720])
      (by linarith only [h0028, h0723, h0065, h0698, h0718, h0045, h0046, h0720])
      (by linarith only [h0028, h0723, h0065, h0698, h0718, h0045, h0046, h0720])
    linarith only [step]
  exact ⟨h0729, h0730, h0731, h0735, h0742, h0755, h0756, h0771, h0776, h0778, h0782, h0784, h0790⟩

private theorem cut_312111113lr_21 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0003 : Y 0 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0039 : Y 9 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0052 : 74 ≤ Y 2)
    (h0213 : Y 1 ≤ 18)
    (h0686 : 162 ≤ Y 5)
    (h0690 : X 8 ≤ 28)
    (h0691 : 106 ≤ X 9)
    (h0698 : Y 7 ≤ 165)
    (h0705 : 110 ≤ X 6)
    (h0710 : 279 ≤ Y 9)
    (h0712 : X 1 ≤ 81)
    (h0713 : 129 ≤ X 2)
    (h0715 : X 9 ≤ 126)
    (h0718 : 279 ≤ X 11)
    (h0720 : Y 11 ≤ 216)
    (h0723 : X 7 ≤ 236)
    (h0727 : X 5 ≤ 43)
    (h0729 : Y 5 ≤ 192)
    (h0730 : 270 ≤ Y 8)
    (h0731 : 21268 ≤ 109 * (X 1 - X 0) + (-154 : ℝ) * (Y 1 - Y 0))
    (h0735 : 19664 ≤ 11 * (X 5 - X 0) + 182 * (Y 5 - Y 0))
    (h0742 : 23184 ≤ 138 * (X 2 - X 1) + 150 * (Y 2 - Y 1))
    (h0755 : 23476 ≤ (-16 : ℝ) * (X 6 - X 2) + 212 * (Y 6 - Y 2))
    (h0756 : 21225 ≤ 157 * (X 7 - X 2) + 116 * (Y 7 - Y 2))
    (h0771 : 19995 ≤ (-144 : ℝ) * (X 7 - X 4) + 124 * (Y 7 - Y 4))
    (h0776 : 23395 ≤ 220 * (X 6 - X 5) + 26 * (Y 6 - Y 5))
    (h0778 : 23160 ≤ (-15 : ℝ) * (X 8 - X 5) + 216 * (Y 8 - Y 5))
    (h0782 : 20737 ≤ 173 * (X 7 - X 6) + (-96 : ℝ) * (Y 7 - Y 6))
    (h0784 : 22328 ≤ (-31 : ℝ) * (X 9 - X 6) + 199 * (Y 9 - Y 6))
    (h0790 : 21295 ≤ 143 * (X 11 - X 7) + 132 * (Y 11 - Y 7))
    : False := by
  have h0791 : 22798 ≤ 204 * (X 9 - X 8) + 9 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 78) (b := 126) (c := (-21 : ℝ)) (d := 30)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0690, h0730, h0035, h0691, h0715, h0710, h0039])
      (by linarith only [h0032, h0690, h0730, h0035, h0691, h0715, h0710, h0039])
      (by linarith only [h0032, h0690, h0730, h0035, h0691, h0715, h0710, h0039])
      (by linarith only [h0032, h0690, h0730, h0035, h0691, h0715, h0710, h0039])
    linarith only [step]
  have h0797 : False := by
    have contradiction : (1 : ℝ) ≤ 0 := by
      linear_combination (((1828080000722117688615397817157681136656362097780838189923081085741478397321684917925996166843134382260224265 : ℝ) / 39419668390515232779618778261967107462434559564700199371600697092263325752898935069928693812374483472270042684) : ℝ) * h0000
        + (((61916323445629555237002192623074322959581858418512712987508669410659141652621023171378846843895147815710310 : ℝ) / 579701005742871070288511445028928050918155287716179402523539663121519496366160809851892556064330639298088863) : ℝ) * h0006
        + (((87947247006713452408005203385902153928307932902973739222463545995225781551700787281589656021208597624021760 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0017
        + (((75732351589114361795782258471193521438265164444227386552676942384777756336186789048035537129374070176240960 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0018
        + (((589456447630277439368602575097922176387548442452198943770501340231355011659424479069209030341845262245238872 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0729
        + (((26900507281719156837444096577509345203496126003817735669061117390771624465442935273306021665282559775618012 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0032
        + (((173339623645211132085733576397731793538231478767742619388143408014226605918562602500318376612350514392360660 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0039
        + (((395973260459078261976656830726961922097876020375645876670221279242484684292185980666712123229896802185478800 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0045
        + (((33228525353212714567717707383132240602607399583879698743908045958839336314173913549886019259351496080268600 : ℝ) / 895901554329891654082244960499252442328058171925004531172743115733257403474975797043833950281238260733410061) : ℝ) * h0720
        + (((15451911579622818261908579069456880544638267907866778531197951485335999387849185795792832951087705800344205 : ℝ) / 39419668390515232779618778261967107462434559564700199371600697092263325752898935069928693812374483472270042684) : ℝ) * h0731
        + (((3268673603255238592440061331520026302063429450530893864147826678178510546502810595104031253967601136879680 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0735
        + (((3051192685013024780575090798121059603356346098242645292040081421483977321540717929646952571325939512101640 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0742
        + (((654868959381199763145838863659468033076825890745728636023482521027799431271435171350700184922230931728380 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0755
        + (((161686959123306289952630975603416850227723664529068628579840625487794162899216384688015295785844359616160 : ℝ) / 579701005742871070288511445028928050918155287716179402523539663121519496366160809851892556064330639298088863) : ℝ) * h0756
        + (((610744770879954530611147245735431624502138422937317633489330180522401260775699911677705944591726372389040 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0771
        + (((163807153034973617736644221353671673911569776113660742411233314138846708432996150528414191668065674185880 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0776
        + (((5477603061204388678635533338427405814337208254961053174071622214018996086611519638586407912270274699840 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0778
        + (((17809593185994670003458111528258811494665439831882367454342858592141907846237708358661336654194705811840 : ℝ) / 579701005742871070288511445028928050918155287716179402523539663121519496366160809851892556064330639298088863) : ℝ) * h0782
        + (((2595323539095438626751408100506510718977297425300030845025334601485048654993353967778850726914540845489820 : ℝ) / 29564751292886424584714083696475330596825919673525149528700522819197494314674201302446520359280862604202532013) : ℝ) * h0784
        + (((22152350234671269586113203782340053429134308113830471412134779594585664177198673308427785589007446818652011 : ℝ) / 78839336781030465559237556523934214924869119129400398743201394184526651505797870139857387624748966944540085368) : ℝ) * h0790
        + (((131462466709918794633761529167828230874695184793535872345097578889430444996760828116879495974456503808800 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0791
        + (((46050158518778263674890227986058308912496580352433353513894113937364249658180760789546532802300265 : ℝ) / 19709834195257616389809389130983553731217279782350099685800348546131662876449467534964346906187241736135021342) : ℝ) * h0003
        + (((51697511670584998007975078312868155727538658694451767242468451785084954576300972296641321557413065 : ℝ) / 39419668390515232779618778261967107462434559564700199371600697092263325752898935069928693812374483472270042684) : ℝ) * h0712
        + (((16540437718586721400029297681732727850896707061028069146345666862512102656746884060899825477154755 : ℝ) / 19709834195257616389809389130983553731217279782350099685800348546131662876449467534964346906187241736135021342) : ℝ) * h0213
        + (((18207871953876121926261859465389484818667461201687672925688959505046493699422166650683248237850640 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0713
        + (((28020636487242503267586311157906240553021012590411794697226970435691277484071716794307107874238080 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0052
        + (((825382026174028173469937185256907725568169704280343451919272064562996248498353985020777547369440 : ℝ) / 579701005742871070288511445028928050918155287716179402523539663121519496366160809851892556064330639298088863) : ℝ) * h0727
        + (((77953477560249437717573172589601933617603027283888421368704209769878938915948775212161942197135432 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0686
        + (((15287376936032346260356822335188545973176056391594842390127089757812756723404843140952862927961340 : ℝ) / 29564751292886424584714083696475330596825919673525149528700522819197494314674201302446520359280862604202532013) : ℝ) * h0705
        + (((61808609157612468594567567603363514833338883315432131848112580017908849256276234163591646568042780 : ℝ) / 29564751292886424584714083696475330596825919673525149528700522819197494314674201302446520359280862604202532013) : ℝ) * h0027
        + (((69219328831709271159185031116174629887654373187553962383739544277332466763195937021508128805808187 : ℝ) / 78839336781030465559237556523934214924869119129400398743201394184526651505797870139857387624748966944540085368) : ℝ) * h0723
        + (((57310231931718083876804576294652298423431840252822494627337586089206900044815873561581029893254837 : ℝ) / 19709834195257616389809389130983553731217279782350099685800348546131662876449467534964346906187241736135021342) : ℝ) * h0698
        + (((2452514263816110147926906819803931834737454719368194269465229885891323049353073487982670807102292 : ℝ) / 895901554329891654082244960499252442328058171925004531172743115733257403474975797043833950281238260733410061) : ℝ) * h0690
        + (((60830878802881421438589865578024580319929764634493592188223229149737240788882748645280270800886240 : ℝ) / 9854917097628808194904694565491776865608639891175049842900174273065831438224733767482173453093620868067510671) : ℝ) * h0035
        + (((85488295113431595264990954992982767090657002320585654365705075966776346193614120997983385879198820 : ℝ) / 29564751292886424584714083696475330596825919673525149528700522819197494314674201302446520359280862604202532013) : ℝ) * h0691
        + (((54473302078558955904868385304595478679096251451071003717140513397097825553808088789747589321770200 : ℝ) / 29564751292886424584714083696475330596825919673525149528700522819197494314674201302446520359280862604202532013) : ℝ) * h0710
        + (((114634544999066504941067736416802102727409601426496751914127496998077562228523646611109522416592827 : ℝ) / 78839336781030465559237556523934214924869119129400398743201394184526651505797870139857387624748966944540085368) : ℝ) * h0718
        + (((2411620377095803419244320917811874826267983251411753133921680096751807174488681751680651704581167 : ℝ) / 1791803108659783308164489920998504884656116343850009062345486231466514806949951594087667900562476521466820122) : ℝ) * h0046
    linarith only [contradiction]
  exact h0797

private theorem case_312111113lr (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
    (outside0 : x 2 ≤ ((15 : ℝ) / 2))
    (outside1 : 14 ≤ x 4)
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
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  have h0049 : 280 ≤ X 4 := by
    dsimp only [X]
    linarith only [outside1]
  obtain ⟨h0051, h0052, h0056, h0057, h0059, h0061, h0062⟩ :=
    cut_312111113lr_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0024 h0025 h0026 h0028 h0029
      h0031 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0048
  obtain ⟨h0063, h0065, h0069, h0071, h0073, h0075⟩ :=
    cut_312111113lr_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0006 h0017 h0018 h0019 h0020 h0021 h0022
      h0024 h0025 h0027 h0028 h0029 h0030 h0036 h0038 h0039 h0040 h0041 h0042
      h0043 h0047 h0049 h0051 h0056 h0059 h0061 h0062
  obtain ⟨h0077, h0144, h0145, h0146, h0147, h0151⟩ :=
    cut_312111113lr_03 X Y dp
      h0000 h0001 h0003 h0004 h0006 h0011 h0017 h0018 h0019 h0020 h0021 h0023
      h0028 h0029 h0044 h0045 h0046 h0047 h0048 h0049 h0051 h0052 h0056 h0057
      h0063 h0065 h0073 h0075
  obtain ⟨h0213, h0216, h0220, h0227, h0239, h0256, h0275⟩ :=
    cut_312111113lr_04 X Y dp
      h0000 h0003 h0004 h0006 h0011 h0017 h0018 h0019 h0020 h0021 h0023 h0028
      h0044 h0045 h0046 h0047 h0048 h0049 h0052 h0056 h0057 h0063 h0065 h0073
      h0077 h0144 h0145 h0146 h0147 h0151
  obtain ⟨h0282, h0350, h0352, h0354, h0356, h0358⟩ :=
    cut_312111113lr_05 X Y dp
      h0000 h0006 h0017 h0018 h0019 h0024 h0025 h0027 h0028 h0033 h0034 h0035
      h0036 h0039 h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047 h0048 h0049
      h0059 h0063 h0065 h0069 h0071 h0073 h0216 h0220 h0227 h0239 h0256 h0275
  obtain ⟨h0360, h0362, h0364, h0366, h0433, h0435⟩ :=
    cut_312111113lr_06 X Y dp
      h0011 h0017 h0018 h0019 h0024 h0027 h0028 h0034 h0035 h0036 h0039 h0040
      h0041 h0042 h0043 h0044 h0045 h0046 h0047 h0048 h0049 h0052 h0057 h0059
      h0063 h0065 h0350 h0352 h0354 h0356 h0358
  obtain ⟨h0437, h0439, h0443, h0445, h0447, h0448⟩ :=
    cut_312111113lr_07 X Y dp
      h0000 h0003 h0020 h0021 h0023 h0024 h0027 h0032 h0034 h0035 h0036 h0039
      h0040 h0041 h0042 h0043 h0073 h0077 h0282 h0360 h0362 h0364 h0366 h0435
  obtain ⟨h0451, h0453, h0455, h0457, h0459, h0461⟩ :=
    cut_312111113lr_08 X Y dp
      h0011 h0020 h0023 h0024 h0027 h0032 h0035 h0036 h0039 h0040 h0041 h0042
      h0043 h0048 h0052 h0057 h0360 h0435 h0437 h0439 h0443 h0445 h0447 h0448
  obtain ⟨h0465, h0469, h0471, h0472, h0474⟩ :=
    cut_312111113lr_09 X Y dp
      h0000 h0003 h0020 h0023 h0024 h0027 h0032 h0035 h0036 h0039 h0073 h0077
      h0435 h0445 h0451 h0453 h0455 h0457 h0459 h0461
  obtain ⟨h0478, h0480, h0481, h0483, h0550, h0551⟩ :=
    cut_312111113lr_10 X Y dp
      h0000 h0003 h0017 h0018 h0019 h0020 h0023 h0027 h0028 h0032 h0035 h0036
      h0039 h0044 h0045 h0046 h0047 h0049 h0063 h0065 h0073 h0077 h0433 h0435
      h0451 h0453 h0455 h0465 h0469 h0471 h0472 h0474
  obtain ⟨h0552, h0554, h0556, h0558, h0559, h0561, h0563, h0564⟩ :=
    cut_312111113lr_11 X Y dp
      h0000 h0003 h0020 h0023 h0027 h0028 h0032 h0036 h0039 h0040 h0041 h0042
      h0043 h0063 h0065 h0073 h0077 h0435 h0451 h0453 h0455 h0478 h0480 h0481
      h0483 h0550 h0551
  obtain ⟨h0567, h0569, h0570, h0572, h0574, h0576, h0577⟩ :=
    cut_312111113lr_12 X Y dp
      h0000 h0003 h0011 h0020 h0023 h0027 h0032 h0035 h0036 h0039 h0048 h0052
      h0057 h0077 h0451 h0481 h0552 h0554 h0556 h0558 h0561 h0563 h0564
  obtain ⟨h0578, h0580, h0582, h0587, h0588, h0589, h0590⟩ :=
    cut_312111113lr_13 X Y dp
      h0020 h0023 h0032 h0035 h0036 h0039 h0041 h0042 h0043 h0044 h0045 h0046
      h0047 h0073 h0558 h0559 h0567 h0569 h0572 h0576 h0577
  obtain ⟨h0591, h0593, h0595, h0596, h0598, h0602, h0603⟩ :=
    cut_312111113lr_14 X Y dp
      h0020 h0023 h0027 h0028 h0032 h0035 h0036 h0039 h0041 h0043 h0044 h0045
      h0046 h0063 h0550 h0554 h0569 h0570 h0574 h0576 h0578 h0580 h0582 h0587
      h0588 h0589 h0590
  obtain ⟨h0604, h0671, h0672, h0674, h0675⟩ :=
    cut_312111113lr_15 X Y dp
      h0004 h0006 h0011 h0012 h0013 h0014 h0015 h0017 h0018 h0019 h0027 h0028
      h0036 h0045 h0046 h0048 h0049 h0052 h0056 h0057 h0065 h0213 h0550 h0554
      h0574 h0576 h0587 h0590 h0593 h0596 h0598 h0603
  obtain ⟨h0676, h0678, h0679, h0681, h0682, h0684, h0686, h0688⟩ :=
    cut_312111113lr_16 X Y dp
      h0000 h0003 h0020 h0023 h0027 h0032 h0036 h0039 h0041 h0043 h0045 h0046
      h0073 h0077 h0578 h0587 h0588 h0590 h0591 h0595 h0596 h0598 h0602 h0604
      h0671 h0674 h0675
  obtain ⟨h0690, h0691, h0693, h0695, h0696, h0698, h0700, h0701⟩ :=
    cut_312111113lr_17 X Y dp
      h0027 h0028 h0032 h0035 h0036 h0039 h0041 h0043 h0045 h0046 h0065 h0593
      h0598 h0604 h0671 h0672 h0674 h0676 h0678 h0679 h0681 h0682 h0688
  obtain ⟨h0702, h0704, h0705, h0707, h0708, h0710, h0712, h0713, h0714⟩ :=
    cut_312111113lr_18 X Y dp
      h0004 h0006 h0011 h0020 h0023 h0027 h0039 h0043 h0048 h0052 h0056 h0057
      h0213 h0596 h0671 h0676 h0678 h0684 h0686 h0691 h0693 h0696 h0700 h0701
  obtain ⟨h0715, h0718, h0720, h0723, h0725, h0727, h0728⟩ :=
    cut_312111113lr_19 X Y dp
      h0020 h0023 h0027 h0028 h0032 h0041 h0043 h0045 h0046 h0065 h0598 h0686
      h0688 h0690 h0691 h0695 h0696 h0698 h0700 h0702 h0704 h0705 h0708 h0714
  obtain ⟨h0729, h0730, h0731, h0735, h0742, h0755, h0756, h0771, h0776, h0778, h0782, h0784, h0790⟩ :=
    cut_312111113lr_20 X Y dp
      h0000 h0003 h0004 h0006 h0017 h0018 h0019 h0020 h0027 h0028 h0032 h0035
      h0039 h0045 h0046 h0048 h0049 h0052 h0065 h0073 h0077 h0213 h0686 h0690
      h0691 h0698 h0705 h0707 h0708 h0710 h0712 h0713 h0715 h0718 h0720 h0723
      h0725 h0727 h0728
  have h0797 :=
    cut_312111113lr_21 X Y dp
      h0000 h0003 h0006 h0017 h0018 h0027 h0032 h0035 h0039 h0045 h0046 h0052
      h0213 h0686 h0690 h0691 h0698 h0705 h0710 h0712 h0713 h0715 h0718 h0720
      h0723 h0727 h0729 h0730 h0731 h0735 h0742 h0755 h0756 h0771 h0776 h0778
      h0782 h0784 h0790
  exact h0797

private theorem cut_312111113r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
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
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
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
    (h0048 : 150 ≤ X 2)
    : Y 3 ≤ 26 ∧ 74 ≤ Y 2 ∧ X 2 ≤ 181 ∧ 209 ≤ X 3 ∧ 157 ≤ Y 6 ∧ X 9 ≤ 181 ∧ 59 < (Y 11 - Y 7) := by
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
  have h0059 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0060 : X 9 ≤ 181 := by
    linarith only [h0059, h0041]
  have h0061 : 59 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0046]
    · linarith only [h0028, h0029, h0044, h0045]
    · linarith only [h0028, h0029, h0044, h0045]
    · norm_num
  exact ⟨h0050, h0051, h0055, h0056, h0058, h0060, h0061⟩

private theorem cut_312111113r_02 (X Y : Fin 12 → ℝ)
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
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0036 : 100 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0047 : Y 11 ≤ 240)
    (h0050 : Y 3 ≤ 26)
    (h0056 : 209 ≤ X 3)
    (h0058 : 157 ≤ Y 6)
    (h0060 : X 9 ≤ 181)
    (h0061 : 59 < (Y 11 - Y 7))
    : Y 7 ≤ 181 ∧ 119 ≤ Y 7 ∧ 119 ≤ Y 5 ∧ 216 ≤ Y 9 ∧ X 9 ≤ 160 ∧ 72 ≤ Y 4 ∧ X 7 ≤ 259 := by
  have h0062 : Y 7 ≤ 181 := by
    linarith only [h0061, h0047]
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
  have h0067 : 59 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0025, h0036, h0060]
    · linarith only [h0024, h0025, h0036, h0060]
    · norm_num
  have h0068 : 216 ≤ Y 9 := by
    linarith only [h0067, h0058]
  have h0069 : 80 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 84) (dp 9 10 (by decide))
    · linarith only [h0060, h0040]
    · linarith only [h0068, h0039, h0042, h0043]
    · linarith only [h0068, h0039, h0042, h0043]
    · norm_num
  have h0070 : X 9 ≤ 160 := by
    linarith only [h0069, h0041]
  have h0071 : 72 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0050, h0018]
    · linarith only [h0056, h0013, h0016, h0017]
    · linarith only [h0056, h0013, h0016, h0017]
    · norm_num
  have h0072 : 72 ≤ Y 4 := by
    linarith only [h0071, h0014]
  have h0073 : 41 < (X 4 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 7)) (b := 109) (dp 7 4 (by decide))
    · linarith only [h0029, h0016]
    · linarith only [h0064, h0062, h0072, h0019]
    · linarith only [h0064, h0062, h0072, h0019]
    · norm_num
  have h0074 : X 7 ≤ 259 := by
    linarith only [h0073, h0017]
  exact ⟨h0062, h0064, h0066, h0068, h0070, h0072, h0074⟩

private theorem cut_312111113r_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0058 : 157 ≤ Y 6)
    (h0062 : Y 7 ≤ 181)
    (h0064 : 119 ≤ Y 7)
    (h0068 : 216 ≤ Y 9)
    (h0070 : X 9 ≤ 160)
    (h0072 : 72 ≤ Y 4)
    (h0074 : X 7 ≤ 259)
    : 245 ≤ Y 9 ∧ X 9 ≤ 138 ∧ 202 ≤ X 10 ∧ X 8 ≤ 79 ∧ 131 ≤ Y 7 ∧ X 6 ≤ 165 := by
  have h0075 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0058, h0027, h0064, h0062]
    · linarith only [h0058, h0027, h0064, h0062]
    · norm_num
  have h0076 : X 6 ≤ 176 := by
    linarith only [h0075, h0074]
  have h0077 : 88 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 76) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0068]
    · linarith only [h0024, h0076, h0036, h0070]
    · linarith only [h0024, h0076, h0036, h0070]
    · norm_num
  have h0078 : 245 ≤ Y 9 := by
    linarith only [h0077, h0058]
  have h0079 : 102 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 55) (dp 9 10 (by decide))
    · linarith only [h0070, h0040]
    · linarith only [h0078, h0039, h0042, h0043]
    · linarith only [h0078, h0039, h0042, h0043]
    · norm_num
  have h0080 : X 9 ≤ 138 := by
    linarith only [h0079, h0041]
  have h0081 : 202 ≤ X 10 := by
    linarith only [h0079, h0036]
  have h0082 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0078, h0039]
    · linarith only [h0034, h0035, h0078, h0039]
    · norm_num
  have h0083 : X 8 ≤ 79 := by
    linarith only [h0082, h0080]
  have h0084 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0064]
    · linarith only [h0016, h0017, h0028, h0074]
    · linarith only [h0016, h0017, h0028, h0074]
    · norm_num
  have h0085 : 131 ≤ Y 7 := by
    linarith only [h0084, h0072]
  have h0086 : 94 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 69) (dp 6 7 (by decide))
    · linarith only [h0076, h0028]
    · linarith only [h0058, h0027, h0085, h0062]
    · linarith only [h0058, h0027, h0085, h0062]
    · norm_num
  have h0087 : X 6 ≤ 165 := by
    linarith only [h0086, h0074]
  exact ⟨h0078, h0080, h0081, h0083, h0085, h0087⟩

private theorem cut_312111113r_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0058 : 157 ≤ Y 6)
    (h0066 : 119 ≤ Y 5)
    (h0078 : 245 ≤ Y 9)
    (h0080 : X 9 ≤ 138)
    (h0083 : X 8 ≤ 79)
    (h0087 : X 6 ≤ 165)
    : 142 ≤ Y 5 ∧ X 8 ≤ 50 ∧ X 5 ≤ 64 ∧ 101 ≤ X 6 ∧ 239 ≤ Y 8 := by
  have h0088 : 83 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 81) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0066, h0023, h0058, h0027]
    · linarith only [h0066, h0023, h0058, h0027]
    · norm_num
  have h0089 : X 5 ≤ 82 := by
    linarith only [h0088, h0087]
  have h0090 : 82 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 82) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0066]
    · linarith only [h0000, h0001, h0020, h0089]
    · linarith only [h0000, h0001, h0020, h0089]
    · norm_num
  have h0091 : 142 ≤ Y 5 := by
    linarith only [h0090, h0002]
  have h0092 : 82 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 82) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0089, h0032, h0083]
    · linarith only [h0020, h0089, h0032, h0083]
    · norm_num
  have h0093 : 224 ≤ Y 8 := by
    linarith only [h0092, h0091]
  have h0094 : 88 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 76) (dp 8 9 (by decide))
    · linarith only [h0083, h0036]
    · linarith only [h0093, h0035, h0078, h0039]
    · linarith only [h0093, h0035, h0078, h0039]
    · norm_num
  have h0095 : X 8 ≤ 50 := by
    linarith only [h0094, h0080]
  have h0096 : 101 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 58) (dp 5 6 (by decide))
    · linarith only [h0089, h0024]
    · linarith only [h0091, h0023, h0058, h0027]
    · linarith only [h0091, h0023, h0058, h0027]
    · norm_num
  have h0097 : X 5 ≤ 64 := by
    linarith only [h0096, h0087]
  have h0098 : 101 ≤ X 6 := by
    linarith only [h0096, h0020]
  have h0099 : 97 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 64) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0093]
    · linarith only [h0020, h0097, h0032, h0095]
    · linarith only [h0020, h0097, h0032, h0095]
    · norm_num
  have h0100 : 239 ≤ Y 8 := by
    linarith only [h0099, h0091]
  exact ⟨h0091, h0095, h0097, h0098, h0100⟩

private theorem cut_312111113r_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0011 : Y 2 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0048 : 150 ≤ X 2)
    (h0050 : Y 3 ≤ 26)
    (h0051 : 74 ≤ Y 2)
    (h0055 : X 2 ≤ 181)
    (h0056 : 209 ≤ X 3)
    (h0058 : 157 ≤ Y 6)
    (h0062 : Y 7 ≤ 181)
    (h0072 : 72 ≤ Y 4)
    (h0074 : X 7 ≤ 259)
    (h0078 : 245 ≤ Y 9)
    (h0080 : X 9 ≤ 138)
    (h0081 : 202 ≤ X 10)
    (h0085 : 131 ≤ Y 7)
    (h0087 : X 6 ≤ 165)
    (h0091 : 142 ≤ Y 5)
    (h0095 : X 8 ≤ 50)
    (h0097 : X 5 ≤ 64)
    (h0098 : 101 ≤ X 6)
    (h0100 : 239 ≤ Y 8)
    : 20920 ≤ 118 * (X 3 - X 2) + (-148 : ℝ) * (Y 3 - Y 2) ∧ 19582 ≤ (-65 : ℝ) * (X 6 - X 2) + 183 * (Y 6 - Y 2) ∧ 18988 ≤ 128 * (X 7 - X 2) + 138 * (Y 7 - Y 2) ∧ 20020 ≤ 111 * (X 4 - X 3) + 146 * (Y 4 - Y 3) ∧ 17079 ≤ (-101 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4) ∧ 17630 ≤ (-28 : ℝ) * (X 9 - X 6) + 188 * (Y 9 - Y 6) ∧ 15771 ≤ 101 * (X 11 - X 7) + 128 * (Y 11 - Y 7) ∧ 17145 ≤ 188 * (X 9 - X 8) + 6 * (Y 9 - Y 8) ∧ 17560 ≤ 118 * (X 11 - X 10) + (-120 : ℝ) * (Y 11 - Y 10) ∧ X 2 ≤ 174 ∧ 144 ≤ Y 5 ∧ 161 ≤ Y 6 := by
  have h0105 : 16920 ≤ 24 * (X 5 - X 0) + 182 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-40 : ℝ)) (b := 64) (c := 42) (d := 140)
      (dp 0 5 (by decide))
      (by linarith only [h0000, h0001, h0002, h0003, h0020, h0097, h0091, h0023])
      (by linarith only [h0000, h0001, h0002, h0003, h0020, h0097, h0091, h0023])
      (by linarith only [h0000, h0001, h0002, h0003, h0020, h0097, h0091, h0023])
      (by linarith only [h0000, h0001, h0002, h0003, h0020, h0097, h0091, h0023])
    linarith only [step]
  have h0122 : 20920 ≤ 118 * (X 3 - X 2) + (-148 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 28) (b := 90) (c := (-100 : ℝ)) (d := (-48 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0048, h0055, h0051, h0011, h0056, h0013, h0014, h0050])
      (by linarith only [h0048, h0055, h0051, h0011, h0056, h0013, h0014, h0050])
      (by linarith only [h0048, h0055, h0051, h0011, h0056, h0013, h0014, h0050])
      (by linarith only [h0048, h0055, h0051, h0011, h0056, h0013, h0014, h0050])
    linarith only [step]
  have h0125 : 19582 ≤ (-65 : ℝ) * (X 6 - X 2) + 183 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := (-80 : ℝ)) (b := 15) (c := 57) (d := 126)
      (dp 2 6 (by decide))
      (by linarith only [h0048, h0055, h0051, h0011, h0098, h0087, h0058, h0027])
      (by linarith only [h0048, h0055, h0051, h0011, h0098, h0087, h0058, h0027])
      (by linarith only [h0048, h0055, h0051, h0011, h0098, h0087, h0058, h0027])
      (by linarith only [h0048, h0055, h0051, h0011, h0098, h0087, h0058, h0027])
    linarith only [step]
  have h0126 : 18988 ≤ 128 * (X 7 - X 2) + 138 * (Y 7 - Y 2) := by
    have step := scaled_secant (a := 19) (b := 109) (c := 31) (d := 107)
      (dp 2 7 (by decide))
      (by linarith only [h0048, h0055, h0051, h0011, h0028, h0074, h0085, h0062])
      (by linarith only [h0048, h0055, h0051, h0011, h0028, h0074, h0085, h0062])
      (by linarith only [h0048, h0055, h0051, h0011, h0028, h0074, h0085, h0062])
      (by linarith only [h0048, h0055, h0051, h0011, h0028, h0074, h0085, h0062])
    linarith only [step]
  have h0131 : 20020 ≤ 111 * (X 4 - X 3) + 146 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 91) (c := 46) (d := 100)
      (dp 3 4 (by decide))
      (by linarith only [h0056, h0013, h0014, h0050, h0016, h0017, h0072, h0019])
      (by linarith only [h0056, h0013, h0014, h0050, h0016, h0017, h0072, h0019])
      (by linarith only [h0056, h0013, h0014, h0050, h0016, h0017, h0072, h0019])
      (by linarith only [h0056, h0013, h0014, h0050, h0016, h0017, h0072, h0019])
    linarith only [step]
  have h0141 : 17079 ≤ (-101 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-1 : ℝ)) (c := 31) (d := 109)
      (dp 4 7 (by decide))
      (by linarith only [h0016, h0017, h0072, h0019, h0028, h0074, h0085, h0062])
      (by linarith only [h0016, h0017, h0072, h0019, h0028, h0074, h0085, h0062])
      (by linarith only [h0016, h0017, h0072, h0019, h0028, h0074, h0085, h0062])
      (by linarith only [h0016, h0017, h0072, h0019, h0028, h0074, h0085, h0062])
    linarith only [step]
  have h0154 : 17630 ≤ (-28 : ℝ) * (X 9 - X 6) + 188 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-65 : ℝ)) (b := 37) (c := 45) (d := 143)
      (dp 6 9 (by decide))
      (by linarith only [h0098, h0087, h0058, h0027, h0036, h0080, h0078, h0039])
      (by linarith only [h0098, h0087, h0058, h0027, h0036, h0080, h0078, h0039])
      (by linarith only [h0098, h0087, h0058, h0027, h0036, h0080, h0078, h0039])
      (by linarith only [h0098, h0087, h0058, h0027, h0036, h0080, h0078, h0039])
    linarith only [step]
  have h0160 : 15771 ≤ 101 * (X 11 - X 7) + 128 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := 1) (b := 100) (c := 19) (d := 109)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0074, h0085, h0062, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0074, h0085, h0062, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0074, h0085, h0062, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0074, h0085, h0062, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0161 : 17145 ≤ 188 * (X 9 - X 8) + 6 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 50) (b := 138) (c := (-55 : ℝ)) (d := 61)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0095, h0100, h0035, h0036, h0080, h0078, h0039])
      (by linarith only [h0032, h0095, h0100, h0035, h0036, h0080, h0078, h0039])
      (by linarith only [h0032, h0095, h0100, h0035, h0036, h0080, h0078, h0039])
      (by linarith only [h0032, h0095, h0100, h0035, h0036, h0080, h0078, h0039])
    linarith only [step]
  have h0166 : 17560 ≤ 118 * (X 11 - X 10) + (-120 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 20) (b := 98) (c := (-100 : ℝ)) (d := (-20 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0081, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0081, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0081, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0081, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0168 : X 2 ≤ 174 := by
    linarith only [h0013, h0014, h0017, h0045, h0047, h0122, h0126, h0131, h0141, h0160]
  have h0170 : 144 ≤ Y 5 := by
    linarith only [h0000, h0002, h0097, h0105]
  have h0171 : 161 ≤ Y 6 := by
    linarith only [h0051, h0013, h0014, h0098, h0122, h0125]
  exact ⟨h0122, h0125, h0126, h0131, h0141, h0154, h0160, h0161, h0166, h0168, h0170, h0171⟩

private theorem cut_312111113r_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0003 : Y 0 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 300)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0043 : Y 10 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 240)
    (h0048 : 150 ≤ X 2)
    (h0051 : 74 ≤ Y 2)
    (h0062 : Y 7 ≤ 181)
    (h0072 : 72 ≤ Y 4)
    (h0080 : X 9 ≤ 138)
    (h0081 : 202 ≤ X 10)
    (h0087 : X 6 ≤ 165)
    (h0097 : X 5 ≤ 64)
    (h0098 : 101 ≤ X 6)
    (h0100 : 239 ≤ Y 8)
    (h0122 : 20920 ≤ 118 * (X 3 - X 2) + (-148 : ℝ) * (Y 3 - Y 2))
    (h0125 : 19582 ≤ (-65 : ℝ) * (X 6 - X 2) + 183 * (Y 6 - Y 2))
    (h0126 : 18988 ≤ 128 * (X 7 - X 2) + 138 * (Y 7 - Y 2))
    (h0131 : 20020 ≤ 111 * (X 4 - X 3) + 146 * (Y 4 - Y 3))
    (h0141 : 17079 ≤ (-101 : ℝ) * (X 7 - X 4) + 140 * (Y 7 - Y 4))
    (h0154 : 17630 ≤ (-28 : ℝ) * (X 9 - X 6) + 188 * (Y 9 - Y 6))
    (h0160 : 15771 ≤ 101 * (X 11 - X 7) + 128 * (Y 11 - Y 7))
    (h0161 : 17145 ≤ 188 * (X 9 - X 8) + 6 * (Y 9 - Y 8))
    (h0166 : 17560 ≤ 118 * (X 11 - X 10) + (-120 : ℝ) * (Y 11 - Y 10))
    (h0170 : 144 ≤ Y 5)
    (h0171 : 161 ≤ Y 6)
    : X 7 ≤ 249 ∧ 147 ≤ Y 7 ∧ X 8 ≤ 49 ∧ 255 ≤ Y 9 ∧ 275 ≤ X 11 ∧ 207 ≤ Y 11 ∧ X 6 ≤ 146 ∧ 204 ≤ X 7 ∧ X 5 ≤ 44 ∧ 102 ≤ X 6 ∧ 107 < (Y 5 - Y 0) := by
  have h0172 : X 7 ≤ 249 := by
    linarith only [h0017, h0072, h0045, h0047, h0141, h0160]
  have h0173 : 147 ≤ Y 7 := by
    linarith only [h0048, h0014, h0017, h0072, h0122, h0126, h0131, h0141]
  have h0174 : X 8 ≤ 49 := by
    linarith only [h0100, h0080, h0039, h0161]
  have h0175 : 255 ≤ Y 9 := by
    linarith only [h0051, h0013, h0014, h0098, h0036, h0122, h0125, h0154]
  have h0176 : 275 ≤ X 11 := by
    linarith only [h0048, h0051, h0014, h0017, h0081, h0043, h0122, h0126, h0131, h0141, h0160, h0166]
  have h0177 : 207 ≤ Y 11 := by
    linarith only [h0048, h0051, h0014, h0017, h0045, h0122, h0126, h0131, h0141, h0160]
  have h0178 : 103 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 53) (dp 6 7 (by decide))
    · linarith only [h0087, h0028]
    · linarith only [h0171, h0027, h0173, h0062]
    · linarith only [h0171, h0027, h0173, h0062]
    · norm_num
  have h0179 : X 6 ≤ 146 := by
    linarith only [h0178, h0172]
  have h0180 : 204 ≤ X 7 := by
    linarith only [h0178, h0098]
  have h0181 : 102 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 56) (dp 5 6 (by decide))
    · linarith only [h0097, h0098]
    · linarith only [h0170, h0023, h0171, h0027]
    · linarith only [h0170, h0023, h0171, h0027]
    · norm_num
  have h0182 : X 5 ≤ 44 := by
    linarith only [h0181, h0179]
  have h0183 : 102 ≤ X 6 := by
    linarith only [h0181, h0020]
  have h0184 : 107 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 44) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0170]
    · linarith only [h0000, h0001, h0020, h0182]
    · linarith only [h0000, h0001, h0020, h0182]
    · norm_num
  exact ⟨h0172, h0173, h0174, h0175, h0176, h0177, h0179, h0180, h0182, h0183, h0184⟩

private theorem cut_312111113r_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0002 : 60 ≤ Y 0)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 240)
    (h0062 : Y 7 ≤ 181)
    (h0080 : X 9 ≤ 138)
    (h0081 : 202 ≤ X 10)
    (h0100 : 239 ≤ Y 8)
    (h0171 : 161 ≤ Y 6)
    (h0172 : X 7 ≤ 249)
    (h0173 : 147 ≤ Y 7)
    (h0174 : X 8 ≤ 49)
    (h0175 : 255 ≤ Y 9)
    (h0176 : 275 ≤ X 11)
    (h0177 : 207 ≤ Y 11)
    (h0179 : X 6 ≤ 146)
    (h0182 : X 5 ≤ 44)
    (h0183 : 102 ≤ X 6)
    (h0184 : 107 < (Y 5 - Y 0))
    : Y 6 ≤ 191 ∧ 90 < (X 11 - X 7) := by
  have h0186 : 167 ≤ Y 5 := by
    linarith only [h0184, h0002]
  have h0187 : 105 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 49) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0100]
    · linarith only [h0020, h0182, h0032, h0174]
    · linarith only [h0020, h0182, h0032, h0174]
    · norm_num
  have h0189 : 272 ≤ Y 8 := by
    linarith only [h0187, h0186]
  have h0190 : 107 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 45) (dp 8 9 (by decide))
    · linarith only [h0174, h0036]
    · linarith only [h0189, h0035, h0175, h0039]
    · linarith only [h0189, h0035, h0175, h0039]
    · norm_num
  have h0192 : 107 ≤ X 9 := by
    linarith only [h0190, h0032]
  have h0193 : 109 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 39) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0175]
    · linarith only [h0183, h0179, h0192, h0080]
    · linarith only [h0183, h0179, h0192, h0080]
    · norm_num
  have h0194 : Y 6 ≤ 191 := by
    linarith only [h0193, h0039]
  have h0195 : 270 ≤ Y 9 := by
    linarith only [h0193, h0171]
  have h0196 : 109 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 40) (dp 9 10 (by decide))
    · linarith only [h0080, h0081]
    · linarith only [h0195, h0039, h0042, h0043]
    · linarith only [h0195, h0039, h0042, h0043]
    · norm_num
  have h0198 : 216 ≤ X 10 := by
    linarith only [h0196, h0192]
  have h0199 : 80 < (Y 10 - Y 11) := by
    apply directed_gap (s := 20) (v := (X 10 - X 11)) (b := 84) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0042]
    · linarith only [h0176, h0045, h0198, h0041]
    · linarith only [h0176, h0045, h0198, h0041]
    · norm_num
  have h0200 : Y 11 ≤ 220 := by
    linarith only [h0199, h0043]
  have h0202 : 90 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 73) (dp 7 11 (by decide))
    · linarith only [h0172, h0176]
    · linarith only [h0173, h0062, h0177, h0200]
    · linarith only [h0173, h0062, h0177, h0200]
    · norm_num
  exact ⟨h0194, h0202⟩

private theorem cut_312111113r_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0045 : X 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0051 : 74 ≤ Y 2)
    (h0062 : Y 7 ≤ 181)
    (h0168 : X 2 ≤ 174)
    (h0171 : 161 ≤ Y 6)
    (h0173 : 147 ≤ Y 7)
    (h0179 : X 6 ≤ 146)
    (h0180 : 204 ≤ X 7)
    (h0183 : 102 ≤ X 6)
    (h0194 : Y 6 ≤ 191)
    (h0202 : 90 < (X 11 - X 7))
    : False := by
  have h0203 : X 7 ≤ 210 := by
    linarith only [h0202, h0045]
  have h0205 : 43 < (Y 6 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 6 - X 7)) (b := 108) (by simpa only [add_comm] using dp 7 6 (by decide : (7 : Fin 12) ≠ 6))
    · linarith only [h0062, h0171]
    · linarith only [h0180, h0203, h0183, h0179]
    · linarith only [h0180, h0203, h0183, h0179]
    · norm_num
  have h0206 : Y 7 ≤ 148 := by
    linarith only [h0205, h0194]
  have h0208 : False := by
    apply box_conflict (a := 60) (b := 74) (dp 2 7 (by decide))
    · linarith only [h0048, h0168, h0051, h0011, h0180, h0203, h0173, h0206]
    · linarith only [h0048, h0168, h0051, h0011, h0180, h0203, h0173, h0206]
    · linarith only [h0048, h0168, h0051, h0011, h0180, h0203, h0173, h0206]
    · linarith only [h0048, h0168, h0051, h0011, h0180, h0203, h0173, h0206]
    · norm_num
  exact h0208

private theorem case_312111113r (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0051, h0055, h0056, h0058, h0060, h0061⟩ :=
    cut_312111113r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0028 h0029
      h0031 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0048
  obtain ⟨h0062, h0064, h0066, h0068, h0070, h0072, h0074⟩ :=
    cut_312111113r_02 X Y dp
      h0000 h0001 h0002 h0003 h0013 h0014 h0016 h0017 h0018 h0019 h0020 h0021
      h0022 h0024 h0025 h0027 h0028 h0029 h0030 h0036 h0038 h0039 h0040 h0041
      h0042 h0043 h0047 h0050 h0056 h0058 h0060 h0061
  obtain ⟨h0078, h0080, h0081, h0083, h0085, h0087⟩ :=
    cut_312111113r_03 X Y dp
      h0016 h0017 h0019 h0024 h0025 h0027 h0028 h0033 h0034 h0035 h0036 h0039
      h0040 h0041 h0042 h0043 h0058 h0062 h0064 h0068 h0070 h0072 h0074
  obtain ⟨h0091, h0095, h0097, h0098, h0100⟩ :=
    cut_312111113r_04 X Y dp
      h0000 h0001 h0002 h0003 h0020 h0021 h0023 h0024 h0027 h0032 h0034 h0035
      h0036 h0039 h0058 h0066 h0078 h0080 h0083 h0087
  obtain ⟨h0122, h0125, h0126, h0131, h0141, h0154, h0160, h0161, h0166, h0168, h0170, h0171⟩ :=
    cut_312111113r_05 X Y dp
      h0000 h0001 h0002 h0003 h0011 h0013 h0014 h0016 h0017 h0019 h0020 h0023
      h0027 h0028 h0032 h0035 h0036 h0039 h0041 h0042 h0043 h0044 h0045 h0046
      h0047 h0048 h0050 h0051 h0055 h0056 h0058 h0062 h0072 h0074 h0078 h0080
      h0081 h0085 h0087 h0091 h0095 h0097 h0098 h0100
  obtain ⟨h0172, h0173, h0174, h0175, h0176, h0177, h0179, h0180, h0182, h0183, h0184⟩ :=
    cut_312111113r_06 X Y dp
      h0000 h0001 h0003 h0013 h0014 h0017 h0020 h0023 h0027 h0028 h0036 h0039
      h0043 h0045 h0047 h0048 h0051 h0062 h0072 h0080 h0081 h0087 h0097 h0098
      h0100 h0122 h0125 h0126 h0131 h0141 h0154 h0160 h0161 h0166 h0170 h0171
  obtain ⟨h0194, h0202⟩ :=
    cut_312111113r_07 X Y dp
      h0002 h0020 h0023 h0027 h0032 h0035 h0036 h0039 h0041 h0042 h0043 h0045
      h0047 h0062 h0080 h0081 h0100 h0171 h0172 h0173 h0174 h0175 h0176 h0177
      h0179 h0182 h0183 h0184
  have h0208 :=
    cut_312111113r_08 X Y dp
      h0011 h0045 h0048 h0051 h0062 h0168 h0171 h0173 h0179 h0180 h0183 h0194
      h0202
  exact h0208

/-- Closed corner boxes for `312 / 111 / 113` force a six-point strip. -/
theorem grid_pattern_312111113 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · rcases le_total (x 4) (14 : ℝ) with h1 | h1
    · exact (case_312111113ll x y fit sep h0 h1).elim
    · exact (case_312111113lr x y fit sep h0 h1).elim
  · exact (case_312111113r x y fit sep h0).elim

def gridPatterns02 : List Pattern := [
  ![1, 2, 2, 1, 0, 1, 2, 1, 2],
  ![1, 2, 2, 1, 1, 1, 2, 0, 3],
  ![1, 2, 2, 3, 0, 0, 3, 1, 2],
  ![1, 2, 2, 3, 0, 1, 1, 1, 3],
  ![1, 3, 3, 1, 0, 1, 3, 1, 3],
  ![1, 3, 3, 2, 0, 0, 2, 1, 3],
  ![2, 1, 2, 0, 1, 1, 3, 1, 2],
  ![2, 1, 2, 1, 0, 2, 2, 2, 0],
  ![2, 1, 2, 1, 1, 0, 1, 3, 3],
  ![2, 1, 2, 1, 1, 1, 3, 0, 2],
  ![2, 1, 2, 2, 0, 1, 1, 3, 1],
  ![3, 1, 2, 0, 1, 1, 2, 1, 2],
  ![3, 1, 2, 0, 2, 0, 2, 1, 3],
  ![3, 1, 2, 1, 0, 2, 1, 3, 1],
  ![3, 1, 2, 1, 0, 2, 3, 1, 1],
  ![3, 1, 2, 1, 1, 1, 1, 1, 2],
  ![3, 1, 2, 1, 1, 1, 1, 1, 3]
]

theorem gridPatterns02_forces_strip {p : Pattern} (hp : p ∈ gridPatterns02)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  simp only [gridPatterns02, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_pattern_122101212 x y fit sep
  · exact grid_pattern_122111203 x y fit sep
  · exact grid_pattern_122300312 x y fit sep
  · exact grid_pattern_122301113 x y fit sep
  · exact grid_pattern_133101313 x y fit sep
  · exact grid_pattern_133200213 x y fit sep
  · exact grid_pattern_212011312 x y fit sep
  · exact grid_pattern_212102220 x y fit sep
  · exact grid_pattern_212110133 x y fit sep
  · exact grid_pattern_212111302 x y fit sep
  · exact grid_pattern_212201131 x y fit sep
  · exact grid_pattern_312011212 x y fit sep
  · exact grid_pattern_312020213 x y fit sep
  · exact grid_pattern_312102131 x y fit sep
  · exact grid_pattern_312102311 x y fit sep
  · exact grid_pattern_312111112 x y fit sep
  · exact grid_pattern_312111113 x y fit sep

end PackingResearch.Twelve.BottomGrid

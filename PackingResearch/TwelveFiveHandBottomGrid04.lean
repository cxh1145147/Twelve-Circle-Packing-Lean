import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

private theorem cut_122201113_01 (X Y : Fin 12 → ℝ)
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
  have h0056 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0057 : 142 ≤ Y 7 := by
    linarith only [h0056, h0055]
  have h0058 : 63 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 98) (dp 7 11 (by decide))
    · linarith only [h0029, h0044]
    · linarith only [h0057, h0031, h0046, h0047]
    · linarith only [h0057, h0031, h0046, h0047]
    · norm_num
  have h0059 : X 7 ≤ 237 := by
    linarith only [h0058, h0045]
  have h0060 : 263 ≤ X 11 := by
    linarith only [h0058, h0028]
  exact ⟨h0050, h0052, h0057, h0059, h0060⟩

private theorem cut_122201113_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0028 : 200 ≤ X 7)
    (h0031 : Y 7 ≤ 200)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0050 : 84 ≤ Y 2)
    (h0052 : X 2 ≤ 181)
    (h0057 : 142 ≤ Y 7)
    (h0059 : X 7 ≤ 237)
    (h0060 : 263 ≤ X 11)
    : False := by
  have h0061 : 87 < (Y 7 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 7 - X 2)) (b := 77) (by simpa only [add_comm] using dp 2 7 (by decide : (2 : Fin 12) ≠ 7))
    · linarith only [h0011, h0057]
    · linarith only [h0008, h0052, h0028, h0059]
    · linarith only [h0008, h0052, h0028, h0059]
    · norm_num
  have h0062 : 171 ≤ Y 7 := by
    linarith only [h0061, h0050]
  have h0063 : 94 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 69) (dp 7 11 (by decide))
    · linarith only [h0059, h0060]
    · linarith only [h0062, h0031, h0046, h0047]
    · linarith only [h0062, h0031, h0046, h0047]
    · norm_num
  have h0064 : X 7 ≤ 206 := by
    linarith only [h0063, h0045]
  have h0065 : 294 ≤ X 11 := by
    linarith only [h0063, h0028]
  have h0066 : 59 < (Y 11 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 11 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0046]
    · linarith only [h0028, h0064, h0065, h0045]
    · linarith only [h0028, h0064, h0065, h0045]
    · norm_num
  have h0067 : Y 7 ≤ 181 := by
    linarith only [h0066, h0047]
  have h0069 : False := by
    apply box_conflict (a := 46) (b := 97) (dp 2 7 (by decide))
    · linarith only [h0008, h0052, h0050, h0011, h0028, h0064, h0062, h0067]
    · linarith only [h0008, h0052, h0050, h0011, h0028, h0064, h0062, h0067]
    · linarith only [h0008, h0052, h0050, h0011, h0028, h0064, h0062, h0067]
    · linarith only [h0008, h0052, h0050, h0011, h0028, h0064, h0062, h0067]
    · norm_num
  exact h0069

private theorem case_122201113 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0052, h0057, h0059, h0060⟩ :=
    cut_122201113_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0028 h0029 h0030 h0031 h0044 h0045 h0046 h0047
  have h0069 :=
    cut_122201113_02 X Y dp
      h0008 h0011 h0028 h0031 h0045 h0046 h0047 h0050 h0052 h0057 h0059 h0060
  exact h0069

/-- Closed corner boxes for `122 / 201 / 113` force a six-point strip. -/
theorem grid_pattern_122201113 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122201113 x y fit sep).elim

private theorem cut_122201202_01 (X Y : Fin 12 → ℝ)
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
  have h0068 : 63 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 98) (dp 10 7 (by decide))
    · linarith only [h0041, h0028]
    · linarith only [h0042, h0043, h0067, h0031]
    · linarith only [h0042, h0043, h0067, h0031]
    · norm_num
  have h0069 : X 10 ≤ 237 := by
    linarith only [h0068, h0029]
  have h0070 : 263 ≤ X 7 := by
    linarith only [h0068, h0040]
  have h0071 : 109 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 40) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0067]
    · linarith only [h0016, h0017, h0070, h0029]
    · linarith only [h0016, h0017, h0070, h0029]
    · norm_num
  exact ⟨h0065, h0069, h0070, h0071⟩

private theorem cut_122201202_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0065 : 83 ≤ Y 4)
    (h0069 : X 10 ≤ 237)
    (h0070 : 263 ≤ X 7)
    (h0071 : 109 < (Y 7 - Y 4))
    : False := by
  have h0073 : 192 ≤ Y 7 := by
    linarith only [h0071, h0065]
  have h0074 : False := by
    apply box_conflict (a := 100) (b := 48) (dp 7 10 (by decide))
    · linarith only [h0070, h0029, h0073, h0031, h0040, h0069, h0042, h0043]
    · linarith only [h0070, h0029, h0073, h0031, h0040, h0069, h0042, h0043]
    · linarith only [h0070, h0029, h0073, h0031, h0040, h0069, h0042, h0043]
    · linarith only [h0070, h0029, h0073, h0031, h0040, h0069, h0042, h0043]
    · norm_num
  exact h0074

private theorem case_122201202 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0065, h0069, h0070, h0071⟩ :=
    cut_122201202_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0028 h0029 h0030 h0031 h0040 h0041 h0042 h0043
  have h0074 :=
    cut_122201202_02 X Y dp
      h0029 h0031 h0040 h0042 h0043 h0065 h0069 h0070 h0071
  exact h0074

/-- Closed corner boxes for `122 / 201 / 202` force a six-point strip. -/
theorem grid_pattern_122201202 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122201202 x y fit sep).elim

private theorem cut_122300133_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0009 : X 2 ≤ 200)
    (h0010 : 60 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0025 : X 6 ≤ 100)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    (h0032 : 100 ≤ X 8)
    (h0033 : X 8 ≤ 140)
    (h0034 : 260 ≤ Y 8)
    (h0036 : 160 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    : 84 ≤ Y 2 ∧ X 2 ≤ 181 ∧ 283 ≤ Y 8 ∧ 102 < (X 2 - X 6) := by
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
  have h0054 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0049, h0050, h0043]
    · linarith only [h0038, h0049, h0050, h0043]
    · norm_num
  have h0055 : X 9 ≤ 181 := by
    linarith only [h0054, h0041]
  have h0057 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0053, h0011, h0014, h0052]
    · linarith only [h0053, h0011, h0014, h0052]
    · norm_num
  have h0058 : X 2 ≤ 181 := by
    linarith only [h0057, h0013]
  have h0062 : 83 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 81) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0049, h0034]
    · linarith only [h0036, h0055, h0032, h0033]
    · linarith only [h0036, h0055, h0032, h0033]
    · norm_num
  have h0063 : 283 ≤ Y 8 := by
    linarith only [h0062, h0038]
  have h0064 : 102 < (X 2 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 6)) (b := 56) (dp 6 2 (by decide))
    · linarith only [h0025, h0008]
    · linarith only [h0026, h0027, h0053, h0011]
    · linarith only [h0026, h0027, h0053, h0011]
    · norm_num
  exact ⟨h0053, h0058, h0063, h0064⟩

private theorem cut_122300133_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 40)
    (h0022 : 160 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 60 ≤ X 6)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 100)
    (h0030 : 200 ≤ Y 7)
    (h0031 : Y 7 ≤ 300)
    (h0032 : 100 ≤ X 8)
    (h0033 : X 8 ≤ 140)
    (h0035 : Y 8 ≤ 300)
    (h0058 : X 2 ≤ 181)
    (h0063 : 283 ≤ Y 8)
    (h0064 : 102 < (X 2 - X 6))
    : X 6 ≤ 79 ∧ 162 ≤ X 2 ∧ Y 6 ≤ 115 ∧ 72 ≤ X 6 := by
  have h0065 : X 6 ≤ 79 := by
    linarith only [h0064, h0058]
  have h0066 : 162 ≤ X 2 := by
    linarith only [h0064, h0024]
  have h0067 : 85 < (Y 5 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 5 - X 6)) (b := 79) (by simpa only [add_comm] using dp 6 5 (by decide : (6 : Fin 12) ≠ 5))
    · linarith only [h0027, h0022]
    · linarith only [h0024, h0065, h0020, h0021]
    · linarith only [h0024, h0065, h0020, h0021]
    · norm_num
  have h0068 : Y 6 ≤ 115 := by
    linarith only [h0067, h0023]
  have h0069 : 185 ≤ Y 5 := by
    linarith only [h0067, h0026]
  have h0075 : 59 < (Y 7 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 7 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0030]
    · linarith only [h0020, h0021, h0028, h0029]
    · linarith only [h0020, h0021, h0028, h0029]
    · norm_num
  have h0076 : 244 ≤ Y 7 := by
    linarith only [h0075, h0069]
  have h0077 : 102 < (X 8 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 8 - Y 7)) (b := 56) (dp 7 8 (by decide))
    · linarith only [h0029, h0032]
    · linarith only [h0076, h0031, h0063, h0035]
    · linarith only [h0076, h0031, h0063, h0035]
    · norm_num
  have h0078 : X 7 ≤ 38 := by
    linarith only [h0077, h0033]
  have h0080 : 109 < (Y 7 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 7 - X 5)) (b := 40) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0076]
    · linarith only [h0020, h0021, h0028, h0078]
    · linarith only [h0020, h0021, h0028, h0078]
    · norm_num
  have h0081 : Y 5 ≤ 191 := by
    linarith only [h0080, h0031]
  have h0083 : 72 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 91) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0069, h0081, h0026, h0068]
    · linarith only [h0069, h0081, h0026, h0068]
    · norm_num
  have h0085 : 72 ≤ X 6 := by
    linarith only [h0083, h0020]
  exact ⟨h0065, h0066, h0068, h0085⟩

private theorem cut_122300133_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0026 : 100 ≤ Y 6)
    (h0053 : 84 ≤ Y 2)
    (h0058 : X 2 ≤ 181)
    (h0065 : X 6 ≤ 79)
    (h0066 : 162 ≤ X 2)
    (h0068 : Y 6 ≤ 115)
    (h0085 : 72 ≤ X 6)
    : False := by
  have h0086 : False := by
    apply box_conflict (a := 109) (b := 31) (dp 2 6 (by decide))
    · linarith only [h0066, h0058, h0053, h0011, h0085, h0065, h0026, h0068]
    · linarith only [h0066, h0058, h0053, h0011, h0085, h0065, h0026, h0068]
    · linarith only [h0066, h0058, h0053, h0011, h0085, h0065, h0026, h0068]
    · linarith only [h0066, h0058, h0053, h0011, h0085, h0065, h0026, h0068]
    · norm_num
  exact h0086

private theorem case_122300133 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 0, 1, 3, 3] x y) (sep : SeparatedAt 1 x y)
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
  have p7 : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 5 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 15 := by
    have h := fit 7
    change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0028 : 0 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 100 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 200 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 300 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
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
  obtain ⟨h0053, h0058, h0063, h0064⟩ :=
    cut_122300133_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0025 h0026 h0027 h0032
      h0033 h0034 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  obtain ⟨h0065, h0066, h0068, h0085⟩ :=
    cut_122300133_02 X Y dp
      h0020 h0021 h0022 h0023 h0024 h0026 h0027 h0028 h0029 h0030 h0031 h0032
      h0033 h0035 h0058 h0063 h0064
  have h0086 :=
    cut_122300133_03 X Y dp
      h0011 h0026 h0053 h0058 h0065 h0066 h0068 h0085
  exact h0086

/-- Closed corner boxes for `122 / 300 / 133` force a six-point strip. -/
theorem grid_pattern_122300133 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 0, 1, 3, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122300133 x y fit sep).elim

private theorem cut_212011331_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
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
    : Y 10 ≤ 217 ∧ 123 ≤ X 5 ∧ Y 5 ≤ 130 := by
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
  have h0060 : 63 < (X 5 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 1)) (b := 98) (dp 1 5 (by decide))
    · linarith only [h0005, h0020]
    · linarith only [h0006, h0007, h0022, h0057]
    · linarith only [h0006, h0007, h0022, h0057]
    · norm_num
  have h0061 : 123 ≤ X 5 := by
    linarith only [h0060, h0004]
  have h0062 : 87 < (Y 10 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 10 - X 5)) (b := 77) (by simpa only [add_comm] using dp 5 10 (by decide : (5 : Fin 12) ≠ 10))
    · linarith only [h0057, h0042]
    · linarith only [h0061, h0021, h0040, h0041]
    · linarith only [h0061, h0021, h0040, h0041]
    · norm_num
  have h0063 : Y 5 ≤ 130 := by
    linarith only [h0062, h0055]
  exact ⟨h0055, h0061, h0063⟩

private theorem cut_212011331_02 (X Y : Fin 12 → ℝ)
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
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0061 : 123 ≤ X 5)
    (h0063 : Y 5 ≤ 130)
    : 228 ≤ X 3 := by
  have h0064 : 93 < (X 5 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 1)) (b := 70) (dp 1 5 (by decide))
    · linarith only [h0005, h0061]
    · linarith only [h0006, h0007, h0022, h0063]
    · linarith only [h0006, h0007, h0022, h0063]
    · norm_num
  have h0065 : 153 ≤ X 5 := by
    linarith only [h0064, h0004]
  have h0066 : 59 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0022]
    · linarith only [h0008, h0009, h0065, h0021]
    · linarith only [h0008, h0009, h0065, h0021]
    · norm_num
  have h0067 : Y 2 ≤ 71 := by
    linarith only [h0066, h0063]
  have h0068 : 92 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 71) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0067, h0014, h0015]
    · linarith only [h0010, h0067, h0014, h0015]
    · norm_num
  have h0069 : X 2 ≤ 148 := by
    linarith only [h0068, h0013]
  have h0070 : 76 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 88) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0067, h0006]
    · linarith only [h0008, h0069, h0004, h0005]
    · linarith only [h0008, h0069, h0004, h0005]
    · norm_num
  have h0071 : Y 2 ≤ 24 := by
    linarith only [h0070, h0007]
  have h0072 : 76 ≤ Y 1 := by
    linarith only [h0070, h0010]
  have h0073 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0072, h0007, h0010, h0071]
    · linarith only [h0072, h0007, h0010, h0071]
    · norm_num
  have h0075 : 119 ≤ X 2 := by
    linarith only [h0073, h0004]
  have h0076 : 109 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 40) (dp 2 3 (by decide))
    · linarith only [h0069, h0012]
    · linarith only [h0010, h0071, h0014, h0015]
    · linarith only [h0010, h0071, h0014, h0015]
    · norm_num
  have h0078 : 228 ≤ X 3 := by
    linarith only [h0076, h0075]
  exact h0078

private theorem cut_212011331_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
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
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0055 : Y 10 ≤ 217)
    (h0078 : 228 ≤ X 3)
    : False := by
  have h0079 : 91 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 72) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0015, h0018]
    · linarith only [h0078, h0013, h0016, h0017]
    · linarith only [h0078, h0013, h0016, h0017]
    · norm_num
  have h0081 : 91 ≤ Y 4 := by
    linarith only [h0079, h0014]
  have h0082 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0016, h0017, h0024, h0025]
    · linarith only [h0016, h0017, h0024, h0025]
    · norm_num
  have h0083 : 150 ≤ Y 6 := by
    linarith only [h0082, h0081]
  have h0084 : 95 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 67) (dp 10 6 (by decide))
    · linarith only [h0041, h0024]
    · linarith only [h0042, h0055, h0083, h0027]
    · linarith only [h0042, h0055, h0083, h0027]
    · norm_num
  have h0085 : 255 ≤ X 6 := by
    linarith only [h0084, h0040]
  have h0086 : 41 < (X 4 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 6)) (b := 109) (dp 6 4 (by decide))
    · linarith only [h0025, h0016]
    · linarith only [h0083, h0027, h0081, h0019]
    · linarith only [h0083, h0027, h0081, h0019]
    · norm_num
  have h0087 : X 6 ≤ 259 := by
    linarith only [h0086, h0017]
  have h0088 : 296 ≤ X 4 := by
    linarith only [h0086, h0085]
  have h0089 : 61 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 99) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0085, h0087, h0040, h0041]
    · linarith only [h0085, h0087, h0040, h0041]
    · norm_num
  have h0090 : Y 6 ≤ 156 := by
    linarith only [h0089, h0055]
  have h0092 : False := by
    apply box_conflict (a := 45) (b := 65) (dp 4 6 (by decide))
    · linarith only [h0088, h0017, h0081, h0019, h0085, h0087, h0083, h0090]
    · linarith only [h0088, h0017, h0081, h0019, h0085, h0087, h0083, h0090]
    · linarith only [h0088, h0017, h0081, h0019, h0085, h0087, h0083, h0090]
    · linarith only [h0088, h0017, h0081, h0019, h0085, h0087, h0083, h0090]
    · norm_num
  exact h0092

private theorem case_212011331 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 3, 3, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0055, h0061, h0063⟩ :=
    cut_212011331_01 X Y dp
      h0004 h0005 h0006 h0007 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0078 :=
    cut_212011331_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0021 h0022 h0061 h0063
  have h0092 :=
    cut_212011331_03 X Y dp
      h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0040
      h0041 h0042 h0055 h0078
  exact h0092

/-- Closed corner boxes for `212 / 011 / 331` force a six-point strip. -/
theorem grid_pattern_212011331 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 3, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212011331 x y fit sep).elim

private theorem cut_212102121_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212102121_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212102121 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 2, 1, 2, 1] x y) (sep : SeparatedAt 1 x y)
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
    cut_212102121_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027
  have h0066 :=
    cut_212102121_02 X Y dp
      h0000 h0001 h0002 h0003 h0008 h0010 h0061 h0064
  exact h0066

/-- Closed corner boxes for `212 / 102 / 121` force a six-point strip. -/
theorem grid_pattern_212102121 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 2, 1, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212102121 x y fit sep).elim

private theorem cut_212111203l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212111203l_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212111203l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_212111203l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0032
      h0033 h0034 h0035 h0048
  have h0069 :=
    cut_212111203l_02 X Y dp
      h0004 h0005 h0021 h0035 h0051 h0057 h0058 h0061 h0066
  exact h0069

private theorem cut_212111203r_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212111203r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_212111203r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0048
  exact h0065

/-- Closed corner boxes for `212 / 111 / 203` force a six-point strip. -/
theorem grid_pattern_212111203 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212111203l x y fit sep h0).elim
  · exact (case_212111203r x y fit sep h0).elim

private theorem cut_212201113_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212201113 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 0, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_212201113_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0020 h0021 h0022 h0023
  exact h0059

/-- Closed corner boxes for `212 / 201 / 113` force a six-point strip. -/
theorem grid_pattern_212201113 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 0, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212201113 x y fit sep).elim

private theorem cut_213003221_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0020 : 200 ≤ X 5)
    (h0021 : X 5 ≤ 240)
    (h0022 : 160 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 260 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    : False := by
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
  have h0051 : 84 < (X 6 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 3)) (b := 80) (dp 3 6 (by decide))
    · linarith only [h0013, h0024]
    · linarith only [h0014, h0015, h0026, h0027]
    · linarith only [h0014, h0015, h0026, h0027]
    · norm_num
  have h0052 : X 3 ≤ 216 := by
    linarith only [h0051, h0025]
  have h0053 : 284 ≤ X 6 := by
    linarith only [h0051, h0012]
  have h0059 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0050, h0035, h0038, h0049]
    · linarith only [h0050, h0035, h0038, h0049]
    · norm_num
  have h0061 : 119 ≤ X 9 := by
    linarith only [h0059, h0032]
  have h0062 : 59 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0052, h0053, h0025]
    · linarith only [h0012, h0052, h0053, h0025]
    · norm_num
  have h0064 : 119 ≤ Y 6 := by
    linarith only [h0062, h0014]
  have h0079 : 102 < (X 5 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 9)) (b := 56) (dp 9 5 (by decide))
    · linarith only [h0037, h0020]
    · linarith only [h0038, h0049, h0022, h0023]
    · linarith only [h0038, h0049, h0022, h0023]
    · norm_num
  have h0081 : 221 ≤ X 5 := by
    linarith only [h0079, h0061]
  have h0082 : False := by
    apply box_conflict (a := 79) (b := 81) (dp 5 6 (by decide))
    · linarith only [h0081, h0021, h0022, h0023, h0053, h0025, h0064, h0027]
    · linarith only [h0081, h0021, h0022, h0023, h0053, h0025, h0064, h0027]
    · linarith only [h0081, h0021, h0022, h0023, h0053, h0025, h0064, h0027]
    · linarith only [h0081, h0021, h0022, h0023, h0053, h0025, h0064, h0027]
    · norm_num
  exact h0082

private theorem case_213003221 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 0, 3, 2, 2, 1] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p3 : (10 : ℝ) ≤ x 3 ∧ x 3 ≤ 12 ∧ (3 : ℝ) ≤ y 3 ∧ y 3 ≤ 5 := by
    have h := fit 3
    change ((10 : ℕ) : ℝ) ≤ x 3 ∧ x 3 ≤ ((12 : ℕ) : ℝ) ∧ ((3 : ℕ) : ℝ) ≤ y 3 ∧ y 3 ≤ ((5 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p5 : (10 : ℝ) ≤ x 5 ∧ x 5 ≤ 12 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((10 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((12 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p6 : (13 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7 := by
    have h := fit 6
    change ((13 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((7 : ℕ) : ℝ) at h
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
  have h0020 : 200 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 240 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 160 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 200 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
  have h0024 : 260 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 300 := by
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
  have h0082 :=
    cut_213003221_01 X Y dp
      h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0024 h0025 h0026 h0027
      h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039
  exact h0082

/-- Closed corner boxes for `213 / 003 / 221` force a six-point strip. -/
theorem grid_pattern_213003221 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 0, 3, 2, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_213003221 x y fit sep).elim

private theorem cut_213011221_01 (X Y : Fin 12 → ℝ)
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
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    : False := by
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
  have h0058 : 90 < (X 3 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 5)) (b := 73) (dp 5 3 (by decide))
    · linarith only [h0021, h0012]
    · linarith only [h0022, h0057, h0014, h0015]
    · linarith only [h0022, h0057, h0014, h0015]
    · norm_num
  have h0059 : X 5 ≤ 150 := by
    linarith only [h0058, h0013]
  have h0060 : False := by
    apply box_conflict (a := 90) (b := 73) (dp 1 5 (by decide))
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0059, h0022, h0057]
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0059, h0022, h0057]
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0059, h0022, h0057]
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0059, h0022, h0057]
    · norm_num
  exact h0060

private theorem case_213011221 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 2, 2, 1] x y) (sep : SeparatedAt 1 x y)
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
  have h0060 :=
    cut_213011221_01 X Y dp
      h0004 h0005 h0006 h0007 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023
      h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039
  exact h0060

/-- Closed corner boxes for `213 / 011 / 221` force a six-point strip. -/
theorem grid_pattern_213011221 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 2, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_213011221 x y fit sep).elim

private theorem cut_213013220_01 (X Y : Fin 12 → ℝ)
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
    (h0028 : 260 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 140)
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
  have h0051 : 84 < (X 7 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 3)) (b := 80) (dp 3 7 (by decide))
    · linarith only [h0013, h0028]
    · linarith only [h0014, h0015, h0030, h0031]
    · linarith only [h0014, h0015, h0030, h0031]
    · norm_num
  have h0052 : X 3 ≤ 216 := by
    linarith only [h0051, h0029]
  have h0054 : 59 < (Y 10 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 10 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 10 (by decide : (5 : Fin 12) ≠ 10))
    · linarith only [h0023, h0042]
    · linarith only [h0020, h0021, h0040, h0041]
    · linarith only [h0020, h0021, h0040, h0041]
    · norm_num
  have h0055 : Y 5 ≤ 157 := by
    linarith only [h0054, h0049]
  have h0056 : 64 < (X 3 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 5)) (b := 97) (dp 5 3 (by decide))
    · linarith only [h0021, h0012]
    · linarith only [h0022, h0055, h0014, h0015]
    · linarith only [h0022, h0055, h0014, h0015]
    · norm_num
  have h0057 : X 5 ≤ 152 := by
    linarith only [h0056, h0052]
  have h0058 : 104 < (Y 10 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 10 - X 5)) (b := 52) (by simpa only [add_comm] using dp 5 10 (by decide : (5 : Fin 12) ≠ 10))
    · linarith only [h0055, h0042]
    · linarith only [h0020, h0057, h0040, h0041]
    · linarith only [h0020, h0057, h0040, h0041]
    · norm_num
  have h0059 : Y 5 ≤ 112 := by
    linarith only [h0058, h0049]
  have h0061 : False := by
    apply box_conflict (a := 92) (b := 52) (dp 1 5 (by decide))
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0057, h0022, h0059]
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0057, h0022, h0059]
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0057, h0022, h0059]
    · linarith only [h0004, h0005, h0006, h0007, h0020, h0057, h0022, h0059]
    · norm_num
  exact h0061

private theorem case_213013220 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 3, 2, 2, 0] x y) (sep : SeparatedAt 1 x y)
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
  have p7 : (13 : ℝ) ≤ x 7 ∧ x 7 ≤ 15 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 7 := by
    have h := fit 7
    change ((13 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((7 : ℕ) : ℝ) at h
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
  have h0061 :=
    cut_213013220_01 X Y dp
      h0004 h0005 h0006 h0007 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023
      h0028 h0029 h0030 h0031 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  exact h0061

/-- Closed corner boxes for `213 / 013 / 220` force a six-point strip. -/
theorem grid_pattern_213013220 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 3, 2, 2, 0] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_213013220 x y fit sep).elim

private theorem cut_213101122_01 (X Y : Fin 12 → ℝ)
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
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : Y 10 ≤ 216 ∧ 284 ≤ Y 9 ∧ X 3 ≤ 236 ∧ 264 ≤ X 6 ∧ X 9 ≤ 181 ∧ 219 ≤ X 10 ∧ Y 6 ≤ 133 := by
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
  have h0051 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0024, h0025, h0040, h0041]
    · linarith only [h0024, h0025, h0040, h0041]
    · norm_num
  have h0052 : Y 6 ≤ 157 := by
    linarith only [h0051, h0049]
  have h0053 : 64 < (X 6 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 3)) (b := 97) (dp 3 6 (by decide))
    · linarith only [h0013, h0024]
    · linarith only [h0014, h0015, h0026, h0052]
    · linarith only [h0014, h0015, h0026, h0052]
    · norm_num
  have h0054 : X 3 ≤ 236 := by
    linarith only [h0053, h0025]
  have h0055 : 264 ≤ X 6 := by
    linarith only [h0053, h0012]
  have h0056 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0050, h0039, h0042, h0049]
    · linarith only [h0050, h0039, h0042, h0049]
    · norm_num
  have h0057 : X 9 ≤ 181 := by
    linarith only [h0056, h0041]
  have h0058 : 219 ≤ X 10 := by
    linarith only [h0056, h0036]
  have h0059 : 83 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 81) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0052, h0042]
    · linarith only [h0055, h0025, h0058, h0041]
    · linarith only [h0055, h0025, h0058, h0041]
    · norm_num
  have h0060 : Y 6 ≤ 133 := by
    linarith only [h0059, h0049]
  exact ⟨h0049, h0050, h0054, h0055, h0057, h0058, h0060⟩

private theorem cut_213101122_02 (X Y : Fin 12 → ℝ)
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
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0054 : X 3 ≤ 236)
    (h0055 : 264 ≤ X 6)
    (h0060 : Y 6 ≤ 133)
    : X 3 ≤ 210 ∧ 290 ≤ X 6 ∧ Y 2 ≤ 28 ∧ 72 ≤ Y 1 ∧ Y 3 ≤ 74 ∧ 119 ≤ Y 6 ∧ X 2 ≤ 120 := by
  have h0061 : 90 < (X 6 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 3)) (b := 73) (dp 3 6 (by decide))
    · linarith only [h0054, h0055]
    · linarith only [h0014, h0015, h0026, h0060]
    · linarith only [h0014, h0015, h0026, h0060]
    · norm_num
  have h0062 : X 3 ≤ 210 := by
    linarith only [h0061, h0025]
  have h0063 : 290 ≤ X 6 := by
    linarith only [h0061, h0012]
  have h0064 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0065 : X 2 ≤ 151 := by
    linarith only [h0064, h0062]
  have h0066 : 72 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 91) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0065, h0004, h0005]
    · linarith only [h0008, h0065, h0004, h0005]
    · norm_num
  have h0067 : Y 2 ≤ 28 := by
    linarith only [h0066, h0007]
  have h0068 : 72 ≤ Y 1 := by
    linarith only [h0066, h0010]
  have h0069 : 59 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0062, h0063, h0025]
    · linarith only [h0012, h0062, h0063, h0025]
    · norm_num
  have h0070 : Y 3 ≤ 74 := by
    linarith only [h0069, h0060]
  have h0071 : 119 ≤ Y 6 := by
    linarith only [h0069, h0014]
  have h0072 : 90 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 74) (dp 2 3 (by decide))
    · linarith only [h0065, h0012]
    · linarith only [h0010, h0067, h0014, h0070]
    · linarith only [h0010, h0067, h0014, h0070]
    · norm_num
  have h0073 : X 2 ≤ 120 := by
    linarith only [h0072, h0062]
  exact ⟨h0062, h0063, h0067, h0068, h0070, h0071, h0073⟩

private theorem cut_213101122_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0014 : 60 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0062 : X 3 ≤ 210)
    (h0067 : Y 2 ≤ 28)
    (h0068 : 72 ≤ Y 1)
    (h0070 : Y 3 ≤ 74)
    (h0073 : X 2 ≤ 120)
    : 119 ≤ X 2 ∧ 99 ≤ Y 1 ∧ X 5 ≤ 3 ∧ Y 2 ≤ 2 ∧ 72 ≤ Y 3 ∧ 99 < (Y 5 - Y 1) := by
  have h0074 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0068, h0007, h0010, h0067]
    · linarith only [h0068, h0007, h0010, h0067]
    · norm_num
  have h0075 : X 1 ≤ 61 := by
    linarith only [h0074, h0073]
  have h0076 : 119 ≤ X 2 := by
    linarith only [h0074, h0004]
  have h0077 : 99 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 61) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0075, h0020, h0021]
    · linarith only [h0004, h0075, h0020, h0021]
    · norm_num
  have h0078 : 171 ≤ Y 5 := by
    linarith only [h0077, h0068]
  have h0079 : 99 < (Y 1 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 1 - X 0)) (b := 61) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0068]
    · linarith only [h0000, h0001, h0004, h0075]
    · linarith only [h0000, h0001, h0004, h0075]
    · norm_num
  have h0081 : 99 ≤ Y 1 := by
    linarith only [h0079, h0002]
  have h0082 : 58 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 101) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0078, h0023, h0081, h0007]
    · linarith only [h0078, h0023, h0081, h0007]
    · norm_num
  have h0083 : X 5 ≤ 3 := by
    linarith only [h0082, h0075]
  have h0084 : 72 < (Y 3 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 3 - X 2)) (b := 91) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0067, h0014]
    · linarith only [h0076, h0073, h0012, h0062]
    · linarith only [h0076, h0073, h0012, h0062]
    · norm_num
  have h0085 : Y 2 ≤ 2 := by
    linarith only [h0084, h0070]
  have h0086 : 72 ≤ Y 3 := by
    linarith only [h0084, h0010]
  have h0093 : 99 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 61) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0078]
    · linarith only [h0004, h0075, h0020, h0083]
    · linarith only [h0004, h0075, h0020, h0083]
    · norm_num
  exact ⟨h0076, h0081, h0083, h0085, h0086, h0093⟩

private theorem cut_213101122_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0025 : X 6 ≤ 300)
    (h0032 : 100 ≤ X 8)
    (h0033 : X 8 ≤ 140)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0036 : 160 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0049 : Y 10 ≤ 216)
    (h0050 : 284 ≤ Y 9)
    (h0057 : X 9 ≤ 181)
    (h0058 : 219 ≤ X 10)
    (h0060 : Y 6 ≤ 133)
    (h0062 : X 3 ≤ 210)
    (h0063 : 290 ≤ X 6)
    (h0070 : Y 3 ≤ 74)
    (h0071 : 119 ≤ Y 6)
    (h0073 : X 2 ≤ 120)
    (h0076 : 119 ≤ X 2)
    (h0081 : 99 ≤ Y 1)
    (h0083 : X 5 ≤ 3)
    (h0085 : Y 2 ≤ 2)
    (h0086 : 72 ≤ Y 3)
    (h0093 : 99 < (Y 5 - Y 1))
    : False := by
  have h0094 : 198 ≤ Y 5 := by
    linarith only [h0093, h0081]
  have h0118 : 26060 ≤ 171 * (X 3 - X 2) + 144 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 80) (b := 91) (c := 70) (d := 74)
      (dp 2 3 (by decide))
      (by linarith only [h0076, h0073, h0010, h0085, h0012, h0062, h0086, h0070])
      (by linarith only [h0076, h0073, h0010, h0085, h0012, h0062, h0086, h0070])
      (by linarith only [h0076, h0073, h0010, h0085, h0012, h0062, h0086, h0070])
      (by linarith only [h0076, h0073, h0010, h0085, h0012, h0062, h0086, h0070])
    linarith only [step]
  have h0129 : 24345 ≤ 180 * (X 6 - X 3) + 106 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := 80) (b := 100) (c := 45) (d := 61)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0062, h0086, h0070, h0063, h0025, h0071, h0060])
      (by linarith only [h0012, h0062, h0086, h0070, h0063, h0025, h0071, h0060])
      (by linarith only [h0012, h0062, h0086, h0070, h0063, h0025, h0071, h0060])
      (by linarith only [h0012, h0062, h0086, h0070, h0063, h0025, h0071, h0060])
    linarith only [step]
  have h0144 : 27180 ≤ 237 * (X 8 - X 5) + 42 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := 97) (b := 140) (c := 0) (d := 42)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0083, h0094, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0020, h0083, h0094, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0020, h0083, h0094, h0023, h0032, h0033, h0034, h0035])
      (by linarith only [h0020, h0083, h0094, h0023, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0151 : 24149 ≤ (-131 : ℝ) * (X 10 - X 6) + 164 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-81 : ℝ)) (b := (-50 : ℝ)) (c := 67) (d := 97)
      (dp 6 10 (by decide))
      (by linarith only [h0063, h0025, h0071, h0060, h0058, h0041, h0042, h0049])
      (by linarith only [h0063, h0025, h0071, h0060, h0058, h0041, h0042, h0049])
      (by linarith only [h0063, h0025, h0071, h0060, h0058, h0041, h0042, h0049])
      (by linarith only [h0063, h0025, h0071, h0060, h0058, h0041, h0042, h0049])
    linarith only [step]
  have h0157 : 19620 ≤ 101 * (X 9 - X 8) + 144 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 20) (b := 81) (c := 44) (d := 100)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0036, h0057, h0050, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0036, h0057, h0050, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0036, h0057, h0050, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0036, h0057, h0050, h0039])
    linarith only [step]
  have h0158 : 24020 ≤ 219 * (X 10 - X 8) + (-24 : ℝ) * (Y 10 - Y 8) := by
    have step := scaled_secant (a := 79) (b := 140) (c := (-40 : ℝ)) (d := 16)
      (dp 8 10 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0058, h0041, h0042, h0049])
      (by linarith only [h0032, h0033, h0034, h0035, h0058, h0041, h0042, h0049])
      (by linarith only [h0032, h0033, h0034, h0035, h0058, h0041, h0042, h0049])
      (by linarith only [h0032, h0033, h0034, h0035, h0058, h0041, h0042, h0049])
    linarith only [step]
  have h0160 : 23440 ≤ 118 * (X 10 - X 9) + (-168 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 38) (b := 80) (c := (-100 : ℝ)) (d := (-68 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0057, h0050, h0039, h0058, h0041, h0042, h0049])
      (by linarith only [h0036, h0057, h0050, h0039, h0058, h0041, h0042, h0049])
      (by linarith only [h0036, h0057, h0050, h0039, h0058, h0041, h0042, h0049])
      (by linarith only [h0036, h0057, h0050, h0039, h0058, h0041, h0042, h0049])
    linarith only [step]
  have h0163 : False := by
    have contradiction : (1 : ℝ) ≤ 0 := by
      linear_combination (((3176167140209083595075740207512114552028349908574942880054416268 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0076
        + (((2674667065439228290590097016852306991181768344063109793730034752 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0010
        + (((804257527314316558496335990870228656419809915175729467448219790 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0070
        + (((480431506808324079132744137876489527460185330039588835377199445 : ℝ) / 114476582938073391262527822349315018993746001906880681994276054106) : ℝ) * h0020
        + (((42569880350104665239610240065005401167358193800976225919498685 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0094
        + (((4670213783456955969428401770598286829254512626374328266412796725 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0025
        + (((1253830889943550615198531591459160405684618606193505430063585880 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0036
        + (((1912979418460425369064414104275119095243169215371836060278898620 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0039
        + (((18574076843327974240209007061474354105428946833771595789791908 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0118
        + (((17645373001235233495468792261539901374977567887037735854176000 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0129
        + (((2027137159528793582838582860238352436540866371475058377118985 : ℝ) / 114476582938073391262527822349315018993746001906880681994276054106) : ℝ) * h0144
        + (((11404936207770554071548225143538162600536591758027695281877834 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0151
        + (((444286862792612740827872762909616183212196558229503272471310 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0157
        + (((891976164855161344648384638131760628330269494648597380497565 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0158
        + (((11005964941403427983238531699262980001602122530293942886298205 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0160
        + (((13258434108642399565067695467612311091849573697263732 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0012
        + (((6023018425930953741151210985663767138619674260841038 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0086
        + (((16671356871201669717605281088256886405907730735120471 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0063
        + (((56563882785783056182970879259621147709457974314691224 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0060
        + (((317655636529521368267035903242663586621143521680061355 : ℝ) / 114476582938073391262527822349315018993746001906880681994276054106) : ℝ) * h0033
        + (((64492302831957793521182925864728357287494091815571605 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0035
        + (((62513233201127100939953724591456325897405184144931540 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0050
        + (((29057746872674517539612082876914042398899995013841329 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0058
        + (((37928905721725633251084228861082004644406715802075224 : ℝ) / 57238291469036695631263911174657509496873000953440340997138027053) : ℝ) * h0042
    linarith only [contradiction]
  exact h0163

private theorem case_213101122 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 1, 1, 2, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p6 : (10 : ℝ) ≤ x 6 ∧ x 6 ≤ 15 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((10 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((15 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
    norm_num at h
    exact h
  have p8 : (5 : ℝ) ≤ x 8 ∧ x 8 ≤ 7 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((5 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((7 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0025 : X 6 ≤ 300 := by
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
  have h0034 : 200 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 240 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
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
  obtain ⟨h0049, h0050, h0054, h0055, h0057, h0058, h0060⟩ :=
    cut_213101122_01 X Y dp
      h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043
  obtain ⟨h0062, h0063, h0067, h0068, h0070, h0071, h0073⟩ :=
    cut_213101122_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0014 h0015 h0025
      h0026 h0054 h0055 h0060
  obtain ⟨h0076, h0081, h0083, h0085, h0086, h0093⟩ :=
    cut_213101122_03 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0007 h0008 h0010 h0012 h0014 h0020
      h0021 h0022 h0023 h0062 h0067 h0068 h0070 h0073
  have h0163 :=
    cut_213101122_04 X Y dp
      h0010 h0012 h0020 h0023 h0025 h0032 h0033 h0034 h0035 h0036 h0039 h0041
      h0042 h0049 h0050 h0057 h0058 h0060 h0062 h0063 h0070 h0071 h0073 h0076
      h0081 h0083 h0085 h0086 h0093
  exact h0163

/-- Closed corner boxes for `213 / 101 / 122` force a six-point strip. -/
theorem grid_pattern_213101122 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 1, 1, 2, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_213101122 x y fit sep).elim

private theorem cut_213111113ll_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 200)
    (h0003 : Y 0 ≤ 200)
    (h0004 : 300 ≤ X 1)
    (h0005 : X 1 ≤ 500)
    (h0006 : 300 ≤ Y 1)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 500 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 500)
    (h0012 : 1000 ≤ X 3)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0030 : 500 ≤ Y 7)
    (h0031 : Y 7 ≤ 1000)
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
    : Y 2 ≤ 130 ∧ 370 ≤ Y 1 ∧ X 1 ≤ 451 ∧ 599 ≤ X 2 ∧ X 9 ≤ 901 ∧ Y 7 ≤ 901 ∧ 599 ≤ Y 7 ∧ 369 < (Y 1 - Y 0) := by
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
  have h0055 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0052, h0007, h0010, h0051]
    · linarith only [h0052, h0007, h0010, h0051]
    · norm_num
  have h0056 : X 1 ≤ 451 := by
    linarith only [h0055, h0048]
  have h0057 : 599 ≤ X 2 := by
    linarith only [h0055, h0004]
  have h0058 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0059 : X 9 ≤ 901 := by
    linarith only [h0058, h0041]
  have h0060 : 299 < (Y 11 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 11 - X 7)) (b := 500) (by simpa only [add_comm] using dp 7 11 (by decide : (7 : Fin 12) ≠ 11))
    · linarith only [h0031, h0046]
    · linarith only [h0028, h0029, h0044, h0045]
    · linarith only [h0028, h0029, h0044, h0045]
    · norm_num
  have h0061 : Y 7 ≤ 901 := by
    linarith only [h0060, h0047]
  have h0062 : 299 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0030]
    · linarith only [h0012, h0049, h0028, h0029]
    · linarith only [h0012, h0049, h0028, h0029]
    · norm_num
  have h0063 : 599 ≤ Y 7 := by
    linarith only [h0062, h0014]
  have h0066 : 369 < (Y 1 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 1 - X 0)) (b := 451) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0052]
    · linarith only [h0000, h0001, h0004, h0056]
    · linarith only [h0000, h0001, h0004, h0056]
    · norm_num
  exact ⟨h0051, h0052, h0056, h0057, h0059, h0061, h0063, h0066⟩

private theorem cut_213111113ll_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 200)
    (h0002 : 0 ≤ Y 0)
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
    (h0024 : 500 ≤ X 6)
    (h0025 : X 6 ≤ 1000)
    (h0026 : 500 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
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
    (h0051 : Y 2 ≤ 130)
    (h0052 : 370 ≤ Y 1)
    (h0056 : X 1 ≤ 451)
    (h0057 : 599 ≤ X 2)
    (h0061 : Y 7 ≤ 901)
    (h0063 : 599 ≤ Y 7)
    (h0066 : 369 < (Y 1 - Y 0))
    : Y 0 ≤ 131 ∧ X 0 ≤ 152 ∧ 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0) ∧ 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1) ∧ 374300 ≤ 749 * (X 6 - X 1) + 630 * (Y 6 - Y 1) ∧ 550250 ≤ 751 * (X 3 - X 2) + 670 * (Y 3 - Y 2) ∧ 490000 ≤ 700 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) ∧ 340000 ≤ (-600 : ℝ) * (X 6 - X 3) + 700 * (Y 6 - Y 3) ∧ 349499 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3) ∧ 299499 ≤ 300 * (X 11 - X 7) + 700 * (Y 11 - Y 7) ∧ 440000 ≤ 600 * (X 11 - X 10) + (-600 : ℝ) * (Y 11 - Y 10) ∧ 408 ≤ Y 1 := by
  have h0067 : Y 0 ≤ 131 := by
    linarith only [h0066, h0007]
  have h0068 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0067, h0052, h0007]
    · linarith only [h0002, h0067, h0052, h0007]
    · norm_num
  have h0069 : X 0 ≤ 152 := by
    linarith only [h0068, h0056]
  have h0072 : 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 239) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0052, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0052, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0052, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0052, h0007])
    linarith only [step]
  have h0083 : 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-240 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0056, h0052, h0007, h0057, h0048, h0010, h0051])
      (by linarith only [h0004, h0056, h0052, h0007, h0057, h0048, h0010, h0051])
      (by linarith only [h0004, h0056, h0052, h0007, h0057, h0048, h0010, h0051])
      (by linarith only [h0004, h0056, h0052, h0007, h0057, h0048, h0010, h0051])
    linarith only [step]
  have h0087 : 374300 ≤ 749 * (X 6 - X 1) + 630 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 0) (d := 630)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0056, h0052, h0007, h0024, h0025, h0026, h0027])
      (by linarith only [h0004, h0056, h0052, h0007, h0024, h0025, h0026, h0027])
      (by linarith only [h0004, h0056, h0052, h0007, h0024, h0025, h0026, h0027])
      (by linarith only [h0004, h0056, h0052, h0007, h0024, h0025, h0026, h0027])
    linarith only [step]
  have h0093 : 550250 ≤ 751 * (X 3 - X 2) + 670 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 170) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0057, h0048, h0010, h0051, h0012, h0049, h0014, h0015])
      (by linarith only [h0057, h0048, h0010, h0051, h0012, h0049, h0014, h0015])
      (by linarith only [h0057, h0048, h0010, h0051, h0012, h0049, h0014, h0015])
      (by linarith only [h0057, h0048, h0010, h0051, h0012, h0049, h0014, h0015])
    linarith only [step]
  have h0102 : 490000 ≤ 700 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0104 : 340000 ≤ (-600 : ℝ) * (X 6 - X 3) + 700 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 0) (d := 700)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0014, h0015, h0024, h0025, h0026, h0027])
      (by linarith only [h0012, h0049, h0014, h0015, h0024, h0025, h0026, h0027])
      (by linarith only [h0012, h0049, h0014, h0015, h0024, h0025, h0026, h0027])
      (by linarith only [h0012, h0049, h0014, h0015, h0024, h0025, h0026, h0027])
    linarith only [step]
  have h0105 : 349499 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 500) (c := 99) (d := 601)
      (dp 3 7 (by decide))
      (by linarith only [h0012, h0049, h0014, h0015, h0028, h0029, h0063, h0061])
      (by linarith only [h0012, h0049, h0014, h0015, h0028, h0029, h0063, h0061])
      (by linarith only [h0012, h0049, h0014, h0015, h0028, h0029, h0063, h0061])
      (by linarith only [h0012, h0049, h0014, h0015, h0028, h0029, h0063, h0061])
    linarith only [step]
  have h0131 : 299499 ≤ 300 * (X 11 - X 7) + 700 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-200 : ℝ)) (b := 500) (c := 99) (d := 601)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0029, h0063, h0061, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0029, h0063, h0061, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0029, h0063, h0061, h0044, h0045, h0046, h0047])
      (by linarith only [h0028, h0029, h0063, h0061, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0137 : 440000 ≤ 600 * (X 11 - X 10) + (-600 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0138 : 408 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0072, h0083]
  exact ⟨h0067, h0069, h0072, h0083, h0087, h0093, h0102, h0104, h0105, h0131, h0137, h0138⟩

private theorem cut_213111113ll_03 (X Y : Fin 12 → ℝ)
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
    (h0024 : 500 ≤ X 6)
    (h0025 : X 6 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0056 : X 1 ≤ 451)
    (h0057 : 599 ≤ X 2)
    (h0061 : Y 7 ≤ 901)
    (h0063 : 599 ≤ Y 7)
    (h0067 : Y 0 ≤ 131)
    (h0069 : X 0 ≤ 152)
    (h0072 : 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0))
    (h0083 : 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1))
    (h0087 : 374300 ≤ 749 * (X 6 - X 1) + 630 * (Y 6 - Y 1))
    (h0093 : 550250 ≤ 751 * (X 3 - X 2) + 670 * (Y 3 - Y 2))
    (h0102 : 490000 ≤ 700 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3))
    (h0104 : 340000 ≤ (-600 : ℝ) * (X 6 - X 3) + 700 * (Y 6 - Y 3))
    (h0105 : 349499 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3))
    (h0131 : 299499 ≤ 300 * (X 11 - X 7) + 700 * (Y 11 - Y 7))
    (h0137 : 440000 ≤ 600 * (X 11 - X 10) + (-600 : ℝ) * (Y 11 - Y 10))
    (h0138 : 408 ≤ Y 1)
    : 1307 ≤ X 11 ∧ 602 ≤ Y 7 ∧ 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0) ∧ 551100 ≤ 598 * (X 2 - X 1) + (-789 : ℝ) * (Y 2 - Y 1) ∧ 389100 ≤ 749 * (X 6 - X 1) + 617 * (Y 6 - Y 1) ∧ 557250 ≤ 751 * (X 3 - X 2) + 684 * (Y 3 - Y 2) ∧ 491500 ≤ 700 * (X 4 - X 3) + (-603 : ℝ) * (Y 4 - Y 3) ∧ 357425 ≤ (-600 : ℝ) * (X 6 - X 3) + 722 * (Y 6 - Y 3) ∧ 350996 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3) := by
  have h0139 : Y 2 ≤ 119 := by
    linarith only [h0004, h0007, h0049, h0015, h0083, h0093]
  have h0140 : 303 ≤ Y 3 := by
    linarith only [h0057, h0010, h0017, h0018, h0093, h0102]
  have h0142 : 525 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0072, h0083, h0087, h0093, h0102, h0104]
  have h0143 : 1307 ≤ X 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0063, h0040, h0043, h0093, h0102, h0105, h0131, h0137]
  have h0150 : 299 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0063]
    · linarith only [h0012, h0049, h0028, h0029]
    · linarith only [h0012, h0049, h0028, h0029]
    · norm_num
  have h0151 : 602 ≤ Y 7 := by
    linarith only [h0150, h0140]
  have h0152 : 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 277) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0138, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0138, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0138, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0138, h0007])
    linarith only [step]
  have h0163 : 551100 ≤ 598 * (X 2 - X 1) + (-789 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-289 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0056, h0138, h0007, h0057, h0048, h0010, h0139])
      (by linarith only [h0004, h0056, h0138, h0007, h0057, h0048, h0010, h0139])
      (by linarith only [h0004, h0056, h0138, h0007, h0057, h0048, h0010, h0139])
      (by linarith only [h0004, h0056, h0138, h0007, h0057, h0048, h0010, h0139])
    linarith only [step]
  have h0167 : 389100 ≤ 749 * (X 6 - X 1) + 617 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 25) (d := 592)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0056, h0138, h0007, h0024, h0025, h0142, h0027])
      (by linarith only [h0004, h0056, h0138, h0007, h0024, h0025, h0142, h0027])
      (by linarith only [h0004, h0056, h0138, h0007, h0024, h0025, h0142, h0027])
      (by linarith only [h0004, h0056, h0138, h0007, h0024, h0025, h0142, h0027])
    linarith only [step]
  have h0173 : 557250 ≤ 751 * (X 3 - X 2) + 684 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 184) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0057, h0048, h0010, h0139, h0012, h0049, h0140, h0015])
      (by linarith only [h0057, h0048, h0010, h0139, h0012, h0049, h0140, h0015])
      (by linarith only [h0057, h0048, h0010, h0139, h0012, h0049, h0140, h0015])
      (by linarith only [h0057, h0048, h0010, h0139, h0012, h0049, h0140, h0015])
    linarith only [step]
  have h0182 : 491500 ≤ 700 * (X 4 - X 3) + (-603 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-103 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0140, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0140, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0140, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0140, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0184 : 357425 ≤ (-600 : ℝ) * (X 6 - X 3) + 722 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 25) (d := 697)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0140, h0015, h0024, h0025, h0142, h0027])
      (by linarith only [h0012, h0049, h0140, h0015, h0024, h0025, h0142, h0027])
      (by linarith only [h0012, h0049, h0140, h0015, h0024, h0025, h0142, h0027])
      (by linarith only [h0012, h0049, h0140, h0015, h0024, h0025, h0142, h0027])
    linarith only [step]
  have h0185 : 350996 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 500) (c := 102) (d := 598)
      (dp 3 7 (by decide))
      (by linarith only [h0012, h0049, h0140, h0015, h0028, h0029, h0151, h0061])
      (by linarith only [h0012, h0049, h0140, h0015, h0028, h0029, h0151, h0061])
      (by linarith only [h0012, h0049, h0140, h0015, h0028, h0029, h0151, h0061])
      (by linarith only [h0012, h0049, h0140, h0015, h0028, h0029, h0151, h0061])
    linarith only [step]
  exact ⟨h0143, h0151, h0152, h0163, h0167, h0173, h0182, h0184, h0185⟩

private theorem cut_213111113ll_04 (X Y : Fin 12 → ℝ)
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
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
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
    (h0057 : 599 ≤ X 2)
    (h0059 : X 9 ≤ 901)
    (h0061 : Y 7 ≤ 901)
    (h0143 : 1307 ≤ X 11)
    (h0151 : 602 ≤ Y 7)
    (h0152 : 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0))
    (h0163 : 551100 ≤ 598 * (X 2 - X 1) + (-789 : ℝ) * (Y 2 - Y 1))
    (h0167 : 389100 ≤ 749 * (X 6 - X 1) + 617 * (Y 6 - Y 1))
    (h0173 : 557250 ≤ 751 * (X 3 - X 2) + 684 * (Y 3 - Y 2))
    (h0182 : 491500 ≤ 700 * (X 4 - X 3) + (-603 : ℝ) * (Y 4 - Y 3))
    (h0184 : 357425 ≤ (-600 : ℝ) * (X 6 - X 3) + 722 * (Y 6 - Y 3))
    (h0185 : 350996 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3))
    : 413 ≤ Y 1 ∧ Y 2 ≤ 110 ∧ 306 ≤ Y 3 ∧ 547 ≤ Y 6 ∧ 1317 ≤ X 11 ∧ 1002 ≤ Y 11 ∧ X 10 ≤ 1197 ∧ X 9 ≤ 898 ∧ 299 < (Y 7 - Y 3) := by
  have h0211 : 302702 ≤ 307 * (X 11 - X 7) + 697 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-193 : ℝ)) (b := 500) (c := 99) (d := 598)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0029, h0151, h0061, h0143, h0045, h0046, h0047])
      (by linarith only [h0028, h0029, h0151, h0061, h0143, h0045, h0046, h0047])
      (by linarith only [h0028, h0029, h0151, h0061, h0143, h0045, h0046, h0047])
      (by linarith only [h0028, h0029, h0151, h0061, h0143, h0045, h0046, h0047])
    linarith only [step]
  have h0217 : 443500 ≤ 607 * (X 11 - X 10) + (-600 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 107) (b := 500) (c := (-500 : ℝ)) (d := (-100 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0143, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0143, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0143, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0143, h0045, h0046, h0047])
    linarith only [step]
  have h0218 : 413 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0152, h0163]
  have h0219 : Y 2 ≤ 110 := by
    linarith only [h0004, h0007, h0049, h0029, h0045, h0047, h0163, h0173, h0185, h0211]
  have h0220 : 306 ≤ Y 3 := by
    linarith only [h0057, h0010, h0017, h0018, h0173, h0182]
  have h0222 : 547 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0152, h0163, h0167, h0173, h0182, h0184]
  have h0223 : 1317 ≤ X 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0151, h0040, h0043, h0173, h0182, h0185, h0211, h0217]
  have h0224 : 1002 ≤ Y 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0151, h0045, h0173, h0182, h0185, h0211]
  have h0227 : 303 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 498) (dp 10 11 (by decide))
    · linarith only [h0041, h0223]
    · linarith only [h0042, h0043, h0224, h0047]
    · linarith only [h0042, h0043, h0224, h0047]
    · norm_num
  have h0228 : X 10 ≤ 1197 := by
    linarith only [h0227, h0045]
  have h0229 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0059, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0230 : X 9 ≤ 898 := by
    linarith only [h0229, h0228]
  have h0231 : 299 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0151]
    · linarith only [h0012, h0049, h0028, h0029]
    · linarith only [h0012, h0049, h0028, h0029]
    · norm_num
  exact ⟨h0218, h0219, h0220, h0222, h0223, h0224, h0228, h0230, h0231⟩

private theorem cut_213111113ll_05 (X Y : Fin 12 → ℝ)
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
    (h0024 : 500 ≤ X 6)
    (h0025 : X 6 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0056 : X 1 ≤ 451)
    (h0057 : 599 ≤ X 2)
    (h0061 : Y 7 ≤ 901)
    (h0067 : Y 0 ≤ 131)
    (h0069 : X 0 ≤ 152)
    (h0218 : 413 ≤ Y 1)
    (h0219 : Y 2 ≤ 110)
    (h0220 : 306 ≤ Y 3)
    (h0222 : 547 ≤ Y 6)
    (h0223 : 1317 ≤ X 11)
    (h0224 : 1002 ≤ Y 11)
    (h0228 : X 10 ≤ 1197)
    (h0231 : 299 < (Y 7 - Y 3))
    : 605 ≤ Y 7 ∧ 1301 ≤ Y 10 ∧ 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1) ∧ 401889 ≤ 749 * (X 6 - X 1) + 634 * (Y 6 - Y 1) ∧ 563250 ≤ 751 * (X 3 - X 2) + 696 * (Y 3 - Y 2) ∧ 493000 ≤ 700 * (X 4 - X 3) + (-606 : ℝ) * (Y 4 - Y 3) ∧ 372618 ≤ (-600 : ℝ) * (X 6 - X 3) + 741 * (Y 6 - Y 3) ∧ 352475 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3) ∧ 308595 ≤ 317 * (X 11 - X 7) + 696 * (Y 11 - Y 7) ∧ 450298 ≤ 620 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10) ∧ 414 ≤ Y 1 := by
  have h0232 : 605 ≤ Y 7 := by
    linarith only [h0231, h0220]
  have h0233 : 299 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 500) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0042]
    · linarith only [h0223, h0045, h0040, h0228]
    · linarith only [h0223, h0045, h0040, h0228]
    · norm_num
  have h0234 : 1301 ≤ Y 10 := by
    linarith only [h0233, h0224]
  have h0239 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0218, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0218, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0218, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0218, h0007])
    linarith only [step]
  have h0250 : 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-303 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0056, h0218, h0007, h0057, h0048, h0010, h0219])
      (by linarith only [h0004, h0056, h0218, h0007, h0057, h0048, h0010, h0219])
      (by linarith only [h0004, h0056, h0218, h0007, h0057, h0048, h0010, h0219])
      (by linarith only [h0004, h0056, h0218, h0007, h0057, h0048, h0010, h0219])
    linarith only [step]
  have h0254 : 401889 ≤ 749 * (X 6 - X 1) + 634 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 47) (d := 587)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0056, h0218, h0007, h0024, h0025, h0222, h0027])
      (by linarith only [h0004, h0056, h0218, h0007, h0024, h0025, h0222, h0027])
      (by linarith only [h0004, h0056, h0218, h0007, h0024, h0025, h0222, h0027])
      (by linarith only [h0004, h0056, h0218, h0007, h0024, h0025, h0222, h0027])
    linarith only [step]
  have h0260 : 563250 ≤ 751 * (X 3 - X 2) + 696 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 196) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0057, h0048, h0010, h0219, h0012, h0049, h0220, h0015])
      (by linarith only [h0057, h0048, h0010, h0219, h0012, h0049, h0220, h0015])
      (by linarith only [h0057, h0048, h0010, h0219, h0012, h0049, h0220, h0015])
      (by linarith only [h0057, h0048, h0010, h0219, h0012, h0049, h0220, h0015])
    linarith only [step]
  have h0269 : 493000 ≤ 700 * (X 4 - X 3) + (-606 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-106 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0220, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0220, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0220, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0220, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0271 : 372618 ≤ (-600 : ℝ) * (X 6 - X 3) + 741 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 47) (d := 694)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0220, h0015, h0024, h0025, h0222, h0027])
      (by linarith only [h0012, h0049, h0220, h0015, h0024, h0025, h0222, h0027])
      (by linarith only [h0012, h0049, h0220, h0015, h0024, h0025, h0222, h0027])
      (by linarith only [h0012, h0049, h0220, h0015, h0024, h0025, h0222, h0027])
    linarith only [step]
  have h0272 : 352475 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 500) (c := 105) (d := 595)
      (dp 3 7 (by decide))
      (by linarith only [h0012, h0049, h0220, h0015, h0028, h0029, h0232, h0061])
      (by linarith only [h0012, h0049, h0220, h0015, h0028, h0029, h0232, h0061])
      (by linarith only [h0012, h0049, h0220, h0015, h0028, h0029, h0232, h0061])
      (by linarith only [h0012, h0049, h0220, h0015, h0028, h0029, h0232, h0061])
    linarith only [step]
  have h0298 : 308595 ≤ 317 * (X 11 - X 7) + 696 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-183 : ℝ)) (b := 500) (c := 101) (d := 595)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0029, h0232, h0061, h0223, h0045, h0224, h0047])
      (by linarith only [h0028, h0029, h0232, h0061, h0223, h0045, h0224, h0047])
      (by linarith only [h0028, h0029, h0232, h0061, h0223, h0045, h0224, h0047])
      (by linarith only [h0028, h0029, h0232, h0061, h0223, h0045, h0224, h0047])
    linarith only [step]
  have h0304 : 450298 ≤ 620 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 120) (b := 500) (c := (-498 : ℝ)) (d := (-101 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0228, h0234, h0043, h0223, h0045, h0224, h0047])
      (by linarith only [h0040, h0228, h0234, h0043, h0223, h0045, h0224, h0047])
      (by linarith only [h0040, h0228, h0234, h0043, h0223, h0045, h0224, h0047])
      (by linarith only [h0040, h0228, h0234, h0043, h0223, h0045, h0224, h0047])
    linarith only [step]
  have h0305 : 414 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0239, h0250]
  exact ⟨h0232, h0234, h0239, h0250, h0254, h0260, h0269, h0271, h0272, h0298, h0304, h0305⟩

private theorem cut_213111113ll_06 (X Y : Fin 12 → ℝ)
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
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0049 : X 3 ≤ 1100)
    (h0057 : 599 ≤ X 2)
    (h0228 : X 10 ≤ 1197)
    (h0230 : X 9 ≤ 898)
    (h0232 : 605 ≤ Y 7)
    (h0234 : 1301 ≤ Y 10)
    (h0239 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0250 : 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1))
    (h0254 : 401889 ≤ 749 * (X 6 - X 1) + 634 * (Y 6 - Y 1))
    (h0260 : 563250 ≤ 751 * (X 3 - X 2) + 696 * (Y 3 - Y 2))
    (h0269 : 493000 ≤ 700 * (X 4 - X 3) + (-606 : ℝ) * (Y 4 - Y 3))
    (h0271 : 372618 ≤ (-600 : ℝ) * (X 6 - X 3) + 741 * (Y 6 - Y 3))
    (h0272 : 352475 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3))
    (h0298 : 308595 ≤ 317 * (X 11 - X 7) + 696 * (Y 11 - Y 7))
    (h0304 : 450298 ≤ 620 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10))
    : Y 2 ≤ 104 ∧ 308 ≤ Y 3 ∧ 564 ≤ Y 6 ∧ 1331 ≤ X 11 ∧ 1014 ≤ Y 11 ∧ X 10 ≤ 1178 ∧ X 9 ≤ 879 ∧ 1313 ≤ Y 10 ∧ 607 ≤ Y 7 := by
  have h0306 : Y 2 ≤ 104 := by
    linarith only [h0004, h0007, h0049, h0029, h0045, h0047, h0250, h0260, h0272, h0298]
  have h0307 : 308 ≤ Y 3 := by
    linarith only [h0057, h0010, h0017, h0018, h0260, h0269]
  have h0309 : 564 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0239, h0250, h0254, h0260, h0269, h0271]
  have h0310 : 1331 ≤ X 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0232, h0040, h0043, h0260, h0269, h0272, h0298, h0304]
  have h0311 : 1014 ≤ Y 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0232, h0045, h0260, h0269, h0272, h0298]
  have h0312 : 322 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 486) (dp 10 11 (by decide))
    · linarith only [h0228, h0310]
    · linarith only [h0234, h0043, h0311, h0047]
    · linarith only [h0234, h0043, h0311, h0047]
    · norm_num
  have h0313 : X 10 ≤ 1178 := by
    linarith only [h0312, h0045]
  have h0314 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0230, h0040]
    · linarith only [h0038, h0039, h0234, h0043]
    · linarith only [h0038, h0039, h0234, h0043]
    · norm_num
  have h0315 : X 9 ≤ 879 := by
    linarith only [h0314, h0313]
  have h0316 : 299 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 500) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0234]
    · linarith only [h0310, h0045, h0040, h0313]
    · linarith only [h0310, h0045, h0040, h0313]
    · norm_num
  have h0317 : 1313 ≤ Y 10 := by
    linarith only [h0316, h0311]
  have h0320 : 299 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0232]
    · linarith only [h0012, h0049, h0028, h0029]
    · linarith only [h0012, h0049, h0028, h0029]
    · norm_num
  have h0321 : 607 ≤ Y 7 := by
    linarith only [h0320, h0307]
  exact ⟨h0306, h0307, h0309, h0310, h0311, h0313, h0315, h0317, h0321⟩

private theorem cut_213111113ll_07 (X Y : Fin 12 → ℝ)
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
    (h0024 : 500 ≤ X 6)
    (h0025 : X 6 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0056 : X 1 ≤ 451)
    (h0057 : 599 ≤ X 2)
    (h0061 : Y 7 ≤ 901)
    (h0067 : Y 0 ≤ 131)
    (h0069 : X 0 ≤ 152)
    (h0305 : 414 ≤ Y 1)
    (h0306 : Y 2 ≤ 104)
    (h0307 : 308 ≤ Y 3)
    (h0309 : 564 ≤ Y 6)
    (h0310 : 1331 ≤ X 11)
    (h0311 : 1014 ≤ Y 11)
    (h0313 : X 10 ≤ 1178)
    (h0317 : 1313 ≤ Y 10)
    (h0321 : 607 ≤ Y 7)
    : 567250 ≤ 751 * (X 3 - X 2) + 704 * (Y 3 - Y 2) ∧ 494000 ≤ 700 * (X 4 - X 3) + (-608 : ℝ) * (Y 4 - Y 3) ∧ 353451 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3) ∧ 322509 ≤ 331 * (X 11 - X 7) + 706 * (Y 11 - Y 7) ∧ Y 2 ≤ 97 ∧ 310 ≤ Y 3 ∧ 576 ≤ Y 6 ∧ 1353 ≤ X 11 := by
  have h0322 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 283) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0305, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0305, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0305, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0305, h0007])
    linarith only [step]
  have h0333 : 561600 ≤ 598 * (X 2 - X 1) + (-810 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-310 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0056, h0305, h0007, h0057, h0048, h0010, h0306])
      (by linarith only [h0004, h0056, h0305, h0007, h0057, h0048, h0010, h0306])
      (by linarith only [h0004, h0056, h0305, h0007, h0057, h0048, h0010, h0306])
      (by linarith only [h0004, h0056, h0305, h0007, h0057, h0048, h0010, h0306])
    linarith only [step]
  have h0337 : 411804 ≤ 749 * (X 6 - X 1) + 650 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 64) (d := 586)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0056, h0305, h0007, h0024, h0025, h0309, h0027])
      (by linarith only [h0004, h0056, h0305, h0007, h0024, h0025, h0309, h0027])
      (by linarith only [h0004, h0056, h0305, h0007, h0024, h0025, h0309, h0027])
      (by linarith only [h0004, h0056, h0305, h0007, h0024, h0025, h0309, h0027])
    linarith only [step]
  have h0343 : 567250 ≤ 751 * (X 3 - X 2) + 704 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 204) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0057, h0048, h0010, h0306, h0012, h0049, h0307, h0015])
      (by linarith only [h0057, h0048, h0010, h0306, h0012, h0049, h0307, h0015])
      (by linarith only [h0057, h0048, h0010, h0306, h0012, h0049, h0307, h0015])
      (by linarith only [h0057, h0048, h0010, h0306, h0012, h0049, h0307, h0015])
    linarith only [step]
  have h0352 : 494000 ≤ 700 * (X 4 - X 3) + (-608 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-108 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0307, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0307, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0307, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0307, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0354 : 384288 ≤ (-600 : ℝ) * (X 6 - X 3) + 756 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 64) (d := 692)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0307, h0015, h0024, h0025, h0309, h0027])
      (by linarith only [h0012, h0049, h0307, h0015, h0024, h0025, h0309, h0027])
      (by linarith only [h0012, h0049, h0307, h0015, h0024, h0025, h0309, h0027])
      (by linarith only [h0012, h0049, h0307, h0015, h0024, h0025, h0309, h0027])
    linarith only [step]
  have h0355 : 353451 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 500) (c := 107) (d := 593)
      (dp 3 7 (by decide))
      (by linarith only [h0012, h0049, h0307, h0015, h0028, h0029, h0321, h0061])
      (by linarith only [h0012, h0049, h0307, h0015, h0028, h0029, h0321, h0061])
      (by linarith only [h0012, h0049, h0307, h0015, h0028, h0029, h0321, h0061])
      (by linarith only [h0012, h0049, h0307, h0015, h0028, h0029, h0321, h0061])
    linarith only [step]
  have h0381 : 322509 ≤ 331 * (X 11 - X 7) + 706 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-169 : ℝ)) (b := 500) (c := 113) (d := 593)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0029, h0321, h0061, h0310, h0045, h0311, h0047])
      (by linarith only [h0028, h0029, h0321, h0061, h0310, h0045, h0311, h0047])
      (by linarith only [h0028, h0029, h0321, h0061, h0310, h0045, h0311, h0047])
      (by linarith only [h0028, h0029, h0321, h0061, h0310, h0045, h0311, h0047])
    linarith only [step]
  have h0387 : 471418 ≤ 653 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 153) (b := 500) (c := (-486 : ℝ)) (d := (-113 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0313, h0317, h0043, h0310, h0045, h0311, h0047])
      (by linarith only [h0040, h0313, h0317, h0043, h0310, h0045, h0311, h0047])
      (by linarith only [h0040, h0313, h0317, h0043, h0310, h0045, h0311, h0047])
      (by linarith only [h0040, h0313, h0317, h0043, h0310, h0045, h0311, h0047])
    linarith only [step]
  have h0388 : Y 2 ≤ 97 := by
    linarith only [h0004, h0007, h0049, h0029, h0045, h0047, h0333, h0343, h0355, h0381]
  have h0389 : 310 ≤ Y 3 := by
    linarith only [h0057, h0010, h0017, h0018, h0343, h0352]
  have h0391 : 576 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0322, h0333, h0337, h0343, h0352, h0354]
  have h0392 : 1353 ≤ X 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0321, h0040, h0043, h0343, h0352, h0355, h0381, h0387]
  exact ⟨h0343, h0352, h0355, h0381, h0388, h0389, h0391, h0392⟩

private theorem cut_213111113ll_08 (X Y : Fin 12 → ℝ)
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
    (h0024 : 500 ≤ X 6)
    (h0025 : X 6 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0056 : X 1 ≤ 451)
    (h0057 : 599 ≤ X 2)
    (h0067 : Y 0 ≤ 131)
    (h0069 : X 0 ≤ 152)
    (h0305 : 414 ≤ Y 1)
    (h0313 : X 10 ≤ 1178)
    (h0315 : X 9 ≤ 879)
    (h0317 : 1313 ≤ Y 10)
    (h0321 : 607 ≤ Y 7)
    (h0343 : 567250 ≤ 751 * (X 3 - X 2) + 704 * (Y 3 - Y 2))
    (h0352 : 494000 ≤ 700 * (X 4 - X 3) + (-608 : ℝ) * (Y 4 - Y 3))
    (h0355 : 353451 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3))
    (h0381 : 322509 ≤ 331 * (X 11 - X 7) + 706 * (Y 11 - Y 7))
    (h0388 : Y 2 ≤ 97)
    (h0389 : 310 ≤ Y 3)
    (h0391 : 576 ≤ Y 6)
    (h0392 : 1353 ≤ X 11)
    : 1029 ≤ Y 11 ∧ X 10 ≤ 1157 ∧ X 9 ≤ 858 ∧ 1328 ≤ Y 10 ∧ 609 ≤ Y 7 ∧ 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) ∧ 565100 ≤ 598 * (X 2 - X 1) + (-817 : ℝ) * (Y 2 - Y 1) ∧ 418836 ≤ 749 * (X 6 - X 1) + 662 * (Y 6 - Y 1) ∧ 571750 ≤ 751 * (X 3 - X 2) + 713 * (Y 3 - Y 2) := by
  have h0393 : 1029 ≤ Y 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0321, h0045, h0343, h0352, h0355, h0381]
  have h0394 : 343 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 471) (dp 10 11 (by decide))
    · linarith only [h0313, h0392]
    · linarith only [h0317, h0043, h0393, h0047]
    · linarith only [h0317, h0043, h0393, h0047]
    · norm_num
  have h0395 : X 10 ≤ 1157 := by
    linarith only [h0394, h0045]
  have h0396 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0315, h0040]
    · linarith only [h0038, h0039, h0317, h0043]
    · linarith only [h0038, h0039, h0317, h0043]
    · norm_num
  have h0397 : X 9 ≤ 858 := by
    linarith only [h0396, h0395]
  have h0398 : 299 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 500) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0317]
    · linarith only [h0392, h0045, h0040, h0395]
    · linarith only [h0392, h0045, h0040, h0395]
    · norm_num
  have h0399 : 1328 ≤ Y 10 := by
    linarith only [h0398, h0393]
  have h0400 : 299 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0321]
    · linarith only [h0012, h0049, h0028, h0029]
    · linarith only [h0012, h0049, h0028, h0029]
    · norm_num
  have h0401 : 609 ≤ Y 7 := by
    linarith only [h0400, h0389]
  have h0404 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 283) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0305, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0305, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0305, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0305, h0007])
    linarith only [step]
  have h0415 : 565100 ≤ 598 * (X 2 - X 1) + (-817 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-317 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0056, h0305, h0007, h0057, h0048, h0010, h0388])
      (by linarith only [h0004, h0056, h0305, h0007, h0057, h0048, h0010, h0388])
      (by linarith only [h0004, h0056, h0305, h0007, h0057, h0048, h0010, h0388])
      (by linarith only [h0004, h0056, h0305, h0007, h0057, h0048, h0010, h0388])
    linarith only [step]
  have h0419 : 418836 ≤ 749 * (X 6 - X 1) + 662 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 76) (d := 586)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0056, h0305, h0007, h0024, h0025, h0391, h0027])
      (by linarith only [h0004, h0056, h0305, h0007, h0024, h0025, h0391, h0027])
      (by linarith only [h0004, h0056, h0305, h0007, h0024, h0025, h0391, h0027])
      (by linarith only [h0004, h0056, h0305, h0007, h0024, h0025, h0391, h0027])
    linarith only [step]
  have h0425 : 571750 ≤ 751 * (X 3 - X 2) + 713 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 213) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0057, h0048, h0010, h0388, h0012, h0049, h0389, h0015])
      (by linarith only [h0057, h0048, h0010, h0388, h0012, h0049, h0389, h0015])
      (by linarith only [h0057, h0048, h0010, h0388, h0012, h0049, h0389, h0015])
      (by linarith only [h0057, h0048, h0010, h0388, h0012, h0049, h0389, h0015])
    linarith only [step]
  exact ⟨h0393, h0395, h0397, h0399, h0401, h0404, h0415, h0419, h0425⟩

private theorem cut_213111113ll_09 (X Y : Fin 12 → ℝ)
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
    (h0024 : 500 ≤ X 6)
    (h0025 : X 6 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0057 : 599 ≤ X 2)
    (h0061 : Y 7 ≤ 901)
    (h0389 : 310 ≤ Y 3)
    (h0391 : 576 ≤ Y 6)
    (h0392 : 1353 ≤ X 11)
    (h0393 : 1029 ≤ Y 11)
    (h0395 : X 10 ≤ 1157)
    (h0399 : 1328 ≤ Y 10)
    (h0401 : 609 ≤ Y 7)
    (h0404 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0))
    (h0415 : 565100 ≤ 598 * (X 2 - X 1) + (-817 : ℝ) * (Y 2 - Y 1))
    (h0419 : 418836 ≤ 749 * (X 6 - X 1) + 662 * (Y 6 - Y 1))
    (h0425 : 571750 ≤ 751 * (X 3 - X 2) + 713 * (Y 3 - Y 2))
    : 415 ≤ Y 1 ∧ Y 2 ≤ 87 ∧ 311 ≤ Y 3 ∧ 584 ≤ Y 6 ∧ 1379 ≤ X 11 ∧ 1050 ≤ Y 11 ∧ X 10 ≤ 1130 := by
  have h0434 : 495000 ≤ 700 * (X 4 - X 3) + (-610 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-110 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0389, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0389, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0389, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0389, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0436 : 392440 ≤ (-600 : ℝ) * (X 6 - X 3) + 766 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 76) (d := 690)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0389, h0015, h0024, h0025, h0391, h0027])
      (by linarith only [h0012, h0049, h0389, h0015, h0024, h0025, h0391, h0027])
      (by linarith only [h0012, h0049, h0389, h0015, h0024, h0025, h0391, h0027])
      (by linarith only [h0012, h0049, h0389, h0015, h0024, h0025, h0391, h0027])
    linarith only [step]
  have h0437 : 354419 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 500) (c := 109) (d := 591)
      (dp 3 7 (by decide))
      (by linarith only [h0012, h0049, h0389, h0015, h0028, h0029, h0401, h0061])
      (by linarith only [h0012, h0049, h0389, h0015, h0028, h0029, h0401, h0061])
      (by linarith only [h0012, h0049, h0389, h0015, h0028, h0029, h0401, h0061])
      (by linarith only [h0012, h0049, h0389, h0015, h0028, h0029, h0401, h0061])
    linarith only [step]
  have h0463 : 342148 ≤ 353 * (X 11 - X 7) + 719 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-147 : ℝ)) (b := 500) (c := 128) (d := 591)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0029, h0401, h0061, h0392, h0045, h0393, h0047])
      (by linarith only [h0028, h0029, h0401, h0061, h0392, h0045, h0393, h0047])
      (by linarith only [h0028, h0029, h0401, h0061, h0392, h0045, h0393, h0047])
      (by linarith only [h0028, h0029, h0401, h0061, h0392, h0045, h0393, h0047])
    linarith only [step]
  have h0469 : 498288 ≤ 696 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 196) (b := 500) (c := (-471 : ℝ)) (d := (-128 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0395, h0399, h0043, h0392, h0045, h0393, h0047])
      (by linarith only [h0040, h0395, h0399, h0043, h0392, h0045, h0393, h0047])
      (by linarith only [h0040, h0395, h0399, h0043, h0392, h0045, h0393, h0047])
      (by linarith only [h0040, h0395, h0399, h0043, h0392, h0045, h0393, h0047])
    linarith only [step]
  have h0470 : 415 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0404, h0415]
  have h0471 : Y 2 ≤ 87 := by
    linarith only [h0004, h0007, h0049, h0029, h0045, h0047, h0415, h0425, h0437, h0463]
  have h0472 : 311 ≤ Y 3 := by
    linarith only [h0057, h0010, h0017, h0018, h0425, h0434]
  have h0474 : 584 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0404, h0415, h0419, h0425, h0434, h0436]
  have h0475 : 1379 ≤ X 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0401, h0040, h0043, h0425, h0434, h0437, h0463, h0469]
  have h0476 : 1050 ≤ Y 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0401, h0045, h0425, h0434, h0437, h0463]
  have h0477 : 370 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 450) (dp 10 11 (by decide))
    · linarith only [h0395, h0475]
    · linarith only [h0399, h0043, h0476, h0047]
    · linarith only [h0399, h0043, h0476, h0047]
    · norm_num
  have h0478 : X 10 ≤ 1130 := by
    linarith only [h0477, h0045]
  exact ⟨h0470, h0471, h0472, h0474, h0475, h0476, h0478⟩

private theorem cut_213111113ll_10 (X Y : Fin 12 → ℝ)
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
    (h0024 : 500 ≤ X 6)
    (h0025 : X 6 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0056 : X 1 ≤ 451)
    (h0057 : 599 ≤ X 2)
    (h0061 : Y 7 ≤ 901)
    (h0067 : Y 0 ≤ 131)
    (h0069 : X 0 ≤ 152)
    (h0397 : X 9 ≤ 858)
    (h0399 : 1328 ≤ Y 10)
    (h0401 : 609 ≤ Y 7)
    (h0470 : 415 ≤ Y 1)
    (h0471 : Y 2 ≤ 87)
    (h0472 : 311 ≤ Y 3)
    (h0474 : 584 ≤ Y 6)
    (h0475 : 1379 ≤ X 11)
    (h0476 : 1050 ≤ Y 11)
    (h0478 : X 10 ≤ 1130)
    : X 9 ≤ 831 ∧ 1349 ≤ Y 10 ∧ 610 ≤ Y 7 ∧ 548748 ≤ 599 * (X 1 - X 0) + 784 * (Y 1 - Y 0) ∧ 570600 ≤ 598 * (X 2 - X 1) + (-828 : ℝ) * (Y 2 - Y 1) ∧ 423440 ≤ 749 * (X 6 - X 1) + 669 * (Y 6 - Y 1) ∧ 577250 ≤ 751 * (X 3 - X 2) + 724 * (Y 3 - Y 2) ∧ 495500 ≤ 700 * (X 4 - X 3) + (-611 : ℝ) * (Y 4 - Y 3) ∧ 397876 ≤ (-600 : ℝ) * (X 6 - X 3) + 773 * (Y 6 - Y 3) ∧ 354900 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3) := by
  have h0479 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0397, h0040]
    · linarith only [h0038, h0039, h0399, h0043]
    · linarith only [h0038, h0039, h0399, h0043]
    · norm_num
  have h0480 : X 9 ≤ 831 := by
    linarith only [h0479, h0478]
  have h0481 : 299 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 500) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0399]
    · linarith only [h0475, h0045, h0040, h0478]
    · linarith only [h0475, h0045, h0040, h0478]
    · norm_num
  have h0482 : 1349 ≤ Y 10 := by
    linarith only [h0481, h0476]
  have h0485 : 299 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0401]
    · linarith only [h0012, h0049, h0028, h0029]
    · linarith only [h0012, h0049, h0028, h0029]
    · norm_num
  have h0486 : 610 ≤ Y 7 := by
    linarith only [h0485, h0472]
  have h0487 : 548748 ≤ 599 * (X 1 - X 0) + 784 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 284) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0470, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0470, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0470, h0007])
      (by linarith only [h0000, h0069, h0002, h0067, h0004, h0056, h0470, h0007])
    linarith only [step]
  have h0498 : 570600 ≤ 598 * (X 2 - X 1) + (-828 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-328 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0056, h0470, h0007, h0057, h0048, h0010, h0471])
      (by linarith only [h0004, h0056, h0470, h0007, h0057, h0048, h0010, h0471])
      (by linarith only [h0004, h0056, h0470, h0007, h0057, h0048, h0010, h0471])
      (by linarith only [h0004, h0056, h0470, h0007, h0057, h0048, h0010, h0471])
    linarith only [step]
  have h0502 : 423440 ≤ 749 * (X 6 - X 1) + 669 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 84) (d := 585)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0056, h0470, h0007, h0024, h0025, h0474, h0027])
      (by linarith only [h0004, h0056, h0470, h0007, h0024, h0025, h0474, h0027])
      (by linarith only [h0004, h0056, h0470, h0007, h0024, h0025, h0474, h0027])
      (by linarith only [h0004, h0056, h0470, h0007, h0024, h0025, h0474, h0027])
    linarith only [step]
  have h0508 : 577250 ≤ 751 * (X 3 - X 2) + 724 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 224) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0057, h0048, h0010, h0471, h0012, h0049, h0472, h0015])
      (by linarith only [h0057, h0048, h0010, h0471, h0012, h0049, h0472, h0015])
      (by linarith only [h0057, h0048, h0010, h0471, h0012, h0049, h0472, h0015])
      (by linarith only [h0057, h0048, h0010, h0471, h0012, h0049, h0472, h0015])
    linarith only [step]
  have h0517 : 495500 ≤ 700 * (X 4 - X 3) + (-611 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-111 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0472, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0472, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0472, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0472, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0519 : 397876 ≤ (-600 : ℝ) * (X 6 - X 3) + 773 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 84) (d := 689)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0472, h0015, h0024, h0025, h0474, h0027])
      (by linarith only [h0012, h0049, h0472, h0015, h0024, h0025, h0474, h0027])
      (by linarith only [h0012, h0049, h0472, h0015, h0024, h0025, h0474, h0027])
      (by linarith only [h0012, h0049, h0472, h0015, h0024, h0025, h0474, h0027])
    linarith only [step]
  have h0520 : 354900 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 500) (c := 110) (d := 590)
      (dp 3 7 (by decide))
      (by linarith only [h0012, h0049, h0472, h0015, h0028, h0029, h0486, h0061])
      (by linarith only [h0012, h0049, h0472, h0015, h0028, h0029, h0486, h0061])
      (by linarith only [h0012, h0049, h0472, h0015, h0028, h0029, h0486, h0061])
      (by linarith only [h0012, h0049, h0472, h0015, h0028, h0029, h0486, h0061])
    linarith only [step]
  exact ⟨h0480, h0482, h0486, h0487, h0498, h0502, h0508, h0517, h0519, h0520⟩

private theorem cut_213111113ll_11 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 200)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0049 : X 3 ≤ 1100)
    (h0057 : 599 ≤ X 2)
    (h0061 : Y 7 ≤ 901)
    (h0475 : 1379 ≤ X 11)
    (h0476 : 1050 ≤ Y 11)
    (h0478 : X 10 ≤ 1130)
    (h0482 : 1349 ≤ Y 10)
    (h0486 : 610 ≤ Y 7)
    (h0487 : 548748 ≤ 599 * (X 1 - X 0) + 784 * (Y 1 - Y 0))
    (h0498 : 570600 ≤ 598 * (X 2 - X 1) + (-828 : ℝ) * (Y 2 - Y 1))
    (h0502 : 423440 ≤ 749 * (X 6 - X 1) + 669 * (Y 6 - Y 1))
    (h0508 : 577250 ≤ 751 * (X 3 - X 2) + 724 * (Y 3 - Y 2))
    (h0517 : 495500 ≤ 700 * (X 4 - X 3) + (-611 : ℝ) * (Y 4 - Y 3))
    (h0519 : 397876 ≤ (-600 : ℝ) * (X 6 - X 3) + 773 * (Y 6 - Y 3))
    (h0520 : 354900 ≤ 400 * (X 7 - X 3) + 700 * (Y 7 - Y 3))
    : 419 ≤ Y 1 ∧ X 2 ≤ 741 ∧ Y 2 ≤ 77 ∧ 313 ≤ Y 3 ∧ Y 3 ≤ 482 ∧ 590 ≤ Y 6 ∧ 1406 ≤ X 11 ∧ 1073 ≤ Y 11 ∧ 1328 ≤ X 4 ∧ 397 < (X 11 - X 10) := by
  have h0546 : 367410 ≤ 379 * (X 11 - X 7) + 739 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-121 : ℝ)) (b := 500) (c := 149) (d := 590)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0029, h0486, h0061, h0475, h0045, h0476, h0047])
      (by linarith only [h0028, h0029, h0486, h0061, h0475, h0045, h0476, h0047])
      (by linarith only [h0028, h0029, h0486, h0061, h0475, h0045, h0476, h0047])
      (by linarith only [h0028, h0029, h0486, h0061, h0475, h0045, h0476, h0047])
    linarith only [step]
  have h0552 : 531550 ≤ 749 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 249) (b := 500) (c := (-450 : ℝ)) (d := (-149 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0478, h0482, h0043, h0475, h0045, h0476, h0047])
      (by linarith only [h0040, h0478, h0482, h0043, h0475, h0045, h0476, h0047])
      (by linarith only [h0040, h0478, h0482, h0043, h0475, h0045, h0476, h0047])
      (by linarith only [h0040, h0478, h0482, h0043, h0475, h0045, h0476, h0047])
    linarith only [step]
  have h0553 : 419 ≤ Y 1 := by
    linarith only [h0000, h0002, h0010, h0049, h0029, h0045, h0047, h0487, h0498, h0508, h0520, h0546]
  have h0554 : X 2 ≤ 741 := by
    linarith only [h0010, h0049, h0029, h0045, h0047, h0508, h0520, h0546]
  have h0555 : Y 2 ≤ 77 := by
    linarith only [h0004, h0007, h0049, h0029, h0045, h0047, h0498, h0508, h0520, h0546]
  have h0556 : 313 ≤ Y 3 := by
    linarith only [h0057, h0010, h0017, h0018, h0508, h0517]
  have h0557 : Y 3 ≤ 482 := by
    linarith only [h0012, h0029, h0045, h0047, h0520, h0546]
  have h0559 : 590 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0487, h0498, h0502, h0508, h0517, h0519]
  have h0560 : 1406 ≤ X 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0486, h0040, h0043, h0508, h0517, h0520, h0546, h0552]
  have h0561 : 1073 ≤ Y 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0486, h0045, h0508, h0517, h0520, h0546]
  have h0562 : 328 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 482) (dp 3 4 (by decide))
    · linarith only [h0049, h0016]
    · linarith only [h0556, h0557, h0018, h0019]
    · linarith only [h0556, h0557, h0018, h0019]
    · norm_num
  have h0563 : 1328 ≤ X 4 := by
    linarith only [h0562, h0012]
  have h0564 : 397 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 427) (dp 10 11 (by decide))
    · linarith only [h0478, h0560]
    · linarith only [h0482, h0043, h0561, h0047]
    · linarith only [h0482, h0043, h0561, h0047]
    · norm_num
  exact ⟨h0553, h0554, h0555, h0556, h0557, h0559, h0560, h0561, h0563, h0564⟩

private theorem cut_213111113ll_12 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 200)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0049 : X 3 ≤ 1100)
    (h0056 : X 1 ≤ 451)
    (h0057 : 599 ≤ X 2)
    (h0067 : Y 0 ≤ 131)
    (h0069 : X 0 ≤ 152)
    (h0480 : X 9 ≤ 831)
    (h0482 : 1349 ≤ Y 10)
    (h0553 : 419 ≤ Y 1)
    (h0554 : X 2 ≤ 741)
    (h0555 : Y 2 ≤ 77)
    (h0556 : 313 ≤ Y 3)
    (h0557 : Y 3 ≤ 482)
    (h0560 : 1406 ≤ X 11)
    (h0561 : 1073 ≤ Y 11)
    (h0563 : 1328 ≤ X 4)
    (h0564 : 397 < (X 11 - X 10))
    : X 10 ≤ 1103 ∧ X 9 ≤ 804 ∧ 1372 ≤ Y 10 ∧ Y 4 ≤ 183 ∧ X 1 ≤ 442 ∧ Y 0 ≤ 120 ∧ X 0 ≤ 143 := by
  have h0565 : X 10 ≤ 1103 := by
    linarith only [h0564, h0045]
  have h0566 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0480, h0040]
    · linarith only [h0038, h0039, h0482, h0043]
    · linarith only [h0038, h0039, h0482, h0043]
    · norm_num
  have h0567 : X 9 ≤ 804 := by
    linarith only [h0566, h0565]
  have h0568 : 299 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 500) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0482]
    · linarith only [h0560, h0045, h0040, h0565]
    · linarith only [h0560, h0045, h0040, h0565]
    · norm_num
  have h0569 : 1372 ≤ Y 10 := by
    linarith only [h0568, h0561]
  have h0570 : 299 < (Y 3 - Y 4) := by
    apply directed_gap (s := 100) (v := (X 3 - X 4)) (b := 500) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0019, h0556]
    · linarith only [h0563, h0017, h0012, h0049]
    · linarith only [h0563, h0017, h0012, h0049]
    · norm_num
  have h0571 : Y 4 ≤ 183 := by
    linarith only [h0570, h0557]
  have h0572 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0056, h0057]
    · linarith only [h0553, h0007, h0010, h0555]
    · linarith only [h0553, h0007, h0010, h0555]
    · norm_num
  have h0573 : X 1 ≤ 442 := by
    linarith only [h0572, h0554]
  have h0574 : 380 < (Y 1 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 1 - X 0)) (b := 442) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0067, h0553]
    · linarith only [h0000, h0069, h0004, h0573]
    · linarith only [h0000, h0069, h0004, h0573]
    · norm_num
  have h0575 : Y 0 ≤ 120 := by
    linarith only [h0574, h0007]
  have h0576 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0069, h0004]
    · linarith only [h0002, h0575, h0553, h0007]
    · linarith only [h0002, h0575, h0553, h0007]
    · norm_num
  have h0577 : X 0 ≤ 143 := by
    linarith only [h0576, h0573]
  exact ⟨h0565, h0567, h0569, h0571, h0573, h0575, h0577⟩

private theorem cut_213111113ll_13 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0024 : 500 ≤ X 6)
    (h0025 : X 6 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0049 : X 3 ≤ 1100)
    (h0057 : 599 ≤ X 2)
    (h0061 : Y 7 ≤ 901)
    (h0486 : 610 ≤ Y 7)
    (h0553 : 419 ≤ Y 1)
    (h0554 : X 2 ≤ 741)
    (h0555 : Y 2 ≤ 77)
    (h0556 : 313 ≤ Y 3)
    (h0557 : Y 3 ≤ 482)
    (h0559 : 590 ≤ Y 6)
    (h0560 : 1406 ≤ X 11)
    (h0561 : 1073 ≤ Y 11)
    (h0563 : 1328 ≤ X 4)
    (h0565 : X 10 ≤ 1103)
    (h0569 : 1372 ≤ Y 10)
    (h0571 : Y 4 ≤ 183)
    (h0573 : X 1 ≤ 442)
    (h0575 : Y 0 ≤ 120)
    (h0577 : X 0 ≤ 143)
    : 612 ≤ Y 7 ∧ 558894 ≤ 599 * (X 1 - X 0) + 799 * (Y 1 - Y 0) ∧ 580237 ≤ 598 * (X 2 - X 1) + (-842 : ℝ) * (Y 2 - Y 1) ∧ 432890 ≤ 758 * (X 6 - X 1) + 671 * (Y 6 - Y 1) ∧ 583511 ≤ 760 * (X 3 - X 2) + 718 * (Y 3 - Y 2) ∧ 516660 ≤ 728 * (X 4 - X 3) + (-612 : ℝ) * (Y 4 - Y 3) ∧ 414196 ≤ (-600 : ℝ) * (X 6 - X 3) + 795 * (Y 6 - Y 3) ∧ 366440 ≤ 400 * (X 7 - X 3) + 718 * (Y 7 - Y 3) ∧ 394136 ≤ 406 * (X 11 - X 7) + 760 * (Y 11 - Y 7) ∧ 564944 ≤ 803 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10) ∧ X 1 ≤ 439 ∧ 437 ≤ Y 1 := by
  have h0582 : 299 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0557, h0486]
    · linarith only [h0012, h0049, h0028, h0029]
    · linarith only [h0012, h0049, h0028, h0029]
    · norm_num
  have h0583 : 612 ≤ Y 7 := by
    linarith only [h0582, h0556]
  have h0584 : 558894 ≤ 599 * (X 1 - X 0) + 799 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 157) (b := 442) (c := 299) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0577, h0002, h0575, h0004, h0573, h0553, h0007])
      (by linarith only [h0000, h0577, h0002, h0575, h0004, h0573, h0553, h0007])
      (by linarith only [h0000, h0577, h0002, h0575, h0004, h0573, h0553, h0007])
      (by linarith only [h0000, h0577, h0002, h0575, h0004, h0573, h0553, h0007])
    linarith only [step]
  have h0595 : 580237 ≤ 598 * (X 2 - X 1) + (-842 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 157) (b := 441) (c := (-500 : ℝ)) (d := (-342 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0573, h0553, h0007, h0057, h0554, h0010, h0555])
      (by linarith only [h0004, h0573, h0553, h0007, h0057, h0554, h0010, h0555])
      (by linarith only [h0004, h0573, h0553, h0007, h0057, h0554, h0010, h0555])
      (by linarith only [h0004, h0573, h0553, h0007, h0057, h0554, h0010, h0555])
    linarith only [step]
  have h0599 : 432890 ≤ 758 * (X 6 - X 1) + 671 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 58) (b := 700) (c := 90) (d := 581)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0573, h0553, h0007, h0024, h0025, h0559, h0027])
      (by linarith only [h0004, h0573, h0553, h0007, h0024, h0025, h0559, h0027])
      (by linarith only [h0004, h0573, h0553, h0007, h0024, h0025, h0559, h0027])
      (by linarith only [h0004, h0573, h0553, h0007, h0024, h0025, h0559, h0027])
    linarith only [step]
  have h0605 : 583511 ≤ 760 * (X 3 - X 2) + 718 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 259) (b := 501) (c := 236) (d := 482)
      (dp 2 3 (by decide))
      (by linarith only [h0057, h0554, h0010, h0555, h0012, h0049, h0556, h0557])
      (by linarith only [h0057, h0554, h0010, h0555, h0012, h0049, h0556, h0557])
      (by linarith only [h0057, h0554, h0010, h0555, h0012, h0049, h0556, h0557])
      (by linarith only [h0057, h0554, h0010, h0555, h0012, h0049, h0556, h0557])
    linarith only [step]
  have h0614 : 516660 ≤ 728 * (X 4 - X 3) + (-612 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 228) (b := 500) (c := (-482 : ℝ)) (d := (-130 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0556, h0557, h0563, h0017, h0018, h0571])
      (by linarith only [h0012, h0049, h0556, h0557, h0563, h0017, h0018, h0571])
      (by linarith only [h0012, h0049, h0556, h0557, h0563, h0017, h0018, h0571])
      (by linarith only [h0012, h0049, h0556, h0557, h0563, h0017, h0018, h0571])
    linarith only [step]
  have h0616 : 414196 ≤ (-600 : ℝ) * (X 6 - X 3) + 795 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 108) (d := 687)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0556, h0557, h0024, h0025, h0559, h0027])
      (by linarith only [h0012, h0049, h0556, h0557, h0024, h0025, h0559, h0027])
      (by linarith only [h0012, h0049, h0556, h0557, h0024, h0025, h0559, h0027])
      (by linarith only [h0012, h0049, h0556, h0557, h0024, h0025, h0559, h0027])
    linarith only [step]
  have h0617 : 366440 ≤ 400 * (X 7 - X 3) + 718 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 500) (c := 130) (d := 588)
      (dp 3 7 (by decide))
      (by linarith only [h0012, h0049, h0556, h0557, h0028, h0029, h0583, h0061])
      (by linarith only [h0012, h0049, h0556, h0557, h0028, h0029, h0583, h0061])
      (by linarith only [h0012, h0049, h0556, h0557, h0028, h0029, h0583, h0061])
      (by linarith only [h0012, h0049, h0556, h0557, h0028, h0029, h0583, h0061])
    linarith only [step]
  have h0643 : 394136 ≤ 406 * (X 11 - X 7) + 760 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-94 : ℝ)) (b := 500) (c := 172) (d := 588)
      (dp 7 11 (by decide))
      (by linarith only [h0028, h0029, h0583, h0061, h0560, h0045, h0561, h0047])
      (by linarith only [h0028, h0029, h0583, h0061, h0560, h0045, h0561, h0047])
      (by linarith only [h0028, h0029, h0583, h0061, h0560, h0045, h0561, h0047])
      (by linarith only [h0028, h0029, h0583, h0061, h0560, h0045, h0561, h0047])
    linarith only [step]
  have h0649 : 564944 ≤ 803 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 303) (b := 500) (c := (-427 : ℝ)) (d := (-172 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0565, h0569, h0043, h0560, h0045, h0561, h0047])
      (by linarith only [h0040, h0565, h0569, h0043, h0560, h0045, h0561, h0047])
      (by linarith only [h0040, h0565, h0569, h0043, h0560, h0045, h0561, h0047])
      (by linarith only [h0040, h0565, h0569, h0043, h0560, h0045, h0561, h0047])
    linarith only [step]
  have h0650 : X 1 ≤ 439 := by
    linarith only [h0007, h0010, h0049, h0029, h0045, h0047, h0595, h0605, h0617, h0643]
  have h0651 : 437 ≤ Y 1 := by
    linarith only [h0000, h0002, h0010, h0049, h0029, h0045, h0047, h0584, h0595, h0605, h0617, h0643]
  exact ⟨h0583, h0584, h0595, h0599, h0605, h0614, h0616, h0617, h0643, h0649, h0650, h0651⟩

private theorem cut_213111113ll_14 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0029 : X 7 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0049 : X 3 ≤ 1100)
    (h0057 : 599 ≤ X 2)
    (h0583 : 612 ≤ Y 7)
    (h0584 : 558894 ≤ 599 * (X 1 - X 0) + 799 * (Y 1 - Y 0))
    (h0595 : 580237 ≤ 598 * (X 2 - X 1) + (-842 : ℝ) * (Y 2 - Y 1))
    (h0599 : 432890 ≤ 758 * (X 6 - X 1) + 671 * (Y 6 - Y 1))
    (h0605 : 583511 ≤ 760 * (X 3 - X 2) + 718 * (Y 3 - Y 2))
    (h0614 : 516660 ≤ 728 * (X 4 - X 3) + (-612 : ℝ) * (Y 4 - Y 3))
    (h0616 : 414196 ≤ (-600 : ℝ) * (X 6 - X 3) + 795 * (Y 6 - Y 3))
    (h0617 : 366440 ≤ 400 * (X 7 - X 3) + 718 * (Y 7 - Y 3))
    (h0643 : 394136 ≤ 406 * (X 11 - X 7) + 760 * (Y 11 - Y 7))
    (h0649 : 564944 ≤ 803 * (X 11 - X 10) + (-599 : ℝ) * (Y 11 - Y 10))
    (h0650 : X 1 ≤ 439)
    (h0651 : 437 ≤ Y 1)
    : 322 ≤ Y 3 ∧ Y 3 ≤ 450 ∧ 610 ≤ Y 6 ∧ X 10 ≤ 1089 ∧ 1436 ≤ X 11 ∧ 1108 ≤ Y 11 ∧ X 1 ≤ 406 ∧ 1407 ≤ Y 10 := by
  have h0652 : X 2 ≤ 705 := by
    linarith only [h0010, h0049, h0029, h0045, h0047, h0605, h0617, h0643]
  have h0653 : Y 2 ≤ 59 := by
    linarith only [h0004, h0007, h0049, h0029, h0045, h0047, h0595, h0605, h0617, h0643]
  have h0654 : 322 ≤ Y 3 := by
    linarith only [h0057, h0010, h0017, h0018, h0605, h0614]
  have h0655 : Y 3 ≤ 450 := by
    linarith only [h0012, h0029, h0045, h0047, h0617, h0643]
  have h0658 : 610 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0584, h0595, h0599, h0605, h0614, h0616]
  have h0659 : X 10 ≤ 1089 := by
    linarith only [h0057, h0010, h0017, h0018, h0583, h0043, h0045, h0605, h0614, h0617, h0643, h0649]
  have h0660 : 1381 ≤ Y 10 := by
    linarith only [h0057, h0010, h0017, h0018, h0583, h0040, h0045, h0605, h0614, h0617, h0643, h0649]
  have h0661 : 1436 ≤ X 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0583, h0040, h0043, h0605, h0614, h0617, h0643, h0649]
  have h0662 : 1108 ≤ Y 11 := by
    linarith only [h0057, h0010, h0017, h0018, h0583, h0045, h0605, h0614, h0617, h0643]
  have h0665 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0650, h0057]
    · linarith only [h0651, h0007, h0010, h0653]
    · linarith only [h0651, h0007, h0010, h0653]
    · norm_num
  have h0666 : X 1 ≤ 406 := by
    linarith only [h0665, h0652]
  have h0677 : 299 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 500) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0660]
    · linarith only [h0661, h0045, h0040, h0659]
    · linarith only [h0661, h0045, h0040, h0659]
    · norm_num
  have h0678 : 1407 ≤ Y 10 := by
    linarith only [h0677, h0662]
  exact ⟨h0654, h0655, h0658, h0659, h0661, h0662, h0666, h0678⟩

private theorem cut_213111113ll_15 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0012 : 1000 ≤ X 3)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1200)
    (h0049 : X 3 ≤ 1100)
    (h0061 : Y 7 ≤ 901)
    (h0567 : X 9 ≤ 804)
    (h0583 : 612 ≤ Y 7)
    (h0654 : 322 ≤ Y 3)
    (h0655 : Y 3 ≤ 450)
    (h0659 : X 10 ≤ 1089)
    (h0661 : 1436 ≤ X 11)
    (h0662 : 1108 ≤ Y 11)
    (h0678 : 1407 ≤ Y 10)
    : Y 9 ≤ 1373 ∧ X 9 ≤ 770 ∧ 713 ≤ Y 7 ∧ 320 < (X 11 - X 7) := by
  have h0679 : 431 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 392) (dp 10 11 (by decide))
    · linarith only [h0659, h0661]
    · linarith only [h0678, h0043, h0662, h0047]
    · linarith only [h0678, h0043, h0662, h0047]
    · norm_num
  have h0680 : X 10 ≤ 1069 := by
    linarith only [h0679, h0045]
  have h0681 : 127 < (Y 10 - Y 9) := by
    apply directed_gap (s := 100) (v := (X 10 - X 9)) (b := 569) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0039, h0678]
    · linarith only [h0036, h0567, h0040, h0680]
    · linarith only [h0036, h0567, h0040, h0680]
    · norm_num
  have h0682 : Y 9 ≤ 1373 := by
    linarith only [h0681, h0043]
  have h0683 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0567, h0040]
    · linarith only [h0038, h0682, h0678, h0043]
    · linarith only [h0038, h0682, h0678, h0043]
    · norm_num
  have h0684 : X 9 ≤ 770 := by
    linarith only [h0683, h0680]
  have h0687 : 299 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0655, h0583]
    · linarith only [h0012, h0049, h0028, h0029]
    · linarith only [h0012, h0049, h0028, h0029]
    · norm_num
  have h0688 : 621 ≤ Y 7 := by
    linarith only [h0687, h0654]
  have h0689 : 68 < (X 11 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 7)) (b := 579) (dp 7 11 (by decide))
    · linarith only [h0029, h0661]
    · linarith only [h0688, h0061, h0662, h0047]
    · linarith only [h0688, h0061, h0662, h0047]
    · norm_num
  have h0690 : X 7 ≤ 1432 := by
    linarith only [h0689, h0045]
  have h0691 : 391 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 432) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0655, h0688]
    · linarith only [h0012, h0049, h0028, h0690]
    · linarith only [h0012, h0049, h0028, h0690]
    · norm_num
  have h0692 : 713 ≤ Y 7 := by
    linarith only [h0691, h0654]
  have h0693 : 320 < (X 11 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 7)) (b := 487) (dp 7 11 (by decide))
    · linarith only [h0690, h0661]
    · linarith only [h0692, h0061, h0662, h0047]
    · linarith only [h0692, h0061, h0662, h0047]
    · norm_num
  exact ⟨h0682, h0684, h0692, h0693⟩

private theorem cut_213111113ll_16 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0024 : 500 ≤ X 6)
    (h0025 : X 6 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0036 : 500 ≤ X 9)
    (h0038 : 1000 ≤ Y 9)
    (h0045 : X 11 ≤ 1500)
    (h0061 : Y 7 ≤ 901)
    (h0651 : 437 ≤ Y 1)
    (h0658 : 610 ≤ Y 6)
    (h0666 : X 1 ≤ 406)
    (h0682 : Y 9 ≤ 1373)
    (h0684 : X 9 ≤ 770)
    (h0692 : 713 ≤ Y 7)
    (h0693 : 320 < (X 11 - X 7))
    : False := by
  have h0694 : X 7 ≤ 1180 := by
    linarith only [h0693, h0045]
  have h0695 : 505 < (X 7 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 6)) (b := 291) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0658, h0027, h0692, h0061]
    · linarith only [h0658, h0027, h0692, h0061]
    · norm_num
  have h0696 : X 6 ≤ 675 := by
    linarith only [h0695, h0694]
  have h0698 : 446 < (Y 6 - Y 1) := by
    apply directed_gap (s := 100) (v := (X 6 - X 1)) (b := 375) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0658]
    · linarith only [h0004, h0666, h0024, h0696]
    · linarith only [h0004, h0666, h0024, h0696]
    · norm_num
  have h0699 : 883 ≤ Y 6 := by
    linarith only [h0698, h0651]
  have h0700 : False := by
    apply box_conflict (a := 270) (b := 490) (dp 6 9 (by decide))
    · linarith only [h0024, h0696, h0699, h0027, h0036, h0684, h0038, h0682]
    · linarith only [h0024, h0696, h0699, h0027, h0036, h0684, h0038, h0682]
    · linarith only [h0024, h0696, h0699, h0027, h0036, h0684, h0038, h0682]
    · linarith only [h0024, h0696, h0699, h0027, h0036, h0684, h0038, h0682]
    · norm_num
  exact h0700

private theorem case_213111113ll (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  have h0024 : 500 ≤ X 6 := by
    dsimp only [X]
    linarith only [p6.1]
  have h0025 : X 6 ≤ 1000 := by
    dsimp only [X]
    linarith only [p6.2.1]
  have h0026 : 500 ≤ Y 6 := by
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
  obtain ⟨h0051, h0052, h0056, h0057, h0059, h0061, h0063, h0066⟩ :=
    cut_213111113ll_01 X Y dp
      h0000 h0001 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012 h0014
      h0015 h0028 h0029 h0030 h0031 h0037 h0038 h0039 h0040 h0041 h0042 h0043
      h0044 h0045 h0046 h0047 h0048 h0049
  obtain ⟨h0067, h0069, h0072, h0083, h0087, h0093, h0102, h0104, h0105, h0131, h0137, h0138⟩ :=
    cut_213111113ll_02 X Y dp
      h0000 h0001 h0002 h0004 h0007 h0010 h0012 h0014 h0015 h0016 h0017 h0018
      h0019 h0024 h0025 h0026 h0027 h0028 h0029 h0040 h0041 h0042 h0043 h0044
      h0045 h0046 h0047 h0048 h0049 h0051 h0052 h0056 h0057 h0061 h0063 h0066
  obtain ⟨h0143, h0151, h0152, h0163, h0167, h0173, h0182, h0184, h0185⟩ :=
    cut_213111113ll_03 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0024
      h0025 h0027 h0028 h0029 h0040 h0043 h0048 h0049 h0056 h0057 h0061 h0063
      h0067 h0069 h0072 h0083 h0087 h0093 h0102 h0104 h0105 h0131 h0137 h0138
  obtain ⟨h0218, h0219, h0220, h0222, h0223, h0224, h0228, h0230, h0231⟩ :=
    cut_213111113ll_04 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0017 h0018 h0028 h0029 h0038
      h0039 h0040 h0041 h0042 h0043 h0045 h0046 h0047 h0048 h0049 h0057 h0059
      h0061 h0143 h0151 h0152 h0163 h0167 h0173 h0182 h0184 h0185
  obtain ⟨h0232, h0234, h0239, h0250, h0254, h0260, h0269, h0271, h0272, h0298, h0304, h0305⟩ :=
    cut_213111113ll_05 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0024
      h0025 h0027 h0028 h0029 h0040 h0042 h0043 h0045 h0047 h0048 h0049 h0056
      h0057 h0061 h0067 h0069 h0218 h0219 h0220 h0222 h0223 h0224 h0228 h0231
  obtain ⟨h0306, h0307, h0309, h0310, h0311, h0313, h0315, h0317, h0321⟩ :=
    cut_213111113ll_06 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0017 h0018 h0028 h0029 h0038
      h0039 h0040 h0043 h0045 h0047 h0049 h0057 h0228 h0230 h0232 h0234 h0239
      h0250 h0254 h0260 h0269 h0271 h0272 h0298 h0304
  obtain ⟨h0343, h0352, h0355, h0381, h0388, h0389, h0391, h0392⟩ :=
    cut_213111113ll_07 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0024
      h0025 h0027 h0028 h0029 h0040 h0043 h0045 h0047 h0048 h0049 h0056 h0057
      h0061 h0067 h0069 h0305 h0306 h0307 h0309 h0310 h0311 h0313 h0317 h0321
  obtain ⟨h0393, h0395, h0397, h0399, h0401, h0404, h0415, h0419, h0425⟩ :=
    cut_213111113ll_08 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0017 h0018 h0024 h0025 h0027
      h0028 h0029 h0038 h0039 h0040 h0043 h0045 h0047 h0048 h0049 h0056 h0057
      h0067 h0069 h0305 h0313 h0315 h0317 h0321 h0343 h0352 h0355 h0381 h0388
      h0389 h0391 h0392
  obtain ⟨h0470, h0471, h0472, h0474, h0475, h0476, h0478⟩ :=
    cut_213111113ll_09 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0024
      h0025 h0027 h0028 h0029 h0040 h0043 h0045 h0047 h0048 h0049 h0057 h0061
      h0389 h0391 h0392 h0393 h0395 h0399 h0401 h0404 h0415 h0419 h0425
  obtain ⟨h0480, h0482, h0486, h0487, h0498, h0502, h0508, h0517, h0519, h0520⟩ :=
    cut_213111113ll_10 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0024
      h0025 h0027 h0028 h0029 h0038 h0039 h0040 h0043 h0045 h0047 h0048 h0049
      h0056 h0057 h0061 h0067 h0069 h0397 h0399 h0401 h0470 h0471 h0472 h0474
      h0475 h0476 h0478
  obtain ⟨h0553, h0554, h0555, h0556, h0557, h0559, h0560, h0561, h0563, h0564⟩ :=
    cut_213111113ll_11 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0016 h0017 h0018 h0019 h0028 h0029
      h0040 h0043 h0045 h0047 h0049 h0057 h0061 h0475 h0476 h0478 h0482 h0486
      h0487 h0498 h0502 h0508 h0517 h0519 h0520
  obtain ⟨h0565, h0567, h0569, h0571, h0573, h0575, h0577⟩ :=
    cut_213111113ll_12 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0017 h0019 h0038 h0039 h0040 h0043
      h0045 h0047 h0049 h0056 h0057 h0067 h0069 h0480 h0482 h0553 h0554 h0555
      h0556 h0557 h0560 h0561 h0563 h0564
  obtain ⟨h0583, h0584, h0595, h0599, h0605, h0614, h0616, h0617, h0643, h0649, h0650, h0651⟩ :=
    cut_213111113ll_13 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0017 h0018 h0024 h0025 h0027 h0028
      h0029 h0040 h0043 h0045 h0047 h0049 h0057 h0061 h0486 h0553 h0554 h0555
      h0556 h0557 h0559 h0560 h0561 h0563 h0565 h0569 h0571 h0573 h0575 h0577
  obtain ⟨h0654, h0655, h0658, h0659, h0661, h0662, h0666, h0678⟩ :=
    cut_213111113ll_14 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0017 h0018 h0029 h0040 h0043 h0045
      h0047 h0049 h0057 h0583 h0584 h0595 h0599 h0605 h0614 h0616 h0617 h0643
      h0649 h0650 h0651
  obtain ⟨h0682, h0684, h0692, h0693⟩ :=
    cut_213111113ll_15 X Y dp
      h0012 h0028 h0029 h0036 h0038 h0039 h0040 h0043 h0045 h0047 h0049 h0061
      h0567 h0583 h0654 h0655 h0659 h0661 h0662 h0678
  have h0700 :=
    cut_213111113ll_16 X Y dp
      h0004 h0007 h0024 h0025 h0027 h0028 h0036 h0038 h0045 h0061 h0651 h0658
      h0666 h0682 h0684 h0692 h0693
  exact h0700

private theorem cut_213111113lr_01 (X Y : Fin 12 → ℝ)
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
    (h0049 : 220 ≤ X 3)
    : 168 ≤ Y 7 ∧ X 7 ≤ 209 ∧ 291 ≤ X 11 ∧ X 6 ≤ 150 ∧ 148 ≤ Y 6 := by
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
  have h0056 : 84 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 80) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0030]
    · linarith only [h0049, h0013, h0028, h0029]
    · linarith only [h0049, h0013, h0028, h0029]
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
  have h0060 : 291 ≤ X 11 := by
    linarith only [h0058, h0028]
  have h0061 : 59 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 100) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0057, h0031]
    · linarith only [h0026, h0027, h0057, h0031]
    · norm_num
  have h0062 : X 6 ≤ 150 := by
    linarith only [h0061, h0059]
  have h0063 : 74 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 90) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0026]
    · linarith only [h0004, h0005, h0024, h0062]
    · linarith only [h0004, h0005, h0024, h0062]
    · norm_num
  have h0064 : 148 ≤ Y 6 := by
    linarith only [h0063, h0052]
  exact ⟨h0057, h0059, h0060, h0062, h0064⟩

private theorem cut_213111113lr_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0031 : Y 7 ≤ 200)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0057 : 168 ≤ Y 7)
    (h0059 : X 7 ≤ 209)
    (h0060 : 291 ≤ X 11)
    (h0062 : X 6 ≤ 150)
    (h0064 : 148 ≤ Y 6)
    : False := by
  have h0065 : 41 < (Y 7 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 7 - X 6)) (b := 109) (by simpa only [add_comm] using dp 6 7 (by decide : (6 : Fin 12) ≠ 7))
    · linarith only [h0027, h0057]
    · linarith only [h0024, h0062, h0028, h0059]
    · linarith only [h0024, h0062, h0028, h0059]
    · norm_num
  have h0067 : 189 ≤ Y 7 := by
    linarith only [h0065, h0064]
  have h0068 : False := by
    apply box_conflict (a := 100) (b := 51) (dp 7 11 (by decide))
    · linarith only [h0028, h0059, h0067, h0031, h0060, h0045, h0046, h0047]
    · linarith only [h0028, h0059, h0067, h0031, h0060, h0045, h0046, h0047]
    · linarith only [h0028, h0059, h0067, h0031, h0060, h0045, h0046, h0047]
    · linarith only [h0028, h0059, h0067, h0031, h0060, h0045, h0046, h0047]
    · norm_num
  exact h0068

private theorem case_213111113lr (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  have h0049 : 220 ≤ X 3 := by
    dsimp only [X]
    linarith only [outside1]
  obtain ⟨h0057, h0059, h0060, h0062, h0064⟩ :=
    cut_213111113lr_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0013 h0014 h0015 h0016 h0017
      h0018 h0019 h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031 h0044 h0045
      h0046 h0047 h0048 h0049
  have h0068 :=
    cut_213111113lr_02 X Y dp
      h0024 h0027 h0028 h0031 h0045 h0046 h0047 h0057 h0059 h0060 h0062 h0064
  exact h0068

private theorem cut_213111113r_01 (X Y : Fin 12 → ℝ)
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
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : X 6 ≤ 143 ∧ 56 < (Y 7 - Y 6) := by
  have h0049 : 74 < (Y 3 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 3 - X 2)) (b := 90) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0011, h0014]
    · linarith only [h0048, h0009, h0012, h0013]
    · linarith only [h0048, h0009, h0012, h0013]
    · norm_num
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
  have h0054 : 46 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 107) (dp 7 11 (by decide))
    · linarith only [h0029, h0044]
    · linarith only [h0053, h0031, h0046, h0047]
    · linarith only [h0053, h0031, h0046, h0047]
    · norm_num
  have h0055 : X 7 ≤ 254 := by
    linarith only [h0054, h0045]
  have h0056 : 103 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 54) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0053]
    · linarith only [h0012, h0013, h0028, h0055]
    · linarith only [h0012, h0013, h0028, h0055]
    · norm_num
  have h0058 : 177 ≤ Y 7 := by
    linarith only [h0056, h0051]
  have h0059 : 98 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 63) (dp 7 11 (by decide))
    · linarith only [h0055, h0044]
    · linarith only [h0058, h0031, h0046, h0047]
    · linarith only [h0058, h0031, h0046, h0047]
    · norm_num
  have h0060 : X 7 ≤ 202 := by
    linarith only [h0059, h0045]
  have h0062 : 59 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 100) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0058, h0031]
    · linarith only [h0026, h0027, h0058, h0031]
    · norm_num
  have h0063 : X 6 ≤ 143 := by
    linarith only [h0062, h0060]
  have h0064 : 56 < (Y 7 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 7 - X 6)) (b := 102) (by simpa only [add_comm] using dp 6 7 (by decide : (6 : Fin 12) ≠ 7))
    · linarith only [h0027, h0058]
    · linarith only [h0024, h0063, h0028, h0060]
    · linarith only [h0024, h0063, h0028, h0060]
    · norm_num
  exact ⟨h0063, h0064⟩

private theorem cut_213111113r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0026 : 100 ≤ Y 6)
    (h0031 : Y 7 ≤ 200)
    (h0063 : X 6 ≤ 143)
    (h0064 : 56 < (Y 7 - Y 6))
    : False := by
  have h0065 : Y 6 ≤ 144 := by
    linarith only [h0064, h0031]
  have h0066 : 81 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 83) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0026]
    · linarith only [h0004, h0005, h0024, h0063]
    · linarith only [h0004, h0005, h0024, h0063]
    · norm_num
  have h0067 : Y 1 ≤ 63 := by
    linarith only [h0066, h0065]
  have h0068 : 141 ≤ Y 6 := by
    linarith only [h0066, h0006]
  have h0069 : 80 < (X 6 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 1)) (b := 84) (dp 1 6 (by decide))
    · linarith only [h0005, h0024]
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

private theorem case_213111113r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0063, h0064⟩ :=
    cut_213111113r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027 h0028
      h0029 h0030 h0031 h0044 h0045 h0046 h0047 h0048
  have h0072 :=
    cut_213111113r_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0024 h0026 h0031 h0063
      h0064
  exact h0072

/-- Closed corner boxes for `213 / 111 / 113` force a six-point strip. -/
theorem grid_pattern_213111113 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · rcases le_total (x 3) (11 : ℝ) with h1 | h1
    · exact (case_213111113ll x y fit sep h0 h1).elim
    · exact (case_213111113lr x y fit sep h0 h1).elim
  · exact (case_213111113r x y fit sep h0).elim

private theorem cut_213111202l_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : 157 ≤ X 6 ∧ 56 < (Y 5 - Y 6) := by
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
  have h0058 : 177 ≤ Y 5 := by
    linarith only [h0056, h0051]
  have h0059 : 98 < (X 5 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 8)) (b := 63) (dp 8 5 (by decide))
    · linarith only [h0033, h0055]
    · linarith only [h0034, h0035, h0058, h0023]
    · linarith only [h0034, h0035, h0058, h0023]
    · norm_num
  have h0061 : 98 ≤ X 5 := by
    linarith only [h0059, h0032]
  have h0062 : 59 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 100) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0058, h0023, h0026, h0027]
    · linarith only [h0058, h0023, h0026, h0027]
    · norm_num
  have h0063 : 157 ≤ X 6 := by
    linarith only [h0062, h0061]
  have h0064 : 56 < (Y 5 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 5 - X 6)) (b := 102) (by simpa only [add_comm] using dp 6 5 (by decide : (6 : Fin 12) ≠ 5))
    · linarith only [h0027, h0058]
    · linarith only [h0063, h0025, h0061, h0021]
    · linarith only [h0063, h0025, h0061, h0021]
    · norm_num
  exact ⟨h0063, h0064⟩

private theorem cut_213111202l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
    (h0023 : Y 5 ≤ 200)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0063 : 157 ≤ X 6)
    (h0064 : 56 < (Y 5 - Y 6))
    : False := by
  have h0065 : Y 6 ≤ 144 := by
    linarith only [h0064, h0023]
  have h0066 : 81 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 83) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0013, h0063, h0025]
    · linarith only [h0012, h0013, h0063, h0025]
    · norm_num
  have h0067 : Y 3 ≤ 63 := by
    linarith only [h0066, h0065]
  have h0068 : 141 ≤ Y 6 := by
    linarith only [h0066, h0014]
  have h0069 : 80 < (X 3 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 6)) (b := 84) (dp 6 3 (by decide))
    · linarith only [h0025, h0012]
    · linarith only [h0068, h0065, h0014, h0067]
    · linarith only [h0068, h0065, h0014, h0067]
    · norm_num
  have h0071 : 237 ≤ X 3 := by
    linarith only [h0069, h0063]
  have h0072 : False := by
    apply box_conflict (a := 63) (b := 63) (dp 3 4 (by decide))
    · linarith only [h0071, h0013, h0014, h0067, h0016, h0017, h0018, h0019]
    · linarith only [h0071, h0013, h0014, h0067, h0016, h0017, h0018, h0019]
    · linarith only [h0071, h0013, h0014, h0067, h0016, h0017, h0018, h0019]
    · linarith only [h0071, h0013, h0014, h0067, h0016, h0017, h0018, h0019]
    · norm_num
  exact h0072

private theorem case_213111202l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0034 : 200 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 240 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0063, h0064⟩ :=
    cut_213111202l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0024
      h0025 h0026 h0027 h0032 h0033 h0034 h0035 h0048
  have h0072 :=
    cut_213111202l_02 X Y dp
      h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0023 h0025 h0026 h0063
      h0064
  exact h0072

private theorem cut_213111202r_01 (X Y : Fin 12 → ℝ)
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
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : Y 2 ≤ 26 ∧ 74 ≤ Y 3 ∧ 133 ≤ Y 7 ∧ 246 ≤ X 7 ∧ X 2 ≤ 181 ∧ 209 ≤ X 3 ∧ Y 7 ≤ 181 ∧ 59 < (Y 8 - Y 5) := by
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
  have h0061 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0033]
    · linarith only [h0020, h0021, h0032, h0033]
    · norm_num
  exact ⟨h0050, h0051, h0053, h0055, h0057, h0058, h0060, h0061⟩

private theorem cut_213111202r_02 (X Y : Fin 12 → ℝ)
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
    (h0035 : Y 8 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0051 : 74 ≤ Y 3)
    (h0053 : 133 ≤ Y 7)
    (h0055 : 246 ≤ X 7)
    (h0058 : 209 ≤ X 3)
    (h0060 : Y 7 ≤ 181)
    (h0061 : 59 < (Y 8 - Y 5))
    : Y 5 ≤ 181 ∧ 119 ≤ Y 5 ∧ 146 ≤ Y 7 ∧ X 10 ≤ 231 ∧ 269 ≤ X 7 ∧ Y 4 ≤ 28 ∧ 268 ≤ X 4 ∧ 59 < (Y 10 - Y 7) := by
  have h0062 : Y 5 ≤ 181 := by
    linarith only [h0061, h0035]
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

private theorem cut_213111202r_03 (X Y : Fin 12 → ℝ)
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

private theorem cut_213111202r_04 (X Y : Fin 12 → ℝ)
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

private theorem cut_213111202r_05 (X Y : Fin 12 → ℝ)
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

private theorem cut_213111202r_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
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
    (h0180 : 11899 ≤ (-60 : ℝ) * (X 5 - X 1) + 140 * (Y 5 - Y 1))
    (h0181 : 13600 ≤ 133 * (X 6 - X 1) + 140 * (Y 6 - Y 1))
    (h0187 : 22504 ≤ 121 * (X 3 - X 2) + 160 * (Y 3 - Y 2))
    (h0196 : 21630 ≤ 121 * (X 4 - X 3) + (-153 : ℝ) * (Y 4 - Y 3))
    : 23977 ≤ 138 * (X 7 - X 3) + 161 * (Y 7 - Y 3) ∧ 23681 ≤ (-170 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) ∧ 23620 ≤ 169 * (X 11 - X 10) + 119 * (Y 11 - Y 10) ∧ 65 ≤ Y 1 ∧ X 2 ≤ 168 ∧ Y 2 ≤ 13 ∧ X 6 ≤ 179 ∧ 104 ≤ Y 6 ∧ X 8 ≤ 38 := by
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
  have h0213 : 11899 ≤ (-60 : ℝ) * (X 8 - X 5) + 140 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 40) (c := 19) (d := 121)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0021, h0064, h0062, h0032, h0033, h0034, h0035])
      (by linarith only [h0020, h0021, h0064, h0062, h0032, h0033, h0034, h0035])
      (by linarith only [h0020, h0021, h0064, h0062, h0032, h0033, h0034, h0035])
      (by linarith only [h0020, h0021, h0064, h0062, h0032, h0033, h0034, h0035])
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
  have h0226 : 17600 ≤ 120 * (X 9 - X 8) + 120 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0036, h0037, h0038, h0039])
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
  have h0237 : X 6 ≤ 179 := by
    linarith only [h0017, h0018, h0029, h0043, h0045, h0047, h0196, h0198, h0199, h0220, h0224, h0231]
  have h0238 : 104 ≤ Y 6 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0029, h0060, h0166, h0177, h0181, h0187, h0196, h0198, h0199]
  have h0241 : X 8 ≤ 38 := by
    linarith only [h0000, h0002, h0010, h0015, h0029, h0060, h0037, h0039, h0166, h0177, h0180, h0187, h0199, h0213, h0226]
  exact ⟨h0199, h0224, h0231, h0232, h0233, h0234, h0237, h0238, h0241⟩

private theorem cut_213111202r_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0032 : 0 ≤ X 8)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0058 : 209 ≤ X 3)
    (h0062 : Y 5 ≤ 181)
    (h0064 : 119 ≤ Y 5)
    (h0187 : 22504 ≤ 121 * (X 3 - X 2) + 160 * (Y 3 - Y 2))
    (h0199 : 23977 ≤ 138 * (X 7 - X 3) + 161 * (Y 7 - Y 3))
    (h0224 : 23681 ≤ (-170 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7))
    (h0231 : 23620 ≤ 169 * (X 11 - X 10) + 119 * (Y 11 - Y 10))
    (h0232 : 65 ≤ Y 1)
    (h0237 : X 6 ≤ 179)
    (h0238 : 104 ≤ Y 6)
    (h0241 : X 8 ≤ 38)
    : X 10 ≤ 207 ∧ 223 ≤ Y 10 ∧ Y 6 ≤ 194 ∧ 94 < (X 1 - X 5) := by
  have h0242 : X 10 ≤ 207 := by
    linarith only [h0048, h0010, h0058, h0029, h0045, h0047, h0187, h0199, h0224, h0231]
  have h0243 : 223 ≤ Y 10 := by
    linarith only [h0048, h0010, h0058, h0029, h0040, h0187, h0199, h0224]
  have h0246 : 46 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 107) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0243]
    · linarith only [h0024, h0237, h0040, h0242]
    · linarith only [h0024, h0237, h0040, h0242]
    · norm_num
  have h0247 : Y 6 ≤ 194 := by
    linarith only [h0246, h0043]
  have h0248 : 87 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 77) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0064, h0062, h0238, h0247]
    · linarith only [h0064, h0062, h0238, h0247]
    · norm_num
  have h0249 : X 5 ≤ 92 := by
    linarith only [h0248, h0237]
  have h0250 : 71 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 92) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0062, h0034]
    · linarith only [h0020, h0249, h0032, h0241]
    · linarith only [h0020, h0249, h0032, h0241]
    · norm_num
  have h0251 : Y 5 ≤ 169 := by
    linarith only [h0250, h0035]
  have h0252 : 52 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 104) (dp 5 1 (by decide))
    · linarith only [h0249, h0004]
    · linarith only [h0064, h0251, h0232, h0007]
    · linarith only [h0064, h0251, h0232, h0007]
    · norm_num
  have h0253 : X 5 ≤ 48 := by
    linarith only [h0252, h0005]
  have h0254 : 106 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 48) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0251, h0034]
    · linarith only [h0020, h0253, h0032, h0241]
    · linarith only [h0020, h0253, h0032, h0241]
    · norm_num
  have h0255 : Y 5 ≤ 134 := by
    linarith only [h0254, h0035]
  have h0257 : 94 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 69) (dp 5 1 (by decide))
    · linarith only [h0253, h0004]
    · linarith only [h0064, h0255, h0232, h0007]
    · linarith only [h0064, h0255, h0232, h0007]
    · norm_num
  exact ⟨h0242, h0243, h0247, h0257⟩

private theorem cut_213111202r_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0024 : 100 ≤ X 6)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    (h0232 : 65 ≤ Y 1)
    (h0233 : X 2 ≤ 168)
    (h0234 : Y 2 ≤ 13)
    (h0237 : X 6 ≤ 179)
    (h0238 : 104 ≤ Y 6)
    (h0242 : X 10 ≤ 207)
    (h0243 : 223 ≤ Y 10)
    (h0247 : Y 6 ≤ 194)
    (h0257 : 94 < (X 1 - X 5))
    : False := by
  have h0259 : 94 ≤ X 1 := by
    linarith only [h0257, h0020]
  have h0263 : 79 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 85) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0238]
    · linarith only [h0259, h0005, h0024, h0237]
    · linarith only [h0259, h0005, h0024, h0237]
    · norm_num
  have h0264 : 144 ≤ Y 6 := by
    linarith only [h0263, h0232]
  have h0265 : 66 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 96) (dp 6 10 (by decide))
    · linarith only [h0237, h0040]
    · linarith only [h0264, h0247, h0243, h0043]
    · linarith only [h0264, h0247, h0243, h0043]
    · norm_num
  have h0266 : X 6 ≤ 141 := by
    linarith only [h0265, h0242]
  have h0267 : 106 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 47) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0264]
    · linarith only [h0259, h0005, h0024, h0266]
    · linarith only [h0259, h0005, h0024, h0266]
    · norm_num
  have h0268 : Y 1 ≤ 88 := by
    linarith only [h0267, h0247]
  have h0270 : False := by
    apply box_conflict (a := 74) (b := 88) (dp 1 2 (by decide))
    · linarith only [h0259, h0005, h0232, h0268, h0048, h0233, h0010, h0234]
    · linarith only [h0259, h0005, h0232, h0268, h0048, h0233, h0010, h0234]
    · linarith only [h0259, h0005, h0232, h0268, h0048, h0233, h0010, h0234]
    · linarith only [h0259, h0005, h0232, h0268, h0048, h0233, h0010, h0234]
    · norm_num
  exact h0270

private theorem case_213111202r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_213111202r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0023 h0028 h0029
      h0030 h0031 h0032 h0033 h0034 h0040 h0041 h0042 h0043 h0048
  obtain ⟨h0062, h0064, h0066, h0068, h0069, h0071, h0073, h0074⟩ :=
    cut_213111202r_02 X Y dp
      h0004 h0005 h0006 h0007 h0013 h0015 h0016 h0017 h0018 h0019 h0020 h0021
      h0022 h0029 h0035 h0040 h0041 h0042 h0043 h0051 h0053 h0055 h0058 h0060
      h0061
  obtain ⟨h0077, h0101, h0110, h0112, h0113, h0134, h0138, h0139, h0145⟩ :=
    cut_213111202r_03 X Y dp
      h0010 h0013 h0015 h0017 h0018 h0024 h0025 h0026 h0027 h0029 h0040 h0043
      h0044 h0045 h0046 h0047 h0048 h0050 h0051 h0057 h0058 h0060 h0066 h0068
      h0069 h0071 h0073 h0074
  obtain ⟨h0146, h0147, h0148, h0149, h0150, h0151, h0152, h0155, h0157, h0158⟩ :=
    cut_213111202r_04 X Y dp
      h0010 h0017 h0018 h0029 h0040 h0043 h0045 h0047 h0048 h0060 h0077 h0101
      h0110 h0112 h0113 h0134 h0138 h0139 h0145
  obtain ⟨h0160, h0162, h0164, h0165, h0166, h0177, h0180, h0181, h0187, h0196⟩ :=
    cut_213111202r_05 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0010 h0015 h0017 h0018
      h0020 h0021 h0024 h0026 h0027 h0029 h0040 h0043 h0045 h0048 h0058 h0060
      h0062 h0064 h0071 h0073 h0146 h0147 h0148 h0149 h0150 h0151 h0152 h0155
      h0157 h0158
  obtain ⟨h0199, h0224, h0231, h0232, h0233, h0234, h0237, h0238, h0241⟩ :=
    cut_213111202r_06 X Y dp
      h0000 h0002 h0010 h0015 h0017 h0018 h0020 h0021 h0024 h0026 h0027 h0029
      h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0043 h0045 h0047
      h0048 h0058 h0060 h0062 h0064 h0148 h0149 h0150 h0152 h0157 h0160 h0162
      h0164 h0165 h0166 h0177 h0180 h0181 h0187 h0196
  obtain ⟨h0242, h0243, h0247, h0257⟩ :=
    cut_213111202r_07 X Y dp
      h0004 h0005 h0007 h0010 h0020 h0021 h0024 h0027 h0029 h0032 h0034 h0035
      h0040 h0043 h0045 h0047 h0048 h0058 h0062 h0064 h0187 h0199 h0224 h0231
      h0232 h0237 h0238 h0241
  have h0270 :=
    cut_213111202r_08 X Y dp
      h0005 h0007 h0010 h0020 h0024 h0040 h0043 h0048 h0232 h0233 h0234 h0237
      h0238 h0242 h0243 h0247 h0257
  exact h0270

/-- Closed corner boxes for `213 / 111 / 202` force a six-point strip. -/
theorem grid_pattern_213111202 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_213111202l x y fit sep h0).elim
  · exact (case_213111202r x y fit sep h0).elim

private theorem cut_312012311_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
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
    : 284 ≤ X 4 ∧ Y 4 ≤ 81 ∧ X 5 ≤ 115 ∧ 102 < (Y 9 - Y 5) := by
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
  have h0056 : 64 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 97) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0052, h0036, h0037]
    · linarith only [h0020, h0052, h0036, h0037]
    · norm_num
  have h0057 : Y 5 ≤ 176 := by
    linarith only [h0056, h0039]
  have h0058 : 101 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 57) (dp 5 6 (by decide))
    · linarith only [h0052, h0024]
    · linarith only [h0022, h0057, h0055, h0027]
    · linarith only [h0022, h0057, h0055, h0027]
    · norm_num
  have h0059 : X 5 ≤ 115 := by
    linarith only [h0058, h0049]
  have h0061 : 102 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 55) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0057, h0038]
    · linarith only [h0020, h0059, h0036, h0037]
    · linarith only [h0020, h0059, h0036, h0037]
    · norm_num
  exact ⟨h0050, h0054, h0059, h0061⟩

private theorem cut_312012311_02 (X Y : Fin 12 → ℝ)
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
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0020 : 100 ≤ X 5)
    (h0022 : 100 ≤ Y 5)
    (h0039 : Y 9 ≤ 240)
    (h0050 : 284 ≤ X 4)
    (h0054 : Y 4 ≤ 81)
    (h0059 : X 5 ≤ 115)
    (h0061 : 102 < (Y 9 - Y 5))
    : False := by
  have h0062 : Y 5 ≤ 138 := by
    linarith only [h0061, h0039]
  have h0068 : 83 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 81) (dp 3 4 (by decide))
    · linarith only [h0013, h0050]
    · linarith only [h0014, h0015, h0018, h0054]
    · linarith only [h0014, h0015, h0018, h0054]
    · norm_num
  have h0069 : X 3 ≤ 217 := by
    linarith only [h0068, h0017]
  have h0070 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0071 : X 2 ≤ 158 := by
    linarith only [h0070, h0069]
  have h0072 : 63 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 98) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0008, h0071]
    · linarith only [h0004, h0005, h0008, h0071]
    · norm_num
  have h0074 : 63 ≤ Y 2 := by
    linarith only [h0072, h0006]
  have h0075 : False := by
    apply box_conflict (a := 58) (b := 75) (dp 2 5 (by decide))
    · linarith only [h0008, h0071, h0074, h0011, h0020, h0059, h0022, h0062]
    · linarith only [h0008, h0071, h0074, h0011, h0020, h0059, h0022, h0062]
    · linarith only [h0008, h0071, h0074, h0011, h0020, h0059, h0022, h0062]
    · linarith only [h0008, h0071, h0074, h0011, h0020, h0059, h0022, h0062]
    · norm_num
  exact h0075

private theorem case_312012311 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 2, 3, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0054, h0059, h0061⟩ :=
    cut_312012311_01 X Y dp
      h0016 h0017 h0018 h0019 h0020 h0021 h0022 h0023 h0024 h0025 h0026 h0027
      h0036 h0037 h0038 h0039
  have h0075 :=
    cut_312012311_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0017 h0018 h0020 h0022 h0039 h0050 h0054 h0059 h0061
  exact h0075

/-- Closed corner boxes for `312 / 012 / 311` force a six-point strip. -/
theorem grid_pattern_312012311 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 2, 3, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312012311 x y fit sep).elim

private theorem cut_312021311_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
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
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 140)
    (h0022 : 100 ≤ Y 5)
    (h0024 : 160 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    : X 3 ≤ 228 ∧ X 2 ≤ 169 ∧ 94 < (Y 5 - Y 2) := by
  have h0052 : 59 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 100) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0030, h0031]
    · linarith only [h0026, h0027, h0030, h0031]
    · norm_num
  have h0053 : 219 ≤ X 7 := by
    linarith only [h0052, h0024]
  have h0054 : 83 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 81) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0053, h0029]
    · linarith only [h0016, h0017, h0053, h0029]
    · norm_num
  have h0055 : 143 ≤ Y 7 := by
    linarith only [h0054, h0018]
  have h0056 : 101 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 57) (dp 6 7 (by decide))
    · linarith only [h0025, h0053]
    · linarith only [h0026, h0027, h0055, h0031]
    · linarith only [h0026, h0027, h0055, h0031]
    · norm_num
  have h0058 : 261 ≤ X 7 := by
    linarith only [h0056, h0024]
  have h0059 : 109 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 40) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0055]
    · linarith only [h0016, h0017, h0058, h0029]
    · linarith only [h0016, h0017, h0058, h0029]
    · norm_num
  have h0060 : Y 4 ≤ 91 := by
    linarith only [h0059, h0031]
  have h0064 : 72 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 91) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0014, h0015, h0018, h0060]
    · linarith only [h0014, h0015, h0018, h0060]
    · norm_num
  have h0065 : X 3 ≤ 228 := by
    linarith only [h0064, h0017]
  have h0067 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0068 : X 2 ≤ 169 := by
    linarith only [h0067, h0065]
  have h0069 : 94 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 69) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0022]
    · linarith only [h0008, h0068, h0020, h0021]
    · linarith only [h0008, h0068, h0020, h0021]
    · norm_num
  exact ⟨h0065, h0068, h0069⟩

private theorem cut_312021311_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0023 : Y 5 ≤ 140)
    (h0065 : X 3 ≤ 228)
    (h0068 : X 2 ≤ 169)
    (h0069 : 94 < (Y 5 - Y 2))
    : False := by
  have h0070 : Y 2 ≤ 46 := by
    linarith only [h0069, h0023]
  have h0071 : 107 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 46) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0007, h0010, h0070]
    · linarith only [h0006, h0007, h0010, h0070]
    · norm_num
  have h0073 : 167 ≤ X 2 := by
    linarith only [h0071, h0004]
  have h0074 : False := by
    apply box_conflict (a := 61) (b := 46) (dp 2 3 (by decide))
    · linarith only [h0073, h0068, h0010, h0070, h0012, h0065, h0014, h0015]
    · linarith only [h0073, h0068, h0010, h0070, h0012, h0065, h0014, h0015]
    · linarith only [h0073, h0068, h0010, h0070, h0012, h0065, h0014, h0015]
    · linarith only [h0073, h0068, h0010, h0070, h0012, h0065, h0014, h0015]
    · norm_num
  exact h0074

private theorem case_312021311 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 2, 1, 3, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0065, h0068, h0069⟩ :=
    cut_312021311_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0020 h0021 h0022 h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031
  have h0074 :=
    cut_312021311_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0012 h0014 h0015 h0023 h0065 h0068
      h0069
  exact h0074

/-- Closed corner boxes for `312 / 021 / 311` force a six-point strip. -/
theorem grid_pattern_312021311 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 2, 1, 3, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312021311 x y fit sep).elim

private theorem cut_312031203_01 (X Y : Fin 12 → ℝ)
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

private theorem case_312031203 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 3, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_312031203_01 X Y dp
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031
      h0044 h0045 h0046 h0047
  exact h0055

/-- Closed corner boxes for `312 / 031 / 203` force a six-point strip. -/
theorem grid_pattern_312031203 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 3, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312031203 x y fit sep).elim

private theorem cut_312101212l_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0030 : 200 ≤ Y 7)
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
    (h0048 : X 2 ≤ 150)
    : Y 1 ≤ 26 ∧ 74 ≤ Y 2 ∧ X 1 ≤ 91 ∧ 119 ≤ X 2 ∧ X 9 ≤ 181 ∧ 119 ≤ X 9 ∧ Y 6 ≤ 181 ∧ 59 < (Y 7 - Y 5) := by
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
  have h0055 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0056 : X 9 ≤ 181 := by
    linarith only [h0055, h0041]
  have h0057 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0058 : 119 ≤ X 9 := by
    linarith only [h0057, h0032]
  have h0059 : 59 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0024, h0025, h0040, h0041]
    · linarith only [h0024, h0025, h0040, h0041]
    · norm_num
  have h0060 : Y 6 ≤ 181 := by
    linarith only [h0059, h0043]
  have h0061 : 59 < (Y 7 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 7 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0030]
    · linarith only [h0020, h0021, h0028, h0029]
    · linarith only [h0020, h0021, h0028, h0029]
    · norm_num
  exact ⟨h0050, h0051, h0053, h0054, h0056, h0058, h0060, h0061⟩

private theorem cut_312101212l_02 (X Y : Fin 12 → ℝ)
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
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0031 : Y 7 ≤ 240)
    (h0050 : Y 1 ≤ 26)
    (h0053 : X 1 ≤ 91)
    (h0061 : 59 < (Y 7 - Y 5))
    : Y 5 ≤ 181 ∧ 119 ≤ Y 6 ∧ 72 ≤ Y 0 ∧ 41 ≤ X 5 ∧ 131 ≤ Y 5 ∧ X 0 ≤ 32 := by
  have h0062 : Y 5 ≤ 181 := by
    linarith only [h0061, h0031]
  have h0063 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0016, h0017, h0024, h0025]
    · linarith only [h0016, h0017, h0024, h0025]
    · norm_num
  have h0064 : 119 ≤ Y 6 := by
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
  have h0070 : 41 ≤ X 5 := by
    linarith only [h0069, h0000]
  have h0071 : 59 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 100) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0066]
    · linarith only [h0000, h0001, h0070, h0021]
    · linarith only [h0000, h0001, h0070, h0021]
    · norm_num
  have h0072 : 131 ≤ Y 5 := by
    linarith only [h0071, h0068]
  have h0073 : 59 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 100) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0068, h0003, h0006, h0050]
    · linarith only [h0068, h0003, h0006, h0050]
    · norm_num
  have h0074 : X 0 ≤ 32 := by
    linarith only [h0073, h0053]
  exact ⟨h0062, h0064, h0068, h0070, h0072, h0074⟩

private theorem cut_312101212l_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 60 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0019 : Y 4 ≤ 100)
    (h0021 : X 5 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0030 : 200 ≤ Y 7)
    (h0031 : Y 7 ≤ 240)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 260 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0050 : Y 1 ≤ 26)
    (h0051 : 74 ≤ Y 2)
    (h0053 : X 1 ≤ 91)
    (h0054 : 119 ≤ X 2)
    (h0056 : X 9 ≤ 181)
    (h0058 : 119 ≤ X 9)
    (h0060 : Y 6 ≤ 181)
    (h0062 : Y 5 ≤ 181)
    (h0064 : 119 ≤ Y 6)
    (h0068 : 72 ≤ Y 0)
    (h0070 : 41 ≤ X 5)
    (h0072 : 131 ≤ Y 5)
    (h0074 : X 0 ≤ 32)
    : 20748 ≤ 119 * (X 1 - X 0) + (-146 : ℝ) * (Y 1 - Y 0) ∧ 17879 ≤ 109 * (X 5 - X 0) + 140 * (Y 5 - Y 0) ∧ 20920 ≤ 118 * (X 2 - X 1) + 148 * (Y 2 - Y 1) ∧ 23050 ≤ 171 * (X 3 - X 2) + (-134 : ℝ) * (Y 3 - Y 2) ∧ 18988 ≤ (-128 : ℝ) * (X 5 - X 2) + 138 * (Y 5 - Y 2) ∧ 17600 ≤ 120 * (X 4 - X 3) + 120 * (Y 4 - Y 3) ∧ 11899 ≤ (-60 : ℝ) * (X 6 - X 4) + 140 * (Y 6 - Y 4) ∧ 15771 ≤ (-101 : ℝ) * (X 7 - X 5) + 128 * (Y 7 - Y 5) ∧ 11899 ≤ (-60 : ℝ) * (X 10 - X 6) + 140 * (Y 10 - Y 6) ∧ 17600 ≤ 120 * (X 8 - X 7) + 120 * (Y 8 - Y 7) ∧ 11899 ≤ 140 * (X 9 - X 8) + (-60 : ℝ) * (Y 9 - Y 8) ∧ 11899 ≤ 140 * (X 10 - X 9) + (-60 : ℝ) * (Y 10 - Y 9) ∧ 17600 ≤ 120 * (X 11 - X 10) + 120 * (Y 11 - Y 10) := by
  have h0075 : 20748 ≤ 119 * (X 1 - X 0) + (-146 : ℝ) * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 28) (b := 91) (c := (-100 : ℝ)) (d := (-46 : ℝ))
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0074, h0068, h0003, h0004, h0053, h0006, h0050])
      (by linarith only [h0000, h0074, h0068, h0003, h0004, h0053, h0006, h0050])
      (by linarith only [h0000, h0074, h0068, h0003, h0004, h0053, h0006, h0050])
      (by linarith only [h0000, h0074, h0068, h0003, h0004, h0053, h0006, h0050])
    linarith only [step]
  have h0079 : 17879 ≤ 109 * (X 5 - X 0) + 140 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := 9) (b := 100) (c := 31) (d := 109)
      (dp 0 5 (by decide))
      (by linarith only [h0000, h0074, h0068, h0003, h0070, h0021, h0072, h0062])
      (by linarith only [h0000, h0074, h0068, h0003, h0070, h0021, h0072, h0062])
      (by linarith only [h0000, h0074, h0068, h0003, h0070, h0021, h0072, h0062])
      (by linarith only [h0000, h0074, h0068, h0003, h0070, h0021, h0072, h0062])
    linarith only [step]
  have h0086 : 20920 ≤ 118 * (X 2 - X 1) + 148 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 28) (b := 90) (c := 48) (d := 100)
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0053, h0006, h0050, h0054, h0048, h0051, h0011])
      (by linarith only [h0004, h0053, h0006, h0050, h0054, h0048, h0051, h0011])
      (by linarith only [h0004, h0053, h0006, h0050, h0054, h0048, h0051, h0011])
      (by linarith only [h0004, h0053, h0006, h0050, h0054, h0048, h0051, h0011])
    linarith only [step]
  have h0096 : 23050 ≤ 171 * (X 3 - X 2) + (-134 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 50) (b := 121) (c := (-100 : ℝ)) (d := (-34 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0054, h0048, h0051, h0011, h0012, h0013, h0014, h0015])
      (by linarith only [h0054, h0048, h0051, h0011, h0012, h0013, h0014, h0015])
      (by linarith only [h0054, h0048, h0051, h0011, h0012, h0013, h0014, h0015])
      (by linarith only [h0054, h0048, h0051, h0011, h0012, h0013, h0014, h0015])
    linarith only [step]
  have h0098 : 18988 ≤ (-128 : ℝ) * (X 5 - X 2) + 138 * (Y 5 - Y 2) := by
    have step := scaled_secant (a := (-109 : ℝ)) (b := (-19 : ℝ)) (c := 31) (d := 107)
      (dp 2 5 (by decide))
      (by linarith only [h0054, h0048, h0051, h0011, h0070, h0021, h0072, h0062])
      (by linarith only [h0054, h0048, h0051, h0011, h0070, h0021, h0072, h0062])
      (by linarith only [h0054, h0048, h0051, h0011, h0070, h0021, h0072, h0062])
      (by linarith only [h0054, h0048, h0051, h0011, h0070, h0021, h0072, h0062])
    linarith only [step]
  have h0105 : 17600 ≤ 120 * (X 4 - X 3) + 120 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0013, h0014, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0114 : 11899 ≤ (-60 : ℝ) * (X 6 - X 4) + 140 * (Y 6 - Y 4) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 40) (c := 19) (d := 121)
      (dp 4 6 (by decide))
      (by linarith only [h0016, h0017, h0018, h0019, h0024, h0025, h0064, h0060])
      (by linarith only [h0016, h0017, h0018, h0019, h0024, h0025, h0064, h0060])
      (by linarith only [h0016, h0017, h0018, h0019, h0024, h0025, h0064, h0060])
      (by linarith only [h0016, h0017, h0018, h0019, h0024, h0025, h0064, h0060])
    linarith only [step]
  have h0121 : 15771 ≤ (-101 : ℝ) * (X 7 - X 5) + 128 * (Y 7 - Y 5) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-1 : ℝ)) (c := 19) (d := 109)
      (dp 5 7 (by decide))
      (by linarith only [h0070, h0021, h0072, h0062, h0028, h0029, h0030, h0031])
      (by linarith only [h0070, h0021, h0072, h0062, h0028, h0029, h0030, h0031])
      (by linarith only [h0070, h0021, h0072, h0062, h0028, h0029, h0030, h0031])
      (by linarith only [h0070, h0021, h0072, h0062, h0028, h0029, h0030, h0031])
    linarith only [step]
  have h0129 : 11899 ≤ (-60 : ℝ) * (X 10 - X 6) + 140 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := 40) (c := 19) (d := 121)
      (dp 6 10 (by decide))
      (by linarith only [h0024, h0025, h0064, h0060, h0040, h0041, h0042, h0043])
      (by linarith only [h0024, h0025, h0064, h0060, h0040, h0041, h0042, h0043])
      (by linarith only [h0024, h0025, h0064, h0060, h0040, h0041, h0042, h0043])
      (by linarith only [h0024, h0025, h0064, h0060, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0131 : 17600 ≤ 120 * (X 8 - X 7) + 120 * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
      (by linarith only [h0028, h0029, h0030, h0031, h0032, h0033, h0034, h0035])
    linarith only [step]
  have h0135 : 11899 ≤ 140 * (X 9 - X 8) + (-60 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 19) (b := 121) (c := (-100 : ℝ)) (d := 40)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0058, h0056, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0058, h0056, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0058, h0056, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0058, h0056, h0038, h0039])
    linarith only [step]
  have h0138 : 11899 ≤ 140 * (X 10 - X 9) + (-60 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 19) (b := 121) (c := (-100 : ℝ)) (d := 40)
      (dp 9 10 (by decide))
      (by linarith only [h0058, h0056, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0058, h0056, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0058, h0056, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0058, h0056, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0140 : 17600 ≤ 120 * (X 11 - X 10) + 120 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  exact ⟨h0075, h0079, h0086, h0096, h0098, h0105, h0114, h0121, h0129, h0131, h0135, h0138, h0140⟩

private theorem cut_312101212l_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0004 : 60 ≤ X 1)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 100)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 300)
    (h0021 : X 5 ≤ 100)
    (h0028 : 0 ≤ X 7)
    (h0031 : Y 7 ≤ 240)
    (h0033 : X 8 ≤ 100)
    (h0035 : Y 8 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : X 2 ≤ 150)
    (h0051 : 74 ≤ Y 2)
    (h0062 : Y 5 ≤ 181)
    (h0068 : 72 ≤ Y 0)
    (h0075 : 20748 ≤ 119 * (X 1 - X 0) + (-146 : ℝ) * (Y 1 - Y 0))
    (h0079 : 17879 ≤ 109 * (X 5 - X 0) + 140 * (Y 5 - Y 0))
    (h0086 : 20920 ≤ 118 * (X 2 - X 1) + 148 * (Y 2 - Y 1))
    (h0096 : 23050 ≤ 171 * (X 3 - X 2) + (-134 : ℝ) * (Y 3 - Y 2))
    (h0098 : 18988 ≤ (-128 : ℝ) * (X 5 - X 2) + 138 * (Y 5 - Y 2))
    (h0105 : 17600 ≤ 120 * (X 4 - X 3) + 120 * (Y 4 - Y 3))
    (h0114 : 11899 ≤ (-60 : ℝ) * (X 6 - X 4) + 140 * (Y 6 - Y 4))
    (h0121 : 15771 ≤ (-101 : ℝ) * (X 7 - X 5) + 128 * (Y 7 - Y 5))
    (h0129 : 11899 ≤ (-60 : ℝ) * (X 10 - X 6) + 140 * (Y 10 - Y 6))
    (h0131 : 17600 ≤ 120 * (X 8 - X 7) + 120 * (Y 8 - Y 7))
    (h0135 : 11899 ≤ 140 * (X 9 - X 8) + (-60 : ℝ) * (Y 9 - Y 8))
    (h0138 : 11899 ≤ 140 * (X 10 - X 9) + (-60 : ℝ) * (Y 10 - Y 9))
    (h0140 : 17600 ≤ 120 * (X 11 - X 10) + 120 * (Y 11 - Y 10))
    : 207 ≤ Y 7 ∧ 265 ≤ Y 8 ∧ 160 ≤ Y 5 ∧ X 7 ≤ 16 ∧ 84 ≤ X 5 := by
  have h0142 : 127 ≤ X 2 := by
    linarith only [h0000, h0004, h0006, h0028, h0031, h0075, h0079, h0086, h0098, h0121]
  have h0145 : 52 ≤ X 5 := by
    linarith only [h0000, h0068, h0028, h0031, h0079, h0121]
  have h0146 : 149 ≤ Y 5 := by
    linarith only [h0000, h0068, h0006, h0048, h0075, h0079, h0086, h0098]
  have h0148 : X 7 ≤ 26 := by
    linarith only [h0000, h0006, h0048, h0051, h0033, h0035, h0075, h0079, h0086, h0098, h0121, h0131]
  have h0149 : 207 ≤ Y 7 := by
    linarith only [h0000, h0006, h0048, h0051, h0028, h0075, h0079, h0086, h0098, h0121]
  have h0150 : 265 ≤ Y 8 := by
    linarith only [h0000, h0006, h0051, h0014, h0017, h0028, h0041, h0045, h0047, h0075, h0079, h0086, h0096, h0098, h0105, h0114, h0121, h0129, h0131, h0135, h0138, h0140]
  have h0151 : 72 < (X 5 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 7)) (b := 91) (dp 7 5 (by decide))
    · linarith only [h0148, h0145]
    · linarith only [h0149, h0031, h0146, h0062]
    · linarith only [h0149, h0031, h0146, h0062]
    · norm_num
  have h0152 : 72 ≤ X 5 := by
    linarith only [h0151, h0028]
  have h0153 : 86 < (Y 5 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 5 - X 2)) (b := 78) (by simpa only [add_comm] using dp 2 5 (by decide : (2 : Fin 12) ≠ 5))
    · linarith only [h0011, h0146]
    · linarith only [h0142, h0048, h0152, h0021]
    · linarith only [h0142, h0048, h0152, h0021]
    · norm_num
  have h0155 : 160 ≤ Y 5 := by
    linarith only [h0153, h0051]
  have h0156 : 84 < (X 5 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 7)) (b := 80) (dp 7 5 (by decide))
    · linarith only [h0148, h0152]
    · linarith only [h0149, h0031, h0155, h0062]
    · linarith only [h0149, h0031, h0155, h0062]
    · norm_num
  have h0157 : X 7 ≤ 16 := by
    linarith only [h0156, h0021]
  have h0158 : 84 ≤ X 5 := by
    linarith only [h0156, h0028]
  exact ⟨h0149, h0150, h0155, h0157, h0158⟩

private theorem cut_312101212l_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0021 : X 5 ≤ 100)
    (h0028 : 0 ≤ X 7)
    (h0031 : Y 7 ≤ 240)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0035 : Y 8 ≤ 300)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0056 : X 9 ≤ 181)
    (h0058 : 119 ≤ X 9)
    (h0062 : Y 5 ≤ 181)
    (h0149 : 207 ≤ Y 7)
    (h0150 : 265 ≤ Y 8)
    (h0155 : 160 ≤ Y 5)
    (h0157 : X 7 ≤ 16)
    (h0158 : 84 ≤ X 5)
    : False := by
  have h0159 : 64 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 97) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0062, h0038]
    · linarith only [h0158, h0021, h0058, h0056]
    · linarith only [h0158, h0021, h0058, h0056]
    · norm_num
  have h0160 : 224 ≤ Y 9 := by
    linarith only [h0159, h0155]
  have h0161 : 88 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 76) (dp 8 9 (by decide))
    · linarith only [h0033, h0058]
    · linarith only [h0150, h0035, h0160, h0039]
    · linarith only [h0150, h0035, h0160, h0039]
    · norm_num
  have h0162 : X 8 ≤ 93 := by
    linarith only [h0161, h0056]
  have h0163 : 148 ≤ X 9 := by
    linarith only [h0161, h0032]
  have h0164 : 71 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 92) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0160]
    · linarith only [h0040, h0041, h0163, h0056]
    · linarith only [h0040, h0041, h0163, h0056]
    · norm_num
  have h0166 : 271 ≤ Y 9 := by
    linarith only [h0164, h0042]
  have h0167 : 111 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 35) (dp 8 9 (by decide))
    · linarith only [h0162, h0163]
    · linarith only [h0150, h0035, h0166, h0039]
    · linarith only [h0150, h0035, h0166, h0039]
    · norm_num
  have h0168 : X 8 ≤ 70 := by
    linarith only [h0167, h0056]
  have h0170 : False := by
    apply box_conflict (a := 70) (b := 93) (dp 7 8 (by decide))
    · linarith only [h0028, h0157, h0149, h0031, h0032, h0168, h0150, h0035]
    · linarith only [h0028, h0157, h0149, h0031, h0032, h0168, h0150, h0035]
    · linarith only [h0028, h0157, h0149, h0031, h0032, h0168, h0150, h0035]
    · linarith only [h0028, h0157, h0149, h0031, h0032, h0168, h0150, h0035]
    · norm_num
  exact h0170

private theorem case_312101212l (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0051, h0053, h0054, h0056, h0058, h0060, h0061⟩ :=
    cut_312101212l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0023 h0024 h0025
      h0027 h0028 h0029 h0030 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043 h0048
  obtain ⟨h0062, h0064, h0068, h0070, h0072, h0074⟩ :=
    cut_312101212l_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0006 h0016 h0017 h0018 h0019 h0020 h0021
      h0022 h0024 h0025 h0026 h0031 h0050 h0053 h0061
  obtain ⟨h0075, h0079, h0086, h0096, h0098, h0105, h0114, h0121, h0129, h0131, h0135, h0138, h0140⟩ :=
    cut_312101212l_03 X Y dp
      h0000 h0003 h0004 h0006 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018
      h0019 h0021 h0024 h0025 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035
      h0038 h0039 h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047 h0048 h0050
      h0051 h0053 h0054 h0056 h0058 h0060 h0062 h0064 h0068 h0070 h0072 h0074
  obtain ⟨h0149, h0150, h0155, h0157, h0158⟩ :=
    cut_312101212l_04 X Y dp
      h0000 h0004 h0006 h0011 h0014 h0017 h0021 h0028 h0031 h0033 h0035 h0041
      h0045 h0047 h0048 h0051 h0062 h0068 h0075 h0079 h0086 h0096 h0098 h0105
      h0114 h0121 h0129 h0131 h0135 h0138 h0140
  have h0170 :=
    cut_312101212l_05 X Y dp
      h0021 h0028 h0031 h0032 h0033 h0035 h0038 h0039 h0040 h0041 h0042 h0043
      h0056 h0058 h0062 h0149 h0150 h0155 h0157 h0158
  exact h0170

private theorem cut_312101212r_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_312101212r_02 (X Y : Fin 12 → ℝ)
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

private theorem case_312101212r (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_312101212r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0024
      h0025 h0026 h0027 h0040 h0041 h0042 h0043 h0048
  have h0077 :=
    cut_312101212r_02 X Y dp
      h0011 h0016 h0017 h0019 h0024 h0040 h0041 h0042 h0043 h0048 h0051 h0053
      h0060 h0064 h0068 h0069
  exact h0077

/-- Closed corner boxes for `312 / 101 / 212` force a six-point strip. -/
theorem grid_pattern_312101212 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_312101212l x y fit sep h0).elim
  · exact (case_312101212r x y fit sep h0).elim

private theorem cut_312111202l_01 (X Y : Fin 12 → ℝ)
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
    : 74 ≤ Y 2 ∧ 119 ≤ X 2 ∧ X 6 ≤ 159 ∧ 105 < (Y 6 - Y 2) ∧ Y 2 ≤ 95 := by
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
  have h0062 : Y 2 ≤ 95 := by
    linarith only [h0061, h0027]
  exact ⟨h0051, h0056, h0060, h0061, h0062⟩

private theorem cut_312111202l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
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
    (h0048 : X 2 ≤ 150)
    (h0051 : 74 ≤ Y 2)
    (h0056 : 119 ≤ X 2)
    (h0060 : X 6 ≤ 159)
    (h0061 : 105 < (Y 6 - Y 2))
    (h0062 : Y 2 ≤ 95)
    : False := by
  have h0063 : 179 ≤ Y 6 := by
    linarith only [h0061, h0051]
  have h0066 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0033]
    · linarith only [h0020, h0021, h0032, h0033]
    · norm_num
  have h0067 : Y 5 ≤ 181 := by
    linarith only [h0066, h0035]
  have h0070 : 59 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 100) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0022]
    · linarith only [h0000, h0001, h0020, h0021]
    · linarith only [h0000, h0001, h0020, h0021]
    · norm_num
  have h0071 : 119 ≤ Y 5 := by
    linarith only [h0070, h0002]
  have h0072 : 83 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 81) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0071, h0067, h0063, h0027]
    · linarith only [h0071, h0067, h0063, h0027]
    · norm_num
  have h0073 : X 5 ≤ 76 := by
    linarith only [h0072, h0060]
  have h0074 : 88 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 76) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0067, h0034]
    · linarith only [h0020, h0073, h0032, h0033]
    · linarith only [h0020, h0073, h0032, h0033]
    · norm_num
  have h0075 : Y 5 ≤ 152 := by
    linarith only [h0074, h0035]
  have h0077 : 71 < (X 5 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 0)) (b := 92) (dp 0 5 (by decide))
    · linarith only [h0001, h0020]
    · linarith only [h0002, h0003, h0071, h0075]
    · linarith only [h0002, h0003, h0071, h0075]
    · norm_num
  have h0079 : 71 ≤ X 5 := by
    linarith only [h0077, h0000]
  have h0080 : False := by
    apply box_conflict (a := 79) (b := 78) (dp 2 5 (by decide))
    · linarith only [h0056, h0048, h0051, h0062, h0079, h0073, h0071, h0075]
    · linarith only [h0056, h0048, h0051, h0062, h0079, h0073, h0071, h0075]
    · linarith only [h0056, h0048, h0051, h0062, h0079, h0073, h0071, h0075]
    · linarith only [h0056, h0048, h0051, h0062, h0079, h0073, h0071, h0075]
    · norm_num
  exact h0080

private theorem case_312111202l (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p6 : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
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
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0051, h0056, h0060, h0061, h0062⟩ :=
    cut_312111202l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0024 h0025 h0026 h0027 h0040
      h0041 h0042 h0043 h0048
  have h0080 :=
    cut_312111202l_02 X Y dp
      h0000 h0001 h0002 h0003 h0020 h0021 h0022 h0023 h0024 h0027 h0032 h0033
      h0034 h0035 h0048 h0051 h0056 h0060 h0061 h0062
  exact h0080

private theorem cut_312111202r_01 (X Y : Fin 12 → ℝ)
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
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : 157 ≤ Y 6 ∧ X 6 ≤ 159 ∧ Y 5 ≤ 181 := by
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
  have h0057 : 83 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0053]
    · linarith only [h0048, h0055, h0024, h0025]
    · linarith only [h0048, h0055, h0024, h0025]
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
  have h0063 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0033]
    · linarith only [h0020, h0021, h0032, h0033]
    · norm_num
  have h0064 : Y 5 ≤ 181 := by
    linarith only [h0063, h0035]
  exact ⟨h0058, h0060, h0064⟩

private theorem cut_312111202r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0058 : 157 ≤ Y 6)
    (h0060 : X 6 ≤ 159)
    (h0064 : Y 5 ≤ 181)
    : False := by
  have h0067 : 59 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 100) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0022]
    · linarith only [h0000, h0001, h0020, h0021]
    · linarith only [h0000, h0001, h0020, h0021]
    · norm_num
  have h0068 : 119 ≤ Y 5 := by
    linarith only [h0067, h0002]
  have h0069 : 83 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 81) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0068, h0064, h0058, h0027]
    · linarith only [h0068, h0064, h0058, h0027]
    · norm_num
  have h0070 : X 5 ≤ 76 := by
    linarith only [h0069, h0060]
  have h0071 : 88 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 76) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0064, h0034]
    · linarith only [h0020, h0070, h0032, h0033]
    · linarith only [h0020, h0070, h0032, h0033]
    · norm_num
  have h0072 : Y 5 ≤ 152 := by
    linarith only [h0071, h0035]
  have h0074 : 71 < (X 5 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 0)) (b := 92) (dp 0 5 (by decide))
    · linarith only [h0001, h0020]
    · linarith only [h0002, h0003, h0068, h0072]
    · linarith only [h0002, h0003, h0068, h0072]
    · norm_num
  have h0075 : X 0 ≤ 5 := by
    linarith only [h0074, h0070]
  have h0076 : 71 ≤ X 5 := by
    linarith only [h0074, h0000]
  have h0077 : 76 < (Y 6 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 6 - X 5)) (b := 88) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0072, h0058]
    · linarith only [h0076, h0070, h0024, h0060]
    · linarith only [h0076, h0070, h0024, h0060]
    · norm_num
  have h0078 : Y 5 ≤ 124 := by
    linarith only [h0077, h0027]
  have h0080 : False := by
    apply box_conflict (a := 76) (b := 64) (dp 0 5 (by decide))
    · linarith only [h0000, h0075, h0002, h0003, h0076, h0070, h0068, h0078]
    · linarith only [h0000, h0075, h0002, h0003, h0076, h0070, h0068, h0078]
    · linarith only [h0000, h0075, h0002, h0003, h0076, h0070, h0068, h0078]
    · linarith only [h0000, h0075, h0002, h0003, h0076, h0070, h0068, h0078]
    · norm_num
  exact h0080

private theorem case_312111202r (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0058, h0060, h0064⟩ :=
    cut_312111202r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0023 h0024 h0025
      h0026 h0027 h0032 h0033 h0034 h0035 h0040 h0041 h0042 h0043 h0048
  have h0080 :=
    cut_312111202r_02 X Y dp
      h0000 h0001 h0002 h0003 h0020 h0021 h0022 h0024 h0027 h0032 h0033 h0034
      h0035 h0058 h0060 h0064
  exact h0080

/-- Closed corner boxes for `312 / 111 / 202` force a six-point strip. -/
theorem grid_pattern_312111202 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_312111202l x y fit sep h0).elim
  · exact (case_312111202r x y fit sep h0).elim

def gridPatterns04 : List Pattern := [
  ![1, 2, 2, 2, 0, 1, 1, 1, 3],
  ![1, 2, 2, 2, 0, 1, 2, 0, 2],
  ![1, 2, 2, 3, 0, 0, 1, 3, 3],
  ![2, 1, 2, 0, 1, 1, 3, 3, 1],
  ![2, 1, 2, 1, 0, 2, 1, 2, 1],
  ![2, 1, 2, 1, 1, 1, 2, 0, 3],
  ![2, 1, 2, 2, 0, 1, 1, 1, 3],
  ![2, 1, 3, 0, 0, 3, 2, 2, 1],
  ![2, 1, 3, 0, 1, 1, 2, 2, 1],
  ![2, 1, 3, 0, 1, 3, 2, 2, 0],
  ![2, 1, 3, 1, 0, 1, 1, 2, 2],
  ![2, 1, 3, 1, 1, 1, 1, 1, 3],
  ![2, 1, 3, 1, 1, 1, 2, 0, 2],
  ![3, 1, 2, 0, 1, 2, 3, 1, 1],
  ![3, 1, 2, 0, 2, 1, 3, 1, 1],
  ![3, 1, 2, 0, 3, 1, 2, 0, 3],
  ![3, 1, 2, 1, 0, 1, 2, 1, 2],
  ![3, 1, 2, 1, 1, 1, 2, 0, 2]
]

theorem gridPatterns04_forces_strip {p : Pattern} (hp : p ∈ gridPatterns04)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  simp only [gridPatterns04, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_pattern_122201113 x y fit sep
  · exact grid_pattern_122201202 x y fit sep
  · exact grid_pattern_122300133 x y fit sep
  · exact grid_pattern_212011331 x y fit sep
  · exact grid_pattern_212102121 x y fit sep
  · exact grid_pattern_212111203 x y fit sep
  · exact grid_pattern_212201113 x y fit sep
  · exact grid_pattern_213003221 x y fit sep
  · exact grid_pattern_213011221 x y fit sep
  · exact grid_pattern_213013220 x y fit sep
  · exact grid_pattern_213101122 x y fit sep
  · exact grid_pattern_213111113 x y fit sep
  · exact grid_pattern_213111202 x y fit sep
  · exact grid_pattern_312012311 x y fit sep
  · exact grid_pattern_312021311 x y fit sep
  · exact grid_pattern_312031203 x y fit sep
  · exact grid_pattern_312101212 x y fit sep
  · exact grid_pattern_312111202 x y fit sep

end PackingResearch.Twelve.BottomGrid

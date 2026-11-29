import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

private theorem cut_122101213_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_122101213_02 (X Y : Fin 12 → ℝ)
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

private theorem case_122101213 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 0, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_122101213_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0024 h0025 h0026 h0027 h0044 h0045 h0046 h0047
  have h0069 :=
    cut_122101213_02 X Y dp
      h0008 h0011 h0024 h0027 h0045 h0046 h0047 h0050 h0052 h0057 h0059 h0060
  exact h0069

/-- Closed corner boxes for `122 / 101 / 213` force a six-point strip. -/
theorem grid_pattern_122101213 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 0, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122101213 x y fit sep).elim

private theorem cut_122101312_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_122101312_02 (X Y : Fin 12 → ℝ)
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

private theorem case_122101312 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 0, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_122101312_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0024 h0025 h0026 h0027 h0040 h0041 h0042 h0043
  have h0064 :=
    cut_122101312_02 X Y dp
      h0025 h0027 h0040 h0042 h0043 h0055 h0059 h0060 h0061
  exact h0064

/-- Closed corner boxes for `122 / 101 / 312` force a six-point strip. -/
theorem grid_pattern_122101312 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 0, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122101312 x y fit sep).elim

private theorem cut_122300313_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 40)
    (h0022 : 160 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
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
    : False := by
  have h0048 : 84 < (X 8 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 8 - Y 5)) (b := 80) (dp 5 8 (by decide))
    · linarith only [h0021, h0032]
    · linarith only [h0022, h0023, h0034, h0035]
    · linarith only [h0022, h0023, h0034, h0035]
    · norm_num
  have h0050 : 84 ≤ X 8 := by
    linarith only [h0048, h0020]
  have h0054 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0055 : 143 ≤ X 9 := by
    linarith only [h0054, h0050]
  have h0056 : 64 < (Y 10 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 10 - X 9)) (b := 97) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0039, h0042]
    · linarith only [h0055, h0037, h0040, h0041]
    · linarith only [h0055, h0037, h0040, h0041]
    · norm_num
  have h0057 : Y 9 ≤ 236 := by
    linarith only [h0056, h0043]
  have h0058 : 264 ≤ Y 10 := by
    linarith only [h0056, h0038]
  have h0059 : 109 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 40) (dp 8 9 (by decide))
    · linarith only [h0033, h0055]
    · linarith only [h0034, h0035, h0038, h0057]
    · linarith only [h0034, h0035, h0038, h0057]
    · norm_num
  have h0061 : 193 ≤ X 9 := by
    linarith only [h0059, h0050]
  have h0062 : False := by
    apply box_conflict (a := 47) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0061, h0037, h0038, h0057, h0040, h0041, h0058, h0043]
    · linarith only [h0061, h0037, h0038, h0057, h0040, h0041, h0058, h0043]
    · linarith only [h0061, h0037, h0038, h0057, h0040, h0041, h0058, h0043]
    · linarith only [h0061, h0037, h0038, h0057, h0040, h0041, h0058, h0043]
    · norm_num
  exact h0062

private theorem case_122300313 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 0, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 2 ∧ (8 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((2 : ℕ) : ℝ) ∧ ((8 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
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
  have h0062 :=
    cut_122300313_01 X Y dp
      h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043
  exact h0062

/-- Closed corner boxes for `122 / 300 / 313` force a six-point strip. -/
theorem grid_pattern_122300313 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 0, 3, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122300313 x y fit sep).elim

private theorem cut_122301311_01 (X Y : Fin 12 → ℝ)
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
  have h0056 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0049, h0050, h0037]
    · linarith only [h0020, h0049, h0050, h0037]
    · norm_num
  have h0057 : Y 5 ≤ 181 := by
    linarith only [h0056, h0039]
  have h0059 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0053, h0011, h0014, h0052]
    · linarith only [h0053, h0011, h0014, h0052]
    · norm_num
  have h0060 : X 2 ≤ 181 := by
    linarith only [h0059, h0013]
  have h0068 : 102 < (X 2 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 6)) (b := 56) (dp 6 2 (by decide))
    · linarith only [h0025, h0008]
    · linarith only [h0026, h0027, h0053, h0011]
    · linarith only [h0026, h0027, h0053, h0011]
    · norm_num
  have h0069 : X 6 ≤ 79 := by
    linarith only [h0068, h0060]
  have h0071 : False := by
    apply box_conflict (a := 79) (b := 81) (dp 5 6 (by decide))
    · linarith only [h0020, h0049, h0022, h0057, h0024, h0069, h0026, h0027]
    · linarith only [h0020, h0049, h0022, h0057, h0024, h0069, h0026, h0027]
    · linarith only [h0020, h0049, h0022, h0057, h0024, h0069, h0026, h0027]
    · linarith only [h0020, h0049, h0022, h0057, h0024, h0069, h0026, h0027]
    · norm_num
  exact h0071

private theorem case_122301311 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 1, 3, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  have h0071 :=
    cut_122301311_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023
      h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039
  exact h0071

/-- Closed corner boxes for `122 / 301 / 311` force a six-point strip. -/
theorem grid_pattern_122301311 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 1, 3, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122301311 x y fit sep).elim

private theorem cut_122310302_01 (X Y : Fin 12 → ℝ)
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
    (h0028 : 100 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : False := by
  have h0048 : 84 < (X 9 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 5)) (b := 80) (dp 5 9 (by decide))
    · linarith only [h0021, h0036]
    · linarith only [h0022, h0023, h0038, h0039]
    · linarith only [h0022, h0023, h0038, h0039]
    · norm_num
  have h0050 : 84 ≤ X 9 := by
    linarith only [h0048, h0020]
  have h0051 : 84 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 80) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0008, h0009]
    · linarith only [h0012, h0013, h0008, h0009]
    · norm_num
  have h0053 : 84 ≤ Y 2 := by
    linarith only [h0051, h0014]
  have h0054 : 59 < (Y 7 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 7 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 7 (by decide : (2 : Fin 12) ≠ 7))
    · linarith only [h0011, h0030]
    · linarith only [h0008, h0009, h0028, h0029]
    · linarith only [h0008, h0009, h0028, h0029]
    · norm_num
  have h0055 : 143 ≤ Y 7 := by
    linarith only [h0054, h0053]
  have h0056 : 64 < (X 7 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 9)) (b := 97) (dp 9 7 (by decide))
    · linarith only [h0037, h0028]
    · linarith only [h0038, h0039, h0055, h0031]
    · linarith only [h0038, h0039, h0055, h0031]
    · norm_num
  have h0057 : 148 ≤ X 7 := by
    linarith only [h0056, h0050]
  have h0058 : 104 < (Y 7 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 7 - X 2)) (b := 52) (by simpa only [add_comm] using dp 2 7 (by decide : (2 : Fin 12) ≠ 7))
    · linarith only [h0011, h0055]
    · linarith only [h0008, h0009, h0057, h0029]
    · linarith only [h0008, h0009, h0057, h0029]
    · norm_num
  have h0060 : 188 ≤ Y 7 := by
    linarith only [h0058, h0053]
  have h0061 : False := by
    apply box_conflict (a := 92) (b := 52) (dp 7 10 (by decide))
    · linarith only [h0057, h0029, h0060, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0057, h0029, h0060, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0057, h0029, h0060, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0057, h0029, h0060, h0031, h0040, h0041, h0042, h0043]
    · norm_num
  exact h0061

private theorem case_122310302 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 1, 0, 3, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p7 : (5 : ℝ) ≤ x 7 ∧ x 7 ≤ 10 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((5 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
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
  have h0061 :=
    cut_122310302_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023
      h0028 h0029 h0030 h0031 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  exact h0061

/-- Closed corner boxes for `122 / 310 / 302` force a six-point strip. -/
theorem grid_pattern_122310302 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 1, 0, 3, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122310302 x y fit sep).elim

private theorem cut_133101221_01 (X Y : Fin 12 → ℝ)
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
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    : Y 9 ≤ 216 ∧ 284 ≤ Y 8 ∧ Y 2 ≤ 16 ∧ 84 ≤ Y 3 ∧ 143 ≤ Y 6 ∧ X 8 ≤ 81 ∧ 119 ≤ X 9 ∧ 59 < (X 3 - X 2) ∧ X 2 ≤ 181 := by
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
  have h0051 : 84 < (Y 3 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 3 - X 2)) (b := 80) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0011, h0014]
    · linarith only [h0008, h0009, h0012, h0013]
    · linarith only [h0008, h0009, h0012, h0013]
    · norm_num
  have h0052 : Y 2 ≤ 16 := by
    linarith only [h0051, h0015]
  have h0053 : 84 ≤ Y 3 := by
    linarith only [h0051, h0010]
  have h0054 : 59 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0013, h0024, h0025]
    · linarith only [h0012, h0013, h0024, h0025]
    · norm_num
  have h0055 : 143 ≤ Y 6 := by
    linarith only [h0054, h0053]
  have h0056 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0050, h0035, h0038, h0049]
    · linarith only [h0050, h0035, h0038, h0049]
    · norm_num
  have h0057 : X 8 ≤ 81 := by
    linarith only [h0056, h0037]
  have h0058 : 119 ≤ X 9 := by
    linarith only [h0056, h0032]
  have h0059 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0052, h0053, h0015]
    · linarith only [h0010, h0052, h0053, h0015]
    · norm_num
  have h0060 : X 2 ≤ 181 := by
    linarith only [h0059, h0013]
  exact ⟨h0049, h0050, h0052, h0053, h0055, h0057, h0058, h0059, h0060⟩

private theorem cut_133101221_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0008 : 160 ≤ X 2)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0027 : Y 6 ≤ 200)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 200 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0049 : Y 9 ≤ 216)
    (h0053 : 84 ≤ Y 3)
    (h0055 : 143 ≤ Y 6)
    (h0058 : 119 ≤ X 9)
    (h0059 : 59 < (X 3 - X 2))
    : 219 ≤ X 3 ∧ 167 ≤ Y 6 ∧ 224 ≤ X 6 ∧ 255 ≤ Y 11 ∧ 107 < (X 11 - X 10) ∧ X 10 ≤ 193 := by
  have h0061 : 219 ≤ X 3 := by
    linarith only [h0059, h0008]
  have h0062 : 83 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0055]
    · linarith only [h0061, h0013, h0024, h0025]
    · linarith only [h0061, h0013, h0024, h0025]
    · norm_num
  have h0063 : 167 ≤ Y 6 := by
    linarith only [h0062, h0053]
  have h0064 : 59 < (Y 11 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 11 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0027, h0046]
    · linarith only [h0024, h0025, h0044, h0045]
    · linarith only [h0024, h0025, h0044, h0045]
    · norm_num
  have h0065 : 226 ≤ Y 11 := by
    linarith only [h0064, h0063]
  have h0066 : 90 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 74) (dp 10 11 (by decide))
    · linarith only [h0041, h0044]
    · linarith only [h0042, h0043, h0065, h0047]
    · linarith only [h0042, h0043, h0065, h0047]
    · norm_num
  have h0067 : 250 ≤ X 11 := by
    linarith only [h0066, h0040]
  have h0068 : 105 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 49) (dp 9 6 (by decide))
    · linarith only [h0037, h0024]
    · linarith only [h0038, h0049, h0063, h0027]
    · linarith only [h0038, h0049, h0063, h0027]
    · norm_num
  have h0069 : 224 ≤ X 6 := by
    linarith only [h0068, h0058]
  have h0070 : 88 < (Y 11 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 11 - X 6)) (b := 76) (by simpa only [add_comm] using dp 6 11 (by decide : (6 : Fin 12) ≠ 11))
    · linarith only [h0027, h0065]
    · linarith only [h0069, h0025, h0067, h0045]
    · linarith only [h0069, h0025, h0067, h0045]
    · norm_num
  have h0071 : 255 ≤ Y 11 := by
    linarith only [h0070, h0063]
  have h0072 : 107 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 45) (dp 10 11 (by decide))
    · linarith only [h0041, h0067]
    · linarith only [h0042, h0043, h0071, h0047]
    · linarith only [h0042, h0043, h0071, h0047]
    · norm_num
  have h0073 : X 10 ≤ 193 := by
    linarith only [h0072, h0045]
  exact ⟨h0061, h0063, h0069, h0071, h0072, h0073⟩

private theorem cut_133101221_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0006 : 60 ≤ Y 1)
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
    (h0035 : Y 8 ≤ 300)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0040 : 160 ≤ X 10)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0049 : Y 9 ≤ 216)
    (h0050 : 284 ≤ Y 8)
    (h0057 : X 8 ≤ 81)
    (h0058 : 119 ≤ X 9)
    (h0072 : 107 < (X 11 - X 10))
    (h0073 : X 10 ≤ 193)
    : 267 ≤ X 11 ∧ Y 9 ≤ 210 ∧ 290 ≤ Y 10 ∧ X 9 ≤ 134 ∧ 178 ≤ X 10 ∧ Y 7 ≤ 217 ∧ Y 5 ≤ 158 ∧ X 5 ≤ 77 := by
  have h0074 : 267 ≤ X 11 := by
    linarith only [h0072, h0040]
  have h0075 : 90 < (Y 10 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 10 - X 9)) (b := 74) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0049, h0042]
    · linarith only [h0058, h0037, h0040, h0073]
    · linarith only [h0058, h0037, h0040, h0073]
    · norm_num
  have h0076 : Y 9 ≤ 210 := by
    linarith only [h0075, h0043]
  have h0077 : 290 ≤ Y 10 := by
    linarith only [h0075, h0038]
  have h0078 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0076, h0077, h0043]
    · linarith only [h0038, h0076, h0077, h0043]
    · norm_num
  have h0079 : X 9 ≤ 134 := by
    linarith only [h0078, h0073]
  have h0080 : 178 ≤ X 10 := by
    linarith only [h0078, h0058]
  have h0081 : 83 < (Y 8 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 8 - X 7)) (b := 81) (by simpa only [add_comm] using dp 7 8 (by decide : (7 : Fin 12) ≠ 8))
    · linarith only [h0031, h0050]
    · linarith only [h0028, h0029, h0032, h0057]
    · linarith only [h0028, h0029, h0032, h0057]
    · norm_num
  have h0082 : Y 7 ≤ 217 := by
    linarith only [h0081, h0035]
  have h0083 : 59 < (Y 7 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 7 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0030]
    · linarith only [h0020, h0021, h0028, h0029]
    · linarith only [h0020, h0021, h0028, h0029]
    · norm_num
  have h0084 : Y 5 ≤ 158 := by
    linarith only [h0083, h0082]
  have h0085 : 63 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 98) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0022, h0084, h0006, h0007]
    · linarith only [h0022, h0084, h0006, h0007]
    · norm_num
  have h0086 : X 5 ≤ 77 := by
    linarith only [h0085, h0005]
  exact ⟨h0074, h0076, h0077, h0079, h0080, h0082, h0084, h0086⟩

private theorem cut_133101221_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 160 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0022 : 100 ≤ Y 5)
    (h0025 : X 6 ≤ 300)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0030 : 200 ≤ Y 7)
    (h0038 : 200 ≤ Y 9)
    (h0052 : Y 2 ≤ 16)
    (h0053 : 84 ≤ Y 3)
    (h0058 : 119 ≤ X 9)
    (h0060 : X 2 ≤ 181)
    (h0061 : 219 ≤ X 3)
    (h0063 : 167 ≤ Y 6)
    (h0069 : 224 ≤ X 6)
    (h0076 : Y 9 ≤ 210)
    (h0079 : X 9 ≤ 134)
    (h0082 : Y 7 ≤ 217)
    (h0084 : Y 5 ≤ 158)
    (h0086 : X 5 ≤ 77)
    : X 5 ≤ 47 ∧ Y 5 ≤ 111 ∧ 206 ≤ Y 7 ∧ 19620 ≤ 101 * (X 2 - X 1) + (-144 : ℝ) * (Y 2 - Y 1) ∧ 21020 ≤ (-193 : ℝ) * (X 5 - X 1) + 51 * (Y 5 - Y 1) ∧ 27886 ≤ 13 * (X 9 - X 1) + 250 * (Y 9 - Y 1) ∧ 23440 ≤ 118 * (X 3 - X 2) + 168 * (Y 3 - Y 2) ∧ 19620 ≤ 101 * (X 4 - X 3) + (-144 : ℝ) * (Y 4 - Y 3) ∧ 20076 ≤ 65 * (X 6 - X 3) + 183 * (Y 6 - Y 3) := by
  have h0087 : 87 < (Y 7 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 7 - X 5)) (b := 77) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0084, h0030]
    · linarith only [h0020, h0086, h0028, h0029]
    · linarith only [h0020, h0086, h0028, h0029]
    · norm_num
  have h0088 : Y 5 ≤ 130 := by
    linarith only [h0087, h0082]
  have h0089 : 93 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 70) (dp 5 1 (by decide))
    · linarith only [h0086, h0004]
    · linarith only [h0022, h0088, h0006, h0007]
    · linarith only [h0022, h0088, h0006, h0007]
    · norm_num
  have h0090 : X 5 ≤ 47 := by
    linarith only [h0089, h0005]
  have h0093 : 106 < (Y 7 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 7 - X 5)) (b := 47) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0088, h0030]
    · linarith only [h0020, h0090, h0028, h0029]
    · linarith only [h0020, h0090, h0028, h0029]
    · norm_num
  have h0094 : Y 5 ≤ 111 := by
    linarith only [h0093, h0082]
  have h0095 : 206 ≤ Y 7 := by
    linarith only [h0093, h0022]
  have h0107 : 19620 ≤ 101 * (X 2 - X 1) + (-144 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 20) (b := 81) (c := (-100 : ℝ)) (d := (-44 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0005, h0006, h0007, h0008, h0060, h0010, h0052])
      (by linarith only [h0004, h0005, h0006, h0007, h0008, h0060, h0010, h0052])
      (by linarith only [h0004, h0005, h0006, h0007, h0008, h0060, h0010, h0052])
      (by linarith only [h0004, h0005, h0006, h0007, h0008, h0060, h0010, h0052])
    linarith only [step]
  have h0110 : 21020 ≤ (-193 : ℝ) * (X 5 - X 1) + 51 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-140 : ℝ)) (b := (-53 : ℝ)) (c := 0) (d := 51)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0005, h0006, h0007, h0020, h0090, h0022, h0094])
      (by linarith only [h0004, h0005, h0006, h0007, h0020, h0090, h0022, h0094])
      (by linarith only [h0004, h0005, h0006, h0007, h0020, h0090, h0022, h0094])
      (by linarith only [h0004, h0005, h0006, h0007, h0020, h0090, h0022, h0094])
    linarith only [step]
  have h0114 : 27886 ≤ 13 * (X 9 - X 1) + 250 * (Y 9 - Y 1) := by
    have step := scaled_secant (a := (-21 : ℝ)) (b := 34) (c := 100) (d := 150)
      (dp 1 9 (by decide))
      (by linarith only [h0004, h0005, h0006, h0007, h0058, h0079, h0038, h0076])
      (by linarith only [h0004, h0005, h0006, h0007, h0058, h0079, h0038, h0076])
      (by linarith only [h0004, h0005, h0006, h0007, h0058, h0079, h0038, h0076])
      (by linarith only [h0004, h0005, h0006, h0007, h0058, h0079, h0038, h0076])
    linarith only [step]
  have h0117 : 23440 ≤ 118 * (X 3 - X 2) + 168 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 38) (b := 80) (c := 68) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0008, h0060, h0010, h0052, h0061, h0013, h0053, h0015])
      (by linarith only [h0008, h0060, h0010, h0052, h0061, h0013, h0053, h0015])
      (by linarith only [h0008, h0060, h0010, h0052, h0061, h0013, h0053, h0015])
      (by linarith only [h0008, h0060, h0010, h0052, h0061, h0013, h0053, h0015])
    linarith only [step]
  have h0126 : 19620 ≤ 101 * (X 4 - X 3) + (-144 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 81) (c := (-100 : ℝ)) (d := (-44 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0061, h0013, h0053, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0061, h0013, h0053, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0061, h0013, h0053, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0061, h0013, h0053, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0128 : 20076 ≤ 65 * (X 6 - X 3) + 183 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-16 : ℝ)) (b := 81) (c := 67) (d := 116)
      (dp 3 6 (by decide))
      (by linarith only [h0061, h0013, h0053, h0015, h0069, h0025, h0063, h0027])
      (by linarith only [h0061, h0013, h0053, h0015, h0069, h0025, h0063, h0027])
      (by linarith only [h0061, h0013, h0053, h0015, h0069, h0025, h0063, h0027])
      (by linarith only [h0061, h0013, h0053, h0015, h0069, h0025, h0063, h0027])
    linarith only [step]
  exact ⟨h0090, h0094, h0095, h0107, h0110, h0114, h0117, h0126, h0128⟩

private theorem cut_133101221_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 240)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 100 ≤ Y 5)
    (h0025 : X 6 ≤ 300)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0032 : 60 ≤ X 8)
    (h0035 : Y 8 ≤ 300)
    (h0038 : 200 ≤ Y 9)
    (h0043 : Y 10 ≤ 300)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0050 : 284 ≤ Y 8)
    (h0057 : X 8 ≤ 81)
    (h0058 : 119 ≤ X 9)
    (h0060 : X 2 ≤ 181)
    (h0063 : 167 ≤ Y 6)
    (h0069 : 224 ≤ X 6)
    (h0071 : 255 ≤ Y 11)
    (h0073 : X 10 ≤ 193)
    (h0074 : 267 ≤ X 11)
    (h0076 : Y 9 ≤ 210)
    (h0077 : 290 ≤ Y 10)
    (h0079 : X 9 ≤ 134)
    (h0080 : 178 ≤ X 10)
    (h0082 : Y 7 ≤ 217)
    (h0090 : X 5 ≤ 47)
    (h0094 : Y 5 ≤ 111)
    (h0095 : 206 ≤ Y 7)
    (h0107 : 19620 ≤ 101 * (X 2 - X 1) + (-144 : ℝ) * (Y 2 - Y 1))
    (h0110 : 21020 ≤ (-193 : ℝ) * (X 5 - X 1) + 51 * (Y 5 - Y 1))
    (h0114 : 27886 ≤ 13 * (X 9 - X 1) + 250 * (Y 9 - Y 1))
    (h0117 : 23440 ≤ 118 * (X 3 - X 2) + 168 * (Y 3 - Y 2))
    (h0126 : 19620 ≤ 101 * (X 4 - X 3) + (-144 : ℝ) * (Y 4 - Y 3))
    (h0128 : 20076 ≤ 65 * (X 6 - X 3) + 183 * (Y 6 - Y 3))
    : False := by
  have h0142 : 22835 ≤ (-7 : ℝ) * (X 7 - X 5) + 212 * (Y 7 - Y 5) := by
    have step := scaled_secant (a := (-47 : ℝ)) (b := 40) (c := 95) (d := 117)
      (dp 5 7 (by decide))
      (by linarith only [h0020, h0090, h0022, h0094, h0028, h0029, h0095, h0082])
      (by linarith only [h0020, h0090, h0022, h0094, h0028, h0029, h0095, h0082])
      (by linarith only [h0020, h0090, h0022, h0094, h0028, h0029, h0095, h0082])
      (by linarith only [h0020, h0090, h0022, h0094, h0028, h0029, h0095, h0082])
    linarith only [step]
  have h0151 : 18407 ≤ 43 * (X 11 - X 6) + 188 * (Y 11 - Y 6) := by
    have step := scaled_secant (a := (-33 : ℝ)) (b := 76) (c := 55) (d := 133)
      (dp 6 11 (by decide))
      (by linarith only [h0069, h0025, h0063, h0027, h0074, h0045, h0071, h0047])
      (by linarith only [h0069, h0025, h0063, h0027, h0074, h0045, h0071, h0047])
      (by linarith only [h0069, h0025, h0063, h0027, h0074, h0045, h0071, h0047])
      (by linarith only [h0069, h0025, h0063, h0027, h0074, h0045, h0071, h0047])
    linarith only [step]
  have h0152 : 21518 ≤ 101 * (X 8 - X 7) + 161 * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 20) (b := 81) (c := 67) (d := 94)
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0095, h0082, h0032, h0057, h0050, h0035])
      (by linarith only [h0028, h0029, h0095, h0082, h0032, h0057, h0050, h0035])
      (by linarith only [h0028, h0029, h0095, h0082, h0032, h0057, h0050, h0035])
      (by linarith only [h0028, h0029, h0095, h0082, h0032, h0057, h0050, h0035])
    linarith only [step]
  have h0156 : 23812 ≤ 112 * (X 9 - X 8) + (-174 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 38) (b := 74) (c := (-100 : ℝ)) (d := (-74 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0057, h0050, h0035, h0058, h0079, h0038, h0076])
      (by linarith only [h0032, h0057, h0050, h0035, h0058, h0079, h0038, h0076])
      (by linarith only [h0032, h0057, h0050, h0035, h0058, h0079, h0038, h0076])
      (by linarith only [h0032, h0057, h0050, h0035, h0058, h0079, h0038, h0076])
    linarith only [step]
  have h0159 : 24856 ≤ 118 * (X 10 - X 9) + 180 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 44) (b := 74) (c := 80) (d := 100)
      (dp 9 10 (by decide))
      (by linarith only [h0058, h0079, h0038, h0076, h0080, h0073, h0077, h0043])
      (by linarith only [h0058, h0079, h0038, h0076, h0080, h0073, h0077, h0043])
      (by linarith only [h0058, h0079, h0038, h0076, h0080, h0073, h0077, h0043])
      (by linarith only [h0058, h0079, h0038, h0076, h0080, h0073, h0077, h0043])
    linarith only [step]
  have h0161 : 22178 ≤ 196 * (X 11 - X 10) + (-35 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 74) (b := 122) (c := (-45 : ℝ)) (d := 10)
      (dp 10 11 (by decide))
      (by linarith only [h0080, h0073, h0077, h0043, h0074, h0045, h0071, h0047])
      (by linarith only [h0080, h0073, h0077, h0043, h0074, h0045, h0071, h0047])
      (by linarith only [h0080, h0073, h0077, h0043, h0074, h0045, h0071, h0047])
      (by linarith only [h0080, h0073, h0077, h0043, h0074, h0045, h0071, h0047])
    linarith only [step]
  have h0174 : X 5 ≤ 11 := by
    linarith only [h0060, h0010, h0013, h0022, h0025, h0028, h0035, h0043, h0045, h0107, h0110, h0114, h0117, h0128, h0142, h0151, h0152, h0156, h0159, h0161]
  have h0175 : Y 5 ≤ 106 := by
    linarith only [h0010, h0017, h0018, h0020, h0025, h0028, h0035, h0038, h0043, h0045, h0107, h0110, h0114, h0117, h0126, h0128, h0142, h0151, h0152, h0156, h0159, h0161]
  have h0178 : X 7 ≤ 9 := by
    linarith only [h0010, h0017, h0018, h0020, h0022, h0025, h0035, h0038, h0043, h0045, h0107, h0110, h0114, h0117, h0126, h0128, h0142, h0151, h0152, h0156, h0159, h0161]
  have h0179 : 207 ≤ Y 7 := by
    linarith only [h0060, h0010, h0013, h0022, h0025, h0028, h0035, h0043, h0045, h0107, h0110, h0114, h0117, h0128, h0142, h0151, h0152, h0156, h0159, h0161]
  have h0180 : Y 7 ≤ 214 := by
    linarith only [h0010, h0017, h0018, h0020, h0025, h0028, h0035, h0038, h0043, h0045, h0107, h0110, h0114, h0117, h0126, h0128, h0142, h0151, h0152, h0156, h0159, h0161]
  have h0192 : False := by
    apply box_conflict (a := 11) (b := 114) (dp 5 7 (by decide))
    · linarith only [h0020, h0174, h0022, h0175, h0028, h0178, h0179, h0180]
    · linarith only [h0020, h0174, h0022, h0175, h0028, h0178, h0179, h0180]
    · linarith only [h0020, h0174, h0022, h0175, h0028, h0178, h0179, h0180]
    · linarith only [h0020, h0174, h0022, h0175, h0028, h0178, h0179, h0180]
    · norm_num
  exact h0192

private theorem case_133101221 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 0, 1, 2, 2, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0049, h0050, h0052, h0053, h0055, h0057, h0058, h0059, h0060⟩ :=
    cut_133101221_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0032
      h0033 h0034 h0035 h0036 h0037 h0038 h0039
  obtain ⟨h0061, h0063, h0069, h0071, h0072, h0073⟩ :=
    cut_133101221_02 X Y dp
      h0008 h0013 h0015 h0024 h0025 h0027 h0037 h0038 h0040 h0041 h0042 h0043
      h0044 h0045 h0046 h0047 h0049 h0053 h0055 h0058 h0059
  obtain ⟨h0074, h0076, h0077, h0079, h0080, h0082, h0084, h0086⟩ :=
    cut_133101221_03 X Y dp
      h0004 h0005 h0006 h0007 h0020 h0021 h0022 h0023 h0028 h0029 h0030 h0031
      h0032 h0035 h0037 h0038 h0040 h0042 h0043 h0049 h0050 h0057 h0058 h0072
      h0073
  obtain ⟨h0090, h0094, h0095, h0107, h0110, h0114, h0117, h0126, h0128⟩ :=
    cut_133101221_04 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0013 h0015 h0016 h0017 h0018 h0019
      h0020 h0022 h0025 h0027 h0028 h0029 h0030 h0038 h0052 h0053 h0058 h0060
      h0061 h0063 h0069 h0076 h0079 h0082 h0084 h0086
  have h0192 :=
    cut_133101221_05 X Y dp
      h0010 h0013 h0017 h0018 h0020 h0022 h0025 h0027 h0028 h0029 h0032 h0035
      h0038 h0043 h0045 h0047 h0050 h0057 h0058 h0060 h0063 h0069 h0071 h0073
      h0074 h0076 h0077 h0079 h0080 h0082 h0090 h0094 h0095 h0107 h0110 h0114
      h0117 h0126 h0128
  exact h0192

/-- Closed corner boxes for `133 / 101 / 221` force a six-point strip. -/
theorem grid_pattern_133101221 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 1, 0, 1, 2, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133101221 x y fit sep).elim

private theorem cut_133200133_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0008 : 800 ≤ X 2)
    (h0009 : X 2 ≤ 1000)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 200)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0025 : X 6 ≤ 500)
    (h0026 : 800 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0036 : 800 ≤ X 9)
    (h0037 : X 9 ≤ 1000)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1200)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1300 ≤ Y 10)
    (h0043 : Y 10 ≤ 1500)
    : Y 9 ≤ 1076 ∧ 1424 ≤ Y 10 ∧ Y 2 ≤ 76 ∧ 424 ≤ Y 3 ∧ X 9 ≤ 901 ∧ 1099 ≤ X 10 ∧ X 2 ≤ 901 ∧ 1099 ≤ X 3 ∧ 513 < (X 9 - X 6) := by
  have h0048 : 424 < (Y 10 - Y 9) := by
    apply directed_gap (s := 100) (v := (X 10 - X 9)) (b := 400) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0039, h0042]
    · linarith only [h0036, h0037, h0040, h0041]
    · linarith only [h0036, h0037, h0040, h0041]
    · norm_num
  have h0049 : Y 9 ≤ 1076 := by
    linarith only [h0048, h0043]
  have h0050 : 1424 ≤ Y 10 := by
    linarith only [h0048, h0038]
  have h0051 : 424 < (Y 3 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 3 - X 2)) (b := 400) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0011, h0014]
    · linarith only [h0008, h0009, h0012, h0013]
    · linarith only [h0008, h0009, h0012, h0013]
    · norm_num
  have h0052 : Y 2 ≤ 76 := by
    linarith only [h0051, h0015]
  have h0053 : 424 ≤ Y 3 := by
    linarith only [h0051, h0010]
  have h0054 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0049, h0050, h0043]
    · linarith only [h0038, h0049, h0050, h0043]
    · norm_num
  have h0055 : X 9 ≤ 901 := by
    linarith only [h0054, h0041]
  have h0056 : 1099 ≤ X 10 := by
    linarith only [h0054, h0036]
  have h0057 : 299 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 500) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0052, h0053, h0015]
    · linarith only [h0010, h0052, h0053, h0015]
    · norm_num
  have h0058 : X 2 ≤ 901 := by
    linarith only [h0057, h0013]
  have h0059 : 1099 ≤ X 3 := by
    linarith only [h0057, h0008]
  have h0060 : 513 < (X 9 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 6)) (b := 276) (dp 6 9 (by decide))
    · linarith only [h0025, h0036]
    · linarith only [h0026, h0027, h0038, h0049]
    · linarith only [h0026, h0027, h0038, h0049]
    · norm_num
  exact ⟨h0049, h0050, h0052, h0053, h0055, h0056, h0058, h0059, h0060⟩

private theorem cut_133200133_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 500)
    (h0003 : Y 0 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 700)
    (h0024 : 300 ≤ X 6)
    (h0026 : 800 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 500)
    (h0030 : 1000 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 500 ≤ X 8)
    (h0033 : X 8 ≤ 700)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0049 : Y 9 ≤ 1076)
    (h0055 : X 9 ≤ 901)
    (h0060 : 513 < (X 9 - X 6))
    : X 6 ≤ 388 ∧ 813 ≤ X 9 ∧ Y 5 ≤ 565 ∧ 935 ≤ Y 6 ∧ 1370 ≤ Y 7 ∧ X 7 ≤ 153 ∧ 547 ≤ X 8 ∧ Y 0 ≤ 266 ∧ 463 < (Y 8 - Y 9) := by
  have h0061 : X 6 ≤ 388 := by
    linarith only [h0060, h0055]
  have h0062 : 813 ≤ X 9 := by
    linarith only [h0060, h0024]
  have h0063 : 435 < (Y 6 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 6 - X 5)) (b := 388) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0023, h0026]
    · linarith only [h0020, h0021, h0024, h0061]
    · linarith only [h0020, h0021, h0024, h0061]
    · norm_num
  have h0064 : Y 5 ≤ 565 := by
    linarith only [h0063, h0027]
  have h0065 : 935 ≤ Y 6 := by
    linarith only [h0063, h0022]
  have h0066 : 435 < (Y 7 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 7 - X 6)) (b := 388) (by simpa only [add_comm] using dp 6 7 (by decide : (6 : Fin 12) ≠ 7))
    · linarith only [h0027, h0030]
    · linarith only [h0024, h0061, h0028, h0029]
    · linarith only [h0024, h0061, h0028, h0029]
    · norm_num
  have h0067 : 1370 ≤ Y 7 := by
    linarith only [h0066, h0065]
  have h0068 : 547 < (X 8 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 7)) (b := 200) (dp 7 8 (by decide))
    · linarith only [h0029, h0032]
    · linarith only [h0067, h0031, h0034, h0035]
    · linarith only [h0067, h0031, h0034, h0035]
    · norm_num
  have h0069 : X 7 ≤ 153 := by
    linarith only [h0068, h0033]
  have h0070 : 547 ≤ X 8 := by
    linarith only [h0068, h0028]
  have h0071 : 299 < (Y 5 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 5 - X 0)) (b := 500) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0022]
    · linarith only [h0000, h0001, h0020, h0021]
    · linarith only [h0000, h0001, h0020, h0021]
    · norm_num
  have h0072 : Y 0 ≤ 266 := by
    linarith only [h0071, h0064]
  have h0073 : 463 < (Y 8 - Y 9) := by
    apply directed_gap (s := 100) (v := (X 8 - X 9)) (b := 354) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0049, h0034]
    · linarith only [h0062, h0055, h0070, h0033]
    · linarith only [h0062, h0055, h0070, h0033]
    · norm_num
  exact ⟨h0061, h0062, h0064, h0065, h0067, h0069, h0070, h0072, h0073⟩

private theorem cut_133200133_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0013 : X 3 ≤ 1200)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 200)
    (h0028 : 0 ≤ X 7)
    (h0031 : Y 7 ≤ 1500)
    (h0033 : X 8 ≤ 700)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0047 : Y 11 ≤ 1200)
    (h0050 : 1424 ≤ Y 10)
    (h0053 : 424 ≤ Y 3)
    (h0055 : X 9 ≤ 901)
    (h0056 : 1099 ≤ X 10)
    (h0059 : 1099 ≤ X 3)
    (h0062 : 813 ≤ X 9)
    (h0067 : 1370 ≤ Y 7)
    (h0069 : X 7 ≤ 153)
    (h0070 : 547 ≤ X 8)
    (h0073 : 463 < (Y 8 - Y 9))
    : Y 9 ≤ 1037 ∧ 1463 ≤ Y 8 ∧ X 8 ≤ 602 ∧ 846 ≤ X 9 ∧ X 7 ≤ 34 ∧ 568 ≤ X 8 ∧ Y 11 ≤ 1077 ∧ 1423 ≤ X 11 ∧ 423 < (Y 3 - Y 4) := by
  have h0074 : Y 9 ≤ 1037 := by
    linarith only [h0073, h0035]
  have h0075 : 1463 ≤ Y 8 := by
    linarith only [h0073, h0038]
  have h0076 : 299 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 500) (dp 8 9 (by decide))
    · linarith only [h0033, h0062]
    · linarith only [h0075, h0035, h0038, h0074]
    · linarith only [h0075, h0035, h0038, h0074]
    · norm_num
  have h0077 : X 8 ≤ 602 := by
    linarith only [h0076, h0055]
  have h0078 : 846 ≤ X 9 := by
    linarith only [h0076, h0070]
  have h0079 : 568 < (X 8 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 7)) (b := 130) (dp 7 8 (by decide))
    · linarith only [h0069, h0070]
    · linarith only [h0067, h0031, h0075, h0035]
    · linarith only [h0067, h0031, h0075, h0035]
    · norm_num
  have h0080 : X 7 ≤ 34 := by
    linarith only [h0079, h0077]
  have h0081 : 568 ≤ X 8 := by
    linarith only [h0079, h0028]
  have h0082 : 423 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 401) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0050]
    · linarith only [h0044, h0045, h0056, h0041]
    · linarith only [h0044, h0045, h0056, h0041]
    · norm_num
  have h0083 : Y 11 ≤ 1077 := by
    linarith only [h0082, h0043]
  have h0084 : 577 < (X 11 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 9)) (b := 77) (dp 9 11 (by decide))
    · linarith only [h0055, h0044]
    · linarith only [h0038, h0074, h0046, h0083]
    · linarith only [h0038, h0074, h0046, h0083]
    · norm_num
  have h0085 : 1423 ≤ X 11 := by
    linarith only [h0084, h0078]
  have h0086 : 423 < (Y 3 - Y 4) := by
    apply directed_gap (s := 100) (v := (X 3 - X 4)) (b := 401) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0019, h0053]
    · linarith only [h0016, h0017, h0059, h0013]
    · linarith only [h0016, h0017, h0059, h0013]
    · norm_num
  exact ⟨h0074, h0075, h0077, h0078, h0080, h0081, h0083, h0085, h0086⟩

private theorem cut_133200133_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 500)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 500 ≤ X 1)
    (h0005 : X 1 ≤ 700)
    (h0006 : 300 ≤ Y 1)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 800 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0015 : Y 3 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 500 ≤ Y 5)
    (h0052 : Y 2 ≤ 76)
    (h0058 : X 2 ≤ 901)
    (h0064 : Y 5 ≤ 565)
    (h0072 : Y 0 ≤ 266)
    (h0086 : 423 < (Y 3 - Y 4))
    : Y 4 ≤ 77 ∧ 423 ≤ Y 1 ∧ X 5 ≤ 135 ∧ 565 ≤ X 1 ∧ X 1 ≤ 602 ∧ 864 ≤ X 2 ∧ X 0 ≤ 303 ∧ Y 0 ≤ 67 := by
  have h0087 : Y 4 ≤ 77 := by
    linarith only [h0086, h0015]
  have h0088 : 423 < (Y 1 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 1 - X 2)) (b := 401) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0052, h0006]
    · linarith only [h0008, h0058, h0004, h0005]
    · linarith only [h0008, h0058, h0004, h0005]
    · norm_num
  have h0089 : 423 ≤ Y 1 := by
    linarith only [h0088, h0010]
  have h0090 : 565 < (X 1 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 5)) (b := 142) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0022, h0064, h0089, h0007]
    · linarith only [h0022, h0064, h0089, h0007]
    · norm_num
  have h0091 : X 5 ≤ 135 := by
    linarith only [h0090, h0005]
  have h0092 : 565 ≤ X 1 := by
    linarith only [h0090, h0020]
  have h0093 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0089, h0007, h0010, h0052]
    · linarith only [h0089, h0007, h0010, h0052]
    · norm_num
  have h0094 : X 1 ≤ 602 := by
    linarith only [h0093, h0058]
  have h0095 : 864 ≤ X 2 := by
    linarith only [h0093, h0092]
  have h0096 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0001, h0092]
    · linarith only [h0002, h0072, h0089, h0007]
    · linarith only [h0002, h0072, h0089, h0007]
    · norm_num
  have h0097 : X 0 ≤ 303 := by
    linarith only [h0096, h0094]
  have h0098 : 498 < (Y 5 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 5 - X 0)) (b := 303) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0072, h0022]
    · linarith only [h0000, h0097, h0020, h0091]
    · linarith only [h0000, h0097, h0020, h0091]
    · norm_num
  have h0099 : Y 0 ≤ 67 := by
    linarith only [h0098, h0064]
  exact ⟨h0087, h0089, h0091, h0092, h0094, h0095, h0097, h0099⟩

private theorem cut_133200133_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0031 : Y 7 ≤ 1500)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0052 : Y 2 ≤ 76)
    (h0053 : 424 ≤ Y 3)
    (h0055 : X 9 ≤ 901)
    (h0058 : X 2 ≤ 901)
    (h0059 : 1099 ≤ X 3)
    (h0061 : X 6 ≤ 388)
    (h0064 : Y 5 ≤ 565)
    (h0065 : 935 ≤ Y 6)
    (h0067 : 1370 ≤ Y 7)
    (h0074 : Y 9 ≤ 1037)
    (h0075 : 1463 ≤ Y 8)
    (h0077 : X 8 ≤ 602)
    (h0078 : 846 ≤ X 9)
    (h0080 : X 7 ≤ 34)
    (h0081 : 568 ≤ X 8)
    (h0083 : Y 11 ≤ 1077)
    (h0085 : 1423 ≤ X 11)
    (h0087 : Y 4 ≤ 77)
    (h0089 : 423 ≤ Y 1)
    (h0091 : X 5 ≤ 135)
    (h0092 : 565 ≤ X 1)
    (h0094 : X 1 ≤ 602)
    (h0095 : 864 ≤ X 2)
    (h0097 : X 0 ≤ 303)
    (h0099 : Y 0 ≤ 67)
    : 675724 ≤ 864 * (X 1 - X 0) + 856 * (Y 1 - Y 0) ∧ 543740 ≤ (-168 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0) ∧ 601532 ≤ 598 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1) ∧ 598860 ≤ (-1032 : ℝ) * (X 5 - X 1) + 142 * (Y 5 - Y 1) ∧ 644449 ≤ (-479 : ℝ) * (X 6 - X 1) + 1012 * (Y 6 - Y 1) ∧ 580528 ≤ 534 * (X 3 - X 2) + 848 * (Y 3 - Y 2) ∧ 587912 ≤ 1035 * (X 4 - X 2) + 1 * (Y 4 - Y 2) ∧ 553600 ≤ 501 * (X 4 - X 3) + (-847 : ℝ) * (Y 4 - Y 3) ∧ 716592 ≤ (-552 : ℝ) * (X 9 - X 3) + 1113 * (Y 9 - Y 3) ∧ 755923 ≤ 624 * (X 11 - X 3) + 1153 * (Y 11 - Y 3) ∧ 589020 ≤ 553 * (X 6 - X 5) + 870 * (Y 6 - Y 5) ∧ 652258 ≤ (-654 : ℝ) * (X 7 - X 6) + 935 * (Y 7 - Y 6) ∧ 655955 ≤ 482 * (X 8 - X 6) + 1028 * (Y 8 - Y 6) := by
  have h0100 : 675724 ≤ 864 * (X 1 - X 0) + 856 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 262) (b := 602) (c := 356) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0097, h0002, h0099, h0092, h0094, h0089, h0007])
      (by linarith only [h0000, h0097, h0002, h0099, h0092, h0094, h0089, h0007])
      (by linarith only [h0000, h0097, h0002, h0099, h0092, h0094, h0089, h0007])
      (by linarith only [h0000, h0097, h0002, h0099, h0092, h0094, h0089, h0007])
    linarith only [step]
  have h0104 : 543740 ≤ (-168 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-303 : ℝ)) (b := 135) (c := 433) (d := 565)
      (dp 0 5 (by decide))
      (by linarith only [h0000, h0097, h0002, h0099, h0020, h0091, h0022, h0064])
      (by linarith only [h0000, h0097, h0002, h0099, h0020, h0091, h0022, h0064])
      (by linarith only [h0000, h0097, h0002, h0099, h0020, h0091, h0022, h0064])
      (by linarith only [h0000, h0097, h0002, h0099, h0020, h0091, h0022, h0064])
    linarith only [step]
  have h0111 : 601532 ≤ 598 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 262) (b := 336) (c := (-500 : ℝ)) (d := (-347 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0092, h0094, h0089, h0007, h0095, h0058, h0010, h0052])
      (by linarith only [h0092, h0094, h0089, h0007, h0095, h0058, h0010, h0052])
      (by linarith only [h0092, h0094, h0089, h0007, h0095, h0058, h0010, h0052])
      (by linarith only [h0092, h0094, h0089, h0007, h0095, h0058, h0010, h0052])
    linarith only [step]
  have h0114 : 598860 ≤ (-1032 : ℝ) * (X 5 - X 1) + 142 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-602 : ℝ)) (b := (-430 : ℝ)) (c := 0) (d := 142)
      (dp 1 5 (by decide))
      (by linarith only [h0092, h0094, h0089, h0007, h0020, h0091, h0022, h0064])
      (by linarith only [h0092, h0094, h0089, h0007, h0020, h0091, h0022, h0064])
      (by linarith only [h0092, h0094, h0089, h0007, h0020, h0091, h0022, h0064])
      (by linarith only [h0092, h0094, h0089, h0007, h0020, h0091, h0022, h0064])
    linarith only [step]
  have h0115 : 644449 ≤ (-479 : ℝ) * (X 6 - X 1) + 1012 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-177 : ℝ)) (c := 435) (d := 577)
      (dp 1 6 (by decide))
      (by linarith only [h0092, h0094, h0089, h0007, h0024, h0061, h0065, h0027])
      (by linarith only [h0092, h0094, h0089, h0007, h0024, h0061, h0065, h0027])
      (by linarith only [h0092, h0094, h0089, h0007, h0024, h0061, h0065, h0027])
      (by linarith only [h0092, h0094, h0089, h0007, h0024, h0061, h0065, h0027])
    linarith only [step]
  have h0121 : 580528 ≤ 534 * (X 3 - X 2) + 848 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 198) (b := 336) (c := 348) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0095, h0058, h0010, h0052, h0059, h0013, h0053, h0015])
      (by linarith only [h0095, h0058, h0010, h0052, h0059, h0013, h0053, h0015])
      (by linarith only [h0095, h0058, h0010, h0052, h0059, h0013, h0053, h0015])
      (by linarith only [h0095, h0058, h0010, h0052, h0059, h0013, h0053, h0015])
    linarith only [step]
  have h0122 : 587912 ≤ 1035 * (X 4 - X 2) + 1 * (Y 4 - Y 2) := by
    have step := scaled_secant (a := 399) (b := 636) (c := (-76 : ℝ)) (d := 77)
      (dp 2 4 (by decide))
      (by linarith only [h0095, h0058, h0010, h0052, h0016, h0017, h0018, h0087])
      (by linarith only [h0095, h0058, h0010, h0052, h0016, h0017, h0018, h0087])
      (by linarith only [h0095, h0058, h0010, h0052, h0016, h0017, h0018, h0087])
      (by linarith only [h0095, h0058, h0010, h0052, h0016, h0017, h0018, h0087])
    linarith only [step]
  have h0130 : 553600 ≤ 501 * (X 4 - X 3) + (-847 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 401) (c := (-500 : ℝ)) (d := (-347 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0059, h0013, h0053, h0015, h0016, h0017, h0018, h0087])
      (by linarith only [h0059, h0013, h0053, h0015, h0016, h0017, h0018, h0087])
      (by linarith only [h0059, h0013, h0053, h0015, h0016, h0017, h0018, h0087])
      (by linarith only [h0059, h0013, h0053, h0015, h0016, h0017, h0018, h0087])
    linarith only [step]
  have h0135 : 716592 ≤ (-552 : ℝ) * (X 9 - X 3) + 1113 * (Y 9 - Y 3) := by
    have step := scaled_secant (a := (-354 : ℝ)) (b := (-198 : ℝ)) (c := 500) (d := 613)
      (dp 3 9 (by decide))
      (by linarith only [h0059, h0013, h0053, h0015, h0078, h0055, h0038, h0074])
      (by linarith only [h0059, h0013, h0053, h0015, h0078, h0055, h0038, h0074])
      (by linarith only [h0059, h0013, h0053, h0015, h0078, h0055, h0038, h0074])
      (by linarith only [h0059, h0013, h0053, h0015, h0078, h0055, h0038, h0074])
    linarith only [step]
  have h0137 : 755923 ≤ 624 * (X 11 - X 3) + 1153 * (Y 11 - Y 3) := by
    have step := scaled_secant (a := 223) (b := 401) (c := 500) (d := 653)
      (dp 3 11 (by decide))
      (by linarith only [h0059, h0013, h0053, h0015, h0085, h0045, h0046, h0083])
      (by linarith only [h0059, h0013, h0053, h0015, h0085, h0045, h0046, h0083])
      (by linarith only [h0059, h0013, h0053, h0015, h0085, h0045, h0046, h0083])
      (by linarith only [h0059, h0013, h0053, h0015, h0085, h0045, h0046, h0083])
    linarith only [step]
  have h0145 : 589020 ≤ 553 * (X 6 - X 5) + 870 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 165) (b := 388) (c := 370) (d := 500)
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0091, h0022, h0064, h0024, h0061, h0065, h0027])
      (by linarith only [h0020, h0091, h0022, h0064, h0024, h0061, h0065, h0027])
      (by linarith only [h0020, h0091, h0022, h0064, h0024, h0061, h0065, h0027])
      (by linarith only [h0020, h0091, h0022, h0064, h0024, h0061, h0065, h0027])
    linarith only [step]
  have h0151 : 652258 ≤ (-654 : ℝ) * (X 7 - X 6) + 935 * (Y 7 - Y 6) := by
    have step := scaled_secant (a := (-388 : ℝ)) (b := (-266 : ℝ)) (c := 370) (d := 565)
      (dp 6 7 (by decide))
      (by linarith only [h0024, h0061, h0065, h0027, h0028, h0080, h0067, h0031])
      (by linarith only [h0024, h0061, h0065, h0027, h0028, h0080, h0067, h0031])
      (by linarith only [h0024, h0061, h0065, h0027, h0028, h0080, h0067, h0031])
      (by linarith only [h0024, h0061, h0065, h0027, h0028, h0080, h0067, h0031])
    linarith only [step]
  have h0152 : 655955 ≤ 482 * (X 8 - X 6) + 1028 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := 180) (b := 302) (c := 463) (d := 565)
      (dp 6 8 (by decide))
      (by linarith only [h0024, h0061, h0065, h0027, h0081, h0077, h0075, h0035])
      (by linarith only [h0024, h0061, h0065, h0027, h0081, h0077, h0075, h0035])
      (by linarith only [h0024, h0061, h0065, h0027, h0081, h0077, h0075, h0035])
      (by linarith only [h0024, h0061, h0065, h0027, h0081, h0077, h0075, h0035])
    linarith only [step]
  exact ⟨h0100, h0104, h0111, h0114, h0115, h0121, h0122, h0130, h0135, h0137, h0145, h0151, h0152⟩

private theorem cut_133200133_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0031 : Y 7 ≤ 1500)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0050 : 1424 ≤ Y 10)
    (h0055 : X 9 ≤ 901)
    (h0056 : 1099 ≤ X 10)
    (h0058 : X 2 ≤ 901)
    (h0061 : X 6 ≤ 388)
    (h0065 : 935 ≤ Y 6)
    (h0067 : 1370 ≤ Y 7)
    (h0074 : Y 9 ≤ 1037)
    (h0075 : 1463 ≤ Y 8)
    (h0077 : X 8 ≤ 602)
    (h0078 : 846 ≤ X 9)
    (h0080 : X 7 ≤ 34)
    (h0081 : 568 ≤ X 8)
    (h0083 : Y 11 ≤ 1077)
    (h0085 : 1423 ≤ X 11)
    (h0094 : X 1 ≤ 602)
    (h0100 : 675724 ≤ 864 * (X 1 - X 0) + 856 * (Y 1 - Y 0))
    (h0104 : 543740 ≤ (-168 : ℝ) * (X 5 - X 0) + 998 * (Y 5 - Y 0))
    (h0111 : 601532 ≤ 598 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1))
    (h0114 : 598860 ≤ (-1032 : ℝ) * (X 5 - X 1) + 142 * (Y 5 - Y 1))
    (h0115 : 644449 ≤ (-479 : ℝ) * (X 6 - X 1) + 1012 * (Y 6 - Y 1))
    (h0121 : 580528 ≤ 534 * (X 3 - X 2) + 848 * (Y 3 - Y 2))
    (h0135 : 716592 ≤ (-552 : ℝ) * (X 9 - X 3) + 1113 * (Y 9 - Y 3))
    (h0145 : 589020 ≤ 553 * (X 6 - X 5) + 870 * (Y 6 - Y 5))
    (h0152 : 655955 ≤ 482 * (X 8 - X 6) + 1028 * (Y 8 - Y 6))
    : 615258 ≤ 1059 * (X 9 - X 6) + 102 * (Y 9 - Y 6) ∧ 656658 ≤ 1136 * (X 8 - X 7) + 93 * (Y 8 - Y 7) ∧ 634252 ≤ 577 * (X 9 - X 8) + (-926 : ℝ) * (Y 9 - Y 8) ∧ 603592 ≤ 552 * (X 10 - X 9) + 887 * (Y 10 - Y 9) ∧ 602923 ≤ 624 * (X 11 - X 10) + (-847 : ℝ) * (Y 11 - Y 10) ∧ 146 ≤ X 0 ∧ Y 0 ≤ 24 ∧ 574 ≤ X 1 ∧ 479 ≤ Y 1 ∧ 883 ≤ X 2 ∧ Y 2 ≤ 8 ∧ 1177 ≤ X 3 ∧ 484 ≤ Y 3 := by
  have h0153 : 615258 ≤ 1059 * (X 9 - X 6) + 102 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := 458) (b := 601) (c := 0) (d := 102)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0061, h0065, h0027, h0078, h0055, h0038, h0074])
      (by linarith only [h0024, h0061, h0065, h0027, h0078, h0055, h0038, h0074])
      (by linarith only [h0024, h0061, h0065, h0027, h0078, h0055, h0038, h0074])
      (by linarith only [h0024, h0061, h0065, h0027, h0078, h0055, h0038, h0074])
    linarith only [step]
  have h0156 : 656658 ≤ 1136 * (X 8 - X 7) + 93 * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 534) (b := 602) (c := (-37 : ℝ)) (d := 130)
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0080, h0067, h0031, h0081, h0077, h0075, h0035])
      (by linarith only [h0028, h0080, h0067, h0031, h0081, h0077, h0075, h0035])
      (by linarith only [h0028, h0080, h0067, h0031, h0081, h0077, h0075, h0035])
      (by linarith only [h0028, h0080, h0067, h0031, h0081, h0077, h0075, h0035])
    linarith only [step]
  have h0160 : 634252 ≤ 577 * (X 9 - X 8) + (-926 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 244) (b := 333) (c := (-500 : ℝ)) (d := (-426 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0081, h0077, h0075, h0035, h0078, h0055, h0038, h0074])
      (by linarith only [h0081, h0077, h0075, h0035, h0078, h0055, h0038, h0074])
      (by linarith only [h0081, h0077, h0075, h0035, h0078, h0055, h0038, h0074])
      (by linarith only [h0081, h0077, h0075, h0035, h0078, h0055, h0038, h0074])
    linarith only [step]
  have h0163 : 603592 ≤ 552 * (X 10 - X 9) + 887 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 198) (b := 354) (c := 387) (d := 500)
      (dp 9 10 (by decide))
      (by linarith only [h0078, h0055, h0038, h0074, h0056, h0041, h0050, h0043])
      (by linarith only [h0078, h0055, h0038, h0074, h0056, h0041, h0050, h0043])
      (by linarith only [h0078, h0055, h0038, h0074, h0056, h0041, h0050, h0043])
      (by linarith only [h0078, h0055, h0038, h0074, h0056, h0041, h0050, h0043])
    linarith only [step]
  have h0165 : 602923 ≤ 624 * (X 11 - X 10) + (-847 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 223) (b := 401) (c := (-500 : ℝ)) (d := (-347 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0056, h0041, h0050, h0043, h0085, h0045, h0046, h0083])
      (by linarith only [h0056, h0041, h0050, h0043, h0085, h0045, h0046, h0083])
      (by linarith only [h0056, h0041, h0050, h0043, h0085, h0045, h0046, h0083])
      (by linarith only [h0056, h0041, h0050, h0043, h0085, h0045, h0046, h0083])
    linarith only [step]
  have h0166 : 146 ≤ X 0 := by
    linarith only [h0002, h0058, h0010, h0020, h0077, h0035, h0104, h0111, h0114, h0115, h0145, h0152]
  have h0167 : Y 0 ≤ 24 := by
    linarith only [h0094, h0058, h0010, h0020, h0077, h0035, h0100, h0104, h0111, h0115, h0145, h0152]
  have h0168 : 574 ≤ X 1 := by
    linarith only [h0058, h0010, h0020, h0077, h0035, h0111, h0114, h0115, h0145, h0152]
  have h0169 : 479 ≤ Y 1 := by
    linarith only [h0058, h0010, h0020, h0077, h0035, h0111, h0114, h0115, h0145, h0152]
  have h0170 : 883 ≤ X 2 := by
    linarith only [h0010, h0020, h0024, h0027, h0111, h0114, h0115, h0145]
  have h0171 : Y 2 ≤ 8 := by
    linarith only [h0013, h0015, h0020, h0024, h0027, h0111, h0114, h0115, h0121, h0145]
  have h0172 : 1177 ≤ X 3 := by
    linarith only [h0010, h0015, h0020, h0024, h0035, h0041, h0043, h0111, h0114, h0115, h0121, h0135, h0145, h0152, h0160, h0163]
  have h0173 : 484 ≤ Y 3 := by
    linarith only [h0010, h0013, h0020, h0024, h0027, h0111, h0114, h0115, h0121, h0145]
  exact ⟨h0153, h0156, h0160, h0163, h0165, h0166, h0167, h0168, h0169, h0170, h0171, h0172, h0173⟩

private theorem cut_133200133_07 (X Y : Fin 12 → ℝ)
    (h0010 : 0 ≤ Y 2)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0020 : 0 ≤ X 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0055 : X 9 ≤ 901)
    (h0058 : X 2 ≤ 901)
    (h0077 : X 8 ≤ 602)
    (h0094 : X 1 ≤ 602)
    (h0111 : 601532 ≤ 598 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1))
    (h0114 : 598860 ≤ (-1032 : ℝ) * (X 5 - X 1) + 142 * (Y 5 - Y 1))
    (h0115 : 644449 ≤ (-479 : ℝ) * (X 6 - X 1) + 1012 * (Y 6 - Y 1))
    (h0121 : 580528 ≤ 534 * (X 3 - X 2) + 848 * (Y 3 - Y 2))
    (h0122 : 587912 ≤ 1035 * (X 4 - X 2) + 1 * (Y 4 - Y 2))
    (h0130 : 553600 ≤ 501 * (X 4 - X 3) + (-847 : ℝ) * (Y 4 - Y 3))
    (h0135 : 716592 ≤ (-552 : ℝ) * (X 9 - X 3) + 1113 * (Y 9 - Y 3))
    (h0145 : 589020 ≤ 553 * (X 6 - X 5) + 870 * (Y 6 - Y 5))
    (h0151 : 652258 ≤ (-654 : ℝ) * (X 7 - X 6) + 935 * (Y 7 - Y 6))
    (h0152 : 655955 ≤ 482 * (X 8 - X 6) + 1028 * (Y 8 - Y 6))
    (h0153 : 615258 ≤ 1059 * (X 9 - X 6) + 102 * (Y 9 - Y 6))
    (h0156 : 656658 ≤ 1136 * (X 8 - X 7) + 93 * (Y 8 - Y 7))
    (h0160 : 634252 ≤ 577 * (X 9 - X 8) + (-926 : ℝ) * (Y 9 - Y 8))
    (h0163 : 603592 ≤ 552 * (X 10 - X 9) + 887 * (Y 10 - Y 9))
    : 1451 ≤ X 4 ∧ Y 4 ≤ 38 ∧ X 5 ≤ 23 ∧ Y 5 ≤ 521 ∧ X 6 ≤ 318 ∧ 987 ≤ Y 6 ∧ X 7 ≤ 25 ∧ 1470 ≤ Y 7 ∧ 575 ≤ X 8 ∧ 1490 ≤ Y 8 ∧ 879 ≤ X 9 ∧ Y 9 ≤ 1012 ∧ 1169 ≤ X 10 := by
  have h0174 : 1451 ≤ X 4 := by
    linarith only [h0010, h0020, h0024, h0027, h0035, h0041, h0043, h0111, h0114, h0115, h0121, h0122, h0130, h0135, h0145, h0152, h0160, h0163]
  have h0175 : Y 4 ≤ 38 := by
    linarith only [h0010, h0015, h0017, h0020, h0024, h0035, h0041, h0043, h0111, h0114, h0115, h0121, h0130, h0135, h0145, h0152, h0160, h0163]
  have h0176 : X 5 ≤ 23 := by
    linarith only [h0094, h0058, h0010, h0077, h0035, h0111, h0114, h0115, h0145, h0152]
  have h0177 : Y 5 ≤ 521 := by
    linarith only [h0058, h0010, h0020, h0077, h0035, h0111, h0114, h0115, h0145, h0152]
  have h0178 : X 6 ≤ 318 := by
    linarith only [h0058, h0010, h0020, h0077, h0035, h0111, h0114, h0115, h0145, h0152]
  have h0179 : 987 ≤ Y 6 := by
    linarith only [h0058, h0010, h0020, h0024, h0111, h0114, h0115, h0145]
  have h0180 : X 7 ≤ 25 := by
    linarith only [h0058, h0010, h0020, h0077, h0035, h0111, h0114, h0115, h0145, h0151, h0152, h0156]
  have h0181 : 1470 ≤ Y 7 := by
    linarith only [h0058, h0010, h0020, h0028, h0077, h0035, h0111, h0114, h0115, h0145, h0151, h0152]
  have h0182 : 575 ≤ X 8 := by
    linarith only [h0058, h0010, h0020, h0028, h0035, h0111, h0114, h0115, h0145, h0151, h0152, h0156]
  have h0183 : 1490 ≤ Y 8 := by
    linarith only [h0058, h0010, h0020, h0024, h0055, h0038, h0111, h0114, h0115, h0145, h0152, h0160]
  have h0184 : 879 ≤ X 9 := by
    linarith only [h0058, h0010, h0020, h0024, h0028, h0035, h0111, h0114, h0115, h0145, h0151, h0153, h0156, h0160]
  have h0185 : Y 9 ≤ 1012 := by
    linarith only [h0058, h0010, h0020, h0028, h0035, h0041, h0043, h0111, h0114, h0115, h0145, h0151, h0152, h0156, h0160, h0163]
  have h0186 : 1169 ≤ X 10 := by
    linarith only [h0058, h0010, h0020, h0024, h0038, h0043, h0111, h0114, h0115, h0145, h0153, h0163]
  exact ⟨h0174, h0175, h0176, h0177, h0178, h0179, h0180, h0181, h0182, h0183, h0184, h0185, h0186⟩

private theorem cut_133200133_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0031 : Y 7 ≤ 1500)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0058 : X 2 ≤ 901)
    (h0111 : 601532 ≤ 598 * (X 2 - X 1) + (-847 : ℝ) * (Y 2 - Y 1))
    (h0114 : 598860 ≤ (-1032 : ℝ) * (X 5 - X 1) + 142 * (Y 5 - Y 1))
    (h0115 : 644449 ≤ (-479 : ℝ) * (X 6 - X 1) + 1012 * (Y 6 - Y 1))
    (h0121 : 580528 ≤ 534 * (X 3 - X 2) + 848 * (Y 3 - Y 2))
    (h0137 : 755923 ≤ 624 * (X 11 - X 3) + 1153 * (Y 11 - Y 3))
    (h0145 : 589020 ≤ 553 * (X 6 - X 5) + 870 * (Y 6 - Y 5))
    (h0152 : 655955 ≤ 482 * (X 8 - X 6) + 1028 * (Y 8 - Y 6))
    (h0153 : 615258 ≤ 1059 * (X 9 - X 6) + 102 * (Y 9 - Y 6))
    (h0160 : 634252 ≤ 577 * (X 9 - X 8) + (-926 : ℝ) * (Y 9 - Y 8))
    (h0163 : 603592 ≤ 552 * (X 10 - X 9) + 887 * (Y 10 - Y 9))
    (h0165 : 602923 ≤ 624 * (X 11 - X 10) + (-847 : ℝ) * (Y 11 - Y 10))
    (h0166 : 146 ≤ X 0)
    (h0167 : Y 0 ≤ 24)
    (h0172 : 1177 ≤ X 3)
    (h0173 : 484 ≤ Y 3)
    (h0174 : 1451 ≤ X 4)
    (h0175 : Y 4 ≤ 38)
    (h0176 : X 5 ≤ 23)
    (h0177 : Y 5 ≤ 521)
    (h0180 : X 7 ≤ 25)
    (h0181 : 1470 ≤ Y 7)
    (h0182 : 575 ≤ X 8)
    (h0183 : 1490 ≤ Y 8)
    (h0186 : 1169 ≤ X 10)
    : 1485 ≤ Y 10 ∧ 1462 ≤ X 11 ∧ 261 ≤ X 0 ∧ 1476 ≤ X 4 ∧ Y 4 ≤ 15 ∧ 485 ≤ Y 3 ∧ Y 11 ≤ 1020 ∧ 582 < (X 8 - X 7) := by
  have h0187 : 1485 ≤ Y 10 := by
    linarith only [h0058, h0010, h0020, h0024, h0038, h0045, h0046, h0111, h0114, h0115, h0145, h0153, h0163, h0165]
  have h0188 : 1462 ≤ X 11 := by
    linarith only [h0010, h0013, h0020, h0024, h0035, h0038, h0043, h0111, h0114, h0115, h0121, h0137, h0145, h0152, h0153, h0160, h0163, h0165]
  have h0189 : Y 11 ≤ 1032 := by
    linarith only [h0058, h0010, h0020, h0024, h0038, h0043, h0045, h0111, h0114, h0115, h0145, h0153, h0163, h0165]
  have h0190 : 261 < (X 0 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 0 - Y 5)) (b := 521) (dp 5 0 (by decide))
    · linarith only [h0176, h0166]
    · linarith only [h0022, h0177, h0002, h0167]
    · linarith only [h0022, h0177, h0002, h0167]
    · norm_num
  have h0191 : 261 ≤ X 0 := by
    linarith only [h0190, h0020]
  have h0192 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0174]
    · linarith only [h0173, h0015, h0018, h0175]
    · linarith only [h0173, h0015, h0018, h0175]
    · norm_num
  have h0193 : 1476 ≤ X 4 := by
    linarith only [h0192, h0172]
  have h0194 : 485 < (Y 3 - Y 4) := by
    apply directed_gap (s := 100) (v := (X 3 - X 4)) (b := 323) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0175, h0173]
    · linarith only [h0193, h0017, h0172, h0013]
    · linarith only [h0193, h0017, h0172, h0013]
    · norm_num
  have h0195 : Y 4 ≤ 15 := by
    linarith only [h0194, h0015]
  have h0196 : 485 ≤ Y 3 := by
    linarith only [h0194, h0018]
  have h0197 : 480 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 331) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0189, h0187]
    · linarith only [h0188, h0045, h0186, h0041]
    · linarith only [h0188, h0045, h0186, h0041]
    · norm_num
  have h0198 : Y 11 ≤ 1020 := by
    linarith only [h0197, h0043]
  have h0199 : 582 < (X 8 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 7)) (b := 30) (dp 7 8 (by decide))
    · linarith only [h0180, h0182]
    · linarith only [h0181, h0031, h0183, h0035]
    · linarith only [h0181, h0031, h0183, h0035]
    · norm_num
  exact ⟨h0187, h0188, h0191, h0193, h0195, h0196, h0198, h0199⟩

private theorem cut_133200133_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0077 : X 8 ≤ 602)
    (h0094 : X 1 ≤ 602)
    (h0097 : X 0 ≤ 303)
    (h0167 : Y 0 ≤ 24)
    (h0168 : 574 ≤ X 1)
    (h0169 : 479 ≤ Y 1)
    (h0176 : X 5 ≤ 23)
    (h0177 : Y 5 ≤ 521)
    (h0178 : X 6 ≤ 318)
    (h0179 : 987 ≤ Y 6)
    (h0191 : 261 ≤ X 0)
    (h0199 : 582 < (X 8 - X 7))
    : X 7 ≤ 20 ∧ 582 ≤ X 8 ∧ Y 5 ≤ 512 ∧ 988 ≤ Y 6 ∧ 279 ≤ X 0 ∧ Y 0 ≤ 15 ∧ 485 ≤ Y 1 ∧ X 5 ≤ 20 ∧ 582 ≤ X 1 := by
  have h0200 : X 7 ≤ 20 := by
    linarith only [h0199, h0077]
  have h0201 : 582 ≤ X 8 := by
    linarith only [h0199, h0028]
  have h0202 : 488 < (Y 6 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 6 - X 5)) (b := 318) (by simpa only [add_comm] using dp 5 6 (by decide : (5 : Fin 12) ≠ 6))
    · linarith only [h0177, h0179]
    · linarith only [h0020, h0176, h0024, h0178]
    · linarith only [h0020, h0176, h0024, h0178]
    · norm_num
  have h0203 : Y 5 ≤ 512 := by
    linarith only [h0202, h0027]
  have h0204 : 988 ≤ Y 6 := by
    linarith only [h0202, h0022]
  have h0205 : 279 < (X 0 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 0 - Y 5)) (b := 512) (dp 5 0 (by decide))
    · linarith only [h0176, h0191]
    · linarith only [h0022, h0203, h0002, h0167]
    · linarith only [h0022, h0203, h0002, h0167]
    · norm_num
  have h0206 : 279 ≤ X 0 := by
    linarith only [h0205, h0020]
  have h0207 : 485 < (Y 1 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 1 - X 0)) (b := 323) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0167, h0169]
    · linarith only [h0206, h0097, h0168, h0094]
    · linarith only [h0206, h0097, h0168, h0094]
    · norm_num
  have h0208 : Y 0 ≤ 15 := by
    linarith only [h0207, h0007]
  have h0209 : 485 ≤ Y 1 := by
    linarith only [h0207, h0002]
  have h0210 : 582 < (X 1 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 5)) (b := 27) (dp 5 1 (by decide))
    · linarith only [h0176, h0168]
    · linarith only [h0022, h0203, h0209, h0007]
    · linarith only [h0022, h0203, h0209, h0007]
    · norm_num
  have h0211 : X 5 ≤ 20 := by
    linarith only [h0210, h0094]
  have h0212 : 582 ≤ X 1 := by
    linarith only [h0210, h0020]
  exact ⟨h0200, h0201, h0203, h0204, h0206, h0208, h0209, h0211, h0212⟩

private theorem cut_133200133_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0038 : 1000 ≤ Y 9)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0055 : X 9 ≤ 901)
    (h0058 : X 2 ≤ 901)
    (h0170 : 883 ≤ X 2)
    (h0171 : Y 2 ≤ 8)
    (h0172 : 1177 ≤ X 3)
    (h0178 : X 6 ≤ 318)
    (h0181 : 1470 ≤ Y 7)
    (h0184 : 879 ≤ X 9)
    (h0185 : Y 9 ≤ 1012)
    (h0186 : 1169 ≤ X 10)
    (h0187 : 1485 ≤ Y 10)
    (h0188 : 1462 ≤ X 11)
    (h0193 : 1476 ≤ X 4)
    (h0195 : Y 4 ≤ 15)
    (h0196 : 485 ≤ Y 3)
    (h0198 : Y 11 ≤ 1020)
    (h0200 : X 7 ≤ 20)
    (h0204 : 988 ≤ Y 6)
    : 1178 ≤ X 10 ∧ 1477 ≤ X 11 ∧ Y 11 ≤ 1014 ∧ 1486 ≤ Y 10 ∧ 1476 ≤ Y 7 ∧ 1182 ≤ X 3 ∧ 488 < (Y 3 - Y 4) ∧ Y 4 ≤ 12 := by
  have h0213 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0055, h0186]
    · linarith only [h0038, h0185, h0187, h0043]
    · linarith only [h0038, h0185, h0187, h0043]
    · norm_num
  have h0214 : 1178 ≤ X 10 := by
    linarith only [h0213, h0184]
  have h0215 : 299 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 500) (dp 10 11 (by decide))
    · linarith only [h0041, h0188]
    · linarith only [h0187, h0043, h0046, h0198]
    · linarith only [h0187, h0043, h0046, h0198]
    · norm_num
  have h0216 : 1477 ≤ X 11 := by
    linarith only [h0215, h0214]
  have h0217 : 486 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 322) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0198, h0187]
    · linarith only [h0216, h0045, h0214, h0041]
    · linarith only [h0216, h0045, h0214, h0041]
    · norm_num
  have h0218 : Y 11 ≤ 1014 := by
    linarith only [h0217, h0043]
  have h0219 : 1486 ≤ Y 10 := by
    linarith only [h0217, h0046]
  have h0220 : 488 < (Y 7 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 7 - X 6)) (b := 318) (by simpa only [add_comm] using dp 6 7 (by decide : (6 : Fin 12) ≠ 7))
    · linarith only [h0027, h0181]
    · linarith only [h0024, h0178, h0028, h0200]
    · linarith only [h0024, h0178, h0028, h0200]
    · norm_num
  have h0221 : 1476 ≤ Y 7 := by
    linarith only [h0220, h0204]
  have h0222 : 299 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 500) (dp 2 3 (by decide))
    · linarith only [h0058, h0172]
    · linarith only [h0010, h0171, h0196, h0015]
    · linarith only [h0010, h0171, h0196, h0015]
    · norm_num
  have h0223 : 1182 ≤ X 3 := by
    linarith only [h0222, h0170]
  have h0224 : 488 < (Y 3 - Y 4) := by
    apply directed_gap (s := 100) (v := (X 3 - X 4)) (b := 318) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0195, h0196]
    · linarith only [h0193, h0017, h0223, h0013]
    · linarith only [h0193, h0017, h0223, h0013]
    · norm_num
  have h0225 : Y 4 ≤ 12 := by
    linarith only [h0224, h0015]
  exact ⟨h0214, h0216, h0218, h0219, h0221, h0223, h0224, h0225⟩

private theorem cut_133200133_11 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0002 : 0 ≤ Y 0)
    (h0007 : Y 1 ≤ 500)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0018 : 0 ≤ Y 4)
    (h0024 : 300 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0038 : 1000 ≤ Y 9)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0055 : X 9 ≤ 901)
    (h0094 : X 1 ≤ 602)
    (h0097 : X 0 ≤ 303)
    (h0178 : X 6 ≤ 318)
    (h0184 : 879 ≤ X 9)
    (h0185 : Y 9 ≤ 1012)
    (h0193 : 1476 ≤ X 4)
    (h0204 : 988 ≤ Y 6)
    (h0206 : 279 ≤ X 0)
    (h0208 : Y 0 ≤ 15)
    (h0209 : 485 ≤ Y 1)
    (h0212 : 582 ≤ X 1)
    (h0214 : 1178 ≤ X 10)
    (h0216 : 1477 ≤ X 11)
    (h0218 : Y 11 ≤ 1014)
    (h0219 : 1486 ≤ Y 10)
    (h0223 : 1182 ≤ X 3)
    (h0224 : 488 < (Y 3 - Y 4))
    (h0225 : Y 4 ≤ 12)
    : 488 ≤ Y 3 ∧ 1481 ≤ X 4 ∧ 882 ≤ X 9 ∧ 1181 ≤ X 10 ∧ Y 11 ≤ 1012 ∧ 1488 ≤ Y 10 ∧ 1480 ≤ X 11 ∧ 665117 ≤ 602 * (X 1 - X 0) + 970 * (Y 1 - Y 0) := by
  have h0226 : 488 ≤ Y 3 := by
    linarith only [h0224, h0018]
  have h0227 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0193]
    · linarith only [h0226, h0015, h0018, h0225]
    · linarith only [h0226, h0015, h0018, h0225]
    · norm_num
  have h0228 : 1481 ≤ X 4 := by
    linarith only [h0227, h0223]
  have h0229 : 582 < (X 9 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 6)) (b := 24) (dp 6 9 (by decide))
    · linarith only [h0178, h0184]
    · linarith only [h0204, h0027, h0038, h0185]
    · linarith only [h0204, h0027, h0038, h0185]
    · norm_num
  have h0230 : 882 ≤ X 9 := by
    linarith only [h0229, h0024]
  have h0231 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0055, h0214]
    · linarith only [h0038, h0185, h0219, h0043]
    · linarith only [h0038, h0185, h0219, h0043]
    · norm_num
  have h0232 : 1181 ≤ X 10 := by
    linarith only [h0231, h0230]
  have h0233 : 488 < (Y 10 - Y 11) := by
    apply directed_gap (s := 100) (v := (X 10 - X 11)) (b := 319) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0218, h0219]
    · linarith only [h0216, h0045, h0232, h0041]
    · linarith only [h0216, h0045, h0232, h0041]
    · norm_num
  have h0234 : Y 11 ≤ 1012 := by
    linarith only [h0233, h0043]
  have h0235 : 1488 ≤ Y 10 := by
    linarith only [h0233, h0046]
  have h0236 : 299 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 500) (dp 10 11 (by decide))
    · linarith only [h0041, h0216]
    · linarith only [h0235, h0043, h0046, h0234]
    · linarith only [h0235, h0043, h0046, h0234]
    · norm_num
  have h0237 : 1480 ≤ X 11 := by
    linarith only [h0236, h0232]
  have h0238 : 665117 ≤ 602 * (X 1 - X 0) + 970 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 279) (b := 323) (c := 470) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0206, h0097, h0002, h0208, h0212, h0094, h0209, h0007])
      (by linarith only [h0206, h0097, h0002, h0208, h0212, h0094, h0209, h0007])
      (by linarith only [h0206, h0097, h0002, h0208, h0212, h0094, h0209, h0007])
      (by linarith only [h0206, h0097, h0002, h0208, h0212, h0094, h0209, h0007])
    linarith only [step]
  exact ⟨h0226, h0228, h0230, h0232, h0234, h0235, h0237, h0238⟩

private theorem cut_133200133_12 (X Y : Fin 12 → ℝ)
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
    (h0028 : 0 ≤ X 7)
    (h0031 : Y 7 ≤ 1500)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0055 : X 9 ≤ 901)
    (h0058 : X 2 ≤ 901)
    (h0077 : X 8 ≤ 602)
    (h0094 : X 1 ≤ 602)
    (h0097 : X 0 ≤ 303)
    (h0170 : 883 ≤ X 2)
    (h0171 : Y 2 ≤ 8)
    (h0178 : X 6 ≤ 318)
    (h0183 : 1490 ≤ Y 8)
    (h0185 : Y 9 ≤ 1012)
    (h0200 : X 7 ≤ 20)
    (h0201 : 582 ≤ X 8)
    (h0203 : Y 5 ≤ 512)
    (h0204 : 988 ≤ Y 6)
    (h0206 : 279 ≤ X 0)
    (h0208 : Y 0 ≤ 15)
    (h0209 : 485 ≤ Y 1)
    (h0211 : X 5 ≤ 20)
    (h0212 : 582 ≤ X 1)
    (h0221 : 1476 ≤ Y 7)
    (h0223 : 1182 ≤ X 3)
    (h0225 : Y 4 ≤ 12)
    (h0226 : 488 ≤ Y 3)
    (h0228 : 1481 ≤ X 4)
    (h0230 : 882 ≤ X 9)
    (h0232 : 1181 ≤ X 10)
    (h0234 : Y 11 ≤ 1012)
    (h0235 : 1488 ≤ Y 10)
    (h0237 : 1480 ≤ X 11)
    : 666797 ≤ (-562 : ℝ) * (X 5 - X 0) + 997 * (Y 5 - Y 0) ∧ 668139 ≤ 600 * (X 2 - X 1) + (-977 : ℝ) * (Y 2 - Y 1) ∧ 671048 ≤ (-566 : ℝ) * (X 6 - X 1) + 1003 * (Y 6 - Y 1) ∧ 669077 ≤ 598 * (X 3 - X 2) + 980 * (Y 3 - Y 2) ∧ 667358 ≤ 599 * (X 4 - X 3) + (-976 : ℝ) * (Y 4 - Y 3) ∧ 691358 ≤ (-599 : ℝ) * (X 9 - X 3) + 1024 * (Y 9 - Y 3) ∧ 691040 ≤ 598 * (X 11 - X 3) + 1024 * (Y 11 - Y 3) ∧ 667040 ≤ 598 * (X 6 - X 5) + 976 * (Y 6 - Y 5) ∧ 672752 ≤ (-598 : ℝ) * (X 7 - X 6) + 988 * (Y 7 - Y 6) ∧ 670608 ≤ 566 * (X 8 - X 6) + 1002 * (Y 8 - Y 6) ∧ 668320 ≤ 599 * (X 9 - X 8) + (-978 : ℝ) * (Y 9 - Y 8) ∧ 667040 ≤ 598 * (X 10 - X 9) + 976 * (Y 10 - Y 9) ∧ 667320 ≤ 599 * (X 11 - X 10) + (-976 : ℝ) * (Y 11 - Y 10) := by
  have h0242 : 666797 ≤ (-562 : ℝ) * (X 5 - X 0) + 997 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-303 : ℝ)) (b := (-259 : ℝ)) (c := 485) (d := 512)
      (dp 0 5 (by decide))
      (by linarith only [h0206, h0097, h0002, h0208, h0020, h0211, h0022, h0203])
      (by linarith only [h0206, h0097, h0002, h0208, h0020, h0211, h0022, h0203])
      (by linarith only [h0206, h0097, h0002, h0208, h0020, h0211, h0022, h0203])
      (by linarith only [h0206, h0097, h0002, h0208, h0020, h0211, h0022, h0203])
    linarith only [step]
  have h0249 : 668139 ≤ 600 * (X 2 - X 1) + (-977 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 281) (b := 319) (c := (-500 : ℝ)) (d := (-477 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0212, h0094, h0209, h0007, h0170, h0058, h0010, h0171])
      (by linarith only [h0212, h0094, h0209, h0007, h0170, h0058, h0010, h0171])
      (by linarith only [h0212, h0094, h0209, h0007, h0170, h0058, h0010, h0171])
      (by linarith only [h0212, h0094, h0209, h0007, h0170, h0058, h0010, h0171])
    linarith only [step]
  have h0253 : 671048 ≤ (-566 : ℝ) * (X 6 - X 1) + 1003 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-264 : ℝ)) (c := 488) (d := 515)
      (dp 1 6 (by decide))
      (by linarith only [h0212, h0094, h0209, h0007, h0024, h0178, h0204, h0027])
      (by linarith only [h0212, h0094, h0209, h0007, h0024, h0178, h0204, h0027])
      (by linarith only [h0212, h0094, h0209, h0007, h0024, h0178, h0204, h0027])
      (by linarith only [h0212, h0094, h0209, h0007, h0024, h0178, h0204, h0027])
    linarith only [step]
  have h0259 : 669077 ≤ 598 * (X 3 - X 2) + 980 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 281) (b := 317) (c := 480) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0170, h0058, h0010, h0171, h0223, h0013, h0226, h0015])
      (by linarith only [h0170, h0058, h0010, h0171, h0223, h0013, h0226, h0015])
      (by linarith only [h0170, h0058, h0010, h0171, h0223, h0013, h0226, h0015])
      (by linarith only [h0170, h0058, h0010, h0171, h0223, h0013, h0226, h0015])
    linarith only [step]
  have h0268 : 667358 ≤ 599 * (X 4 - X 3) + (-976 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 281) (b := 318) (c := (-500 : ℝ)) (d := (-476 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0223, h0013, h0226, h0015, h0228, h0017, h0018, h0225])
      (by linarith only [h0223, h0013, h0226, h0015, h0228, h0017, h0018, h0225])
      (by linarith only [h0223, h0013, h0226, h0015, h0228, h0017, h0018, h0225])
      (by linarith only [h0223, h0013, h0226, h0015, h0228, h0017, h0018, h0225])
    linarith only [step]
  have h0273 : 691358 ≤ (-599 : ℝ) * (X 9 - X 3) + 1024 * (Y 9 - Y 3) := by
    have step := scaled_secant (a := (-318 : ℝ)) (b := (-281 : ℝ)) (c := 500) (d := 524)
      (dp 3 9 (by decide))
      (by linarith only [h0223, h0013, h0226, h0015, h0230, h0055, h0038, h0185])
      (by linarith only [h0223, h0013, h0226, h0015, h0230, h0055, h0038, h0185])
      (by linarith only [h0223, h0013, h0226, h0015, h0230, h0055, h0038, h0185])
      (by linarith only [h0223, h0013, h0226, h0015, h0230, h0055, h0038, h0185])
    linarith only [step]
  have h0275 : 691040 ≤ 598 * (X 11 - X 3) + 1024 * (Y 11 - Y 3) := by
    have step := scaled_secant (a := 280) (b := 318) (c := 500) (d := 524)
      (dp 3 11 (by decide))
      (by linarith only [h0223, h0013, h0226, h0015, h0237, h0045, h0046, h0234])
      (by linarith only [h0223, h0013, h0226, h0015, h0237, h0045, h0046, h0234])
      (by linarith only [h0223, h0013, h0226, h0015, h0237, h0045, h0046, h0234])
      (by linarith only [h0223, h0013, h0226, h0015, h0237, h0045, h0046, h0234])
    linarith only [step]
  have h0283 : 667040 ≤ 598 * (X 6 - X 5) + 976 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 280) (b := 318) (c := 476) (d := 500)
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0211, h0022, h0203, h0024, h0178, h0204, h0027])
      (by linarith only [h0020, h0211, h0022, h0203, h0024, h0178, h0204, h0027])
      (by linarith only [h0020, h0211, h0022, h0203, h0024, h0178, h0204, h0027])
      (by linarith only [h0020, h0211, h0022, h0203, h0024, h0178, h0204, h0027])
    linarith only [step]
  have h0289 : 672752 ≤ (-598 : ℝ) * (X 7 - X 6) + 988 * (Y 7 - Y 6) := by
    have step := scaled_secant (a := (-318 : ℝ)) (b := (-280 : ℝ)) (c := 476) (d := 512)
      (dp 6 7 (by decide))
      (by linarith only [h0024, h0178, h0204, h0027, h0028, h0200, h0221, h0031])
      (by linarith only [h0024, h0178, h0204, h0027, h0028, h0200, h0221, h0031])
      (by linarith only [h0024, h0178, h0204, h0027, h0028, h0200, h0221, h0031])
      (by linarith only [h0024, h0178, h0204, h0027, h0028, h0200, h0221, h0031])
    linarith only [step]
  have h0290 : 670608 ≤ 566 * (X 8 - X 6) + 1002 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := 264) (b := 302) (c := 490) (d := 512)
      (dp 6 8 (by decide))
      (by linarith only [h0024, h0178, h0204, h0027, h0201, h0077, h0183, h0035])
      (by linarith only [h0024, h0178, h0204, h0027, h0201, h0077, h0183, h0035])
      (by linarith only [h0024, h0178, h0204, h0027, h0201, h0077, h0183, h0035])
      (by linarith only [h0024, h0178, h0204, h0027, h0201, h0077, h0183, h0035])
    linarith only [step]
  have h0298 : 668320 ≤ 599 * (X 9 - X 8) + (-978 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 280) (b := 319) (c := (-500 : ℝ)) (d := (-478 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0201, h0077, h0183, h0035, h0230, h0055, h0038, h0185])
      (by linarith only [h0201, h0077, h0183, h0035, h0230, h0055, h0038, h0185])
      (by linarith only [h0201, h0077, h0183, h0035, h0230, h0055, h0038, h0185])
      (by linarith only [h0201, h0077, h0183, h0035, h0230, h0055, h0038, h0185])
    linarith only [step]
  have h0301 : 667040 ≤ 598 * (X 10 - X 9) + 976 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 280) (b := 318) (c := 476) (d := 500)
      (dp 9 10 (by decide))
      (by linarith only [h0230, h0055, h0038, h0185, h0232, h0041, h0235, h0043])
      (by linarith only [h0230, h0055, h0038, h0185, h0232, h0041, h0235, h0043])
      (by linarith only [h0230, h0055, h0038, h0185, h0232, h0041, h0235, h0043])
      (by linarith only [h0230, h0055, h0038, h0185, h0232, h0041, h0235, h0043])
    linarith only [step]
  have h0303 : 667320 ≤ 599 * (X 11 - X 10) + (-976 : ℝ) * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 280) (b := 319) (c := (-500 : ℝ)) (d := (-476 : ℝ))
      (dp 10 11 (by decide))
      (by linarith only [h0232, h0041, h0235, h0043, h0237, h0045, h0046, h0234])
      (by linarith only [h0232, h0041, h0235, h0043, h0237, h0045, h0046, h0234])
      (by linarith only [h0232, h0041, h0235, h0043, h0237, h0045, h0046, h0234])
      (by linarith only [h0232, h0041, h0235, h0043, h0237, h0045, h0046, h0234])
    linarith only [step]
  exact ⟨h0242, h0249, h0253, h0259, h0268, h0273, h0275, h0283, h0289, h0290, h0298, h0301, h0303⟩

private theorem cut_133200133_13 (X Y : Fin 12 → ℝ)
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
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0238 : 665117 ≤ 602 * (X 1 - X 0) + 970 * (Y 1 - Y 0))
    (h0242 : 666797 ≤ (-562 : ℝ) * (X 5 - X 0) + 997 * (Y 5 - Y 0))
    (h0249 : 668139 ≤ 600 * (X 2 - X 1) + (-977 : ℝ) * (Y 2 - Y 1))
    (h0253 : 671048 ≤ (-566 : ℝ) * (X 6 - X 1) + 1003 * (Y 6 - Y 1))
    (h0259 : 669077 ≤ 598 * (X 3 - X 2) + 980 * (Y 3 - Y 2))
    (h0268 : 667358 ≤ 599 * (X 4 - X 3) + (-976 : ℝ) * (Y 4 - Y 3))
    (h0273 : 691358 ≤ (-599 : ℝ) * (X 9 - X 3) + 1024 * (Y 9 - Y 3))
    (h0283 : 667040 ≤ 598 * (X 6 - X 5) + 976 * (Y 6 - Y 5))
    (h0290 : 670608 ≤ 566 * (X 8 - X 6) + 1002 * (Y 8 - Y 6))
    (h0298 : 668320 ≤ 599 * (X 9 - X 8) + (-978 : ℝ) * (Y 9 - Y 8))
    (h0301 : 667040 ≤ 598 * (X 10 - X 9) + 976 * (Y 10 - Y 9))
    : 297 ≤ X 0 ∧ X 0 ≤ 302 ∧ Y 0 ≤ 2 ∧ 598 ≤ X 1 ∧ 498 ≤ Y 1 ∧ 898 ≤ X 2 ∧ Y 2 ≤ 1 ∧ 1198 ≤ X 3 ∧ 499 ≤ Y 3 ∧ 1497 ≤ X 4 ∧ Y 4 ≤ 2 ∧ X 5 ≤ 3 ∧ Y 5 ≤ 502 := by
  have h0304 : 297 ≤ X 0 := by
    linarith only [h0002, h0010, h0013, h0020, h0035, h0038, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0273, h0283, h0290, h0298, h0301]
  have h0305 : X 0 ≤ 302 := by
    linarith only [h0002, h0007, h0010, h0013, h0015, h0238, h0249, h0259]
  have h0306 : Y 0 ≤ 2 := by
    linarith only [h0007, h0010, h0013, h0020, h0027, h0035, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0273, h0283, h0290, h0298, h0301]
  have h0307 : 598 ≤ X 1 := by
    linarith only [h0002, h0020, h0027, h0035, h0038, h0041, h0043, h0238, h0242, h0253, h0283, h0290, h0298, h0301]
  have h0308 : 498 ≤ Y 1 := by
    linarith only [h0002, h0010, h0013, h0020, h0035, h0038, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0273, h0283, h0290, h0298, h0301]
  have h0309 : 898 ≤ X 2 := by
    linarith only [h0002, h0010, h0020, h0024, h0027, h0238, h0242, h0249, h0253, h0283]
  have h0310 : Y 2 ≤ 1 := by
    linarith only [h0002, h0013, h0015, h0020, h0024, h0027, h0238, h0242, h0249, h0253, h0259, h0283]
  have h0311 : 1198 ≤ X 3 := by
    linarith only [h0002, h0010, h0020, h0024, h0027, h0035, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0273, h0283, h0290, h0298, h0301]
  have h0312 : 499 ≤ Y 3 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0024, h0027, h0238, h0242, h0249, h0253, h0259, h0268, h0283]
  have h0313 : 1497 ≤ X 4 := by
    linarith only [h0002, h0010, h0015, h0018, h0020, h0024, h0035, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0268, h0273, h0283, h0290, h0298, h0301]
  have h0314 : Y 4 ≤ 2 := by
    linarith only [h0002, h0010, h0015, h0017, h0020, h0024, h0035, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0268, h0273, h0283, h0290, h0298, h0301]
  have h0315 : X 5 ≤ 3 := by
    linarith only [h0002, h0010, h0013, h0022, h0027, h0035, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0273, h0283, h0290, h0298, h0301]
  have h0316 : Y 5 ≤ 502 := by
    linarith only [h0002, h0010, h0013, h0020, h0035, h0038, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0273, h0283, h0290, h0298, h0301]
  exact ⟨h0304, h0305, h0306, h0307, h0308, h0309, h0310, h0311, h0312, h0313, h0314, h0315, h0316⟩

private theorem cut_133200133_14 (X Y : Fin 12 → ℝ)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0022 : 500 ≤ Y 5)
    (h0024 : 300 ≤ X 6)
    (h0028 : 0 ≤ X 7)
    (h0031 : Y 7 ≤ 1500)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0041 : X 10 ≤ 1200)
    (h0043 : Y 10 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1000 ≤ Y 11)
    (h0238 : 665117 ≤ 602 * (X 1 - X 0) + 970 * (Y 1 - Y 0))
    (h0242 : 666797 ≤ (-562 : ℝ) * (X 5 - X 0) + 997 * (Y 5 - Y 0))
    (h0249 : 668139 ≤ 600 * (X 2 - X 1) + (-977 : ℝ) * (Y 2 - Y 1))
    (h0253 : 671048 ≤ (-566 : ℝ) * (X 6 - X 1) + 1003 * (Y 6 - Y 1))
    (h0259 : 669077 ≤ 598 * (X 3 - X 2) + 980 * (Y 3 - Y 2))
    (h0268 : 667358 ≤ 599 * (X 4 - X 3) + (-976 : ℝ) * (Y 4 - Y 3))
    (h0273 : 691358 ≤ (-599 : ℝ) * (X 9 - X 3) + 1024 * (Y 9 - Y 3))
    (h0275 : 691040 ≤ 598 * (X 11 - X 3) + 1024 * (Y 11 - Y 3))
    (h0283 : 667040 ≤ 598 * (X 6 - X 5) + 976 * (Y 6 - Y 5))
    (h0289 : 672752 ≤ (-598 : ℝ) * (X 7 - X 6) + 988 * (Y 7 - Y 6))
    (h0290 : 670608 ≤ 566 * (X 8 - X 6) + 1002 * (Y 8 - Y 6))
    (h0298 : 668320 ≤ 599 * (X 9 - X 8) + (-978 : ℝ) * (Y 9 - Y 8))
    (h0301 : 667040 ≤ 598 * (X 10 - X 9) + 976 * (Y 10 - Y 9))
    (h0303 : 667320 ≤ 599 * (X 11 - X 10) + (-976 : ℝ) * (Y 11 - Y 10))
    : X 6 ≤ 302 ∧ 999 ≤ Y 6 ∧ X 7 ≤ 3 ∧ 1498 ≤ Y 7 ∧ 598 ≤ X 8 ∧ 1499 ≤ Y 8 ∧ 898 ≤ X 9 ∧ Y 9 ≤ 1001 ∧ 1197 ≤ X 10 ∧ 1499 ≤ Y 10 ∧ 1497 ≤ X 11 ∧ Y 11 ≤ 1002 := by
  have h0317 : X 6 ≤ 302 := by
    linarith only [h0002, h0010, h0013, h0020, h0035, h0038, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0273, h0283, h0290, h0298, h0301]
  have h0318 : 999 ≤ Y 6 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0022, h0238, h0242, h0249, h0253, h0259, h0283]
  have h0319 : X 7 ≤ 3 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0031, h0035, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0273, h0283, h0289, h0290, h0298, h0301]
  have h0320 : 1498 ≤ Y 7 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0028, h0035, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0273, h0283, h0289, h0290, h0298, h0301]
  have h0321 : 598 ≤ X 8 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0022, h0035, h0238, h0242, h0249, h0253, h0259, h0283, h0290]
  have h0322 : 1499 ≤ Y 8 := by
    linarith only [h0002, h0010, h0013, h0020, h0022, h0038, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0273, h0283, h0290, h0298, h0301]
  have h0323 : 898 ≤ X 9 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0022, h0035, h0038, h0238, h0242, h0249, h0253, h0259, h0283, h0290, h0298]
  have h0324 : Y 9 ≤ 1001 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0022, h0035, h0041, h0043, h0238, h0242, h0249, h0253, h0259, h0283, h0290, h0298, h0301]
  have h0325 : 1197 ≤ X 10 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0022, h0035, h0038, h0043, h0238, h0242, h0249, h0253, h0259, h0283, h0290, h0298, h0301]
  have h0326 : 1499 ≤ Y 10 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0022, h0035, h0038, h0045, h0046, h0238, h0242, h0249, h0253, h0259, h0283, h0290, h0298, h0301, h0303]
  have h0327 : 1497 ≤ X 11 := by
    linarith only [h0002, h0010, h0017, h0018, h0020, h0022, h0024, h0035, h0038, h0043, h0238, h0242, h0249, h0253, h0259, h0268, h0275, h0283, h0290, h0298, h0301, h0303]
  have h0328 : Y 11 ≤ 1002 := by
    linarith only [h0002, h0010, h0013, h0015, h0020, h0022, h0035, h0038, h0043, h0045, h0238, h0242, h0249, h0253, h0259, h0283, h0290, h0298, h0301, h0303]
  exact ⟨h0317, h0318, h0319, h0320, h0321, h0322, h0323, h0324, h0325, h0326, h0327, h0328⟩

private theorem case_133200133 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 0, 1, 3, 3] x y) (sep : SeparatedAt 1 x y)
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
  have h0028 : 0 ≤ X 7 := by
    dsimp only [X]
    linarith only [p7.1]
  have h0029 : X 7 ≤ 500 := by
    dsimp only [X]
    linarith only [p7.2.1]
  have h0030 : 1000 ≤ Y 7 := by
    dsimp only [Y]
    linarith only [p7.2.2.1]
  have h0031 : Y 7 ≤ 1500 := by
    dsimp only [Y]
    linarith only [p7.2.2.2]
  have h0032 : 500 ≤ X 8 := by
    dsimp only [X]
    linarith only [p8.1]
  have h0033 : X 8 ≤ 700 := by
    dsimp only [X]
    linarith only [p8.2.1]
  have h0034 : 1300 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 1500 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0036 : 800 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 1000 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 1000 ≤ Y 9 := by
    dsimp only [Y]
    linarith only [p9.2.2.1]
  have h0039 : Y 9 ≤ 1200 := by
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
  obtain ⟨h0049, h0050, h0052, h0053, h0055, h0056, h0058, h0059, h0060⟩ :=
    cut_133200133_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0025 h0026 h0027 h0036
      h0037 h0038 h0039 h0040 h0041 h0042 h0043
  obtain ⟨h0061, h0062, h0064, h0065, h0067, h0069, h0070, h0072, h0073⟩ :=
    cut_133200133_02 X Y dp
      h0000 h0001 h0003 h0020 h0021 h0022 h0023 h0024 h0026 h0027 h0028 h0029
      h0030 h0031 h0032 h0033 h0034 h0035 h0049 h0055 h0060
  obtain ⟨h0074, h0075, h0077, h0078, h0080, h0081, h0083, h0085, h0086⟩ :=
    cut_133200133_03 X Y dp
      h0013 h0016 h0017 h0019 h0028 h0031 h0033 h0035 h0038 h0041 h0043 h0044
      h0045 h0046 h0047 h0050 h0053 h0055 h0056 h0059 h0062 h0067 h0069 h0070
      h0073
  obtain ⟨h0087, h0089, h0091, h0092, h0094, h0095, h0097, h0099⟩ :=
    cut_133200133_04 X Y dp
      h0000 h0001 h0002 h0004 h0005 h0006 h0007 h0008 h0010 h0015 h0020 h0021
      h0022 h0052 h0058 h0064 h0072 h0086
  obtain ⟨h0100, h0104, h0111, h0114, h0115, h0121, h0122, h0130, h0135, h0137, h0145, h0151, h0152⟩ :=
    cut_133200133_05 X Y dp
      h0000 h0002 h0007 h0010 h0013 h0015 h0016 h0017 h0018 h0020 h0022 h0024
      h0027 h0028 h0031 h0035 h0038 h0045 h0046 h0052 h0053 h0055 h0058 h0059
      h0061 h0064 h0065 h0067 h0074 h0075 h0077 h0078 h0080 h0081 h0083 h0085
      h0087 h0089 h0091 h0092 h0094 h0095 h0097 h0099
  obtain ⟨h0153, h0156, h0160, h0163, h0165, h0166, h0167, h0168, h0169, h0170, h0171, h0172, h0173⟩ :=
    cut_133200133_06 X Y dp
      h0002 h0010 h0013 h0015 h0020 h0024 h0027 h0028 h0031 h0035 h0038 h0041
      h0043 h0045 h0046 h0050 h0055 h0056 h0058 h0061 h0065 h0067 h0074 h0075
      h0077 h0078 h0080 h0081 h0083 h0085 h0094 h0100 h0104 h0111 h0114 h0115
      h0121 h0135 h0145 h0152
  obtain ⟨h0174, h0175, h0176, h0177, h0178, h0179, h0180, h0181, h0182, h0183, h0184, h0185, h0186⟩ :=
    cut_133200133_07 X Y
      h0010 h0015 h0017 h0020 h0024 h0027 h0028 h0035 h0038 h0041 h0043 h0055
      h0058 h0077 h0094 h0111 h0114 h0115 h0121 h0122 h0130 h0135 h0145 h0151
      h0152 h0153 h0156 h0160 h0163
  obtain ⟨h0187, h0188, h0191, h0193, h0195, h0196, h0198, h0199⟩ :=
    cut_133200133_08 X Y dp
      h0002 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0031 h0035 h0038
      h0041 h0043 h0045 h0046 h0058 h0111 h0114 h0115 h0121 h0137 h0145 h0152
      h0153 h0160 h0163 h0165 h0166 h0167 h0172 h0173 h0174 h0175 h0176 h0177
      h0180 h0181 h0182 h0183 h0186
  obtain ⟨h0200, h0201, h0203, h0204, h0206, h0208, h0209, h0211, h0212⟩ :=
    cut_133200133_09 X Y dp
      h0002 h0007 h0020 h0022 h0024 h0027 h0028 h0077 h0094 h0097 h0167 h0168
      h0169 h0176 h0177 h0178 h0179 h0191 h0199
  obtain ⟨h0214, h0216, h0218, h0219, h0221, h0223, h0224, h0225⟩ :=
    cut_133200133_10 X Y dp
      h0010 h0013 h0015 h0017 h0024 h0027 h0028 h0038 h0041 h0043 h0045 h0046
      h0055 h0058 h0170 h0171 h0172 h0178 h0181 h0184 h0185 h0186 h0187 h0188
      h0193 h0195 h0196 h0198 h0200 h0204
  obtain ⟨h0226, h0228, h0230, h0232, h0234, h0235, h0237, h0238⟩ :=
    cut_133200133_11 X Y dp
      h0002 h0007 h0013 h0015 h0018 h0024 h0027 h0038 h0041 h0043 h0045 h0046
      h0055 h0094 h0097 h0178 h0184 h0185 h0193 h0204 h0206 h0208 h0209 h0212
      h0214 h0216 h0218 h0219 h0223 h0224 h0225
  obtain ⟨h0242, h0249, h0253, h0259, h0268, h0273, h0275, h0283, h0289, h0290, h0298, h0301, h0303⟩ :=
    cut_133200133_12 X Y dp
      h0002 h0007 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0027 h0028
      h0031 h0035 h0038 h0041 h0043 h0045 h0046 h0055 h0058 h0077 h0094 h0097
      h0170 h0171 h0178 h0183 h0185 h0200 h0201 h0203 h0204 h0206 h0208 h0209
      h0211 h0212 h0221 h0223 h0225 h0226 h0228 h0230 h0232 h0234 h0235 h0237
  obtain ⟨h0304, h0305, h0306, h0307, h0308, h0309, h0310, h0311, h0312, h0313, h0314, h0315, h0316⟩ :=
    cut_133200133_13 X Y
      h0002 h0007 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0027 h0035
      h0038 h0041 h0043 h0238 h0242 h0249 h0253 h0259 h0268 h0273 h0283 h0290
      h0298 h0301
  obtain ⟨h0317, h0318, h0319, h0320, h0321, h0322, h0323, h0324, h0325, h0326, h0327, h0328⟩ :=
    cut_133200133_14 X Y
      h0002 h0010 h0013 h0015 h0017 h0018 h0020 h0022 h0024 h0028 h0031 h0035
      h0038 h0041 h0043 h0045 h0046 h0238 h0242 h0249 h0253 h0259 h0268 h0273
      h0275 h0283 h0289 h0290 h0298 h0301 h0303
  let order : Fin 12 → Fin 12 := ![7, 5, 6, 0, 8, 1, 9, 2, 10, 3, 11, 4]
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
    · change |15 - y 7 - (node 0).1| < 1 / 20 ∧ |x 7 - (node 0).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0028 h0319 h0320 h0031
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0028, h0319, h0320, h0031]
    · change |15 - y 5 - (node 1).1| < 1 / 20 ∧ |x 5 - (node 1).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0020 h0315 h0022 h0316
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0020, h0315, h0022, h0316]
    · change |15 - y 6 - (node 2).1| < 1 / 20 ∧ |x 6 - (node 2).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0024 h0317 h0318 h0027
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0024, h0317, h0318, h0027]
    · change |15 - y 0 - (node 3).1| < 1 / 20 ∧ |x 0 - (node 3).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0304 h0305 h0002 h0306
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0304, h0305, h0002, h0306]
    · change |15 - y 8 - (node 4).1| < 1 / 20 ∧ |x 8 - (node 4).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0321 h0077 h0322 h0035
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0321, h0077, h0322, h0035]
    · change |15 - y 1 - (node 5).1| < 1 / 20 ∧ |x 1 - (node 5).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0307 h0094 h0308 h0007
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0307, h0094, h0308, h0007]
    · change |15 - y 9 - (node 6).1| < 1 / 20 ∧ |x 9 - (node 6).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0323 h0055 h0038 h0324
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0323, h0055, h0038, h0324]
    · change |15 - y 2 - (node 7).1| < 1 / 20 ∧ |x 2 - (node 7).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0309 h0058 h0010 h0310
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0309, h0058, h0010, h0310]
    · change |15 - y 10 - (node 8).1| < 1 / 20 ∧ |x 10 - (node 8).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0325 h0041 h0326 h0043
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0325, h0041, h0326, h0043]
    · change |15 - y 3 - (node 9).1| < 1 / 20 ∧ |x 3 - (node 9).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0311 h0013 h0312 h0015
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0311, h0013, h0312, h0015]
    · change |15 - y 11 - (node 10).1| < 1 / 20 ∧ |x 11 - (node 10).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0327 h0045 h0046 h0328
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0327, h0045, h0046, h0328]
    · change |15 - y 4 - (node 11).1| < 1 / 20 ∧ |x 4 - (node 11).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0313 h0017 h0018 h0314
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0313, h0017, h0018, h0314]
  have hpin := local_unique u v hw hsep hnear
  refine Or.inr ⟨{7, 6, 8, 9, 10, 11}, 10, by decide, ?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · have hc : 15 - y 7 = (node 0).1 := (hpin 0).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : 15 - y 6 = (node 2).1 := (hpin 2).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : 15 - y 8 = (node 4).1 := (hpin 4).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : 15 - y 9 = (node 6).1 := (hpin 6).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : 15 - y 10 = (node 8).1 := (hpin 8).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : 15 - y 11 = (node 10).1 := (hpin 10).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]

/-- Closed corner boxes for `133 / 200 / 133` force a six-point strip. -/
theorem grid_pattern_133200133 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 0, 1, 3, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact case_133200133 x y fit sep

private theorem cut_133201113_01 (X Y : Fin 12 → ℝ)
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

private theorem case_133201113 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_133201113_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0028 h0029 h0030 h0031
      h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047
  exact h0059

/-- Closed corner boxes for `133 / 201 / 113` force a six-point strip. -/
theorem grid_pattern_133201113 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 1, 1, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133201113 x y fit sep).elim

private theorem cut_212101313l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212101313l_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212101313l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_212101313l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0048
  have h0067 :=
    cut_212101313l_02 X Y dp
      h0004 h0007 h0020 h0023 h0032 h0033 h0034 h0035 h0053 h0055 h0060 h0064
  exact h0067

private theorem cut_212101313r_01 (X Y : Fin 12 → ℝ)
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
    apply box_conflict (a := 100) (b := 58) (dp 5 8 (by decide))
    · linarith only [h0020, h0021, h0062, h0023, h0032, h0033, h0034, h0035]
    · linarith only [h0020, h0021, h0062, h0023, h0032, h0033, h0034, h0035]
    · linarith only [h0020, h0021, h0062, h0023, h0032, h0033, h0034, h0035]
    · linarith only [h0020, h0021, h0062, h0023, h0032, h0033, h0034, h0035]
    · norm_num
  exact h0063

private theorem case_212101313r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  have h0063 :=
    cut_212101313r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0048
  exact h0063

/-- Closed corner boxes for `212 / 101 / 313` force a six-point strip. -/
theorem grid_pattern_212101313 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 3, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212101313l x y fit sep h0).elim
  · exact (case_212101313r x y fit sep h0).elim

private theorem cut_212101331_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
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
    : 90 < (X 1 - X 5) := by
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
  have h0051 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0033]
    · linarith only [h0020, h0021, h0032, h0033]
    · norm_num
  have h0052 : Y 5 ≤ 157 := by
    linarith only [h0051, h0049]
  have h0053 : 64 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 97) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0022, h0052, h0006, h0007]
    · linarith only [h0022, h0052, h0006, h0007]
    · norm_num
  have h0054 : X 5 ≤ 36 := by
    linarith only [h0053, h0005]
  have h0055 : 64 ≤ X 1 := by
    linarith only [h0053, h0020]
  have h0056 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0049, h0050, h0039]
    · linarith only [h0034, h0049, h0050, h0039]
    · norm_num
  have h0057 : X 8 ≤ 81 := by
    linarith only [h0056, h0037]
  have h0059 : 83 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0052, h0034]
    · linarith only [h0020, h0054, h0032, h0057]
    · linarith only [h0020, h0054, h0032, h0057]
    · norm_num
  have h0060 : Y 5 ≤ 133 := by
    linarith only [h0059, h0049]
  have h0061 : 90 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 73) (dp 5 1 (by decide))
    · linarith only [h0054, h0055]
    · linarith only [h0022, h0060, h0006, h0007]
    · linarith only [h0022, h0060, h0006, h0007]
    · norm_num
  exact h0061

private theorem cut_212101331_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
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
    (h0061 : 90 < (X 1 - X 5))
    : False := by
  have h0063 : 90 ≤ X 1 := by
    linarith only [h0061, h0020]
  have h0064 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0007, h0010, h0011]
    · linarith only [h0006, h0007, h0010, h0011]
    · norm_num
  have h0065 : 149 ≤ X 2 := by
    linarith only [h0064, h0063]
  have h0066 : 72 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0065, h0009]
    · linarith only [h0012, h0013, h0065, h0009]
    · norm_num
  have h0068 : 72 ≤ Y 2 := by
    linarith only [h0066, h0014]
  have h0069 : 38 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 110) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0068]
    · linarith only [h0063, h0005, h0065, h0009]
    · linarith only [h0063, h0005, h0065, h0009]
    · norm_num
  have h0070 : Y 1 ≤ 62 := by
    linarith only [h0069, h0011]
  have h0071 : 98 ≤ Y 2 := by
    linarith only [h0069, h0006]
  have h0072 : 109 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 40) (dp 1 2 (by decide))
    · linarith only [h0005, h0065]
    · linarith only [h0006, h0070, h0071, h0011]
    · linarith only [h0006, h0070, h0071, h0011]
    · norm_num
  have h0073 : X 1 ≤ 91 := by
    linarith only [h0072, h0009]
  have h0075 : False := by
    apply box_conflict (a := 91) (b := 62) (dp 0 1 (by decide))
    · linarith only [h0000, h0001, h0002, h0003, h0063, h0073, h0006, h0070]
    · linarith only [h0000, h0001, h0002, h0003, h0063, h0073, h0006, h0070]
    · linarith only [h0000, h0001, h0002, h0003, h0063, h0073, h0006, h0070]
    · linarith only [h0000, h0001, h0002, h0003, h0063, h0073, h0006, h0070]
    · norm_num
  exact h0075

private theorem case_212101331 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 3, 3, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p9 : (5 : ℝ) ≤ x 9 ∧ x 9 ≤ 7 ∧ (13 : ℝ) ≤ y 9 ∧ y 9 ≤ 15 := by
    have h := fit 9
    change ((5 : ℕ) : ℝ) ≤ x 9 ∧ x 9 ≤ ((7 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 9 ∧ y 9 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0061 :=
    cut_212101331_01 X Y dp
      h0004 h0005 h0006 h0007 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035
      h0036 h0037 h0038 h0039
  have h0075 :=
    cut_212101331_02 X Y dp
      h0000 h0001 h0002 h0003 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0061
  exact h0075

/-- Closed corner boxes for `212 / 101 / 331` force a six-point strip. -/
theorem grid_pattern_212101331 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 3, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212101331 x y fit sep).elim

private theorem cut_212110213l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212110213l_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212110213l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_212110213l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0028
      h0029 h0030 h0031 h0048
  have h0069 :=
    cut_212110213l_02 X Y dp
      h0004 h0005 h0021 h0031 h0051 h0057 h0058 h0061 h0066
  exact h0069

private theorem cut_212110213r_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212110213r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_212110213r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0028 h0029 h0030 h0031 h0048
  exact h0065

/-- Closed corner boxes for `212 / 110 / 213` force a six-point strip. -/
theorem grid_pattern_212110213 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212110213l x y fit sep h0).elim
  · exact (case_212110213r x y fit sep h0).elim

private theorem cut_212111131l_01 (X Y : Fin 12 → ℝ)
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
  have h0062 : 91 ≤ Y 1 := by
    linarith only [h0060, h0002]
  have h0076 : 72 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 91) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0015, h0018]
    · linarith only [h0056, h0013, h0016, h0017]
    · linarith only [h0056, h0013, h0016, h0017]
    · norm_num
  have h0077 : Y 3 ≤ 28 := by
    linarith only [h0076, h0019]
  exact ⟨h0050, h0055, h0056, h0058, h0059, h0062, h0076, h0077⟩

private theorem cut_212111131l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0050 : Y 2 ≤ 26)
    (h0055 : X 2 ≤ 131)
    (h0056 : 209 ≤ X 3)
    (h0059 : 119 ≤ X 2)
    (h0076 : 72 < (Y 4 - Y 3))
    (h0077 : Y 3 ≤ 28)
    : 131 ≤ Y 7 ∧ Y 7 ≤ 169 ∧ X 7 ≤ 211 := by
  have h0078 : 72 ≤ Y 4 := by
    linarith only [h0076, h0014]
  have h0079 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0080 : 131 ≤ Y 7 := by
    linarith only [h0079, h0078]
  have h0081 : 113 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 28) (dp 2 3 (by decide))
    · linarith only [h0055, h0056]
    · linarith only [h0010, h0050, h0014, h0077]
    · linarith only [h0010, h0050, h0014, h0077]
    · norm_num
  have h0083 : 232 ≤ X 3 := by
    linarith only [h0081, h0059]
  have h0084 : 94 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 68) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0077, h0078]
    · linarith only [h0083, h0013, h0016, h0017]
    · linarith only [h0083, h0013, h0016, h0017]
    · norm_num
  have h0086 : 94 ≤ Y 4 := by
    linarith only [h0084, h0014]
  have h0087 : 48 < (X 4 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 7)) (b := 106) (dp 7 4 (by decide))
    · linarith only [h0029, h0016]
    · linarith only [h0080, h0031, h0086, h0019]
    · linarith only [h0080, h0031, h0086, h0019]
    · norm_num
  have h0088 : X 7 ≤ 252 := by
    linarith only [h0087, h0017]
  have h0089 : 71 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 92) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0028, h0088, h0040, h0041]
    · linarith only [h0028, h0088, h0040, h0041]
    · norm_num
  have h0090 : Y 7 ≤ 169 := by
    linarith only [h0089, h0043]
  have h0092 : 89 < (X 4 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 7)) (b := 75) (dp 7 4 (by decide))
    · linarith only [h0088, h0016]
    · linarith only [h0080, h0090, h0086, h0019]
    · linarith only [h0080, h0090, h0086, h0019]
    · norm_num
  have h0093 : X 7 ≤ 211 := by
    linarith only [h0092, h0017]
  exact ⟨h0080, h0090, h0093⟩

private theorem cut_212111131l_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 200 ≤ X 7)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0058 : X 1 ≤ 72)
    (h0062 : 91 ≤ Y 1)
    (h0080 : 131 ≤ Y 7)
    (h0090 : Y 7 ≤ 169)
    (h0093 : X 7 ≤ 211)
    : False := by
  have h0095 : 94 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 69) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0026, h0027, h0080, h0090]
    · linarith only [h0026, h0027, h0080, h0090]
    · norm_num
  have h0096 : X 6 ≤ 117 := by
    linarith only [h0095, h0093]
  have h0097 : 101 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 57) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0026]
    · linarith only [h0004, h0058, h0024, h0096]
    · linarith only [h0004, h0058, h0024, h0096]
    · norm_num
  have h0099 : 192 ≤ Y 6 := by
    linarith only [h0097, h0062]
  have h0100 : False := by
    apply box_conflict (a := 40) (b := 108) (dp 6 9 (by decide))
    · linarith only [h0024, h0096, h0099, h0027, h0036, h0037, h0038, h0039]
    · linarith only [h0024, h0096, h0099, h0027, h0036, h0037, h0038, h0039]
    · linarith only [h0024, h0096, h0099, h0027, h0036, h0037, h0038, h0039]
    · linarith only [h0024, h0096, h0099, h0027, h0036, h0037, h0038, h0039]
    · norm_num
  exact h0100

private theorem case_212111131l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 1, 3, 1] x y) (sep : SeparatedAt 1 x y)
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
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0050, h0055, h0056, h0058, h0059, h0062, h0076, h0077⟩ :=
    cut_212111131l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012
      h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0048
  obtain ⟨h0080, h0090, h0093⟩ :=
    cut_212111131l_02 X Y dp
      h0010 h0013 h0014 h0016 h0017 h0019 h0028 h0029 h0030 h0031 h0040 h0041
      h0042 h0043 h0050 h0055 h0056 h0059 h0076 h0077
  have h0100 :=
    cut_212111131l_03 X Y dp
      h0004 h0007 h0024 h0025 h0026 h0027 h0028 h0036 h0037 h0038 h0039 h0058
      h0062 h0080 h0090 h0093
  exact h0100

private theorem cut_212111131r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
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
    (h0027 : Y 6 ≤ 200)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : Y 3 ≤ 26 ∧ 74 ≤ Y 2 ∧ 133 ≤ Y 6 ∧ X 6 ≤ 154 ∧ X 2 ≤ 181 ∧ 209 ≤ X 3 ∧ X 1 ≤ 72 ∧ 169 ≤ X 2 := by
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
  have h0054 : 46 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 107) (dp 6 10 (by decide))
    · linarith only [h0025, h0040]
    · linarith only [h0053, h0027, h0042, h0043]
    · linarith only [h0053, h0027, h0042, h0043]
    · norm_num
  have h0055 : X 6 ≤ 154 := by
    linarith only [h0054, h0041]
  have h0056 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0051, h0011, h0014, h0050]
    · linarith only [h0051, h0011, h0014, h0050]
    · norm_num
  have h0057 : X 2 ≤ 181 := by
    linarith only [h0056, h0013]
  have h0058 : 209 ≤ X 3 := by
    linarith only [h0056, h0048]
  have h0059 : 109 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 40) (dp 1 2 (by decide))
    · linarith only [h0005, h0048]
    · linarith only [h0006, h0007, h0051, h0011]
    · linarith only [h0006, h0007, h0051, h0011]
    · norm_num
  have h0060 : X 1 ≤ 72 := by
    linarith only [h0059, h0057]
  have h0061 : 169 ≤ X 2 := by
    linarith only [h0059, h0004]
  exact ⟨h0050, h0051, h0053, h0055, h0057, h0058, h0060, h0061⟩

private theorem cut_212111131r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0050 : Y 3 ≤ 26)
    (h0051 : 74 ≤ Y 2)
    (h0057 : X 2 ≤ 181)
    (h0058 : 209 ≤ X 3)
    (h0060 : X 1 ≤ 72)
    (h0061 : 169 ≤ X 2)
    : 182 ≤ Y 5 ∧ X 5 ≤ 31 ∧ Y 5 ≤ 191 ∧ 92 < (Y 2 - Y 3) := by
  have h0062 : 91 < (Y 1 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 1 - X 0)) (b := 72) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0006]
    · linarith only [h0000, h0001, h0004, h0060]
    · linarith only [h0000, h0001, h0004, h0060]
    · norm_num
  have h0064 : 91 ≤ Y 1 := by
    linarith only [h0062, h0002]
  have h0065 : 91 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 72) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0060, h0020, h0021]
    · linarith only [h0004, h0060, h0020, h0021]
    · norm_num
  have h0066 : 182 ≤ Y 5 := by
    linarith only [h0065, h0064]
  have h0067 : 41 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 109) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0066, h0023, h0064, h0007]
    · linarith only [h0066, h0023, h0064, h0007]
    · norm_num
  have h0068 : X 5 ≤ 31 := by
    linarith only [h0067, h0060]
  have h0069 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0068, h0032, h0033]
    · linarith only [h0020, h0068, h0032, h0033]
    · norm_num
  have h0070 : 241 ≤ Y 8 := by
    linarith only [h0069, h0066]
  have h0071 : 100 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 59) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0070, h0035, h0038, h0039]
    · linarith only [h0070, h0035, h0038, h0039]
    · norm_num
  have h0072 : X 8 ≤ 40 := by
    linarith only [h0071, h0037]
  have h0073 : 109 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 40) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0070]
    · linarith only [h0020, h0068, h0032, h0072]
    · linarith only [h0020, h0068, h0032, h0072]
    · norm_num
  have h0074 : Y 5 ≤ 191 := by
    linarith only [h0073, h0035]
  have h0076 : 92 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 71) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0050, h0051]
    · linarith only [h0058, h0013, h0061, h0057]
    · linarith only [h0058, h0013, h0061, h0057]
    · norm_num
  exact ⟨h0066, h0068, h0074, h0076⟩

private theorem cut_212111131r_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0011 : Y 2 ≤ 100)
    (h0014 : 0 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0053 : 133 ≤ Y 6)
    (h0055 : X 6 ≤ 154)
    (h0057 : X 2 ≤ 181)
    (h0061 : 169 ≤ X 2)
    (h0066 : 182 ≤ Y 5)
    (h0068 : X 5 ≤ 31)
    (h0074 : Y 5 ≤ 191)
    (h0076 : 92 < (Y 2 - Y 3))
    : False := by
  have h0078 : 92 ≤ Y 2 := by
    linarith only [h0076, h0014]
  have h0079 : 83 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0053]
    · linarith only [h0061, h0057, h0024, h0055]
    · linarith only [h0061, h0057, h0024, h0055]
    · norm_num
  have h0080 : 175 ≤ Y 6 := by
    linarith only [h0079, h0078]
  have h0081 : 96 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 65) (dp 6 10 (by decide))
    · linarith only [h0055, h0040]
    · linarith only [h0080, h0027, h0042, h0043]
    · linarith only [h0080, h0027, h0042, h0043]
    · norm_num
  have h0082 : X 6 ≤ 104 := by
    linarith only [h0081, h0041]
  have h0084 : False := by
    apply box_conflict (a := 104) (b := 18) (dp 5 6 (by decide))
    · linarith only [h0020, h0068, h0066, h0074, h0024, h0082, h0080, h0027]
    · linarith only [h0020, h0068, h0066, h0074, h0024, h0082, h0080, h0027]
    · linarith only [h0020, h0068, h0066, h0074, h0024, h0082, h0080, h0027]
    · linarith only [h0020, h0068, h0066, h0074, h0024, h0082, h0080, h0027]
    · norm_num
  exact h0084

private theorem case_212111131r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 1, 3, 1] x y) (sep : SeparatedAt 1 x y)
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
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0050, h0051, h0053, h0055, h0057, h0058, h0060, h0061⟩ :=
    cut_212111131r_01 X Y dp
      h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024
      h0025 h0026 h0027 h0040 h0041 h0042 h0043 h0048
  obtain ⟨h0066, h0068, h0074, h0076⟩ :=
    cut_212111131r_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0006 h0007 h0013 h0020 h0021 h0022 h0023
      h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0050 h0051 h0057 h0058
      h0060 h0061
  have h0084 :=
    cut_212111131r_03 X Y dp
      h0011 h0014 h0020 h0024 h0027 h0040 h0041 h0042 h0043 h0053 h0055 h0057
      h0061 h0066 h0068 h0074 h0076
  exact h0084

/-- Closed corner boxes for `212 / 111 / 131` force a six-point strip. -/
theorem grid_pattern_212111131 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 1, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212111131l x y fit sep h0).elim
  · exact (case_212111131r x y fit sep h0).elim

private theorem cut_212210033_01 (X Y : Fin 12 → ℝ)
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
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 40)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 140)
    (h0028 : 100 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0036 : 160 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    : 84 ≤ X 1 ∧ Y 2 ≤ 53 ∧ 103 < (X 3 - X 2) := by
  have h0048 : 84 < (Y 10 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 10 - X 9)) (b := 80) (by simpa only [add_comm] using dp 9 10 (by decide : (9 : Fin 12) ≠ 10))
    · linarith only [h0039, h0042]
    · linarith only [h0036, h0037, h0040, h0041]
    · linarith only [h0036, h0037, h0040, h0041]
    · norm_num
  have h0049 : Y 9 ≤ 216 := by
    linarith only [h0048, h0043]
  have h0051 : 84 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 80) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0022, h0023, h0006, h0007]
    · linarith only [h0022, h0023, h0006, h0007]
    · norm_num
  have h0053 : 84 ≤ X 1 := by
    linarith only [h0051, h0020]
  have h0054 : 59 < (Y 9 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 9 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 9 (by decide : (7 : Fin 12) ≠ 9))
    · linarith only [h0031, h0038]
    · linarith only [h0028, h0029, h0036, h0037]
    · linarith only [h0028, h0029, h0036, h0037]
    · norm_num
  have h0055 : Y 7 ≤ 157 := by
    linarith only [h0054, h0049]
  have h0056 : 64 < (X 7 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 1)) (b := 97) (dp 1 7 (by decide))
    · linarith only [h0005, h0028]
    · linarith only [h0006, h0007, h0030, h0055]
    · linarith only [h0006, h0007, h0030, h0055]
    · norm_num
  have h0057 : 148 ≤ X 7 := by
    linarith only [h0056, h0053]
  have h0058 : 104 < (Y 9 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 9 - X 7)) (b := 52) (by simpa only [add_comm] using dp 7 9 (by decide : (7 : Fin 12) ≠ 9))
    · linarith only [h0055, h0038]
    · linarith only [h0057, h0029, h0036, h0037]
    · linarith only [h0057, h0029, h0036, h0037]
    · norm_num
  have h0059 : Y 7 ≤ 112 := by
    linarith only [h0058, h0049]
  have h0064 : 59 < (Y 7 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 7 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 7 (by decide : (2 : Fin 12) ≠ 7))
    · linarith only [h0011, h0030]
    · linarith only [h0008, h0009, h0057, h0029]
    · linarith only [h0008, h0009, h0057, h0029]
    · norm_num
  have h0065 : Y 2 ≤ 53 := by
    linarith only [h0064, h0059]
  have h0066 : 103 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 53) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0065, h0014, h0015]
    · linarith only [h0010, h0065, h0014, h0015]
    · norm_num
  exact ⟨h0053, h0065, h0066⟩

private theorem cut_212210033_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 240)
    (h0053 : 84 ≤ X 1)
    (h0065 : Y 2 ≤ 53)
    (h0066 : 103 < (X 3 - X 2))
    : False := by
  have h0067 : X 2 ≤ 137 := by
    linarith only [h0066, h0013]
  have h0069 : False := by
    apply box_conflict (a := 53) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0053, h0005, h0006, h0007, h0008, h0067, h0010, h0065]
    · linarith only [h0053, h0005, h0006, h0007, h0008, h0067, h0010, h0065]
    · linarith only [h0053, h0005, h0006, h0007, h0008, h0067, h0010, h0065]
    · linarith only [h0053, h0005, h0006, h0007, h0008, h0067, h0010, h0065]
    · norm_num
  exact h0069

private theorem case_212210033 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 1, 0, 0, 3, 3] x y) (sep : SeparatedAt 1 x y)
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
  have p7 : (5 : ℝ) ≤ x 7 ∧ x 7 ≤ 10 ∧ (5 : ℝ) ≤ y 7 ∧ y 7 ≤ 10 := by
    have h := fit 7
    change ((5 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((10 : ℕ) : ℝ) at h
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
  obtain ⟨h0053, h0065, h0066⟩ :=
    cut_212210033_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0014 h0015 h0020
      h0021 h0022 h0023 h0028 h0029 h0030 h0031 h0036 h0037 h0038 h0039 h0040
      h0041 h0042 h0043
  have h0069 :=
    cut_212210033_02 X Y dp
      h0005 h0006 h0007 h0008 h0010 h0013 h0053 h0065 h0066
  exact h0069

/-- Closed corner boxes for `212 / 210 / 033` force a six-point strip. -/
theorem grid_pattern_212210033 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 1, 0, 0, 3, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212210033 x y fit sep).elim

private theorem cut_213011212ll_01 (X Y : Fin 12 → ℝ)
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
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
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
  have h0060 : 299 < (Y 10 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 10 - X 6)) (b := 500) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0024, h0025, h0040, h0041]
    · linarith only [h0024, h0025, h0040, h0041]
    · norm_num
  have h0061 : Y 6 ≤ 901 := by
    linarith only [h0060, h0043]
  have h0062 : 299 < (Y 6 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 6 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0049, h0024, h0025]
    · linarith only [h0012, h0049, h0024, h0025]
    · norm_num
  exact ⟨h0051, h0052, h0054, h0055, h0057, h0059, h0061, h0062⟩

private theorem cut_213011212ll_02 (X Y : Fin 12 → ℝ)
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
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0051 : Y 2 ≤ 130)
    (h0052 : 370 ≤ Y 1)
    (h0054 : X 1 ≤ 451)
    (h0055 : 599 ≤ X 2)
    (h0061 : Y 6 ≤ 901)
    (h0062 : 299 < (Y 6 - Y 3))
    : 599 ≤ Y 6 ∧ Y 0 ≤ 131 ∧ X 0 ≤ 152 ∧ 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0) ∧ 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1) ∧ 374300 ≤ 749 * (X 5 - X 1) + 630 * (Y 5 - Y 1) ∧ 550250 ≤ 751 * (X 3 - X 2) + 670 * (Y 3 - Y 2) ∧ 490000 ≤ 700 * (X 4 - X 3) + (-600 : ℝ) * (Y 4 - Y 3) ∧ 340000 ≤ (-600 : ℝ) * (X 5 - X 3) + 700 * (Y 5 - Y 3) ∧ 349499 ≤ 400 * (X 6 - X 3) + 700 * (Y 6 - Y 3) ∧ 299499 ≤ (-300 : ℝ) * (X 10 - X 6) + 700 * (Y 10 - Y 6) := by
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
  have h0122 : 299499 ≤ (-300 : ℝ) * (X 10 - X 6) + 700 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-500 : ℝ)) (b := 200) (c := 99) (d := 601)
      (dp 6 10 (by decide))
      (by linarith only [h0024, h0025, h0063, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0024, h0025, h0063, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0024, h0025, h0063, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0024, h0025, h0063, h0061, h0040, h0041, h0042, h0043])
    linarith only [step]
  exact ⟨h0063, h0065, h0067, h0068, h0079, h0082, h0089, h0098, h0099, h0100, h0122⟩

private theorem cut_213011212ll_03 (X Y : Fin 12 → ℝ)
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
    (h0025 : X 6 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0054 : X 1 ≤ 451)
    (h0055 : 599 ≤ X 2)
    (h0057 : X 9 ≤ 901)
    (h0059 : 599 ≤ X 9)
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
    (h0122 : 299499 ≤ (-300 : ℝ) * (X 10 - X 6) + 700 * (Y 10 - Y 6))
    : 303 ≤ Y 3 ∧ 525 ≤ Y 5 ∧ 1077 ≤ X 6 ∧ 602 ≤ Y 6 ∧ 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0) ∧ 551100 ≤ 598 * (X 2 - X 1) + (-789 : ℝ) * (Y 2 - Y 1) ∧ 389100 ≤ 749 * (X 5 - X 1) + 617 * (Y 5 - Y 1) ∧ 557250 ≤ 751 * (X 3 - X 2) + 684 * (Y 3 - Y 2) := by
  have h0128 : 299499 ≤ 700 * (X 9 - X 8) + (-300 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 99) (b := 601) (c := (-500 : ℝ)) (d := 200)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
    linarith only [step]
  have h0131 : 299499 ≤ 700 * (X 10 - X 9) + (-300 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 99) (b := 601) (c := (-500 : ℝ)) (d := 200)
      (dp 9 10 (by decide))
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0134 : 408 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0068, h0079]
  have h0135 : Y 2 ≤ 119 := by
    linarith only [h0004, h0007, h0049, h0015, h0079, h0089]
  have h0136 : 303 ≤ Y 3 := by
    linarith only [h0055, h0010, h0017, h0018, h0089, h0098]
  have h0137 : 525 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0068, h0079, h0082, h0089, h0098, h0099]
  have h0138 : 1077 ≤ X 6 := by
    linarith only [h0055, h0010, h0017, h0018, h0032, h0035, h0043, h0089, h0098, h0100, h0122, h0128, h0131]
  have h0139 : 299 < (Y 6 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 6 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0063]
    · linarith only [h0012, h0049, h0138, h0025]
    · linarith only [h0012, h0049, h0138, h0025]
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
  exact ⟨h0136, h0137, h0138, h0140, h0141, h0152, h0155, h0162⟩

private theorem cut_213011212ll_04 (X Y : Fin 12 → ℝ)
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
    (h0025 : X 6 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0055 : 599 ≤ X 2)
    (h0057 : X 9 ≤ 901)
    (h0059 : 599 ≤ X 9)
    (h0061 : Y 6 ≤ 901)
    (h0136 : 303 ≤ Y 3)
    (h0137 : 525 ≤ Y 5)
    (h0138 : 1077 ≤ X 6)
    (h0140 : 602 ≤ Y 6)
    (h0141 : 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0))
    (h0152 : 551100 ≤ 598 * (X 2 - X 1) + (-789 : ℝ) * (Y 2 - Y 1))
    (h0155 : 389100 ≤ 749 * (X 5 - X 1) + 617 * (Y 5 - Y 1))
    (h0162 : 557250 ≤ 751 * (X 3 - X 2) + 684 * (Y 3 - Y 2))
    : 413 ≤ Y 1 ∧ Y 2 ≤ 113 ∧ 306 ≤ Y 3 ∧ 547 ≤ Y 5 ∧ 1167 ≤ X 6 ∧ 605 ≤ Y 6 := by
  have h0171 : 491500 ≤ 700 * (X 4 - X 3) + (-603 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-103 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0136, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0136, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0136, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0136, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0172 : 357425 ≤ (-600 : ℝ) * (X 5 - X 3) + 722 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 25) (d := 697)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0049, h0136, h0015, h0020, h0021, h0137, h0023])
      (by linarith only [h0012, h0049, h0136, h0015, h0020, h0021, h0137, h0023])
      (by linarith only [h0012, h0049, h0136, h0015, h0020, h0021, h0137, h0023])
      (by linarith only [h0012, h0049, h0136, h0015, h0020, h0021, h0137, h0023])
    linarith only [step]
  have h0173 : 389496 ≤ 477 * (X 6 - X 3) + 700 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-23 : ℝ)) (b := 500) (c := 102) (d := 598)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0136, h0015, h0138, h0025, h0140, h0061])
      (by linarith only [h0012, h0049, h0136, h0015, h0138, h0025, h0140, h0061])
      (by linarith only [h0012, h0049, h0136, h0015, h0138, h0025, h0140, h0061])
      (by linarith only [h0012, h0049, h0136, h0015, h0138, h0025, h0140, h0061])
    linarith only [step]
  have h0195 : 337702 ≤ (-377 : ℝ) * (X 10 - X 6) + 697 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-500 : ℝ)) (b := 123) (c := 99) (d := 598)
      (dp 6 10 (by decide))
      (by linarith only [h0138, h0025, h0140, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0138, h0025, h0140, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0138, h0025, h0140, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0138, h0025, h0140, h0061, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0201 : 299499 ≤ 700 * (X 9 - X 8) + (-300 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 99) (b := 601) (c := (-500 : ℝ)) (d := 200)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
    linarith only [step]
  have h0204 : 299499 ≤ 700 * (X 10 - X 9) + (-300 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 99) (b := 601) (c := (-500 : ℝ)) (d := 200)
      (dp 9 10 (by decide))
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0207 : 413 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0141, h0152]
  have h0208 : Y 2 ≤ 113 := by
    linarith only [h0004, h0007, h0049, h0015, h0152, h0162]
  have h0209 : 306 ≤ Y 3 := by
    linarith only [h0055, h0010, h0017, h0018, h0162, h0171]
  have h0210 : 547 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0141, h0152, h0155, h0162, h0171, h0172]
  have h0211 : 1167 ≤ X 6 := by
    linarith only [h0055, h0010, h0017, h0018, h0032, h0035, h0043, h0162, h0171, h0173, h0195, h0201, h0204]
  have h0212 : 299 < (Y 6 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 6 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0140]
    · linarith only [h0012, h0049, h0211, h0025]
    · linarith only [h0012, h0049, h0211, h0025]
    · norm_num
  have h0213 : 605 ≤ Y 6 := by
    linarith only [h0212, h0209]
  exact ⟨h0207, h0208, h0209, h0210, h0211, h0213⟩

private theorem cut_213011212ll_05 (X Y : Fin 12 → ℝ)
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
    (h0025 : X 6 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0054 : X 1 ≤ 451)
    (h0055 : 599 ≤ X 2)
    (h0057 : X 9 ≤ 901)
    (h0059 : 599 ≤ X 9)
    (h0061 : Y 6 ≤ 901)
    (h0065 : Y 0 ≤ 131)
    (h0067 : X 0 ≤ 152)
    (h0207 : 413 ≤ Y 1)
    (h0208 : Y 2 ≤ 113)
    (h0209 : 306 ≤ Y 3)
    (h0210 : 547 ≤ Y 5)
    (h0211 : 1167 ≤ X 6)
    (h0213 : 605 ≤ Y 6)
    : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 556600 ≤ 598 * (X 2 - X 1) + (-800 : ℝ) * (Y 2 - Y 1) ∧ 401889 ≤ 749 * (X 5 - X 1) + 634 * (Y 5 - Y 1) ∧ 561750 ≤ 751 * (X 3 - X 2) + 693 * (Y 3 - Y 2) ∧ 493000 ≤ 700 * (X 4 - X 3) + (-606 : ℝ) * (Y 4 - Y 3) ∧ 372618 ≤ (-600 : ℝ) * (X 5 - X 3) + 741 * (Y 5 - Y 3) ∧ 435975 ≤ 567 * (X 6 - X 3) + 700 * (Y 6 - Y 3) ∧ 382405 ≤ (-467 : ℝ) * (X 10 - X 6) + 694 * (Y 10 - Y 6) ∧ 299499 ≤ 700 * (X 9 - X 8) + (-300 : ℝ) * (Y 9 - Y 8) ∧ 299499 ≤ 700 * (X 10 - X 9) + (-300 : ℝ) * (Y 10 - Y 9) ∧ 414 ≤ Y 1 ∧ Y 2 ≤ 112 ∧ 308 ≤ Y 3 := by
  have h0214 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0207, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0207, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0207, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0207, h0007])
    linarith only [step]
  have h0225 : 556600 ≤ 598 * (X 2 - X 1) + (-800 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-300 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0054, h0207, h0007, h0055, h0048, h0010, h0208])
      (by linarith only [h0004, h0054, h0207, h0007, h0055, h0048, h0010, h0208])
      (by linarith only [h0004, h0054, h0207, h0007, h0055, h0048, h0010, h0208])
      (by linarith only [h0004, h0054, h0207, h0007, h0055, h0048, h0010, h0208])
    linarith only [step]
  have h0228 : 401889 ≤ 749 * (X 5 - X 1) + 634 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 47) (d := 587)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0054, h0207, h0007, h0020, h0021, h0210, h0023])
      (by linarith only [h0004, h0054, h0207, h0007, h0020, h0021, h0210, h0023])
      (by linarith only [h0004, h0054, h0207, h0007, h0020, h0021, h0210, h0023])
      (by linarith only [h0004, h0054, h0207, h0007, h0020, h0021, h0210, h0023])
    linarith only [step]
  have h0235 : 561750 ≤ 751 * (X 3 - X 2) + 693 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 193) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0055, h0048, h0010, h0208, h0012, h0049, h0209, h0015])
      (by linarith only [h0055, h0048, h0010, h0208, h0012, h0049, h0209, h0015])
      (by linarith only [h0055, h0048, h0010, h0208, h0012, h0049, h0209, h0015])
      (by linarith only [h0055, h0048, h0010, h0208, h0012, h0049, h0209, h0015])
    linarith only [step]
  have h0244 : 493000 ≤ 700 * (X 4 - X 3) + (-606 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-106 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0209, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0209, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0209, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0209, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0245 : 372618 ≤ (-600 : ℝ) * (X 5 - X 3) + 741 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 47) (d := 694)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0049, h0209, h0015, h0020, h0021, h0210, h0023])
      (by linarith only [h0012, h0049, h0209, h0015, h0020, h0021, h0210, h0023])
      (by linarith only [h0012, h0049, h0209, h0015, h0020, h0021, h0210, h0023])
      (by linarith only [h0012, h0049, h0209, h0015, h0020, h0021, h0210, h0023])
    linarith only [step]
  have h0246 : 435975 ≤ 567 * (X 6 - X 3) + 700 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := 67) (b := 500) (c := 105) (d := 595)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0209, h0015, h0211, h0025, h0213, h0061])
      (by linarith only [h0012, h0049, h0209, h0015, h0211, h0025, h0213, h0061])
      (by linarith only [h0012, h0049, h0209, h0015, h0211, h0025, h0213, h0061])
      (by linarith only [h0012, h0049, h0209, h0015, h0211, h0025, h0213, h0061])
    linarith only [step]
  have h0268 : 382405 ≤ (-467 : ℝ) * (X 10 - X 6) + 694 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-500 : ℝ)) (b := 33) (c := 99) (d := 595)
      (dp 6 10 (by decide))
      (by linarith only [h0211, h0025, h0213, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0211, h0025, h0213, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0211, h0025, h0213, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0211, h0025, h0213, h0061, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0274 : 299499 ≤ 700 * (X 9 - X 8) + (-300 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 99) (b := 601) (c := (-500 : ℝ)) (d := 200)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
    linarith only [step]
  have h0277 : 299499 ≤ 700 * (X 10 - X 9) + (-300 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 99) (b := 601) (c := (-500 : ℝ)) (d := 200)
      (dp 9 10 (by decide))
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0280 : 414 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0214, h0225]
  have h0281 : Y 2 ≤ 112 := by
    linarith only [h0004, h0007, h0049, h0015, h0225, h0235]
  have h0282 : 308 ≤ Y 3 := by
    linarith only [h0055, h0010, h0017, h0018, h0235, h0244]
  exact ⟨h0214, h0225, h0228, h0235, h0244, h0245, h0246, h0268, h0274, h0277, h0280, h0281, h0282⟩

private theorem cut_213011212ll_06 (X Y : Fin 12 → ℝ)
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
    (h0025 : X 6 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0054 : X 1 ≤ 451)
    (h0055 : 599 ≤ X 2)
    (h0061 : Y 6 ≤ 901)
    (h0065 : Y 0 ≤ 131)
    (h0067 : X 0 ≤ 152)
    (h0213 : 605 ≤ Y 6)
    (h0214 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0225 : 556600 ≤ 598 * (X 2 - X 1) + (-800 : ℝ) * (Y 2 - Y 1))
    (h0228 : 401889 ≤ 749 * (X 5 - X 1) + 634 * (Y 5 - Y 1))
    (h0235 : 561750 ≤ 751 * (X 3 - X 2) + 693 * (Y 3 - Y 2))
    (h0244 : 493000 ≤ 700 * (X 4 - X 3) + (-606 : ℝ) * (Y 4 - Y 3))
    (h0245 : 372618 ≤ (-600 : ℝ) * (X 5 - X 3) + 741 * (Y 5 - Y 3))
    (h0246 : 435975 ≤ 567 * (X 6 - X 3) + 700 * (Y 6 - Y 3))
    (h0268 : 382405 ≤ (-467 : ℝ) * (X 10 - X 6) + 694 * (Y 10 - Y 6))
    (h0274 : 299499 ≤ 700 * (X 9 - X 8) + (-300 : ℝ) * (Y 9 - Y 8))
    (h0277 : 299499 ≤ 700 * (X 10 - X 9) + (-300 : ℝ) * (Y 10 - Y 9))
    (h0280 : 414 ≤ Y 1)
    (h0281 : Y 2 ≤ 112)
    (h0282 : 308 ≤ Y 3)
    : 607 ≤ Y 6 ∧ 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) ∧ 557600 ≤ 598 * (X 2 - X 1) + (-802 : ℝ) * (Y 2 - Y 1) ∧ 411804 ≤ 749 * (X 5 - X 1) + 650 * (Y 5 - Y 1) ∧ 563250 ≤ 751 * (X 3 - X 2) + 696 * (Y 3 - Y 2) ∧ 494000 ≤ 700 * (X 4 - X 3) + (-608 : ℝ) * (Y 4 - Y 3) ∧ 384288 ≤ (-600 : ℝ) * (X 5 - X 3) + 756 * (Y 5 - Y 3) ∧ 471451 ≤ 636 * (X 6 - X 3) + 700 * (Y 6 - Y 3) ∧ 340000 ≤ 700 * (X 10 - X 5) + 636 * (Y 10 - Y 5) ∧ 416707 ≤ (-536 : ℝ) * (X 10 - X 6) + 692 * (Y 10 - Y 6) := by
  have h0283 : 564 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0214, h0225, h0228, h0235, h0244, h0245]
  have h0284 : 1236 ≤ X 6 := by
    linarith only [h0055, h0010, h0017, h0018, h0032, h0035, h0043, h0235, h0244, h0246, h0268, h0274, h0277]
  have h0285 : 299 < (Y 6 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 6 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0213]
    · linarith only [h0012, h0049, h0284, h0025]
    · linarith only [h0012, h0049, h0284, h0025]
    · norm_num
  have h0286 : 607 ≤ Y 6 := by
    linarith only [h0285, h0282]
  have h0287 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 283) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
    linarith only [step]
  have h0298 : 557600 ≤ 598 * (X 2 - X 1) + (-802 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-302 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0281])
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0281])
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0281])
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0281])
    linarith only [step]
  have h0301 : 411804 ≤ 749 * (X 5 - X 1) + 650 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 700) (c := 64) (d := 586)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0021, h0283, h0023])
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0021, h0283, h0023])
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0021, h0283, h0023])
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0021, h0283, h0023])
    linarith only [step]
  have h0308 : 563250 ≤ 751 * (X 3 - X 2) + 696 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 196) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0055, h0048, h0010, h0281, h0012, h0049, h0282, h0015])
      (by linarith only [h0055, h0048, h0010, h0281, h0012, h0049, h0282, h0015])
      (by linarith only [h0055, h0048, h0010, h0281, h0012, h0049, h0282, h0015])
      (by linarith only [h0055, h0048, h0010, h0281, h0012, h0049, h0282, h0015])
    linarith only [step]
  have h0317 : 494000 ≤ 700 * (X 4 - X 3) + (-608 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-108 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0282, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0282, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0282, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0282, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0318 : 384288 ≤ (-600 : ℝ) * (X 5 - X 3) + 756 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := 0) (c := 64) (d := 692)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0049, h0282, h0015, h0020, h0021, h0283, h0023])
      (by linarith only [h0012, h0049, h0282, h0015, h0020, h0021, h0283, h0023])
      (by linarith only [h0012, h0049, h0282, h0015, h0020, h0021, h0283, h0023])
      (by linarith only [h0012, h0049, h0282, h0015, h0020, h0021, h0283, h0023])
    linarith only [step]
  have h0319 : 471451 ≤ 636 * (X 6 - X 3) + 700 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := 136) (b := 500) (c := 107) (d := 593)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0282, h0015, h0284, h0025, h0286, h0061])
      (by linarith only [h0012, h0049, h0282, h0015, h0284, h0025, h0286, h0061])
      (by linarith only [h0012, h0049, h0282, h0015, h0284, h0025, h0286, h0061])
      (by linarith only [h0012, h0049, h0282, h0015, h0284, h0025, h0286, h0061])
    linarith only [step]
  have h0336 : 340000 ≤ 700 * (X 10 - X 5) + 636 * (Y 10 - Y 5) := by
    have step := scaled_secant (a := 0) (b := 700) (c := 0) (d := 636)
      (dp 5 10 (by decide))
      (by linarith only [h0020, h0021, h0283, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0020, h0021, h0283, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0020, h0021, h0283, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0020, h0021, h0283, h0023, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0341 : 416707 ≤ (-536 : ℝ) * (X 10 - X 6) + 692 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-500 : ℝ)) (b := (-36 : ℝ)) (c := 99) (d := 593)
      (dp 6 10 (by decide))
      (by linarith only [h0284, h0025, h0286, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0284, h0025, h0286, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0284, h0025, h0286, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0284, h0025, h0286, h0061, h0040, h0041, h0042, h0043])
    linarith only [step]
  exact ⟨h0286, h0287, h0298, h0301, h0308, h0317, h0318, h0319, h0336, h0341⟩

private theorem cut_213011212ll_07 (X Y : Fin 12 → ℝ)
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
    (h0023 : Y 5 ≤ 1000)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1300 ≤ Y 11)
    (h0047 : Y 11 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0054 : X 1 ≤ 451)
    (h0055 : 599 ≤ X 2)
    (h0057 : X 9 ≤ 901)
    (h0059 : 599 ≤ X 9)
    (h0065 : Y 0 ≤ 131)
    (h0067 : X 0 ≤ 152)
    (h0280 : 414 ≤ Y 1)
    (h0282 : 308 ≤ Y 3)
    (h0287 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0))
    (h0298 : 557600 ≤ 598 * (X 2 - X 1) + (-802 : ℝ) * (Y 2 - Y 1))
    (h0301 : 411804 ≤ 749 * (X 5 - X 1) + 650 * (Y 5 - Y 1))
    (h0308 : 563250 ≤ 751 * (X 3 - X 2) + 696 * (Y 3 - Y 2))
    (h0317 : 494000 ≤ 700 * (X 4 - X 3) + (-608 : ℝ) * (Y 4 - Y 3))
    (h0318 : 384288 ≤ (-600 : ℝ) * (X 5 - X 3) + 756 * (Y 5 - Y 3))
    (h0319 : 471451 ≤ 636 * (X 6 - X 3) + 700 * (Y 6 - Y 3))
    (h0336 : 340000 ≤ 700 * (X 10 - X 5) + 636 * (Y 10 - Y 5))
    (h0341 : 416707 ≤ (-536 : ℝ) * (X 10 - X 6) + 692 * (Y 10 - Y 6))
    : Y 2 ≤ 111 ∧ X 5 ≤ 992 ∧ 576 ≤ Y 5 ∧ 1274 ≤ X 6 ∧ 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) ∧ 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1) ∧ 418444 ≤ 741 * (X 5 - X 1) + 662 * (Y 5 - Y 1) ∧ 563750 ≤ 751 * (X 3 - X 2) + 697 * (Y 3 - Y 2) ∧ 494000 ≤ 700 * (X 4 - X 3) + (-608 : ℝ) * (Y 4 - Y 3) ∧ 397392 ≤ (-608 : ℝ) * (X 5 - X 3) + 768 * (Y 5 - Y 3) := by
  have h0347 : 299499 ≤ 700 * (X 9 - X 8) + (-300 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 99) (b := 601) (c := (-500 : ℝ)) (d := 200)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
    linarith only [step]
  have h0350 : 299499 ≤ 700 * (X 10 - X 9) + (-300 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 99) (b := 601) (c := (-500 : ℝ)) (d := 200)
      (dp 9 10 (by decide))
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0352 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := 100) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0353 : Y 2 ≤ 111 := by
    linarith only [h0004, h0007, h0049, h0015, h0298, h0308]
  have h0354 : X 5 ≤ 992 := by
    linarith only [h0055, h0010, h0017, h0018, h0041, h0045, h0047, h0308, h0317, h0318, h0336, h0352]
  have h0355 : 576 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0287, h0298, h0301, h0308, h0317, h0318]
  have h0356 : 1274 ≤ X 6 := by
    linarith only [h0055, h0010, h0017, h0018, h0032, h0035, h0043, h0308, h0317, h0319, h0341, h0347, h0350]
  have h0357 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 283) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
    linarith only [step]
  have h0368 : 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-303 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0353])
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0353])
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0353])
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0353])
    linarith only [step]
  have h0371 : 418444 ≤ 741 * (X 5 - X 1) + 662 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 692) (c := 76) (d := 586)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0354, h0355, h0023])
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0354, h0355, h0023])
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0354, h0355, h0023])
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0354, h0355, h0023])
    linarith only [step]
  have h0378 : 563750 ≤ 751 * (X 3 - X 2) + 697 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 197) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0055, h0048, h0010, h0353, h0012, h0049, h0282, h0015])
      (by linarith only [h0055, h0048, h0010, h0353, h0012, h0049, h0282, h0015])
      (by linarith only [h0055, h0048, h0010, h0353, h0012, h0049, h0282, h0015])
      (by linarith only [h0055, h0048, h0010, h0353, h0012, h0049, h0282, h0015])
    linarith only [step]
  have h0387 : 494000 ≤ 700 * (X 4 - X 3) + (-608 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-108 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0282, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0282, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0282, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0282, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0388 : 397392 ≤ (-608 : ℝ) * (X 5 - X 3) + 768 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := (-8 : ℝ)) (c := 76) (d := 692)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0049, h0282, h0015, h0020, h0354, h0355, h0023])
      (by linarith only [h0012, h0049, h0282, h0015, h0020, h0354, h0355, h0023])
      (by linarith only [h0012, h0049, h0282, h0015, h0020, h0354, h0355, h0023])
      (by linarith only [h0012, h0049, h0282, h0015, h0020, h0354, h0355, h0023])
    linarith only [step]
  exact ⟨h0353, h0354, h0355, h0356, h0357, h0368, h0371, h0378, h0387, h0388⟩

private theorem cut_213011212ll_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0015 : Y 3 ≤ 500)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 500 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0025 : X 6 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1300 ≤ Y 11)
    (h0047 : Y 11 ≤ 1500)
    (h0049 : X 3 ≤ 1100)
    (h0055 : 599 ≤ X 2)
    (h0057 : X 9 ≤ 901)
    (h0059 : 599 ≤ X 9)
    (h0061 : Y 6 ≤ 901)
    (h0282 : 308 ≤ Y 3)
    (h0286 : 607 ≤ Y 6)
    (h0354 : X 5 ≤ 992)
    (h0355 : 576 ≤ Y 5)
    (h0356 : 1274 ≤ X 6)
    (h0357 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0))
    (h0368 : 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1))
    (h0371 : 418444 ≤ 741 * (X 5 - X 1) + 662 * (Y 5 - Y 1))
    (h0378 : 563750 ≤ 751 * (X 3 - X 2) + 697 * (Y 3 - Y 2))
    (h0387 : 494000 ≤ 700 * (X 4 - X 3) + (-608 : ℝ) * (Y 4 - Y 3))
    (h0388 : 397392 ≤ (-608 : ℝ) * (X 5 - X 3) + 768 * (Y 5 - Y 3))
    : 309 ≤ Y 3 ∧ X 5 ≤ 981 ∧ 587 ≤ Y 5 ∧ 1291 ≤ X 6 ∧ 1010 ≤ Y 9 ∧ 316 < (X 9 - X 8) := by
  have h0389 : 490451 ≤ 674 * (X 6 - X 3) + 700 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := 174) (b := 500) (c := 107) (d := 593)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0282, h0015, h0356, h0025, h0286, h0061])
      (by linarith only [h0012, h0049, h0282, h0015, h0356, h0025, h0286, h0061])
      (by linarith only [h0012, h0049, h0282, h0015, h0356, h0025, h0286, h0061])
      (by linarith only [h0012, h0049, h0282, h0015, h0356, h0025, h0286, h0061])
    linarith only [step]
  have h0406 : 345600 ≤ 708 * (X 10 - X 5) + 624 * (Y 10 - Y 5) := by
    have step := scaled_secant (a := 8) (b := 700) (c := 0) (d := 624)
      (dp 5 10 (by decide))
      (by linarith only [h0020, h0354, h0355, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0020, h0354, h0355, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0020, h0354, h0355, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0020, h0354, h0355, h0023, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0411 : 435707 ≤ (-574 : ℝ) * (X 10 - X 6) + 692 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-500 : ℝ)) (b := (-74 : ℝ)) (c := 99) (d := 593)
      (dp 6 10 (by decide))
      (by linarith only [h0356, h0025, h0286, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0356, h0025, h0286, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0356, h0025, h0286, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0356, h0025, h0286, h0061, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0417 : 299499 ≤ 700 * (X 9 - X 8) + (-300 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 99) (b := 601) (c := (-500 : ℝ)) (d := 200)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0059, h0057, h0038, h0039])
    linarith only [step]
  have h0420 : 299499 ≤ 700 * (X 10 - X 9) + (-300 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 99) (b := 601) (c := (-500 : ℝ)) (d := 200)
      (dp 9 10 (by decide))
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0059, h0057, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0422 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := 100) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0423 : 309 ≤ Y 3 := by
    linarith only [h0055, h0010, h0017, h0018, h0378, h0387]
  have h0424 : X 5 ≤ 981 := by
    linarith only [h0055, h0010, h0017, h0018, h0041, h0045, h0047, h0378, h0387, h0388, h0406, h0422]
  have h0425 : 587 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0357, h0368, h0371, h0378, h0387, h0388]
  have h0426 : 1291 ≤ X 6 := by
    linarith only [h0055, h0010, h0017, h0018, h0032, h0035, h0043, h0378, h0387, h0389, h0411, h0417, h0420]
  have h0427 : 423 < (Y 9 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 9 - X 5)) (b := 401) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0424, h0059, h0057]
    · linarith only [h0020, h0424, h0059, h0057]
    · norm_num
  have h0428 : 1010 ≤ Y 9 := by
    linarith only [h0427, h0425]
  have h0429 : 316 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 490) (dp 8 9 (by decide))
    · linarith only [h0033, h0059]
    · linarith only [h0034, h0035, h0428, h0039]
    · linarith only [h0034, h0035, h0428, h0039]
    · norm_num
  exact ⟨h0423, h0424, h0425, h0426, h0428, h0429⟩

private theorem cut_213011212ll_09 (X Y : Fin 12 → ℝ)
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
    (h0023 : Y 5 ≤ 1000)
    (h0025 : X 6 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0054 : X 1 ≤ 451)
    (h0055 : 599 ≤ X 2)
    (h0057 : X 9 ≤ 901)
    (h0061 : Y 6 ≤ 901)
    (h0065 : Y 0 ≤ 131)
    (h0067 : X 0 ≤ 152)
    (h0280 : 414 ≤ Y 1)
    (h0286 : 607 ≤ Y 6)
    (h0353 : Y 2 ≤ 111)
    (h0423 : 309 ≤ Y 3)
    (h0424 : X 5 ≤ 981)
    (h0425 : 587 ≤ Y 5)
    (h0426 : 1291 ≤ X 6)
    (h0428 : 1010 ≤ Y 9)
    (h0429 : 316 < (X 9 - X 8))
    : 616 ≤ X 9 ∧ 608 ≤ Y 6 ∧ 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) ∧ 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1) ∧ 424351 ≤ 730 * (X 5 - X 1) + 673 * (Y 5 - Y 1) ∧ 564250 ≤ 751 * (X 3 - X 2) + 698 * (Y 3 - Y 2) ∧ 494500 ≤ 700 * (X 4 - X 3) + (-609 : ℝ) * (Y 4 - Y 3) ∧ 411517 ≤ (-619 : ℝ) * (X 5 - X 3) + 778 * (Y 5 - Y 3) ∧ 499436 ≤ 691 * (X 6 - X 3) + 700 * (Y 6 - Y 3) ∧ 353300 ≤ 719 * (X 10 - X 5) + 613 * (Y 10 - Y 5) ∧ 444108 ≤ (-591 : ℝ) * (X 10 - X 6) + 691 * (Y 10 - Y 6) ∧ 311716 ≤ 717 * (X 9 - X 8) + (-290 : ℝ) * (Y 9 - Y 8) := by
  have h0430 : 616 ≤ X 9 := by
    linarith only [h0429, h0032]
  have h0431 : 299 < (Y 6 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 6 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0286]
    · linarith only [h0012, h0049, h0426, h0025]
    · linarith only [h0012, h0049, h0426, h0025]
    · norm_num
  have h0432 : 608 ≤ Y 6 := by
    linarith only [h0431, h0423]
  have h0433 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 283) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
    linarith only [step]
  have h0444 : 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-303 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0353])
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0353])
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0353])
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0353])
    linarith only [step]
  have h0447 : 424351 ≤ 730 * (X 5 - X 1) + 673 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 681) (c := 87) (d := 586)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0424, h0425, h0023])
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0424, h0425, h0023])
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0424, h0425, h0023])
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0424, h0425, h0023])
    linarith only [step]
  have h0454 : 564250 ≤ 751 * (X 3 - X 2) + 698 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 198) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0055, h0048, h0010, h0353, h0012, h0049, h0423, h0015])
      (by linarith only [h0055, h0048, h0010, h0353, h0012, h0049, h0423, h0015])
      (by linarith only [h0055, h0048, h0010, h0353, h0012, h0049, h0423, h0015])
      (by linarith only [h0055, h0048, h0010, h0353, h0012, h0049, h0423, h0015])
    linarith only [step]
  have h0463 : 494500 ≤ 700 * (X 4 - X 3) + (-609 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-109 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0423, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0423, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0423, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0423, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0464 : 411517 ≤ (-619 : ℝ) * (X 5 - X 3) + 778 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := (-19 : ℝ)) (c := 87) (d := 691)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0049, h0423, h0015, h0020, h0424, h0425, h0023])
      (by linarith only [h0012, h0049, h0423, h0015, h0020, h0424, h0425, h0023])
      (by linarith only [h0012, h0049, h0423, h0015, h0020, h0424, h0425, h0023])
      (by linarith only [h0012, h0049, h0423, h0015, h0020, h0424, h0425, h0023])
    linarith only [step]
  have h0465 : 499436 ≤ 691 * (X 6 - X 3) + 700 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := 191) (b := 500) (c := 108) (d := 592)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0423, h0015, h0426, h0025, h0432, h0061])
      (by linarith only [h0012, h0049, h0423, h0015, h0426, h0025, h0432, h0061])
      (by linarith only [h0012, h0049, h0423, h0015, h0426, h0025, h0432, h0061])
      (by linarith only [h0012, h0049, h0423, h0015, h0426, h0025, h0432, h0061])
    linarith only [step]
  have h0482 : 353300 ≤ 719 * (X 10 - X 5) + 613 * (Y 10 - Y 5) := by
    have step := scaled_secant (a := 19) (b := 700) (c := 0) (d := 613)
      (dp 5 10 (by decide))
      (by linarith only [h0020, h0424, h0425, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0020, h0424, h0425, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0020, h0424, h0425, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0020, h0424, h0425, h0023, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0487 : 444108 ≤ (-591 : ℝ) * (X 10 - X 6) + 691 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-500 : ℝ)) (b := (-91 : ℝ)) (c := 99) (d := 592)
      (dp 6 10 (by decide))
      (by linarith only [h0426, h0025, h0432, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0426, h0025, h0432, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0426, h0025, h0432, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0426, h0025, h0432, h0061, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0493 : 311716 ≤ 717 * (X 9 - X 8) + (-290 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 116) (b := 601) (c := (-490 : ℝ)) (d := 200)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0430, h0057, h0428, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0430, h0057, h0428, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0430, h0057, h0428, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0430, h0057, h0428, h0039])
    linarith only [step]
  exact ⟨h0430, h0432, h0433, h0444, h0447, h0454, h0463, h0464, h0465, h0482, h0487, h0493⟩

private theorem cut_213011212ll_10 (X Y : Fin 12 → ℝ)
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
    (h0023 : Y 5 ≤ 1000)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1300 ≤ Y 11)
    (h0047 : Y 11 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 3 ≤ 1100)
    (h0054 : X 1 ≤ 451)
    (h0055 : 599 ≤ X 2)
    (h0057 : X 9 ≤ 901)
    (h0065 : Y 0 ≤ 131)
    (h0067 : X 0 ≤ 152)
    (h0280 : 414 ≤ Y 1)
    (h0353 : Y 2 ≤ 111)
    (h0423 : 309 ≤ Y 3)
    (h0428 : 1010 ≤ Y 9)
    (h0430 : 616 ≤ X 9)
    (h0433 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0))
    (h0444 : 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1))
    (h0447 : 424351 ≤ 730 * (X 5 - X 1) + 673 * (Y 5 - Y 1))
    (h0454 : 564250 ≤ 751 * (X 3 - X 2) + 698 * (Y 3 - Y 2))
    (h0463 : 494500 ≤ 700 * (X 4 - X 3) + (-609 : ℝ) * (Y 4 - Y 3))
    (h0464 : 411517 ≤ (-619 : ℝ) * (X 5 - X 3) + 778 * (Y 5 - Y 3))
    (h0465 : 499436 ≤ 691 * (X 6 - X 3) + 700 * (Y 6 - Y 3))
    (h0482 : 353300 ≤ 719 * (X 10 - X 5) + 613 * (Y 10 - Y 5))
    (h0487 : 444108 ≤ (-591 : ℝ) * (X 10 - X 6) + 691 * (Y 10 - Y 6))
    (h0493 : 311716 ≤ 717 * (X 9 - X 8) + (-290 : ℝ) * (Y 9 - Y 8))
    : X 5 ≤ 968 ∧ 599 ≤ Y 5 ∧ 1305 ≤ X 6 ∧ 1022 ≤ Y 9 ∧ 633 ≤ X 9 ∧ 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) ∧ 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1) ∧ 430746 ≤ 717 * (X 5 - X 1) + 685 * (Y 5 - Y 1) ∧ 564250 ≤ 751 * (X 3 - X 2) + 698 * (Y 3 - Y 2) := by
  have h0496 : 302816 ≤ 683 * (X 10 - X 9) + (-310 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 99) (b := 584) (c := (-500 : ℝ)) (d := 190)
      (dp 9 10 (by decide))
      (by linarith only [h0430, h0057, h0428, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0430, h0057, h0428, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0430, h0057, h0428, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0430, h0057, h0428, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0498 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := 100) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0499 : X 5 ≤ 968 := by
    linarith only [h0055, h0010, h0017, h0018, h0041, h0045, h0047, h0454, h0463, h0464, h0482, h0498]
  have h0500 : 599 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0433, h0444, h0447, h0454, h0463, h0464]
  have h0501 : 1305 ≤ X 6 := by
    linarith only [h0055, h0010, h0017, h0018, h0032, h0035, h0039, h0043, h0454, h0463, h0465, h0487, h0493, h0496]
  have h0502 : 423 < (Y 9 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 9 - X 5)) (b := 401) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0428]
    · linarith only [h0020, h0499, h0430, h0057]
    · linarith only [h0020, h0499, h0430, h0057]
    · norm_num
  have h0503 : 1022 ≤ Y 9 := by
    linarith only [h0502, h0500]
  have h0504 : 333 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 478) (dp 8 9 (by decide))
    · linarith only [h0033, h0430]
    · linarith only [h0034, h0035, h0503, h0039]
    · linarith only [h0034, h0035, h0503, h0039]
    · norm_num
  have h0505 : 633 ≤ X 9 := by
    linarith only [h0504, h0032]
  have h0506 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 283) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
      (by linarith only [h0000, h0067, h0002, h0065, h0004, h0054, h0280, h0007])
    linarith only [step]
  have h0517 : 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-303 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0353])
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0353])
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0353])
      (by linarith only [h0004, h0054, h0280, h0007, h0055, h0048, h0010, h0353])
    linarith only [step]
  have h0520 : 430746 ≤ 717 * (X 5 - X 1) + 685 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := 49) (b := 668) (c := 99) (d := 586)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0499, h0500, h0023])
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0499, h0500, h0023])
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0499, h0500, h0023])
      (by linarith only [h0004, h0054, h0280, h0007, h0020, h0499, h0500, h0023])
    linarith only [step]
  have h0527 : 564250 ≤ 751 * (X 3 - X 2) + 698 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 501) (c := 198) (d := 500)
      (dp 2 3 (by decide))
      (by linarith only [h0055, h0048, h0010, h0353, h0012, h0049, h0423, h0015])
      (by linarith only [h0055, h0048, h0010, h0353, h0012, h0049, h0423, h0015])
      (by linarith only [h0055, h0048, h0010, h0353, h0012, h0049, h0423, h0015])
      (by linarith only [h0055, h0048, h0010, h0353, h0012, h0049, h0423, h0015])
    linarith only [step]
  exact ⟨h0499, h0500, h0501, h0503, h0505, h0506, h0517, h0520, h0527⟩

private theorem cut_213011212ll_11 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 200)
    (h0020 : 500 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0025 : X 6 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1300 ≤ Y 11)
    (h0047 : Y 11 ≤ 1500)
    (h0049 : X 3 ≤ 1100)
    (h0055 : 599 ≤ X 2)
    (h0057 : X 9 ≤ 901)
    (h0061 : Y 6 ≤ 901)
    (h0423 : 309 ≤ Y 3)
    (h0432 : 608 ≤ Y 6)
    (h0499 : X 5 ≤ 968)
    (h0500 : 599 ≤ Y 5)
    (h0501 : 1305 ≤ X 6)
    (h0503 : 1022 ≤ Y 9)
    (h0505 : 633 ≤ X 9)
    (h0506 : 548248 ≤ 599 * (X 1 - X 0) + 783 * (Y 1 - Y 0))
    (h0517 : 558100 ≤ 598 * (X 2 - X 1) + (-803 : ℝ) * (Y 2 - Y 1))
    (h0520 : 430746 ≤ 717 * (X 5 - X 1) + 685 * (Y 5 - Y 1))
    (h0527 : 564250 ≤ 751 * (X 3 - X 2) + 698 * (Y 3 - Y 2))
    : 1318 ≤ X 6 ∧ 1035 ≤ Y 9 := by
  have h0536 : 494500 ≤ 700 * (X 4 - X 3) + (-609 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 200) (b := 500) (c := (-500 : ℝ)) (d := (-109 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0049, h0423, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0423, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0423, h0015, h0016, h0017, h0018, h0019])
      (by linarith only [h0012, h0049, h0423, h0015, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0537 : 427609 ≤ (-632 : ℝ) * (X 5 - X 3) + 790 * (Y 5 - Y 3) := by
    have step := scaled_secant (a := (-600 : ℝ)) (b := (-32 : ℝ)) (c := 99) (d := 691)
      (dp 3 5 (by decide))
      (by linarith only [h0012, h0049, h0423, h0015, h0020, h0499, h0500, h0023])
      (by linarith only [h0012, h0049, h0423, h0015, h0020, h0499, h0500, h0023])
      (by linarith only [h0012, h0049, h0423, h0015, h0020, h0499, h0500, h0023])
      (by linarith only [h0012, h0049, h0423, h0015, h0020, h0499, h0500, h0023])
    linarith only [step]
  have h0538 : 506436 ≤ 705 * (X 6 - X 3) + 700 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := 205) (b := 500) (c := 108) (d := 592)
      (dp 3 6 (by decide))
      (by linarith only [h0012, h0049, h0423, h0015, h0501, h0025, h0432, h0061])
      (by linarith only [h0012, h0049, h0423, h0015, h0501, h0025, h0432, h0061])
      (by linarith only [h0012, h0049, h0423, h0015, h0501, h0025, h0432, h0061])
      (by linarith only [h0012, h0049, h0423, h0015, h0501, h0025, h0432, h0061])
    linarith only [step]
  have h0555 : 362400 ≤ 732 * (X 10 - X 5) + 601 * (Y 10 - Y 5) := by
    have step := scaled_secant (a := 32) (b := 700) (c := 0) (d := 601)
      (dp 5 10 (by decide))
      (by linarith only [h0020, h0499, h0500, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0020, h0499, h0500, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0020, h0499, h0500, h0023, h0040, h0041, h0042, h0043])
      (by linarith only [h0020, h0499, h0500, h0023, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0560 : 451108 ≤ (-605 : ℝ) * (X 10 - X 6) + 691 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-500 : ℝ)) (b := (-105 : ℝ)) (c := 99) (d := 592)
      (dp 6 10 (by decide))
      (by linarith only [h0501, h0025, h0432, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0501, h0025, h0432, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0501, h0025, h0432, h0061, h0040, h0041, h0042, h0043])
      (by linarith only [h0501, h0025, h0432, h0061, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0566 : 324333 ≤ 734 * (X 9 - X 8) + (-278 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 133) (b := 601) (c := (-478 : ℝ)) (d := 200)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0035, h0505, h0057, h0503, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0505, h0057, h0503, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0505, h0057, h0503, h0039])
      (by linarith only [h0032, h0033, h0034, h0035, h0505, h0057, h0503, h0039])
    linarith only [step]
  have h0569 : 307133 ≤ 666 * (X 10 - X 9) + (-322 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 99) (b := 567) (c := (-500 : ℝ)) (d := 178)
      (dp 9 10 (by decide))
      (by linarith only [h0505, h0057, h0503, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0505, h0057, h0503, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0505, h0057, h0503, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0505, h0057, h0503, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0571 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := 100) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0572 : X 5 ≤ 954 := by
    linarith only [h0055, h0010, h0017, h0018, h0041, h0045, h0047, h0527, h0536, h0537, h0555, h0571]
  have h0573 : 612 ≤ Y 5 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0506, h0517, h0520, h0527, h0536, h0537]
  have h0574 : 1318 ≤ X 6 := by
    linarith only [h0055, h0010, h0017, h0018, h0032, h0035, h0039, h0043, h0527, h0536, h0538, h0560, h0566, h0569]
  have h0575 : 423 < (Y 9 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 9 - X 5)) (b := 401) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0503]
    · linarith only [h0020, h0572, h0505, h0057]
    · linarith only [h0020, h0572, h0505, h0057]
    · norm_num
  have h0576 : 1035 ≤ Y 9 := by
    linarith only [h0575, h0573]
  exact ⟨h0574, h0576⟩

private theorem cut_213011212ll_12 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 200)
    (h0030 : 1000 ≤ Y 7)
    (h0031 : Y 7 ≤ 1200)
    (h0032 : 300 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1300 ≤ Y 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0057 : X 9 ≤ 901)
    (h0505 : 633 ≤ X 9)
    (h0576 : 1035 ≤ Y 9)
    : Y 10 ≤ 1079 ∧ 1421 ≤ Y 9 ∧ 577 < (X 9 - X 8) := by
  have h0577 : 351 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 465) (dp 8 9 (by decide))
    · linarith only [h0033, h0505]
    · linarith only [h0034, h0035, h0576, h0039]
    · linarith only [h0034, h0035, h0576, h0039]
    · norm_num
  have h0578 : 651 ≤ X 9 := by
    linarith only [h0577, h0032]
  have h0579 : 196 < (Y 9 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 9 - X 10)) (b := 549) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0576]
    · linarith only [h0040, h0041, h0578, h0057]
    · linarith only [h0040, h0041, h0578, h0057]
    · norm_num
  have h0580 : 1196 ≤ Y 9 := by
    linarith only [h0579, h0042]
  have h0581 : 497 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 304) (dp 8 9 (by decide))
    · linarith only [h0033, h0578]
    · linarith only [h0034, h0035, h0580, h0039]
    · linarith only [h0034, h0035, h0580, h0039]
    · norm_num
  have h0582 : X 8 ≤ 404 := by
    linarith only [h0581, h0057]
  have h0583 : 797 ≤ X 9 := by
    linarith only [h0581, h0032]
  have h0584 : 421 < (Y 9 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 9 - X 10)) (b := 403) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0580]
    · linarith only [h0040, h0041, h0583, h0057]
    · linarith only [h0040, h0041, h0583, h0057]
    · norm_num
  have h0585 : Y 10 ≤ 1079 := by
    linarith only [h0584, h0039]
  have h0586 : 1421 ≤ Y 9 := by
    linarith only [h0584, h0042]
  have h0587 : 420 < (Y 8 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 8 - X 7)) (b := 404) (by simpa only [add_comm] using dp 7 8 (by decide : (7 : Fin 12) ≠ 8))
    · linarith only [h0031, h0034]
    · linarith only [h0028, h0029, h0032, h0582]
    · linarith only [h0028, h0029, h0032, h0582]
    · norm_num
  have h0589 : 1420 ≤ Y 8 := by
    linarith only [h0587, h0030]
  have h0590 : 577 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 80) (dp 8 9 (by decide))
    · linarith only [h0582, h0583]
    · linarith only [h0589, h0035, h0586, h0039]
    · linarith only [h0589, h0035, h0586, h0039]
    · norm_num
  exact ⟨h0585, h0586, h0590⟩

private theorem cut_213011212ll_13 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0025 : X 6 ≤ 1500)
    (h0032 : 300 ≤ X 8)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0057 : X 9 ≤ 901)
    (h0061 : Y 6 ≤ 901)
    (h0432 : 608 ≤ Y 6)
    (h0574 : 1318 ≤ X 6)
    (h0585 : Y 10 ≤ 1079)
    (h0586 : 1421 ≤ Y 9)
    (h0590 : 577 < (X 9 - X 8))
    : False := by
  have h0592 : 877 ≤ X 9 := by
    linarith only [h0590, h0032]
  have h0593 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0057, h0040]
    · linarith only [h0586, h0039, h0042, h0585]
    · linarith only [h0586, h0039, h0042, h0585]
    · norm_num
  have h0594 : 1176 ≤ X 10 := by
    linarith only [h0593, h0592]
  have h0595 : False := by
    apply box_conflict (a := 324) (b := 471) (dp 6 10 (by decide))
    · linarith only [h0574, h0025, h0432, h0061, h0594, h0041, h0042, h0585]
    · linarith only [h0574, h0025, h0432, h0061, h0594, h0041, h0042, h0585]
    · linarith only [h0574, h0025, h0432, h0061, h0594, h0041, h0042, h0585]
    · linarith only [h0574, h0025, h0432, h0061, h0594, h0041, h0042, h0585]
    · norm_num
  exact h0595

private theorem case_213011212ll (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  have h0048 : X 2 ≤ 750 := by
    dsimp only [X]
    linarith only [outside0]
  have h0049 : X 3 ≤ 1100 := by
    dsimp only [X]
    linarith only [outside1]
  obtain ⟨h0051, h0052, h0054, h0055, h0057, h0059, h0061, h0062⟩ :=
    cut_213011212ll_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012 h0015 h0024 h0025 h0026
      h0027 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042
      h0043 h0048 h0049
  obtain ⟨h0063, h0065, h0067, h0068, h0079, h0082, h0089, h0098, h0099, h0100, h0122⟩ :=
    cut_213011212ll_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0007 h0010 h0012 h0014 h0015 h0016 h0017
      h0018 h0019 h0020 h0021 h0022 h0023 h0024 h0025 h0040 h0041 h0042 h0043
      h0048 h0049 h0051 h0052 h0054 h0055 h0061 h0062
  obtain ⟨h0136, h0137, h0138, h0140, h0141, h0152, h0155, h0162⟩ :=
    cut_213011212ll_03 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0017 h0018 h0020 h0021 h0023
      h0025 h0032 h0033 h0034 h0035 h0038 h0039 h0040 h0041 h0042 h0043 h0048
      h0049 h0054 h0055 h0057 h0059 h0063 h0065 h0067 h0068 h0079 h0082 h0089
      h0098 h0099 h0100 h0122
  obtain ⟨h0207, h0208, h0209, h0210, h0211, h0213⟩ :=
    cut_213011212ll_04 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0020
      h0021 h0023 h0025 h0032 h0033 h0034 h0035 h0038 h0039 h0040 h0041 h0042
      h0043 h0048 h0049 h0055 h0057 h0059 h0061 h0136 h0137 h0138 h0140 h0141
      h0152 h0155 h0162
  obtain ⟨h0214, h0225, h0228, h0235, h0244, h0245, h0246, h0268, h0274, h0277, h0280, h0281, h0282⟩ :=
    cut_213011212ll_05 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0020
      h0021 h0023 h0025 h0032 h0033 h0034 h0035 h0038 h0039 h0040 h0041 h0042
      h0043 h0048 h0049 h0054 h0055 h0057 h0059 h0061 h0065 h0067 h0207 h0208
      h0209 h0210 h0211 h0213
  obtain ⟨h0286, h0287, h0298, h0301, h0308, h0317, h0318, h0319, h0336, h0341⟩ :=
    cut_213011212ll_06 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0020
      h0021 h0023 h0025 h0032 h0035 h0040 h0041 h0042 h0043 h0048 h0049 h0054
      h0055 h0061 h0065 h0067 h0213 h0214 h0225 h0228 h0235 h0244 h0245 h0246
      h0268 h0274 h0277 h0280 h0281 h0282
  obtain ⟨h0353, h0354, h0355, h0356, h0357, h0368, h0371, h0378, h0387, h0388⟩ :=
    cut_213011212ll_07 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0020
      h0023 h0032 h0033 h0034 h0035 h0038 h0039 h0040 h0041 h0042 h0043 h0044
      h0045 h0046 h0047 h0048 h0049 h0054 h0055 h0057 h0059 h0065 h0067 h0280
      h0282 h0287 h0298 h0301 h0308 h0317 h0318 h0319 h0336 h0341
  obtain ⟨h0423, h0424, h0425, h0426, h0428, h0429⟩ :=
    cut_213011212ll_08 X Y dp
      h0000 h0002 h0004 h0010 h0012 h0015 h0017 h0018 h0020 h0023 h0025 h0032
      h0033 h0034 h0035 h0038 h0039 h0040 h0041 h0042 h0043 h0044 h0045 h0046
      h0047 h0049 h0055 h0057 h0059 h0061 h0282 h0286 h0354 h0355 h0356 h0357
      h0368 h0371 h0378 h0387 h0388
  obtain ⟨h0430, h0432, h0433, h0444, h0447, h0454, h0463, h0464, h0465, h0482, h0487, h0493⟩ :=
    cut_213011212ll_09 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0020
      h0023 h0025 h0032 h0033 h0034 h0035 h0039 h0040 h0041 h0042 h0043 h0048
      h0049 h0054 h0055 h0057 h0061 h0065 h0067 h0280 h0286 h0353 h0423 h0424
      h0425 h0426 h0428 h0429
  obtain ⟨h0499, h0500, h0501, h0503, h0505, h0506, h0517, h0520, h0527⟩ :=
    cut_213011212ll_10 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0012 h0015 h0017 h0018 h0020 h0023 h0032
      h0033 h0034 h0035 h0039 h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047
      h0048 h0049 h0054 h0055 h0057 h0065 h0067 h0280 h0353 h0423 h0428 h0430
      h0433 h0444 h0447 h0454 h0463 h0464 h0465 h0482 h0487 h0493
  obtain ⟨h0574, h0576⟩ :=
    cut_213011212ll_11 X Y dp
      h0000 h0002 h0004 h0010 h0012 h0015 h0016 h0017 h0018 h0019 h0020 h0023
      h0025 h0032 h0033 h0034 h0035 h0039 h0040 h0041 h0042 h0043 h0044 h0045
      h0046 h0047 h0049 h0055 h0057 h0061 h0423 h0432 h0499 h0500 h0501 h0503
      h0505 h0506 h0517 h0520 h0527
  obtain ⟨h0585, h0586, h0590⟩ :=
    cut_213011212ll_12 X Y dp
      h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0039 h0040 h0041 h0042
      h0043 h0057 h0505 h0576
  have h0595 :=
    cut_213011212ll_13 X Y dp
      h0025 h0032 h0039 h0040 h0041 h0042 h0057 h0061 h0432 h0574 h0585 h0586
      h0590
  exact h0595

private theorem cut_213011212lr_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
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
    (h0049 : 220 ≤ X 3)
    : False := by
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
  have h0058 : 91 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 72) (dp 10 6 (by decide))
    · linarith only [h0041, h0024]
    · linarith only [h0042, h0043, h0057, h0027]
    · linarith only [h0042, h0043, h0057, h0027]
    · norm_num
  have h0059 : X 10 ≤ 209 := by
    linarith only [h0058, h0025]
  have h0061 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0062 : X 9 ≤ 150 := by
    linarith only [h0061, h0059]
  have h0063 : 74 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 90) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0034]
    · linarith only [h0036, h0062, h0032, h0033]
    · linarith only [h0036, h0062, h0032, h0033]
    · norm_num
  have h0064 : Y 9 ≤ 226 := by
    linarith only [h0063, h0035]
  have h0066 : False := by
    apply box_conflict (a := 109) (b := 40) (dp 9 10 (by decide))
    · linarith only [h0036, h0062, h0038, h0064, h0040, h0059, h0042, h0043]
    · linarith only [h0036, h0062, h0038, h0064, h0040, h0059, h0042, h0043]
    · linarith only [h0036, h0062, h0038, h0064, h0040, h0059, h0042, h0043]
    · linarith only [h0036, h0062, h0038, h0064, h0040, h0059, h0042, h0043]
    · norm_num
  exact h0066

private theorem case_213011212lr (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
    (outside1 : 11 ≤ x 3)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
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
  have h0049 : 220 ≤ X 3 := by
    dsimp only [X]
    linarith only [outside1]
  have h0066 :=
    cut_213011212lr_01 X Y dp
      h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0032
      h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0049
  exact h0066

private theorem cut_213011212r_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_213011212r_02 (X Y : Fin 12 → ℝ)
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
    : X 10 ≤ 231 ∧ 205 ≤ Y 10 ∧ X 9 ≤ 164 := by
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
  have h0072 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0060, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0073 : X 9 ≤ 172 := by
    linarith only [h0072, h0068]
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
  exact ⟨h0068, h0077, h0079⟩

private theorem cut_213011212r_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0013 : X 3 ≤ 240)
    (h0015 : Y 3 ≤ 100)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0051 : 74 ≤ Y 3)
    (h0058 : 209 ≤ X 3)
    (h0062 : 119 ≤ X 9)
    (h0068 : X 10 ≤ 231)
    (h0077 : 205 ≤ Y 10)
    (h0079 : X 9 ≤ 164)
    : False := by
  have h0080 : 52 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 104) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0039, h0034]
    · linarith only [h0062, h0079, h0032, h0033]
    · linarith only [h0062, h0079, h0032, h0033]
    · norm_num
  have h0081 : Y 9 ≤ 248 := by
    linarith only [h0080, h0035]
  have h0082 : 108 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 43) (dp 9 10 (by decide))
    · linarith only [h0079, h0040]
    · linarith only [h0038, h0081, h0077, h0043]
    · linarith only [h0038, h0081, h0077, h0043]
    · norm_num
  have h0083 : X 9 ≤ 123 := by
    linarith only [h0082, h0068]
  have h0085 : 98 < (Y 8 - Y 9) := by
    apply directed_gap (s := 20) (v := (X 8 - X 9)) (b := 63) (by simpa only [add_comm] using dp 9 8 (by decide : (9 : Fin 12) ≠ 8))
    · linarith only [h0081, h0034]
    · linarith only [h0062, h0083, h0032, h0033]
    · linarith only [h0062, h0083, h0032, h0033]
    · norm_num
  have h0086 : Y 9 ≤ 202 := by
    linarith only [h0085, h0035]
  have h0088 : 83 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0021, h0062, h0083]
    · linarith only [h0020, h0021, h0062, h0083]
    · norm_num
  have h0089 : Y 5 ≤ 119 := by
    linarith only [h0088, h0086]
  have h0090 : 56 < (X 5 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 9)) (b := 102) (dp 9 5 (by decide))
    · linarith only [h0083, h0020]
    · linarith only [h0038, h0086, h0022, h0089]
    · linarith only [h0038, h0086, h0022, h0089]
    · norm_num
  have h0091 : 175 ≤ X 5 := by
    linarith only [h0090, h0062]
  have h0092 : False := by
    apply box_conflict (a := 65) (b := 45) (dp 3 5 (by decide))
    · linarith only [h0058, h0013, h0051, h0015, h0091, h0021, h0022, h0089]
    · linarith only [h0058, h0013, h0051, h0015, h0091, h0021, h0022, h0089]
    · linarith only [h0058, h0013, h0051, h0015, h0091, h0021, h0022, h0089]
    · linarith only [h0058, h0013, h0051, h0015, h0091, h0021, h0022, h0089]
    · norm_num
  exact h0092

private theorem case_213011212r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0051, h0053, h0055, h0058, h0060, h0062⟩ :=
    cut_213011212r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027 h0032
      h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0048
  obtain ⟨h0068, h0077, h0079⟩ :=
    cut_213011212r_02 X Y dp
      h0013 h0015 h0025 h0027 h0038 h0039 h0040 h0041 h0042 h0043 h0051 h0053
      h0055 h0058 h0060
  have h0092 :=
    cut_213011212r_03 X Y dp
      h0013 h0015 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0038 h0039
      h0040 h0043 h0051 h0058 h0062 h0068 h0077 h0079
  exact h0092

/-- Closed corner boxes for `213 / 011 / 212` force a six-point strip. -/
theorem grid_pattern_213011212 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 1, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · rcases le_total (x 3) (11 : ℝ) with h1 | h1
    · exact (case_213011212ll x y fit sep h0 h1).elim
    · exact (case_213011212lr x y fit sep h1).elim
  · exact (case_213011212r x y fit sep h0).elim

private theorem cut_213103220_01 (X Y : Fin 12 → ℝ)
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
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 100 ≤ X 10)
    (h0041 : X 10 ≤ 140)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : Y 10 ≤ 216 ∧ X 3 ≤ 216 ∧ 284 ≤ X 7 ∧ X 2 ≤ 157 ∧ Y 2 ≤ 36 ∧ 64 ≤ Y 1 ∧ 119 ≤ X 10 := by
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
  have h0051 : 84 < (X 7 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 3)) (b := 80) (dp 3 7 (by decide))
    · linarith only [h0013, h0028]
    · linarith only [h0014, h0015, h0030, h0031]
    · linarith only [h0014, h0015, h0030, h0031]
    · norm_num
  have h0052 : X 3 ≤ 216 := by
    linarith only [h0051, h0029]
  have h0053 : 284 ≤ X 7 := by
    linarith only [h0051, h0012]
  have h0054 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0055 : X 2 ≤ 157 := by
    linarith only [h0054, h0052]
  have h0056 : 64 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 97) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0055, h0004, h0005]
    · linarith only [h0008, h0055, h0004, h0005]
    · norm_num
  have h0057 : Y 2 ≤ 36 := by
    linarith only [h0056, h0007]
  have h0058 : 64 ≤ Y 1 := by
    linarith only [h0056, h0010]
  have h0059 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0050, h0039, h0042, h0049]
    · linarith only [h0050, h0039, h0042, h0049]
    · norm_num
  have h0061 : 119 ≤ X 10 := by
    linarith only [h0059, h0036]
  exact ⟨h0049, h0052, h0053, h0055, h0057, h0058, h0061⟩

private theorem cut_213103220_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 100)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 140)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0041 : X 10 ≤ 140)
    (h0042 : 200 ≤ Y 10)
    (h0049 : Y 10 ≤ 216)
    (h0052 : X 3 ≤ 216)
    (h0053 : 284 ≤ X 7)
    (h0055 : X 2 ≤ 157)
    (h0057 : Y 2 ≤ 36)
    (h0058 : 64 ≤ Y 1)
    (h0061 : 119 ≤ X 10)
    : False := by
  have h0062 : 59 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0030]
    · linarith only [h0012, h0052, h0053, h0029]
    · linarith only [h0012, h0052, h0053, h0029]
    · norm_num
  have h0063 : Y 3 ≤ 81 := by
    linarith only [h0062, h0031]
  have h0065 : 83 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 81) (dp 2 3 (by decide))
    · linarith only [h0055, h0012]
    · linarith only [h0010, h0057, h0014, h0063]
    · linarith only [h0010, h0057, h0014, h0063]
    · norm_num
  have h0066 : X 2 ≤ 133 := by
    linarith only [h0065, h0052]
  have h0067 : 90 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 73) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0057, h0058]
    · linarith only [h0008, h0066, h0004, h0005]
    · linarith only [h0008, h0066, h0004, h0005]
    · norm_num
  have h0069 : 90 ≤ Y 1 := by
    linarith only [h0067, h0010]
  have h0070 : 59 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 100) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0005, h0020, h0021]
    · linarith only [h0004, h0005, h0020, h0021]
    · norm_num
  have h0071 : 149 ≤ Y 5 := by
    linarith only [h0070, h0069]
  have h0072 : 72 < (X 5 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 8)) (b := 91) (dp 8 5 (by decide))
    · linarith only [h0033, h0020]
    · linarith only [h0034, h0035, h0071, h0023]
    · linarith only [h0034, h0035, h0071, h0023]
    · norm_num
  have h0074 : 72 ≤ X 5 := by
    linarith only [h0072, h0032]
  have h0075 : False := by
    apply box_conflict (a := 68) (b := 67) (dp 5 10 (by decide))
    · linarith only [h0074, h0021, h0071, h0023, h0061, h0041, h0042, h0049]
    · linarith only [h0074, h0021, h0071, h0023, h0061, h0041, h0042, h0049]
    · linarith only [h0074, h0021, h0071, h0023, h0061, h0041, h0042, h0049]
    · linarith only [h0074, h0021, h0071, h0023, h0061, h0041, h0042, h0049]
    · norm_num
  exact h0075

private theorem case_213103220 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 3, 2, 2, 0] x y) (sep : SeparatedAt 1 x y)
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
  have p5 : (0 : ℝ) ≤ x 5 ∧ x 5 ≤ 5 ∧ (5 : ℝ) ≤ y 5 ∧ y 5 ≤ 10 := by
    have h := fit 5
    change ((0 : ℕ) : ℝ) ≤ x 5 ∧ x 5 ≤ ((5 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 5 ∧ y 5 ≤ ((10 : ℕ) : ℝ) at h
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
  obtain ⟨h0049, h0052, h0053, h0055, h0057, h0058, h0061⟩ :=
    cut_213103220_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0028 h0029 h0030 h0031 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0075 :=
    cut_213103220_02 X Y dp
      h0004 h0005 h0007 h0008 h0010 h0012 h0014 h0015 h0020 h0021 h0022 h0023
      h0029 h0030 h0031 h0032 h0033 h0034 h0035 h0041 h0042 h0049 h0052 h0053
      h0055 h0057 h0058 h0061
  exact h0075

/-- Closed corner boxes for `213 / 103 / 220` force a six-point strip. -/
theorem grid_pattern_213103220 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 3, 2, 2, 0] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_213103220 x y fit sep).elim

private theorem cut_312011213l_01 (X Y : Fin 12 → ℝ)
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
    (h0048 : X 2 ≤ 150)
    : 157 ≤ Y 5 ∧ X 9 ≤ 181 ∧ 119 ≤ X 9 := by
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
  exact ⟨h0058, h0060, h0062⟩

private theorem cut_312011213l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0058 : 157 ≤ Y 5)
    (h0060 : X 9 ≤ 181)
    (h0062 : 119 ≤ X 9)
    : False := by
  have h0063 : 83 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0021, h0062, h0060]
    · linarith only [h0020, h0021, h0062, h0060]
    · norm_num
  have h0064 : 240 ≤ Y 9 := by
    linarith only [h0063, h0058]
  have h0065 : 99 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 60) (dp 9 10 (by decide))
    · linarith only [h0060, h0040]
    · linarith only [h0064, h0039, h0042, h0043]
    · linarith only [h0064, h0039, h0042, h0043]
    · norm_num
  have h0066 : X 9 ≤ 141 := by
    linarith only [h0065, h0041]
  have h0068 : False := by
    apply box_conflict (a := 81) (b := 60) (dp 8 9 (by decide))
    · linarith only [h0032, h0033, h0034, h0035, h0062, h0066, h0064, h0039]
    · linarith only [h0032, h0033, h0034, h0035, h0062, h0066, h0064, h0039]
    · linarith only [h0032, h0033, h0034, h0035, h0062, h0066, h0064, h0039]
    · linarith only [h0032, h0033, h0034, h0035, h0062, h0066, h0064, h0039]
    · norm_num
  exact h0068

private theorem case_312011213l (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  have h0048 : X 2 ≤ 150 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0058, h0060, h0062⟩ :=
    cut_312011213l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0032 h0033
      h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0048
  have h0068 :=
    cut_312011213l_02 X Y dp
      h0020 h0021 h0023 h0032 h0033 h0034 h0035 h0038 h0039 h0040 h0041 h0042
      h0043 h0058 h0060 h0062
  exact h0068

private theorem cut_312011213r_01 (X Y : Fin 12 → ℝ)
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
    (h0048 : 150 ≤ X 2)
    : 157 ≤ Y 5 ∧ X 9 ≤ 181 ∧ 119 ≤ X 9 := by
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
  exact ⟨h0058, h0060, h0062⟩

private theorem cut_312011213r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 100 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0058 : 157 ≤ Y 5)
    (h0060 : X 9 ≤ 181)
    (h0062 : 119 ≤ X 9)
    : False := by
  have h0063 : 83 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0021, h0062, h0060]
    · linarith only [h0020, h0021, h0062, h0060]
    · norm_num
  have h0064 : 240 ≤ Y 9 := by
    linarith only [h0063, h0058]
  have h0065 : 99 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 60) (dp 9 10 (by decide))
    · linarith only [h0060, h0040]
    · linarith only [h0064, h0039, h0042, h0043]
    · linarith only [h0064, h0039, h0042, h0043]
    · norm_num
  have h0066 : X 9 ≤ 141 := by
    linarith only [h0065, h0041]
  have h0068 : False := by
    apply box_conflict (a := 81) (b := 60) (dp 8 9 (by decide))
    · linarith only [h0032, h0033, h0034, h0035, h0062, h0066, h0064, h0039]
    · linarith only [h0032, h0033, h0034, h0035, h0062, h0066, h0064, h0039]
    · linarith only [h0032, h0033, h0034, h0035, h0062, h0066, h0064, h0039]
    · linarith only [h0032, h0033, h0034, h0035, h0062, h0066, h0064, h0039]
    · norm_num
  exact h0068

private theorem case_312011213r (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  have h0048 : 150 ≤ X 2 := by
    dsimp only [X]
    linarith only [outside0]
  obtain ⟨h0058, h0060, h0062⟩ :=
    cut_312011213r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0032 h0033
      h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0048
  have h0068 :=
    cut_312011213r_02 X Y dp
      h0020 h0021 h0023 h0032 h0033 h0034 h0035 h0038 h0039 h0040 h0041 h0042
      h0043 h0058 h0060 h0062
  exact h0068

/-- Closed corner boxes for `312 / 011 / 213` force a six-point strip. -/
theorem grid_pattern_312011213 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_312011213l x y fit sep h0).elim
  · exact (case_312011213r x y fit sep h0).elim

private theorem cut_312031211_01 (X Y : Fin 12 → ℝ)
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
    (h0024 : 160 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 140)
    : False := by
  have h0058 : 59 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 100) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0026]
    · linarith only [h0008, h0009, h0024, h0025]
    · linarith only [h0008, h0009, h0024, h0025]
    · norm_num
  have h0059 : Y 2 ≤ 81 := by
    linarith only [h0058, h0027]
  have h0060 : 83 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 81) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0059, h0014, h0015]
    · linarith only [h0010, h0059, h0014, h0015]
    · norm_num
  have h0061 : X 2 ≤ 157 := by
    linarith only [h0060, h0013]
  have h0062 : 64 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 97) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0010]
    · linarith only [h0004, h0005, h0008, h0061]
    · linarith only [h0004, h0005, h0008, h0061]
    · norm_num
  have h0063 : Y 1 ≤ 17 := by
    linarith only [h0062, h0059]
  have h0064 : 64 ≤ Y 2 := by
    linarith only [h0062, h0006]
  have h0065 : 88 < (X 6 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 2)) (b := 76) (dp 2 6 (by decide))
    · linarith only [h0061, h0024]
    · linarith only [h0064, h0059, h0026, h0027]
    · linarith only [h0064, h0059, h0026, h0027]
    · norm_num
  have h0066 : X 2 ≤ 112 := by
    linarith only [h0065, h0025]
  have h0068 : False := by
    apply box_conflict (a := 52) (b := 81) (dp 1 2 (by decide))
    · linarith only [h0004, h0005, h0006, h0063, h0008, h0066, h0064, h0059]
    · linarith only [h0004, h0005, h0006, h0063, h0008, h0066, h0064, h0059]
    · linarith only [h0004, h0005, h0006, h0063, h0008, h0066, h0064, h0059]
    · linarith only [h0004, h0005, h0006, h0063, h0008, h0066, h0064, h0059]
    · norm_num
  exact h0068

private theorem case_312031211 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 3, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  have p6 : (8 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 7 := by
    have h := fit 6
    change ((8 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((7 : ℕ) : ℝ) at h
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
  have h0068 :=
    cut_312031211_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0024 h0025 h0026 h0027
  exact h0068

/-- Closed corner boxes for `312 / 031 / 211` force a six-point strip. -/
theorem grid_pattern_312031211 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 3, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312031211 x y fit sep).elim

private theorem cut_312102211_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_312102211_02 (X Y : Fin 12 → ℝ)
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

private theorem case_312102211 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 2, 2, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
    cut_312102211_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027
  have h0071 :=
    cut_312102211_02 X Y dp
      h0004 h0005 h0006 h0008 h0011 h0024 h0027 h0049 h0053 h0059 h0061 h0062
  exact h0071

/-- Closed corner boxes for `312 / 102 / 211` force a six-point strip. -/
theorem grid_pattern_312102211 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 2, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312102211 x y fit sep).elim

def gridPatterns07 : List Pattern := [
  ![1, 2, 2, 1, 0, 1, 2, 1, 3],
  ![1, 2, 2, 1, 0, 1, 3, 1, 2],
  ![1, 2, 2, 3, 0, 0, 3, 1, 3],
  ![1, 2, 2, 3, 0, 1, 3, 1, 1],
  ![1, 2, 2, 3, 1, 0, 3, 0, 2],
  ![1, 3, 3, 1, 0, 1, 2, 2, 1],
  ![1, 3, 3, 2, 0, 0, 1, 3, 3],
  ![1, 3, 3, 2, 0, 1, 1, 1, 3],
  ![2, 1, 2, 1, 0, 1, 3, 1, 3],
  ![2, 1, 2, 1, 0, 1, 3, 3, 1],
  ![2, 1, 2, 1, 1, 0, 2, 1, 3],
  ![2, 1, 2, 1, 1, 1, 1, 3, 1],
  ![2, 1, 2, 2, 1, 0, 0, 3, 3],
  ![2, 1, 3, 0, 1, 1, 2, 1, 2],
  ![2, 1, 3, 1, 0, 3, 2, 2, 0],
  ![3, 1, 2, 0, 1, 1, 2, 1, 3],
  ![3, 1, 2, 0, 3, 1, 2, 1, 1],
  ![3, 1, 2, 1, 0, 2, 2, 1, 1]
]

theorem gridPatterns07_forces_strip {p : Pattern} (hp : p ∈ gridPatterns07)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  simp only [gridPatterns07, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_pattern_122101213 x y fit sep
  · exact grid_pattern_122101312 x y fit sep
  · exact grid_pattern_122300313 x y fit sep
  · exact grid_pattern_122301311 x y fit sep
  · exact grid_pattern_122310302 x y fit sep
  · exact grid_pattern_133101221 x y fit sep
  · exact grid_pattern_133200133 x y fit sep
  · exact grid_pattern_133201113 x y fit sep
  · exact grid_pattern_212101313 x y fit sep
  · exact grid_pattern_212101331 x y fit sep
  · exact grid_pattern_212110213 x y fit sep
  · exact grid_pattern_212111131 x y fit sep
  · exact grid_pattern_212210033 x y fit sep
  · exact grid_pattern_213011212 x y fit sep
  · exact grid_pattern_213103220 x y fit sep
  · exact grid_pattern_312011213 x y fit sep
  · exact grid_pattern_312031211 x y fit sep
  · exact grid_pattern_312102211 x y fit sep

end PackingResearch.Twelve.BottomGrid

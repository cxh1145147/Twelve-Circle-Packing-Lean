import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

private theorem cut_122110313_01 (X Y : Fin 12 → ℝ)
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
    : Y 3 ≤ 16 ∧ 84 ≤ Y 2 ∧ X 2 ≤ 181 ∧ 219 ≤ X 3 ∧ 124 ≤ X 6 ∧ Y 2 ≤ 99 ∧ 185 ≤ Y 6 := by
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
  have h0059 : Y 2 ≤ 99 := by
    linarith only [h0058, h0027]
  have h0060 : 185 ≤ Y 6 := by
    linarith only [h0058, h0050]
  exact ⟨h0049, h0050, h0054, h0055, h0057, h0059, h0060⟩

private theorem cut_122110313_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0025 : X 6 ≤ 200)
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
    (h0057 : 124 ≤ X 6)
    (h0060 : 185 ≤ Y 6)
    : X 9 ≤ 138 ∧ 202 ≤ X 10 ∧ 286 ≤ Y 9 ∧ 172 ≤ X 6 ∧ 119 ≤ X 9 := by
  have h0061 : 59 < (Y 9 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 9 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0057, h0025, h0036, h0037]
    · linarith only [h0057, h0025, h0036, h0037]
    · norm_num
  have h0062 : 244 ≤ Y 9 := by
    linarith only [h0061, h0060]
  have h0063 : 102 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 56) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0062, h0039, h0042, h0043]
    · linarith only [h0062, h0039, h0042, h0043]
    · norm_num
  have h0064 : X 9 ≤ 138 := by
    linarith only [h0063, h0041]
  have h0065 : 202 ≤ X 10 := by
    linarith only [h0063, h0036]
  have h0066 : 86 < (Y 9 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 9 - X 8)) (b := 78) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0035, h0062]
    · linarith only [h0032, h0033, h0036, h0064]
    · linarith only [h0032, h0033, h0036, h0064]
    · norm_num
  have h0067 : Y 8 ≤ 214 := by
    linarith only [h0066, h0039]
  have h0068 : 286 ≤ Y 9 := by
    linarith only [h0066, h0034]
  have h0069 : 112 < (X 6 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 8)) (b := 29) (dp 8 6 (by decide))
    · linarith only [h0033, h0057]
    · linarith only [h0034, h0067, h0060, h0027]
    · linarith only [h0034, h0067, h0060, h0027]
    · norm_num
  have h0070 : X 8 ≤ 88 := by
    linarith only [h0069, h0025]
  have h0071 : 172 ≤ X 6 := by
    linarith only [h0069, h0032]
  have h0074 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0070, h0036]
    · linarith only [h0034, h0067, h0068, h0039]
    · linarith only [h0034, h0067, h0068, h0039]
    · norm_num
  have h0076 : 119 ≤ X 9 := by
    linarith only [h0074, h0032]
  exact ⟨h0064, h0065, h0068, h0071, h0076⟩

private theorem cut_122110313_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 160 ≤ X 2)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0025 : X 6 ≤ 200)
    (h0027 : Y 6 ≤ 200)
    (h0039 : Y 9 ≤ 300)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 200 ≤ Y 11)
    (h0047 : Y 11 ≤ 240)
    (h0049 : Y 3 ≤ 16)
    (h0050 : 84 ≤ Y 2)
    (h0054 : X 2 ≤ 181)
    (h0055 : 219 ≤ X 3)
    (h0059 : Y 2 ≤ 99)
    (h0060 : 185 ≤ Y 6)
    (h0064 : X 9 ≤ 138)
    (h0065 : 202 ≤ X 10)
    (h0068 : 286 ≤ Y 9)
    (h0071 : 172 ≤ X 6)
    (h0076 : 119 ≤ X 9)
    : False := by
  have h0077 : 109 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 40) (dp 9 10 (by decide))
    · linarith only [h0064, h0065]
    · linarith only [h0068, h0039, h0042, h0043]
    · linarith only [h0068, h0039, h0042, h0043]
    · norm_num
  have h0079 : 228 ≤ X 10 := by
    linarith only [h0077, h0076]
  have h0080 : 91 < (Y 10 - Y 11) := by
    apply directed_gap (s := 20) (v := (X 10 - X 11)) (b := 72) (by simpa only [add_comm] using dp 11 10 (by decide : (11 : Fin 12) ≠ 10))
    · linarith only [h0047, h0042]
    · linarith only [h0044, h0045, h0079, h0041]
    · linarith only [h0044, h0045, h0079, h0041]
    · norm_num
  have h0081 : Y 11 ≤ 209 := by
    linarith only [h0080, h0043]
  have h0083 : 114 < (X 11 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 6)) (b := 24) (dp 6 11 (by decide))
    · linarith only [h0025, h0044]
    · linarith only [h0060, h0027, h0046, h0081]
    · linarith only [h0060, h0027, h0046, h0081]
    · norm_num
  have h0084 : X 6 ≤ 186 := by
    linarith only [h0083, h0045]
  have h0090 : 113 < (Y 6 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 6 - X 2)) (b := 26) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0059, h0060]
    · linarith only [h0008, h0054, h0071, h0084]
    · linarith only [h0008, h0054, h0071, h0084]
    · norm_num
  have h0091 : Y 2 ≤ 87 := by
    linarith only [h0090, h0027]
  have h0093 : 77 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 87) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0007, h0050, h0091]
    · linarith only [h0006, h0007, h0050, h0091]
    · norm_num
  have h0095 : 177 ≤ X 2 := by
    linarith only [h0093, h0004]
  have h0096 : False := by
    apply box_conflict (a := 63) (b := 87) (dp 2 3 (by decide))
    · linarith only [h0095, h0054, h0050, h0091, h0055, h0013, h0014, h0049]
    · linarith only [h0095, h0054, h0050, h0091, h0055, h0013, h0014, h0049]
    · linarith only [h0095, h0054, h0050, h0091, h0055, h0013, h0014, h0049]
    · linarith only [h0095, h0054, h0050, h0091, h0055, h0013, h0014, h0049]
    · norm_num
  exact h0096

private theorem case_122110313 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 0, 3, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0049, h0050, h0054, h0055, h0057, h0059, h0060⟩ :=
    cut_122110313_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0032 h0033 h0034 h0035
  obtain ⟨h0064, h0065, h0068, h0071, h0076⟩ :=
    cut_122110313_02 X Y dp
      h0025 h0027 h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0040 h0041
      h0042 h0043 h0057 h0060
  have h0096 :=
    cut_122110313_03 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0013 h0014 h0025 h0027 h0039 h0041 h0042
      h0043 h0044 h0045 h0046 h0047 h0049 h0050 h0054 h0055 h0059 h0060 h0064
      h0065 h0068 h0071 h0076
  exact h0096

/-- Closed corner boxes for `122 / 110 / 313` force a six-point strip. -/
theorem grid_pattern_122110313 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 0, 3, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122110313 x y fit sep).elim

private theorem cut_122111311_01 (X Y : Fin 12 → ℝ)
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
    : Y 3 ≤ 16 ∧ 84 ≤ Y 2 ∧ X 2 ≤ 181 ∧ 219 ≤ X 3 ∧ 124 ≤ X 6 ∧ Y 2 ≤ 99 ∧ 185 ≤ Y 6 := by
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
  have h0059 : Y 2 ≤ 99 := by
    linarith only [h0058, h0027]
  have h0060 : 185 ≤ Y 6 := by
    linarith only [h0058, h0050]
  exact ⟨h0049, h0050, h0054, h0055, h0057, h0059, h0060⟩

private theorem cut_122111311_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 160 ≤ X 2)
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
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0049 : Y 3 ≤ 16)
    (h0050 : 84 ≤ Y 2)
    (h0054 : X 2 ≤ 181)
    (h0055 : 219 ≤ X 3)
    (h0057 : 124 ≤ X 6)
    (h0059 : Y 2 ≤ 99)
    (h0060 : 185 ≤ Y 6)
    : 162 ≤ X 6 ∧ Y 1 ≤ 16 ∧ 83 ≤ Y 4 ∧ X 6 ≤ 199 ∧ 263 ≤ X 7 ∧ 109 < (Y 7 - Y 4) ∧ Y 4 ≤ 91 := by
  have h0063 : 102 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 55) (dp 9 6 (by decide))
    · linarith only [h0037, h0057]
    · linarith only [h0038, h0039, h0060, h0027]
    · linarith only [h0038, h0039, h0060, h0027]
    · norm_num
  have h0065 : 162 ≤ X 6 := by
    linarith only [h0063, h0036]
  have h0066 : 83 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 81) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0050]
    · linarith only [h0004, h0005, h0008, h0054]
    · linarith only [h0004, h0005, h0008, h0054]
    · norm_num
  have h0067 : Y 1 ≤ 16 := by
    linarith only [h0066, h0059]
  have h0070 : 83 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0049, h0018]
    · linarith only [h0055, h0013, h0016, h0017]
    · linarith only [h0055, h0013, h0016, h0017]
    · norm_num
  have h0071 : 83 ≤ Y 4 := by
    linarith only [h0070, h0014]
  have h0072 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0073 : 142 ≤ Y 7 := by
    linarith only [h0072, h0071]
  have h0074 : 101 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 58) (dp 6 7 (by decide))
    · linarith only [h0025, h0028]
    · linarith only [h0060, h0027, h0073, h0031]
    · linarith only [h0060, h0027, h0073, h0031]
    · norm_num
  have h0075 : X 6 ≤ 199 := by
    linarith only [h0074, h0029]
  have h0076 : 263 ≤ X 7 := by
    linarith only [h0074, h0065]
  have h0077 : 109 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 40) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0073]
    · linarith only [h0016, h0017, h0076, h0029]
    · linarith only [h0016, h0017, h0076, h0029]
    · norm_num
  have h0078 : Y 4 ≤ 91 := by
    linarith only [h0077, h0031]
  exact ⟨h0065, h0067, h0071, h0075, h0076, h0077, h0078⟩

private theorem cut_122111311_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0006 : 0 ≤ Y 1)
    (h0008 : 160 ≤ X 2)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0049 : Y 3 ≤ 16)
    (h0050 : 84 ≤ Y 2)
    (h0054 : X 2 ≤ 181)
    (h0055 : 219 ≤ X 3)
    (h0059 : Y 2 ≤ 99)
    (h0060 : 185 ≤ Y 6)
    (h0065 : 162 ≤ X 6)
    (h0067 : Y 1 ≤ 16)
    (h0071 : 83 ≤ Y 4)
    (h0075 : X 6 ≤ 199)
    (h0076 : 263 ≤ X 7)
    (h0077 : 109 < (Y 7 - Y 4))
    (h0078 : Y 4 ≤ 91)
    : False := by
  have h0079 : 192 ≤ Y 7 := by
    linarith only [h0077, h0071]
  have h0087 : 72 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 91) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0014, h0049, h0071, h0078]
    · linarith only [h0014, h0049, h0071, h0078]
    · norm_num
  have h0088 : X 3 ≤ 228 := by
    linarith only [h0087, h0017]
  have h0093 : 115 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 15) (dp 6 7 (by decide))
    · linarith only [h0075, h0076]
    · linarith only [h0060, h0027, h0079, h0031]
    · linarith only [h0060, h0027, h0079, h0031]
    · norm_num
  have h0094 : X 6 ≤ 185 := by
    linarith only [h0093, h0029]
  have h0096 : 115 < (X 3 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 1)) (b := 16) (dp 1 3 (by decide))
    · linarith only [h0005, h0055]
    · linarith only [h0006, h0067, h0014, h0049]
    · linarith only [h0006, h0067, h0014, h0049]
    · norm_num
  have h0097 : X 1 ≤ 113 := by
    linarith only [h0096, h0088]
  have h0109 : 24139 ≤ 128 * (X 2 - X 1) + 167 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 47) (b := 81) (c := 68) (d := 99)
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0097, h0006, h0067, h0008, h0054, h0050, h0059])
      (by linarith only [h0004, h0097, h0006, h0067, h0008, h0054, h0050, h0059])
      (by linarith only [h0004, h0097, h0006, h0067, h0008, h0054, h0050, h0059])
      (by linarith only [h0004, h0097, h0006, h0067, h0008, h0054, h0050, h0059])
    linarith only [step]
  have h0119 : 22916 ≤ 106 * (X 3 - X 2) + (-167 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 38) (b := 68) (c := (-99 : ℝ)) (d := (-68 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0008, h0054, h0050, h0059, h0055, h0088, h0014, h0049])
      (by linarith only [h0008, h0054, h0050, h0059, h0055, h0088, h0014, h0049])
      (by linarith only [h0008, h0054, h0050, h0059, h0055, h0088, h0014, h0049])
      (by linarith only [h0008, h0054, h0050, h0059, h0055, h0088, h0014, h0049])
    linarith only [step]
  have h0122 : 23101 ≤ 6 * (X 6 - X 2) + 202 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := (-19 : ℝ)) (b := 25) (c := 86) (d := 116)
      (dp 2 6 (by decide))
      (by linarith only [h0008, h0054, h0050, h0059, h0065, h0094, h0060, h0027])
      (by linarith only [h0008, h0054, h0050, h0059, h0065, h0094, h0060, h0027])
      (by linarith only [h0008, h0054, h0050, h0059, h0065, h0094, h0060, h0027])
      (by linarith only [h0008, h0054, h0050, h0059, h0065, h0094, h0060, h0027])
    linarith only [step]
  have h0164 : False := by
    have contradiction : (1 : ℝ) ≤ 0 := by
      linear_combination (((20347479016798995267855470303300 : ℝ) / 549267408469801569180944364278553) : ℝ) * h0004
        + (((17698067686487588682920913388303 : ℝ) / 366178272313201046120629576185702) : ℝ) * h0006
        + (((18684583929131440766629450271225 : ℝ) / 549267408469801569180944364278553) : ℝ) * h0088
        + (((58874066342734917132587135760275 : ℝ) / 1098534816939603138361888728557106) : ℝ) * h0014
        + (((554298363347554756632167119225 : ℝ) / 183089136156600523060314788092851) : ℝ) * h0094
        + (((55984134698103030419848879041725 : ℝ) / 549267408469801569180944364278553) : ℝ) * h0027
        + (((317929359613881520312764666775 : ℝ) / 1098534816939603138361888728557106) : ℝ) * h0109
        + (((352539319417574354087348118325 : ℝ) / 1098534816939603138361888728557106) : ℝ) * h0119
        + (((554298363347554756632167119225 : ℝ) / 1098534816939603138361888728557106) : ℝ) * h0122
        + (((1510577967838531629700 : ℝ) / 549267408469801569180944364278553) : ℝ) * h0097
        + (((1972276078265520406742 : ℝ) / 549267408469801569180944364278553) : ℝ) * h0067
        + (((3885687736509012955300 : ℝ) / 549267408469801569180944364278553) : ℝ) * h0008
        + (((341178364186846171375 : ℝ) / 183089136156600523060314788092851) : ℝ) * h0059
    linarith only [contradiction]
  exact h0164

private theorem case_122111311 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 1, 3, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0049, h0050, h0054, h0055, h0057, h0059, h0060⟩ :=
    cut_122111311_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0036 h0037 h0038 h0039
  obtain ⟨h0065, h0067, h0071, h0075, h0076, h0077, h0078⟩ :=
    cut_122111311_02 X Y dp
      h0004 h0005 h0007 h0008 h0013 h0014 h0016 h0017 h0018 h0019 h0025 h0027
      h0028 h0029 h0030 h0031 h0036 h0037 h0038 h0039 h0049 h0050 h0054 h0055
      h0057 h0059 h0060
  have h0164 :=
    cut_122111311_03 X Y dp
      h0004 h0005 h0006 h0008 h0013 h0014 h0016 h0017 h0027 h0029 h0031 h0049
      h0050 h0054 h0055 h0059 h0060 h0065 h0067 h0071 h0075 h0076 h0077 h0078
  exact h0164

/-- Closed corner boxes for `122 / 111 / 311` force a six-point strip. -/
theorem grid_pattern_122111311 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 1, 3, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122111311 x y fit sep).elim

private theorem cut_122300122_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0008 : 800 ≤ X 2)
    (h0009 : X 2 ≤ 1000)
    (h0010 : 300 ≤ Y 2)
    (h0011 : Y 2 ≤ 500)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 200)
    (h0025 : X 6 ≤ 500)
    (h0026 : 500 ≤ Y 6)
    (h0027 : Y 6 ≤ 700)
    (h0036 : 800 ≤ X 9)
    (h0037 : X 9 ≤ 1000)
    (h0038 : 1300 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    : Y 10 ≤ 1076 ∧ 1424 ≤ Y 9 ∧ Y 3 ≤ 76 ∧ 424 ≤ Y 2 ∧ X 9 ≤ 901 ∧ 1099 ≤ X 10 ∧ X 2 ≤ 901 ∧ 1099 ≤ X 3 ∧ 513 < (X 2 - X 6) := by
  have h0048 : 424 < (Y 9 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 9 - X 10)) (b := 400) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0038]
    · linarith only [h0040, h0041, h0036, h0037]
    · linarith only [h0040, h0041, h0036, h0037]
    · norm_num
  have h0049 : Y 10 ≤ 1076 := by
    linarith only [h0048, h0039]
  have h0050 : 1424 ≤ Y 9 := by
    linarith only [h0048, h0042]
  have h0051 : 424 < (Y 2 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 2 - X 3)) (b := 400) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0008, h0009]
    · linarith only [h0012, h0013, h0008, h0009]
    · norm_num
  have h0052 : Y 3 ≤ 76 := by
    linarith only [h0051, h0011]
  have h0053 : 424 ≤ Y 2 := by
    linarith only [h0051, h0014]
  have h0054 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0050, h0039, h0042, h0049]
    · linarith only [h0050, h0039, h0042, h0049]
    · norm_num
  have h0055 : X 9 ≤ 901 := by
    linarith only [h0054, h0041]
  have h0056 : 1099 ≤ X 10 := by
    linarith only [h0054, h0036]
  have h0057 : 299 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 500) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0053, h0011, h0014, h0052]
    · linarith only [h0053, h0011, h0014, h0052]
    · norm_num
  have h0058 : X 2 ≤ 901 := by
    linarith only [h0057, h0013]
  have h0059 : 1099 ≤ X 3 := by
    linarith only [h0057, h0008]
  have h0060 : 513 < (X 2 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 6)) (b := 276) (dp 6 2 (by decide))
    · linarith only [h0025, h0008]
    · linarith only [h0026, h0027, h0053, h0011]
    · linarith only [h0026, h0027, h0053, h0011]
    · norm_num
  exact ⟨h0049, h0050, h0052, h0053, h0055, h0056, h0058, h0059, h0060⟩

private theorem cut_122300122_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 500)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 500)
    (h0004 : 500 ≤ X 1)
    (h0005 : X 1 ≤ 700)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 200)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 200)
    (h0022 : 800 ≤ Y 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0027 : Y 6 ≤ 700)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 500)
    (h0030 : 1000 ≤ Y 7)
    (h0053 : 424 ≤ Y 2)
    (h0058 : X 2 ≤ 901)
    (h0060 : 513 < (X 2 - X 6))
    : X 6 ≤ 388 ∧ 813 ≤ X 2 ∧ Y 6 ≤ 565 ∧ 935 ≤ Y 5 ∧ Y 0 ≤ 130 ∧ X 0 ≤ 153 ∧ 547 ≤ X 1 ∧ 1234 ≤ Y 7 ∧ 463 < (Y 2 - Y 1) := by
  have h0061 : X 6 ≤ 388 := by
    linarith only [h0060, h0058]
  have h0062 : 813 ≤ X 2 := by
    linarith only [h0060, h0024]
  have h0063 : 435 < (Y 5 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 5 - X 6)) (b := 388) (by simpa only [add_comm] using dp 6 5 (by decide : (6 : Fin 12) ≠ 5))
    · linarith only [h0027, h0022]
    · linarith only [h0024, h0061, h0020, h0021]
    · linarith only [h0024, h0061, h0020, h0021]
    · norm_num
  have h0064 : Y 6 ≤ 565 := by
    linarith only [h0063, h0023]
  have h0065 : 935 ≤ Y 5 := by
    linarith only [h0063, h0026]
  have h0066 : 435 < (Y 6 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 6 - X 0)) (b := 388) (by simpa only [add_comm] using dp 0 6 (by decide : (0 : Fin 12) ≠ 6))
    · linarith only [h0003, h0026]
    · linarith only [h0000, h0001, h0024, h0061]
    · linarith only [h0000, h0001, h0024, h0061]
    · norm_num
  have h0067 : Y 0 ≤ 130 := by
    linarith only [h0066, h0064]
  have h0068 : 547 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 200) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0067, h0006, h0007]
    · linarith only [h0002, h0067, h0006, h0007]
    · norm_num
  have h0069 : X 0 ≤ 153 := by
    linarith only [h0068, h0005]
  have h0070 : 547 ≤ X 1 := by
    linarith only [h0068, h0000]
  have h0071 : 299 < (Y 7 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 7 - X 5)) (b := 500) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0030]
    · linarith only [h0020, h0021, h0028, h0029]
    · linarith only [h0020, h0021, h0028, h0029]
    · norm_num
  have h0072 : 1234 ≤ Y 7 := by
    linarith only [h0071, h0065]
  have h0073 : 463 < (Y 2 - Y 1) := by
    apply directed_gap (s := 100) (v := (X 2 - X 1)) (b := 354) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0053]
    · linarith only [h0070, h0005, h0062, h0058]
    · linarith only [h0070, h0005, h0062, h0058]
    · norm_num
  exact ⟨h0061, h0062, h0064, h0065, h0067, h0069, h0070, h0072, h0073⟩

private theorem cut_122300122_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0005 : X 1 ≤ 700)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 500)
    (h0021 : X 5 ≤ 200)
    (h0023 : Y 5 ≤ 1000)
    (h0032 : 500 ≤ X 8)
    (h0033 : X 8 ≤ 700)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0036 : 800 ≤ X 9)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1300 ≤ Y 11)
    (h0049 : Y 10 ≤ 1076)
    (h0050 : 1424 ≤ Y 9)
    (h0055 : X 9 ≤ 901)
    (h0056 : 1099 ≤ X 10)
    (h0058 : X 2 ≤ 901)
    (h0062 : 813 ≤ X 2)
    (h0065 : 935 ≤ Y 5)
    (h0067 : Y 0 ≤ 130)
    (h0069 : X 0 ≤ 153)
    (h0070 : 547 ≤ X 1)
    (h0073 : 463 < (Y 2 - Y 1))
    : Y 1 ≤ 37 ∧ 463 ≤ Y 2 ∧ X 1 ≤ 602 ∧ 846 ≤ X 2 ∧ X 0 ≤ 34 ∧ 568 ≤ X 1 ∧ 1423 ≤ Y 11 ∧ Y 8 ≤ 1077 ∧ 565 < (X 8 - X 5) := by
  have h0074 : Y 1 ≤ 37 := by
    linarith only [h0073, h0011]
  have h0075 : 463 ≤ Y 2 := by
    linarith only [h0073, h0006]
  have h0076 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0005, h0062]
    · linarith only [h0006, h0074, h0075, h0011]
    · linarith only [h0006, h0074, h0075, h0011]
    · norm_num
  have h0077 : X 1 ≤ 602 := by
    linarith only [h0076, h0058]
  have h0078 : 846 ≤ X 2 := by
    linarith only [h0076, h0070]
  have h0079 : 568 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 130) (dp 0 1 (by decide))
    · linarith only [h0069, h0070]
    · linarith only [h0002, h0067, h0006, h0074]
    · linarith only [h0002, h0067, h0006, h0074]
    · norm_num
  have h0080 : X 0 ≤ 34 := by
    linarith only [h0079, h0077]
  have h0081 : 568 ≤ X 1 := by
    linarith only [h0079, h0000]
  have h0082 : 423 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 401) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0049, h0046]
    · linarith only [h0056, h0041, h0044, h0045]
    · linarith only [h0056, h0041, h0044, h0045]
    · norm_num
  have h0083 : 1423 ≤ Y 11 := by
    linarith only [h0082, h0042]
  have h0084 : 423 < (Y 9 - Y 8) := by
    apply directed_gap (s := 100) (v := (X 9 - X 8)) (b := 401) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0035, h0050]
    · linarith only [h0032, h0033, h0036, h0055]
    · linarith only [h0032, h0033, h0036, h0055]
    · norm_num
  have h0085 : Y 8 ≤ 1077 := by
    linarith only [h0084, h0039]
  have h0086 : 565 < (X 8 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 5)) (b := 142) (dp 5 8 (by decide))
    · linarith only [h0021, h0032]
    · linarith only [h0065, h0023, h0034, h0085]
    · linarith only [h0065, h0023, h0034, h0085]
    · norm_num
  exact ⟨h0074, h0075, h0077, h0078, h0080, h0081, h0083, h0085, h0086⟩

private theorem cut_122300122_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 500)
    (h0031 : Y 7 ≤ 1500)
    (h0033 : X 8 ≤ 700)
    (h0034 : 1000 ≤ Y 8)
    (h0036 : 800 ≤ X 9)
    (h0039 : Y 9 ≤ 1500)
    (h0044 : 1300 ≤ X 11)
    (h0047 : Y 11 ≤ 1500)
    (h0050 : 1424 ≤ Y 9)
    (h0055 : X 9 ≤ 901)
    (h0065 : 935 ≤ Y 5)
    (h0072 : 1234 ≤ Y 7)
    (h0083 : 1423 ≤ Y 11)
    (h0085 : Y 8 ≤ 1077)
    (h0086 : 565 < (X 8 - X 5))
    : X 5 ≤ 135 ∧ 565 ≤ X 8 ∧ X 8 ≤ 602 ∧ 864 ≤ X 9 ∧ X 7 ≤ 303 ∧ 1433 ≤ Y 7 ∧ 144 ≤ X 7 ∧ 1441 ≤ X 11 := by
  have h0087 : X 5 ≤ 135 := by
    linarith only [h0086, h0033]
  have h0088 : 565 ≤ X 8 := by
    linarith only [h0086, h0020]
  have h0089 : 299 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 500) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0085, h0050, h0039]
    · linarith only [h0034, h0085, h0050, h0039]
    · norm_num
  have h0090 : X 8 ≤ 602 := by
    linarith only [h0089, h0055]
  have h0091 : 864 ≤ X 9 := by
    linarith only [h0089, h0088]
  have h0092 : 299 < (X 8 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 7)) (b := 500) (dp 7 8 (by decide))
    · linarith only [h0029, h0088]
    · linarith only [h0072, h0031, h0034, h0085]
    · linarith only [h0072, h0031, h0034, h0085]
    · norm_num
  have h0093 : X 7 ≤ 303 := by
    linarith only [h0092, h0090]
  have h0094 : 498 < (Y 7 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 7 - X 5)) (b := 303) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0072]
    · linarith only [h0020, h0087, h0028, h0093]
    · linarith only [h0020, h0087, h0028, h0093]
    · norm_num
  have h0095 : 1433 ≤ Y 7 := by
    linarith only [h0094, h0065]
  have h0096 : 144 < (X 7 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 5)) (b := 565) (dp 5 7 (by decide))
    · linarith only [h0087, h0028]
    · linarith only [h0065, h0023, h0095, h0031]
    · linarith only [h0065, h0023, h0095, h0031]
    · norm_num
  have h0097 : 144 ≤ X 7 := by
    linarith only [h0096, h0020]
  have h0098 : 577 < (X 11 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 9)) (b := 77) (dp 9 11 (by decide))
    · linarith only [h0055, h0044]
    · linarith only [h0050, h0039, h0083, h0047]
    · linarith only [h0050, h0039, h0083, h0047]
    · norm_num
  have h0099 : 1441 ≤ X 11 := by
    linarith only [h0098, h0091]
  exact ⟨h0087, h0088, h0090, h0091, h0093, h0095, h0097, h0099⟩

private theorem cut_122300122_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 500)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 300 ≤ Y 4)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0049 : Y 10 ≤ 1076)
    (h0052 : Y 3 ≤ 76)
    (h0056 : 1099 ≤ X 10)
    (h0058 : X 2 ≤ 901)
    (h0059 : 1099 ≤ X 3)
    (h0061 : X 6 ≤ 388)
    (h0064 : Y 6 ≤ 565)
    (h0065 : 935 ≤ Y 5)
    (h0067 : Y 0 ≤ 130)
    (h0074 : Y 1 ≤ 37)
    (h0075 : 463 ≤ Y 2)
    (h0077 : X 1 ≤ 602)
    (h0078 : 846 ≤ X 2)
    (h0080 : X 0 ≤ 34)
    (h0081 : 568 ≤ X 1)
    (h0085 : Y 8 ≤ 1077)
    (h0087 : X 5 ≤ 135)
    (h0088 : 565 ≤ X 8)
    (h0090 : X 8 ≤ 602)
    (h0093 : X 7 ≤ 303)
    (h0095 : 1433 ≤ Y 7)
    (h0097 : 144 ≤ X 7)
    : 656658 ≤ 1136 * (X 1 - X 0) + (-93 : ℝ) * (Y 1 - Y 0) ∧ 652258 ≤ 654 * (X 6 - X 0) + 935 * (Y 6 - Y 0) ∧ 634252 ≤ 577 * (X 2 - X 1) + 926 * (Y 2 - Y 1) ∧ 655955 ≤ (-482 : ℝ) * (X 6 - X 1) + 1028 * (Y 6 - Y 1) ∧ 603592 ≤ 552 * (X 3 - X 2) + (-887 : ℝ) * (Y 3 - Y 2) ∧ 593546 ≤ 1053 * (X 4 - X 2) + (-163 : ℝ) * (Y 4 - Y 2) ∧ 615258 ≤ (-1059 : ℝ) * (X 6 - X 2) + 102 * (Y 6 - Y 2) ∧ 716592 ≤ 552 * (X 10 - X 2) + 1113 * (Y 10 - Y 2) ∧ 492100 ≤ 501 * (X 4 - X 3) + 724 * (Y 4 - Y 3) ∧ 589020 ≤ 553 * (X 6 - X 5) + (-870 : ℝ) * (Y 6 - Y 5) ∧ 587372 ≤ 312 * (X 7 - X 5) + 998 * (Y 7 - Y 5) ∧ 598860 ≤ 1032 * (X 8 - X 5) + 142 * (Y 8 - Y 5) ∧ 644449 ≤ 479 * (X 8 - X 6) + 1012 * (Y 8 - Y 6) := by
  have h0100 : 656658 ≤ 1136 * (X 1 - X 0) + (-93 : ℝ) * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 534) (b := 602) (c := (-130 : ℝ)) (d := 37)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0080, h0002, h0067, h0081, h0077, h0006, h0074])
      (by linarith only [h0000, h0080, h0002, h0067, h0081, h0077, h0006, h0074])
      (by linarith only [h0000, h0080, h0002, h0067, h0081, h0077, h0006, h0074])
      (by linarith only [h0000, h0080, h0002, h0067, h0081, h0077, h0006, h0074])
    linarith only [step]
  have h0105 : 652258 ≤ 654 * (X 6 - X 0) + 935 * (Y 6 - Y 0) := by
    have step := scaled_secant (a := 266) (b := 388) (c := 370) (d := 565)
      (dp 0 6 (by decide))
      (by linarith only [h0000, h0080, h0002, h0067, h0024, h0061, h0026, h0064])
      (by linarith only [h0000, h0080, h0002, h0067, h0024, h0061, h0026, h0064])
      (by linarith only [h0000, h0080, h0002, h0067, h0024, h0061, h0026, h0064])
      (by linarith only [h0000, h0080, h0002, h0067, h0024, h0061, h0026, h0064])
    linarith only [step]
  have h0111 : 634252 ≤ 577 * (X 2 - X 1) + 926 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 244) (b := 333) (c := 426) (d := 500)
      (dp 1 2 (by decide))
      (by linarith only [h0081, h0077, h0006, h0074, h0078, h0058, h0075, h0011])
      (by linarith only [h0081, h0077, h0006, h0074, h0078, h0058, h0075, h0011])
      (by linarith only [h0081, h0077, h0006, h0074, h0078, h0058, h0075, h0011])
      (by linarith only [h0081, h0077, h0006, h0074, h0078, h0058, h0075, h0011])
    linarith only [step]
  have h0115 : 655955 ≤ (-482 : ℝ) * (X 6 - X 1) + 1028 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-180 : ℝ)) (c := 463) (d := 565)
      (dp 1 6 (by decide))
      (by linarith only [h0081, h0077, h0006, h0074, h0024, h0061, h0026, h0064])
      (by linarith only [h0081, h0077, h0006, h0074, h0024, h0061, h0026, h0064])
      (by linarith only [h0081, h0077, h0006, h0074, h0024, h0061, h0026, h0064])
      (by linarith only [h0081, h0077, h0006, h0074, h0024, h0061, h0026, h0064])
    linarith only [step]
  have h0121 : 603592 ≤ 552 * (X 3 - X 2) + (-887 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 198) (b := 354) (c := (-500 : ℝ)) (d := (-387 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0078, h0058, h0075, h0011, h0059, h0013, h0014, h0052])
      (by linarith only [h0078, h0058, h0075, h0011, h0059, h0013, h0014, h0052])
      (by linarith only [h0078, h0058, h0075, h0011, h0059, h0013, h0014, h0052])
      (by linarith only [h0078, h0058, h0075, h0011, h0059, h0013, h0014, h0052])
    linarith only [step]
  have h0122 : 593546 ≤ 1053 * (X 4 - X 2) + (-163 : ℝ) * (Y 4 - Y 2) := by
    have step := scaled_secant (a := 399) (b := 654) (c := (-200 : ℝ)) (d := 37)
      (dp 2 4 (by decide))
      (by linarith only [h0078, h0058, h0075, h0011, h0016, h0017, h0018, h0019])
      (by linarith only [h0078, h0058, h0075, h0011, h0016, h0017, h0018, h0019])
      (by linarith only [h0078, h0058, h0075, h0011, h0016, h0017, h0018, h0019])
      (by linarith only [h0078, h0058, h0075, h0011, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0124 : 615258 ≤ (-1059 : ℝ) * (X 6 - X 2) + 102 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := (-601 : ℝ)) (b := (-458 : ℝ)) (c := 0) (d := 102)
      (dp 2 6 (by decide))
      (by linarith only [h0078, h0058, h0075, h0011, h0024, h0061, h0026, h0064])
      (by linarith only [h0078, h0058, h0075, h0011, h0024, h0061, h0026, h0064])
      (by linarith only [h0078, h0058, h0075, h0011, h0024, h0061, h0026, h0064])
      (by linarith only [h0078, h0058, h0075, h0011, h0024, h0061, h0026, h0064])
    linarith only [step]
  have h0128 : 716592 ≤ 552 * (X 10 - X 2) + 1113 * (Y 10 - Y 2) := by
    have step := scaled_secant (a := 198) (b := 354) (c := 500) (d := 613)
      (dp 2 10 (by decide))
      (by linarith only [h0078, h0058, h0075, h0011, h0056, h0041, h0042, h0049])
      (by linarith only [h0078, h0058, h0075, h0011, h0056, h0041, h0042, h0049])
      (by linarith only [h0078, h0058, h0075, h0011, h0056, h0041, h0042, h0049])
      (by linarith only [h0078, h0058, h0075, h0011, h0056, h0041, h0042, h0049])
    linarith only [step]
  have h0130 : 492100 ≤ 501 * (X 4 - X 3) + 724 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 401) (c := 224) (d := 500)
      (dp 3 4 (by decide))
      (by linarith only [h0059, h0013, h0014, h0052, h0016, h0017, h0018, h0019])
      (by linarith only [h0059, h0013, h0014, h0052, h0016, h0017, h0018, h0019])
      (by linarith only [h0059, h0013, h0014, h0052, h0016, h0017, h0018, h0019])
      (by linarith only [h0059, h0013, h0014, h0052, h0016, h0017, h0018, h0019])
    linarith only [step]
  have h0145 : 589020 ≤ 553 * (X 6 - X 5) + (-870 : ℝ) * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 165) (b := 388) (c := (-500 : ℝ)) (d := (-370 : ℝ))
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0087, h0065, h0023, h0024, h0061, h0026, h0064])
      (by linarith only [h0020, h0087, h0065, h0023, h0024, h0061, h0026, h0064])
      (by linarith only [h0020, h0087, h0065, h0023, h0024, h0061, h0026, h0064])
      (by linarith only [h0020, h0087, h0065, h0023, h0024, h0061, h0026, h0064])
    linarith only [step]
  have h0146 : 587372 ≤ 312 * (X 7 - X 5) + 998 * (Y 7 - Y 5) := by
    have step := scaled_secant (a := 9) (b := 303) (c := 433) (d := 565)
      (dp 5 7 (by decide))
      (by linarith only [h0020, h0087, h0065, h0023, h0097, h0093, h0095, h0031])
      (by linarith only [h0020, h0087, h0065, h0023, h0097, h0093, h0095, h0031])
      (by linarith only [h0020, h0087, h0065, h0023, h0097, h0093, h0095, h0031])
      (by linarith only [h0020, h0087, h0065, h0023, h0097, h0093, h0095, h0031])
    linarith only [step]
  have h0147 : 598860 ≤ 1032 * (X 8 - X 5) + 142 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := 430) (b := 602) (c := 0) (d := 142)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0087, h0065, h0023, h0088, h0090, h0034, h0085])
      (by linarith only [h0020, h0087, h0065, h0023, h0088, h0090, h0034, h0085])
      (by linarith only [h0020, h0087, h0065, h0023, h0088, h0090, h0034, h0085])
      (by linarith only [h0020, h0087, h0065, h0023, h0088, h0090, h0034, h0085])
    linarith only [step]
  have h0152 : 644449 ≤ 479 * (X 8 - X 6) + 1012 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := 177) (b := 302) (c := 435) (d := 577)
      (dp 6 8 (by decide))
      (by linarith only [h0024, h0061, h0026, h0064, h0088, h0090, h0034, h0085])
      (by linarith only [h0024, h0061, h0026, h0064, h0088, h0090, h0034, h0085])
      (by linarith only [h0024, h0061, h0026, h0064, h0088, h0090, h0034, h0085])
      (by linarith only [h0024, h0061, h0026, h0064, h0088, h0090, h0034, h0085])
    linarith only [step]
  exact ⟨h0100, h0105, h0111, h0115, h0121, h0122, h0124, h0128, h0130, h0145, h0146, h0147, h0152⟩

private theorem cut_122300122_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 500)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0024 : 300 ≤ X 6)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0049 : Y 10 ≤ 1076)
    (h0050 : 1424 ≤ Y 9)
    (h0055 : X 9 ≤ 901)
    (h0056 : 1099 ≤ X 10)
    (h0058 : X 2 ≤ 901)
    (h0077 : X 1 ≤ 602)
    (h0083 : 1423 ≤ Y 11)
    (h0085 : Y 8 ≤ 1077)
    (h0088 : 565 ≤ X 8)
    (h0090 : X 8 ≤ 602)
    (h0091 : 864 ≤ X 9)
    (h0093 : X 7 ≤ 303)
    (h0095 : 1433 ≤ Y 7)
    (h0097 : 144 ≤ X 7)
    (h0099 : 1441 ≤ X 11)
    (h0100 : 656658 ≤ 1136 * (X 1 - X 0) + (-93 : ℝ) * (Y 1 - Y 0))
    (h0105 : 652258 ≤ 654 * (X 6 - X 0) + 935 * (Y 6 - Y 0))
    (h0111 : 634252 ≤ 577 * (X 2 - X 1) + 926 * (Y 2 - Y 1))
    (h0115 : 655955 ≤ (-482 : ℝ) * (X 6 - X 1) + 1028 * (Y 6 - Y 1))
    (h0121 : 603592 ≤ 552 * (X 3 - X 2) + (-887 : ℝ) * (Y 3 - Y 2))
    (h0122 : 593546 ≤ 1053 * (X 4 - X 2) + (-163 : ℝ) * (Y 4 - Y 2))
    (h0124 : 615258 ≤ (-1059 : ℝ) * (X 6 - X 2) + 102 * (Y 6 - Y 2))
    (h0130 : 492100 ≤ 501 * (X 4 - X 3) + 724 * (Y 4 - Y 3))
    (h0145 : 589020 ≤ 553 * (X 6 - X 5) + (-870 : ℝ) * (Y 6 - Y 5))
    (h0146 : 587372 ≤ 312 * (X 7 - X 5) + 998 * (Y 7 - Y 5))
    (h0147 : 598860 ≤ 1032 * (X 8 - X 5) + 142 * (Y 8 - Y 5))
    (h0152 : 644449 ≤ 479 * (X 8 - X 6) + 1012 * (Y 8 - Y 6))
    : 637996 ≤ 720 * (X 8 - X 7) + (-856 : ℝ) * (Y 8 - Y 7) ∧ 601532 ≤ 598 * (X 9 - X 8) + 847 * (Y 9 - Y 8) ∧ 580528 ≤ 534 * (X 10 - X 9) + (-848 : ℝ) * (Y 10 - Y 9) ∧ 610141 ≤ 642 * (X 11 - X 10) + 847 * (Y 11 - Y 10) ∧ X 0 ≤ 25 ∧ Y 0 ≤ 30 ∧ 575 ≤ X 1 ∧ Y 1 ≤ 10 ∧ 879 ≤ X 2 ∧ 488 ≤ Y 2 ∧ 1169 ≤ X 3 ∧ Y 3 ≤ 19 ∧ 1442 ≤ X 4 := by
  have h0156 : 637996 ≤ 720 * (X 8 - X 7) + (-856 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 262) (b := 458) (c := (-500 : ℝ)) (d := (-356 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0097, h0093, h0095, h0031, h0088, h0090, h0034, h0085])
      (by linarith only [h0097, h0093, h0095, h0031, h0088, h0090, h0034, h0085])
      (by linarith only [h0097, h0093, h0095, h0031, h0088, h0090, h0034, h0085])
      (by linarith only [h0097, h0093, h0095, h0031, h0088, h0090, h0034, h0085])
    linarith only [step]
  have h0160 : 601532 ≤ 598 * (X 9 - X 8) + 847 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 262) (b := 336) (c := 347) (d := 500)
      (dp 8 9 (by decide))
      (by linarith only [h0088, h0090, h0034, h0085, h0091, h0055, h0050, h0039])
      (by linarith only [h0088, h0090, h0034, h0085, h0091, h0055, h0050, h0039])
      (by linarith only [h0088, h0090, h0034, h0085, h0091, h0055, h0050, h0039])
      (by linarith only [h0088, h0090, h0034, h0085, h0091, h0055, h0050, h0039])
    linarith only [step]
  have h0163 : 580528 ≤ 534 * (X 10 - X 9) + (-848 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 198) (b := 336) (c := (-500 : ℝ)) (d := (-348 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0091, h0055, h0050, h0039, h0056, h0041, h0042, h0049])
      (by linarith only [h0091, h0055, h0050, h0039, h0056, h0041, h0042, h0049])
      (by linarith only [h0091, h0055, h0050, h0039, h0056, h0041, h0042, h0049])
      (by linarith only [h0091, h0055, h0050, h0039, h0056, h0041, h0042, h0049])
    linarith only [step]
  have h0165 : 610141 ≤ 642 * (X 11 - X 10) + 847 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 241) (b := 401) (c := 347) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0056, h0041, h0042, h0049, h0099, h0045, h0083, h0047])
      (by linarith only [h0056, h0041, h0042, h0049, h0099, h0045, h0083, h0047])
      (by linarith only [h0056, h0041, h0042, h0049, h0099, h0045, h0083, h0047])
      (by linarith only [h0056, h0041, h0042, h0049, h0099, h0045, h0083, h0047])
    linarith only [step]
  have h0166 : X 0 ≤ 25 := by
    linarith only [h0077, h0006, h0020, h0055, h0039, h0100, h0105, h0115, h0145, h0147, h0152, h0160]
  have h0167 : Y 0 ≤ 30 := by
    linarith only [h0000, h0077, h0006, h0020, h0055, h0039, h0105, h0115, h0145, h0147, h0152, h0160]
  have h0168 : 575 ≤ X 1 := by
    linarith only [h0000, h0006, h0020, h0031, h0055, h0039, h0100, h0105, h0115, h0145, h0146, h0152, h0156, h0160]
  have h0169 : Y 1 ≤ 10 := by
    linarith only [h0058, h0011, h0020, h0024, h0031, h0055, h0039, h0111, h0115, h0145, h0146, h0152, h0156, h0160]
  have h0170 : 879 ≤ X 2 := by
    linarith only [h0000, h0006, h0020, h0024, h0031, h0055, h0039, h0100, h0105, h0111, h0124, h0145, h0146, h0152, h0156, h0160]
  have h0171 : 488 ≤ Y 2 := by
    linarith only [h0000, h0006, h0013, h0014, h0020, h0031, h0055, h0039, h0100, h0105, h0111, h0115, h0121, h0145, h0146, h0152, h0156, h0160]
  have h0172 : 1169 ≤ X 3 := by
    linarith only [h0011, h0014, h0020, h0024, h0031, h0055, h0039, h0121, h0124, h0145, h0146, h0152, h0156, h0160]
  have h0173 : Y 3 ≤ 19 := by
    linarith only [h0011, h0013, h0020, h0024, h0031, h0055, h0039, h0121, h0124, h0145, h0146, h0152, h0156, h0160]
  have h0174 : 1442 ≤ X 4 := by
    linarith only [h0011, h0014, h0020, h0024, h0031, h0055, h0039, h0121, h0122, h0124, h0130, h0145, h0146, h0152, h0156, h0160]
  exact ⟨h0156, h0160, h0163, h0165, h0166, h0167, h0168, h0169, h0170, h0171, h0172, h0173, h0174⟩

private theorem cut_122300122_07 (X Y : Fin 12 → ℝ)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 500)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0020 : 0 ≤ X 5)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0055 : X 9 ≤ 901)
    (h0077 : X 1 ≤ 602)
    (h0090 : X 8 ≤ 602)
    (h0111 : 634252 ≤ 577 * (X 2 - X 1) + 926 * (Y 2 - Y 1))
    (h0115 : 655955 ≤ (-482 : ℝ) * (X 6 - X 1) + 1028 * (Y 6 - Y 1))
    (h0121 : 603592 ≤ 552 * (X 3 - X 2) + (-887 : ℝ) * (Y 3 - Y 2))
    (h0124 : 615258 ≤ (-1059 : ℝ) * (X 6 - X 2) + 102 * (Y 6 - Y 2))
    (h0128 : 716592 ≤ 552 * (X 10 - X 2) + 1113 * (Y 10 - Y 2))
    (h0130 : 492100 ≤ 501 * (X 4 - X 3) + 724 * (Y 4 - Y 3))
    (h0145 : 589020 ≤ 553 * (X 6 - X 5) + (-870 : ℝ) * (Y 6 - Y 5))
    (h0146 : 587372 ≤ 312 * (X 7 - X 5) + 998 * (Y 7 - Y 5))
    (h0147 : 598860 ≤ 1032 * (X 8 - X 5) + 142 * (Y 8 - Y 5))
    (h0152 : 644449 ≤ 479 * (X 8 - X 6) + 1012 * (Y 8 - Y 6))
    (h0156 : 637996 ≤ 720 * (X 8 - X 7) + (-856 : ℝ) * (Y 8 - Y 7))
    (h0160 : 601532 ≤ 598 * (X 9 - X 8) + 847 * (Y 9 - Y 8))
    (h0163 : 580528 ≤ 534 * (X 10 - X 9) + (-848 : ℝ) * (Y 10 - Y 9))
    (h0165 : 610141 ≤ 642 * (X 11 - X 10) + 847 * (Y 11 - Y 10))
    : 451 ≤ Y 4 ∧ X 5 ≤ 23 ∧ 979 ≤ Y 5 ∧ X 6 ≤ 318 ∧ Y 6 ≤ 512 ∧ 218 ≤ X 7 ∧ 1480 ≤ Y 7 ∧ 574 ≤ X 8 ∧ Y 8 ≤ 1021 ∧ 883 ≤ X 9 ∧ 1492 ≤ Y 9 ∧ 1177 ≤ X 10 ∧ Y 10 ≤ 1012 := by
  have h0175 : 451 ≤ Y 4 := by
    linarith only [h0011, h0014, h0017, h0020, h0024, h0031, h0055, h0039, h0121, h0124, h0130, h0145, h0146, h0152, h0156, h0160]
  have h0176 : X 5 ≤ 23 := by
    linarith only [h0077, h0006, h0090, h0055, h0039, h0115, h0145, h0147, h0152, h0160]
  have h0177 : 979 ≤ Y 5 := by
    linarith only [h0077, h0006, h0020, h0055, h0039, h0115, h0145, h0147, h0152, h0160]
  have h0178 : X 6 ≤ 318 := by
    linarith only [h0077, h0006, h0020, h0055, h0039, h0115, h0145, h0147, h0152, h0160]
  have h0179 : Y 6 ≤ 512 := by
    linarith only [h0020, h0024, h0031, h0055, h0039, h0145, h0146, h0152, h0156, h0160]
  have h0180 : 218 ≤ X 7 := by
    linarith only [h0077, h0006, h0020, h0031, h0055, h0039, h0115, h0145, h0146, h0147, h0152, h0160]
  have h0181 : 1480 ≤ Y 7 := by
    linarith only [h0077, h0006, h0020, h0090, h0034, h0115, h0145, h0146, h0152, h0156]
  have h0182 : 574 ≤ X 8 := by
    linarith only [h0077, h0006, h0020, h0055, h0039, h0115, h0145, h0147, h0152, h0160]
  have h0183 : Y 8 ≤ 1021 := by
    linarith only [h0077, h0006, h0020, h0055, h0039, h0115, h0145, h0147, h0152, h0160]
  have h0184 : 883 ≤ X 9 := by
    linarith only [h0020, h0024, h0026, h0039, h0145, h0147, h0152, h0160]
  have h0185 : 1492 ≤ Y 9 := by
    linarith only [h0020, h0024, h0026, h0041, h0042, h0145, h0147, h0152, h0160, h0163]
  have h0186 : 1177 ≤ X 10 := by
    linarith only [h0006, h0013, h0014, h0020, h0024, h0039, h0042, h0111, h0115, h0121, h0128, h0145, h0147, h0152, h0160, h0163]
  have h0187 : Y 10 ≤ 1012 := by
    linarith only [h0020, h0024, h0026, h0039, h0045, h0047, h0145, h0147, h0152, h0160, h0163, h0165]
  exact ⟨h0175, h0176, h0177, h0178, h0179, h0180, h0181, h0182, h0183, h0184, h0185, h0186, h0187⟩

private theorem cut_122300122_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0006 : 0 ≤ Y 1)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0031 : Y 7 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0077 : X 1 ≤ 602)
    (h0111 : 634252 ≤ 577 * (X 2 - X 1) + 926 * (Y 2 - Y 1))
    (h0115 : 655955 ≤ (-482 : ℝ) * (X 6 - X 1) + 1028 * (Y 6 - Y 1))
    (h0121 : 603592 ≤ 552 * (X 3 - X 2) + (-887 : ℝ) * (Y 3 - Y 2))
    (h0128 : 716592 ≤ 552 * (X 10 - X 2) + 1113 * (Y 10 - Y 2))
    (h0145 : 589020 ≤ 553 * (X 6 - X 5) + (-870 : ℝ) * (Y 6 - Y 5))
    (h0147 : 598860 ≤ 1032 * (X 8 - X 5) + 142 * (Y 8 - Y 5))
    (h0152 : 644449 ≤ 479 * (X 8 - X 6) + 1012 * (Y 8 - Y 6))
    (h0160 : 601532 ≤ 598 * (X 9 - X 8) + 847 * (Y 9 - Y 8))
    (h0163 : 580528 ≤ 534 * (X 10 - X 9) + (-848 : ℝ) * (Y 10 - Y 9))
    (h0165 : 610141 ≤ 642 * (X 11 - X 10) + 847 * (Y 11 - Y 10))
    (h0166 : X 0 ≤ 25)
    (h0167 : Y 0 ≤ 30)
    (h0168 : 575 ≤ X 1)
    (h0169 : Y 1 ≤ 10)
    (h0172 : 1169 ≤ X 3)
    (h0173 : Y 3 ≤ 19)
    (h0174 : 1442 ≤ X 4)
    (h0175 : 451 ≤ Y 4)
    (h0176 : X 5 ≤ 23)
    (h0177 : 979 ≤ Y 5)
    (h0180 : 218 ≤ X 7)
    (h0181 : 1480 ≤ Y 7)
    (h0186 : 1177 ≤ X 10)
    (h0187 : Y 10 ≤ 1012)
    : 1467 ≤ X 11 ∧ 261 ≤ X 7 ∧ 480 ≤ Y 4 ∧ 1468 ≤ X 4 ∧ X 0 ≤ 20 ∧ 582 ≤ X 1 ∧ 1485 ≤ Y 11 := by
  have h0188 : 1467 ≤ X 11 := by
    linarith only [h0006, h0013, h0014, h0020, h0024, h0039, h0042, h0047, h0111, h0115, h0121, h0128, h0145, h0147, h0152, h0160, h0163, h0165]
  have h0189 : 1475 ≤ Y 11 := by
    linarith only [h0006, h0013, h0014, h0020, h0024, h0039, h0042, h0045, h0111, h0115, h0121, h0128, h0145, h0147, h0152, h0160, h0163, h0165]
  have h0190 : 261 < (X 7 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 5)) (b := 521) (dp 5 7 (by decide))
    · linarith only [h0176, h0180]
    · linarith only [h0177, h0023, h0181, h0031]
    · linarith only [h0177, h0023, h0181, h0031]
    · norm_num
  have h0191 : 261 ≤ X 7 := by
    linarith only [h0190, h0020]
  have h0192 : 480 < (Y 4 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 4 - X 3)) (b := 331) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0173, h0175]
    · linarith only [h0172, h0013, h0174, h0017]
    · linarith only [h0172, h0013, h0174, h0017]
    · norm_num
  have h0193 : 480 ≤ Y 4 := by
    linarith only [h0192, h0014]
  have h0194 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0174]
    · linarith only [h0014, h0173, h0193, h0019]
    · linarith only [h0014, h0173, h0193, h0019]
    · norm_num
  have h0195 : 1468 ≤ X 4 := by
    linarith only [h0194, h0172]
  have h0196 : 582 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 30) (dp 0 1 (by decide))
    · linarith only [h0166, h0168]
    · linarith only [h0002, h0167, h0006, h0169]
    · linarith only [h0002, h0167, h0006, h0169]
    · norm_num
  have h0197 : X 0 ≤ 20 := by
    linarith only [h0196, h0077]
  have h0198 : 582 ≤ X 1 := by
    linarith only [h0196, h0000]
  have h0199 : 485 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 323) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0187, h0189]
    · linarith only [h0186, h0041, h0188, h0045]
    · linarith only [h0186, h0041, h0188, h0045]
    · norm_num
  have h0200 : 1485 ≤ Y 11 := by
    linarith only [h0199, h0042]
  exact ⟨h0188, h0191, h0193, h0195, h0197, h0198, h0200⟩

private theorem cut_122300122_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0011 : Y 2 ≤ 500)
    (h0014 : 0 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0047 : Y 11 ≤ 1500)
    (h0058 : X 2 ≤ 901)
    (h0090 : X 8 ≤ 602)
    (h0093 : X 7 ≤ 303)
    (h0171 : 488 ≤ Y 2)
    (h0172 : 1169 ≤ X 3)
    (h0173 : Y 3 ≤ 19)
    (h0176 : X 5 ≤ 23)
    (h0177 : 979 ≤ Y 5)
    (h0178 : X 6 ≤ 318)
    (h0179 : Y 6 ≤ 512)
    (h0181 : 1480 ≤ Y 7)
    (h0182 : 574 ≤ X 8)
    (h0183 : Y 8 ≤ 1021)
    (h0186 : 1177 ≤ X 10)
    (h0187 : Y 10 ≤ 1012)
    (h0188 : 1467 ≤ X 11)
    (h0191 : 261 ≤ X 7)
    (h0200 : 1485 ≤ Y 11)
    : 1476 ≤ X 11 ∧ 988 ≤ Y 5 ∧ 279 ≤ X 7 ∧ Y 8 ≤ 1015 ∧ 1485 ≤ Y 7 ∧ X 5 ≤ 20 ∧ 582 ≤ X 8 ∧ 299 < (X 3 - X 2) := by
  have h0201 : 299 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 500) (dp 10 11 (by decide))
    · linarith only [h0041, h0188]
    · linarith only [h0042, h0187, h0200, h0047]
    · linarith only [h0042, h0187, h0200, h0047]
    · norm_num
  have h0202 : 1476 ≤ X 11 := by
    linarith only [h0201, h0186]
  have h0203 : 488 < (Y 5 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 5 - X 6)) (b := 318) (by simpa only [add_comm] using dp 6 5 (by decide : (6 : Fin 12) ≠ 5))
    · linarith only [h0179, h0177]
    · linarith only [h0024, h0178, h0020, h0176]
    · linarith only [h0024, h0178, h0020, h0176]
    · norm_num
  have h0204 : 988 ≤ Y 5 := by
    linarith only [h0203, h0026]
  have h0205 : 279 < (X 7 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 5)) (b := 512) (dp 5 7 (by decide))
    · linarith only [h0176, h0191]
    · linarith only [h0204, h0023, h0181, h0031]
    · linarith only [h0204, h0023, h0181, h0031]
    · norm_num
  have h0206 : 279 ≤ X 7 := by
    linarith only [h0205, h0020]
  have h0207 : 485 < (Y 7 - Y 8) := by
    apply directed_gap (s := 100) (v := (X 7 - X 8)) (b := 323) (by simpa only [add_comm] using dp 8 7 (by decide : (8 : Fin 12) ≠ 7))
    · linarith only [h0183, h0181]
    · linarith only [h0182, h0090, h0206, h0093]
    · linarith only [h0182, h0090, h0206, h0093]
    · norm_num
  have h0208 : Y 8 ≤ 1015 := by
    linarith only [h0207, h0031]
  have h0209 : 1485 ≤ Y 7 := by
    linarith only [h0207, h0034]
  have h0210 : 582 < (X 8 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 5)) (b := 27) (dp 5 8 (by decide))
    · linarith only [h0176, h0182]
    · linarith only [h0204, h0023, h0034, h0208]
    · linarith only [h0204, h0023, h0034, h0208]
    · norm_num
  have h0211 : X 5 ≤ 20 := by
    linarith only [h0210, h0090]
  have h0212 : 582 ≤ X 8 := by
    linarith only [h0210, h0020]
  have h0213 : 299 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 500) (dp 2 3 (by decide))
    · linarith only [h0058, h0172]
    · linarith only [h0171, h0011, h0014, h0173]
    · linarith only [h0171, h0011, h0014, h0173]
    · norm_num
  exact ⟨h0202, h0204, h0206, h0208, h0209, h0211, h0212, h0213⟩

private theorem cut_122300122_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0055 : X 9 ≤ 901)
    (h0167 : Y 0 ≤ 30)
    (h0170 : 879 ≤ X 2)
    (h0173 : Y 3 ≤ 19)
    (h0178 : X 6 ≤ 318)
    (h0179 : Y 6 ≤ 512)
    (h0184 : 883 ≤ X 9)
    (h0185 : 1492 ≤ Y 9)
    (h0186 : 1177 ≤ X 10)
    (h0187 : Y 10 ≤ 1012)
    (h0193 : 480 ≤ Y 4)
    (h0195 : 1468 ≤ X 4)
    (h0197 : X 0 ≤ 20)
    (h0200 : 1485 ≤ Y 11)
    (h0202 : 1476 ≤ X 11)
    (h0213 : 299 < (X 3 - X 2))
    : 1178 ≤ X 3 ∧ Y 3 ≤ 14 ∧ 486 ≤ Y 4 ∧ 1477 ≤ X 4 ∧ Y 0 ≤ 24 ∧ 1182 ≤ X 10 ∧ 1481 ≤ X 11 ∧ 488 < (Y 11 - Y 10) := by
  have h0214 : 1178 ≤ X 3 := by
    linarith only [h0213, h0170]
  have h0215 : 486 < (Y 4 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 4 - X 3)) (b := 322) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0173, h0193]
    · linarith only [h0214, h0013, h0195, h0017]
    · linarith only [h0214, h0013, h0195, h0017]
    · norm_num
  have h0216 : Y 3 ≤ 14 := by
    linarith only [h0215, h0019]
  have h0217 : 486 ≤ Y 4 := by
    linarith only [h0215, h0014]
  have h0218 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0195]
    · linarith only [h0014, h0216, h0217, h0019]
    · linarith only [h0014, h0216, h0217, h0019]
    · norm_num
  have h0219 : 1477 ≤ X 4 := by
    linarith only [h0218, h0214]
  have h0220 : 488 < (Y 6 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 6 - X 0)) (b := 318) (by simpa only [add_comm] using dp 0 6 (by decide : (0 : Fin 12) ≠ 6))
    · linarith only [h0167, h0026]
    · linarith only [h0000, h0197, h0024, h0178]
    · linarith only [h0000, h0197, h0024, h0178]
    · norm_num
  have h0221 : Y 0 ≤ 24 := by
    linarith only [h0220, h0179]
  have h0222 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0055, h0186]
    · linarith only [h0185, h0039, h0042, h0187]
    · linarith only [h0185, h0039, h0042, h0187]
    · norm_num
  have h0223 : 1182 ≤ X 10 := by
    linarith only [h0222, h0184]
  have h0224 : 299 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 500) (dp 10 11 (by decide))
    · linarith only [h0041, h0202]
    · linarith only [h0042, h0187, h0200, h0047]
    · linarith only [h0042, h0187, h0200, h0047]
    · norm_num
  have h0225 : 1481 ≤ X 11 := by
    linarith only [h0224, h0223]
  have h0226 : 488 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 318) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0187, h0200]
    · linarith only [h0223, h0041, h0225, h0045]
    · linarith only [h0223, h0041, h0225, h0045]
    · norm_num
  exact ⟨h0214, h0216, h0217, h0219, h0221, h0223, h0225, h0226⟩

private theorem cut_122300122_11 (X Y : Fin 12 → ℝ)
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
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0055 : X 9 ≤ 901)
    (h0058 : X 2 ≤ 901)
    (h0077 : X 1 ≤ 602)
    (h0090 : X 8 ≤ 602)
    (h0169 : Y 1 ≤ 10)
    (h0170 : 879 ≤ X 2)
    (h0171 : 488 ≤ Y 2)
    (h0178 : X 6 ≤ 318)
    (h0179 : Y 6 ≤ 512)
    (h0184 : 883 ≤ X 9)
    (h0185 : 1492 ≤ Y 9)
    (h0187 : Y 10 ≤ 1012)
    (h0197 : X 0 ≤ 20)
    (h0198 : 582 ≤ X 1)
    (h0208 : Y 8 ≤ 1015)
    (h0212 : 582 ≤ X 8)
    (h0214 : 1178 ≤ X 3)
    (h0216 : Y 3 ≤ 14)
    (h0217 : 486 ≤ Y 4)
    (h0219 : 1477 ≤ X 4)
    (h0221 : Y 0 ≤ 24)
    (h0223 : 1182 ≤ X 10)
    (h0226 : 488 < (Y 11 - Y 10))
    : 1488 ≤ Y 11 ∧ Y 8 ≤ 1012 ∧ 672752 ≤ 598 * (X 6 - X 0) + 988 * (Y 6 - Y 0) ∧ 668320 ≤ 599 * (X 2 - X 1) + 978 * (Y 2 - Y 1) ∧ 670608 ≤ (-566 : ℝ) * (X 6 - X 1) + 1002 * (Y 6 - Y 1) ∧ 666040 ≤ 598 * (X 3 - X 2) + (-974 : ℝ) * (Y 3 - Y 2) ∧ 691358 ≤ 599 * (X 10 - X 2) + 1024 * (Y 10 - Y 2) ∧ 664363 ≤ 596 * (X 4 - X 3) + 972 * (Y 4 - Y 3) := by
  have h0227 : 1488 ≤ Y 11 := by
    linarith only [h0226, h0042]
  have h0228 : 488 < (Y 9 - Y 8) := by
    apply directed_gap (s := 100) (v := (X 9 - X 8)) (b := 319) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0208, h0185]
    · linarith only [h0212, h0090, h0184, h0055]
    · linarith only [h0212, h0090, h0184, h0055]
    · norm_num
  have h0229 : Y 8 ≤ 1012 := by
    linarith only [h0228, h0039]
  have h0230 : 582 < (X 2 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 6)) (b := 24) (dp 6 2 (by decide))
    · linarith only [h0178, h0170]
    · linarith only [h0026, h0179, h0171, h0011]
    · linarith only [h0026, h0179, h0171, h0011]
    · norm_num
  have h0231 : 882 ≤ X 2 := by
    linarith only [h0230, h0024]
  have h0232 : 299 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 500) (dp 2 3 (by decide))
    · linarith only [h0058, h0214]
    · linarith only [h0171, h0011, h0014, h0216]
    · linarith only [h0171, h0011, h0014, h0216]
    · norm_num
  have h0233 : 1181 ≤ X 3 := by
    linarith only [h0232, h0231]
  have h0239 : 672752 ≤ 598 * (X 6 - X 0) + 988 * (Y 6 - Y 0) := by
    have step := scaled_secant (a := 280) (b := 318) (c := 476) (d := 512)
      (dp 0 6 (by decide))
      (by linarith only [h0000, h0197, h0002, h0221, h0024, h0178, h0026, h0179])
      (by linarith only [h0000, h0197, h0002, h0221, h0024, h0178, h0026, h0179])
      (by linarith only [h0000, h0197, h0002, h0221, h0024, h0178, h0026, h0179])
      (by linarith only [h0000, h0197, h0002, h0221, h0024, h0178, h0026, h0179])
    linarith only [step]
  have h0245 : 668320 ≤ 599 * (X 2 - X 1) + 978 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 280) (b := 319) (c := 478) (d := 500)
      (dp 1 2 (by decide))
      (by linarith only [h0198, h0077, h0006, h0169, h0231, h0058, h0171, h0011])
      (by linarith only [h0198, h0077, h0006, h0169, h0231, h0058, h0171, h0011])
      (by linarith only [h0198, h0077, h0006, h0169, h0231, h0058, h0171, h0011])
      (by linarith only [h0198, h0077, h0006, h0169, h0231, h0058, h0171, h0011])
    linarith only [step]
  have h0249 : 670608 ≤ (-566 : ℝ) * (X 6 - X 1) + 1002 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-264 : ℝ)) (c := 490) (d := 512)
      (dp 1 6 (by decide))
      (by linarith only [h0198, h0077, h0006, h0169, h0024, h0178, h0026, h0179])
      (by linarith only [h0198, h0077, h0006, h0169, h0024, h0178, h0026, h0179])
      (by linarith only [h0198, h0077, h0006, h0169, h0024, h0178, h0026, h0179])
      (by linarith only [h0198, h0077, h0006, h0169, h0024, h0178, h0026, h0179])
    linarith only [step]
  have h0255 : 666040 ≤ 598 * (X 3 - X 2) + (-974 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 280) (b := 318) (c := (-500 : ℝ)) (d := (-474 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0231, h0058, h0171, h0011, h0233, h0013, h0014, h0216])
      (by linarith only [h0231, h0058, h0171, h0011, h0233, h0013, h0014, h0216])
      (by linarith only [h0231, h0058, h0171, h0011, h0233, h0013, h0014, h0216])
      (by linarith only [h0231, h0058, h0171, h0011, h0233, h0013, h0014, h0216])
    linarith only [step]
  have h0262 : 691358 ≤ 599 * (X 10 - X 2) + 1024 * (Y 10 - Y 2) := by
    have step := scaled_secant (a := 281) (b := 318) (c := 500) (d := 524)
      (dp 2 10 (by decide))
      (by linarith only [h0231, h0058, h0171, h0011, h0223, h0041, h0042, h0187])
      (by linarith only [h0231, h0058, h0171, h0011, h0223, h0041, h0042, h0187])
      (by linarith only [h0231, h0058, h0171, h0011, h0223, h0041, h0042, h0187])
      (by linarith only [h0231, h0058, h0171, h0011, h0223, h0041, h0042, h0187])
    linarith only [step]
  have h0264 : 664363 ≤ 596 * (X 4 - X 3) + 972 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 277) (b := 319) (c := 472) (d := 500)
      (dp 3 4 (by decide))
      (by linarith only [h0233, h0013, h0014, h0216, h0219, h0017, h0217, h0019])
      (by linarith only [h0233, h0013, h0014, h0216, h0219, h0017, h0217, h0019])
      (by linarith only [h0233, h0013, h0014, h0216, h0219, h0017, h0217, h0019])
      (by linarith only [h0233, h0013, h0014, h0216, h0219, h0017, h0217, h0019])
    linarith only [step]
  exact ⟨h0227, h0229, h0239, h0245, h0249, h0255, h0262, h0264⟩

private theorem cut_122300122_12 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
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
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0055 : X 9 ≤ 901)
    (h0090 : X 8 ≤ 602)
    (h0093 : X 7 ≤ 303)
    (h0178 : X 6 ≤ 318)
    (h0179 : Y 6 ≤ 512)
    (h0184 : 883 ≤ X 9)
    (h0185 : 1492 ≤ Y 9)
    (h0187 : Y 10 ≤ 1012)
    (h0204 : 988 ≤ Y 5)
    (h0206 : 279 ≤ X 7)
    (h0209 : 1485 ≤ Y 7)
    (h0211 : X 5 ≤ 20)
    (h0212 : 582 ≤ X 8)
    (h0217 : 486 ≤ Y 4)
    (h0219 : 1477 ≤ X 4)
    (h0223 : 1182 ≤ X 10)
    (h0225 : 1481 ≤ X 11)
    (h0227 : 1488 ≤ Y 11)
    (h0229 : Y 8 ≤ 1012)
    (h0239 : 672752 ≤ 598 * (X 6 - X 0) + 988 * (Y 6 - Y 0))
    (h0245 : 668320 ≤ 599 * (X 2 - X 1) + 978 * (Y 2 - Y 1))
    (h0249 : 670608 ≤ (-566 : ℝ) * (X 6 - X 1) + 1002 * (Y 6 - Y 1))
    (h0255 : 666040 ≤ 598 * (X 3 - X 2) + (-974 : ℝ) * (Y 3 - Y 2))
    (h0262 : 691358 ≤ 599 * (X 10 - X 2) + 1024 * (Y 10 - Y 2))
    : 691086 ≤ (-595 : ℝ) * (X 10 - X 4) + 1026 * (Y 10 - Y 4) ∧ 667040 ≤ 598 * (X 6 - X 5) + (-976 : ℝ) * (Y 6 - Y 5) ∧ 666797 ≤ 562 * (X 7 - X 5) + 997 * (Y 7 - Y 5) ∧ 669584 ≤ 566 * (X 8 - X 6) + 1000 * (Y 8 - Y 6) ∧ 666617 ≤ 602 * (X 8 - X 7) + (-973 : ℝ) * (Y 8 - Y 7) ∧ 669639 ≤ 600 * (X 9 - X 8) + 980 * (Y 9 - Y 8) ∧ 669077 ≤ 598 * (X 10 - X 9) + (-980 : ℝ) * (Y 10 - Y 9) ∧ 667358 ≤ 599 * (X 11 - X 10) + 976 * (Y 11 - Y 10) ∧ X 0 ≤ 3 ∧ Y 0 ≤ 2 ∧ 598 ≤ X 1 ∧ Y 1 ≤ 1 ∧ 898 ≤ X 2 := by
  have h0277 : 691086 ≤ (-595 : ℝ) * (X 10 - X 4) + 1026 * (Y 10 - Y 4) := by
    have step := scaled_secant (a := (-318 : ℝ)) (b := (-277 : ℝ)) (c := 500) (d := 526)
      (dp 4 10 (by decide))
      (by linarith only [h0219, h0017, h0217, h0019, h0223, h0041, h0042, h0187])
      (by linarith only [h0219, h0017, h0217, h0019, h0223, h0041, h0042, h0187])
      (by linarith only [h0219, h0017, h0217, h0019, h0223, h0041, h0042, h0187])
      (by linarith only [h0219, h0017, h0217, h0019, h0223, h0041, h0042, h0187])
    linarith only [step]
  have h0279 : 667040 ≤ 598 * (X 6 - X 5) + (-976 : ℝ) * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 280) (b := 318) (c := (-500 : ℝ)) (d := (-476 : ℝ))
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0211, h0204, h0023, h0024, h0178, h0026, h0179])
      (by linarith only [h0020, h0211, h0204, h0023, h0024, h0178, h0026, h0179])
      (by linarith only [h0020, h0211, h0204, h0023, h0024, h0178, h0026, h0179])
      (by linarith only [h0020, h0211, h0204, h0023, h0024, h0178, h0026, h0179])
    linarith only [step]
  have h0280 : 666797 ≤ 562 * (X 7 - X 5) + 997 * (Y 7 - Y 5) := by
    have step := scaled_secant (a := 259) (b := 303) (c := 485) (d := 512)
      (dp 5 7 (by decide))
      (by linarith only [h0020, h0211, h0204, h0023, h0206, h0093, h0209, h0031])
      (by linarith only [h0020, h0211, h0204, h0023, h0206, h0093, h0209, h0031])
      (by linarith only [h0020, h0211, h0204, h0023, h0206, h0093, h0209, h0031])
      (by linarith only [h0020, h0211, h0204, h0023, h0206, h0093, h0209, h0031])
    linarith only [step]
  have h0286 : 669584 ≤ 566 * (X 8 - X 6) + 1000 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := 264) (b := 302) (c := 488) (d := 512)
      (dp 6 8 (by decide))
      (by linarith only [h0024, h0178, h0026, h0179, h0212, h0090, h0034, h0229])
      (by linarith only [h0024, h0178, h0026, h0179, h0212, h0090, h0034, h0229])
      (by linarith only [h0024, h0178, h0026, h0179, h0212, h0090, h0034, h0229])
      (by linarith only [h0024, h0178, h0026, h0179, h0212, h0090, h0034, h0229])
    linarith only [step]
  have h0290 : 666617 ≤ 602 * (X 8 - X 7) + (-973 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 279) (b := 323) (c := (-500 : ℝ)) (d := (-473 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0206, h0093, h0209, h0031, h0212, h0090, h0034, h0229])
      (by linarith only [h0206, h0093, h0209, h0031, h0212, h0090, h0034, h0229])
      (by linarith only [h0206, h0093, h0209, h0031, h0212, h0090, h0034, h0229])
      (by linarith only [h0206, h0093, h0209, h0031, h0212, h0090, h0034, h0229])
    linarith only [step]
  have h0294 : 669639 ≤ 600 * (X 9 - X 8) + 980 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 281) (b := 319) (c := 480) (d := 500)
      (dp 8 9 (by decide))
      (by linarith only [h0212, h0090, h0034, h0229, h0184, h0055, h0185, h0039])
      (by linarith only [h0212, h0090, h0034, h0229, h0184, h0055, h0185, h0039])
      (by linarith only [h0212, h0090, h0034, h0229, h0184, h0055, h0185, h0039])
      (by linarith only [h0212, h0090, h0034, h0229, h0184, h0055, h0185, h0039])
    linarith only [step]
  have h0297 : 669077 ≤ 598 * (X 10 - X 9) + (-980 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 281) (b := 317) (c := (-500 : ℝ)) (d := (-480 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0184, h0055, h0185, h0039, h0223, h0041, h0042, h0187])
      (by linarith only [h0184, h0055, h0185, h0039, h0223, h0041, h0042, h0187])
      (by linarith only [h0184, h0055, h0185, h0039, h0223, h0041, h0042, h0187])
      (by linarith only [h0184, h0055, h0185, h0039, h0223, h0041, h0042, h0187])
    linarith only [step]
  have h0299 : 667358 ≤ 599 * (X 11 - X 10) + 976 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 281) (b := 318) (c := 476) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0223, h0041, h0042, h0187, h0225, h0045, h0227, h0047])
      (by linarith only [h0223, h0041, h0042, h0187, h0225, h0045, h0227, h0047])
      (by linarith only [h0223, h0041, h0042, h0187, h0225, h0045, h0227, h0047])
      (by linarith only [h0223, h0041, h0042, h0187, h0225, h0045, h0227, h0047])
    linarith only [step]
  have h0300 : X 0 ≤ 3 := by
    linarith only [h0002, h0006, h0013, h0014, h0020, h0031, h0039, h0041, h0042, h0239, h0245, h0249, h0255, h0262, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0301 : Y 0 ≤ 2 := by
    linarith only [h0000, h0006, h0013, h0014, h0020, h0031, h0039, h0041, h0042, h0239, h0245, h0249, h0255, h0262, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0302 : 598 ≤ X 1 := by
    linarith only [h0006, h0020, h0023, h0031, h0039, h0041, h0042, h0249, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0303 : Y 1 ≤ 1 := by
    linarith only [h0011, h0013, h0014, h0020, h0023, h0031, h0039, h0041, h0245, h0249, h0255, h0262, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0304 : 898 ≤ X 2 := by
    linarith only [h0006, h0011, h0020, h0023, h0031, h0039, h0041, h0042, h0245, h0249, h0279, h0280, h0286, h0290, h0294, h0297]
  exact ⟨h0277, h0279, h0280, h0286, h0290, h0294, h0297, h0299, h0300, h0301, h0302, h0303, h0304⟩

private theorem cut_122300122_13 (X Y : Fin 12 → ℝ)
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
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0245 : 668320 ≤ 599 * (X 2 - X 1) + 978 * (Y 2 - Y 1))
    (h0249 : 670608 ≤ (-566 : ℝ) * (X 6 - X 1) + 1002 * (Y 6 - Y 1))
    (h0255 : 666040 ≤ 598 * (X 3 - X 2) + (-974 : ℝ) * (Y 3 - Y 2))
    (h0262 : 691358 ≤ 599 * (X 10 - X 2) + 1024 * (Y 10 - Y 2))
    (h0264 : 664363 ≤ 596 * (X 4 - X 3) + 972 * (Y 4 - Y 3))
    (h0277 : 691086 ≤ (-595 : ℝ) * (X 10 - X 4) + 1026 * (Y 10 - Y 4))
    (h0279 : 667040 ≤ 598 * (X 6 - X 5) + (-976 : ℝ) * (Y 6 - Y 5))
    (h0280 : 666797 ≤ 562 * (X 7 - X 5) + 997 * (Y 7 - Y 5))
    (h0286 : 669584 ≤ 566 * (X 8 - X 6) + 1000 * (Y 8 - Y 6))
    (h0290 : 666617 ≤ 602 * (X 8 - X 7) + (-973 : ℝ) * (Y 8 - Y 7))
    (h0294 : 669639 ≤ 600 * (X 9 - X 8) + 980 * (Y 9 - Y 8))
    (h0297 : 669077 ≤ 598 * (X 10 - X 9) + (-980 : ℝ) * (Y 10 - Y 9))
    (h0299 : 667358 ≤ 599 * (X 11 - X 10) + 976 * (Y 11 - Y 10))
    : 499 ≤ Y 2 ∧ 1197 ≤ X 3 ∧ Y 3 ≤ 1 ∧ 1497 ≤ X 4 ∧ 498 ≤ Y 4 ∧ X 5 ≤ 3 ∧ 998 ≤ Y 5 ∧ X 6 ≤ 302 ∧ Y 6 ≤ 501 ∧ 297 ≤ X 7 ∧ X 7 ≤ 302 ∧ 1498 ≤ Y 7 ∧ 598 ≤ X 8 := by
  have h0305 : 499 ≤ Y 2 := by
    linarith only [h0006, h0013, h0014, h0020, h0023, h0031, h0039, h0041, h0042, h0245, h0249, h0255, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0306 : 1197 ≤ X 3 := by
    linarith only [h0006, h0011, h0014, h0020, h0023, h0031, h0039, h0041, h0042, h0245, h0249, h0255, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0307 : Y 3 ≤ 1 := by
    linarith only [h0006, h0011, h0017, h0019, h0020, h0023, h0031, h0039, h0041, h0042, h0245, h0249, h0255, h0264, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0308 : 1497 ≤ X 4 := by
    linarith only [h0006, h0011, h0014, h0020, h0023, h0024, h0031, h0039, h0045, h0047, h0245, h0249, h0255, h0264, h0277, h0279, h0280, h0286, h0290, h0294, h0297, h0299]
  have h0309 : 498 ≤ Y 4 := by
    linarith only [h0006, h0011, h0014, h0017, h0020, h0023, h0031, h0039, h0041, h0042, h0245, h0249, h0255, h0264, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0310 : X 5 ≤ 3 := by
    linarith only [h0023, h0026, h0031, h0039, h0041, h0042, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0311 : 998 ≤ Y 5 := by
    linarith only [h0006, h0011, h0013, h0014, h0020, h0031, h0039, h0041, h0245, h0249, h0255, h0262, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0312 : X 6 ≤ 302 := by
    linarith only [h0006, h0011, h0013, h0014, h0020, h0031, h0039, h0041, h0245, h0249, h0255, h0262, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0313 : Y 6 ≤ 501 := by
    linarith only [h0020, h0023, h0031, h0039, h0041, h0042, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0314 : 297 ≤ X 7 := by
    linarith only [h0006, h0011, h0013, h0014, h0020, h0031, h0039, h0041, h0245, h0249, h0255, h0262, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0315 : X 7 ≤ 302 := by
    linarith only [h0031, h0034, h0039, h0041, h0042, h0290, h0294, h0297]
  have h0316 : 1498 ≤ Y 7 := by
    linarith only [h0020, h0026, h0034, h0039, h0041, h0042, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0317 : 598 ≤ X 8 := by
    linarith only [h0006, h0011, h0013, h0014, h0020, h0026, h0031, h0245, h0249, h0255, h0279, h0280, h0286, h0290]
  exact ⟨h0305, h0306, h0307, h0308, h0309, h0310, h0311, h0312, h0313, h0314, h0315, h0316, h0317⟩

private theorem cut_122300122_14 (X Y : Fin 12 → ℝ)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 500)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0024 : 300 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0245 : 668320 ≤ 599 * (X 2 - X 1) + 978 * (Y 2 - Y 1))
    (h0249 : 670608 ≤ (-566 : ℝ) * (X 6 - X 1) + 1002 * (Y 6 - Y 1))
    (h0255 : 666040 ≤ 598 * (X 3 - X 2) + (-974 : ℝ) * (Y 3 - Y 2))
    (h0262 : 691358 ≤ 599 * (X 10 - X 2) + 1024 * (Y 10 - Y 2))
    (h0279 : 667040 ≤ 598 * (X 6 - X 5) + (-976 : ℝ) * (Y 6 - Y 5))
    (h0280 : 666797 ≤ 562 * (X 7 - X 5) + 997 * (Y 7 - Y 5))
    (h0286 : 669584 ≤ 566 * (X 8 - X 6) + 1000 * (Y 8 - Y 6))
    (h0290 : 666617 ≤ 602 * (X 8 - X 7) + (-973 : ℝ) * (Y 8 - Y 7))
    (h0294 : 669639 ≤ 600 * (X 9 - X 8) + 980 * (Y 9 - Y 8))
    (h0297 : 669077 ≤ 598 * (X 10 - X 9) + (-980 : ℝ) * (Y 10 - Y 9))
    (h0299 : 667358 ≤ 599 * (X 11 - X 10) + 976 * (Y 11 - Y 10))
    : Y 8 ≤ 1002 ∧ 898 ≤ X 9 ∧ 1499 ≤ Y 9 ∧ 1198 ≤ X 10 ∧ Y 10 ≤ 1001 ∧ 1497 ≤ X 11 ∧ 1498 ≤ Y 11 := by
  have h0318 : Y 8 ≤ 1002 := by
    linarith only [h0006, h0011, h0013, h0014, h0020, h0031, h0039, h0041, h0245, h0249, h0255, h0262, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0319 : 898 ≤ X 9 := by
    linarith only [h0020, h0024, h0026, h0031, h0039, h0279, h0280, h0286, h0290, h0294]
  have h0320 : 1499 ≤ Y 9 := by
    linarith only [h0020, h0024, h0026, h0031, h0041, h0042, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0321 : 1198 ≤ X 10 := by
    linarith only [h0006, h0013, h0014, h0020, h0024, h0026, h0031, h0039, h0245, h0249, h0255, h0262, h0279, h0280, h0286, h0290, h0294, h0297]
  have h0322 : Y 10 ≤ 1001 := by
    linarith only [h0020, h0024, h0026, h0031, h0039, h0045, h0047, h0279, h0280, h0286, h0290, h0294, h0297, h0299]
  have h0323 : 1497 ≤ X 11 := by
    linarith only [h0006, h0013, h0014, h0020, h0024, h0031, h0039, h0042, h0047, h0245, h0249, h0255, h0262, h0279, h0280, h0286, h0290, h0294, h0297, h0299]
  have h0324 : 1498 ≤ Y 11 := by
    linarith only [h0006, h0013, h0014, h0020, h0024, h0031, h0039, h0042, h0045, h0245, h0249, h0255, h0262, h0279, h0280, h0286, h0290, h0294, h0297, h0299]
  exact ⟨h0318, h0319, h0320, h0321, h0322, h0323, h0324⟩

private theorem case_122300122 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 0, 1, 2, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p7 : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 5 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 15 := by
    have h := fit 7
    change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0034 : 1000 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 1200 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0036 : 800 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 1000 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 1300 ≤ Y 9 := by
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
  obtain ⟨h0049, h0050, h0052, h0053, h0055, h0056, h0058, h0059, h0060⟩ :=
    cut_122300122_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0025 h0026 h0027 h0036
      h0037 h0038 h0039 h0040 h0041 h0042 h0043
  obtain ⟨h0061, h0062, h0064, h0065, h0067, h0069, h0070, h0072, h0073⟩ :=
    cut_122300122_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0020 h0021 h0022 h0023
      h0024 h0026 h0027 h0028 h0029 h0030 h0053 h0058 h0060
  obtain ⟨h0074, h0075, h0077, h0078, h0080, h0081, h0083, h0085, h0086⟩ :=
    cut_122300122_03 X Y dp
      h0000 h0002 h0005 h0006 h0011 h0021 h0023 h0032 h0033 h0034 h0035 h0036
      h0039 h0041 h0042 h0044 h0045 h0046 h0049 h0050 h0055 h0056 h0058 h0062
      h0065 h0067 h0069 h0070 h0073
  obtain ⟨h0087, h0088, h0090, h0091, h0093, h0095, h0097, h0099⟩ :=
    cut_122300122_04 X Y dp
      h0020 h0023 h0028 h0029 h0031 h0033 h0034 h0036 h0039 h0044 h0047 h0050
      h0055 h0065 h0072 h0083 h0085 h0086
  obtain ⟨h0100, h0105, h0111, h0115, h0121, h0122, h0124, h0128, h0130, h0145, h0146, h0147, h0152⟩ :=
    cut_122300122_05 X Y dp
      h0000 h0002 h0006 h0011 h0013 h0014 h0016 h0017 h0018 h0019 h0020 h0023
      h0024 h0026 h0031 h0034 h0041 h0042 h0049 h0052 h0056 h0058 h0059 h0061
      h0064 h0065 h0067 h0074 h0075 h0077 h0078 h0080 h0081 h0085 h0087 h0088
      h0090 h0093 h0095 h0097
  obtain ⟨h0156, h0160, h0163, h0165, h0166, h0167, h0168, h0169, h0170, h0171, h0172, h0173, h0174⟩ :=
    cut_122300122_06 X Y dp
      h0000 h0006 h0011 h0013 h0014 h0020 h0024 h0031 h0034 h0039 h0041 h0042
      h0045 h0047 h0049 h0050 h0055 h0056 h0058 h0077 h0083 h0085 h0088 h0090
      h0091 h0093 h0095 h0097 h0099 h0100 h0105 h0111 h0115 h0121 h0122 h0124
      h0130 h0145 h0146 h0147 h0152
  obtain ⟨h0175, h0176, h0177, h0178, h0179, h0180, h0181, h0182, h0183, h0184, h0185, h0186, h0187⟩ :=
    cut_122300122_07 X Y
      h0006 h0011 h0013 h0014 h0017 h0020 h0024 h0026 h0031 h0034 h0039 h0041
      h0042 h0045 h0047 h0055 h0077 h0090 h0111 h0115 h0121 h0124 h0128 h0130
      h0145 h0146 h0147 h0152 h0156 h0160 h0163 h0165
  obtain ⟨h0188, h0191, h0193, h0195, h0197, h0198, h0200⟩ :=
    cut_122300122_08 X Y dp
      h0000 h0002 h0006 h0013 h0014 h0017 h0019 h0020 h0023 h0024 h0031 h0039
      h0041 h0042 h0045 h0047 h0077 h0111 h0115 h0121 h0128 h0145 h0147 h0152
      h0160 h0163 h0165 h0166 h0167 h0168 h0169 h0172 h0173 h0174 h0175 h0176
      h0177 h0180 h0181 h0186 h0187
  obtain ⟨h0202, h0204, h0206, h0208, h0209, h0211, h0212, h0213⟩ :=
    cut_122300122_09 X Y dp
      h0011 h0014 h0020 h0023 h0024 h0026 h0031 h0034 h0041 h0042 h0047 h0058
      h0090 h0093 h0171 h0172 h0173 h0176 h0177 h0178 h0179 h0181 h0182 h0183
      h0186 h0187 h0188 h0191 h0200
  obtain ⟨h0214, h0216, h0217, h0219, h0221, h0223, h0225, h0226⟩ :=
    cut_122300122_10 X Y dp
      h0000 h0013 h0014 h0017 h0019 h0024 h0026 h0039 h0041 h0042 h0045 h0047
      h0055 h0167 h0170 h0173 h0178 h0179 h0184 h0185 h0186 h0187 h0193 h0195
      h0197 h0200 h0202 h0213
  obtain ⟨h0227, h0229, h0239, h0245, h0249, h0255, h0262, h0264⟩ :=
    cut_122300122_11 X Y dp
      h0000 h0002 h0006 h0011 h0013 h0014 h0017 h0019 h0024 h0026 h0039 h0041
      h0042 h0055 h0058 h0077 h0090 h0169 h0170 h0171 h0178 h0179 h0184 h0185
      h0187 h0197 h0198 h0208 h0212 h0214 h0216 h0217 h0219 h0221 h0223 h0226
  obtain ⟨h0277, h0279, h0280, h0286, h0290, h0294, h0297, h0299, h0300, h0301, h0302, h0303, h0304⟩ :=
    cut_122300122_12 X Y dp
      h0000 h0002 h0006 h0011 h0013 h0014 h0017 h0019 h0020 h0023 h0024 h0026
      h0031 h0034 h0039 h0041 h0042 h0045 h0047 h0055 h0090 h0093 h0178 h0179
      h0184 h0185 h0187 h0204 h0206 h0209 h0211 h0212 h0217 h0219 h0223 h0225
      h0227 h0229 h0239 h0245 h0249 h0255 h0262
  obtain ⟨h0305, h0306, h0307, h0308, h0309, h0310, h0311, h0312, h0313, h0314, h0315, h0316, h0317⟩ :=
    cut_122300122_13 X Y
      h0006 h0011 h0013 h0014 h0017 h0019 h0020 h0023 h0024 h0026 h0031 h0034
      h0039 h0041 h0042 h0045 h0047 h0245 h0249 h0255 h0262 h0264 h0277 h0279
      h0280 h0286 h0290 h0294 h0297 h0299
  obtain ⟨h0318, h0319, h0320, h0321, h0322, h0323, h0324⟩ :=
    cut_122300122_14 X Y
      h0006 h0011 h0013 h0014 h0020 h0024 h0026 h0031 h0039 h0041 h0042 h0045
      h0047 h0245 h0249 h0255 h0262 h0279 h0280 h0286 h0290 h0294 h0297 h0299
  let order : Fin 12 → Fin 12 := ![0, 5, 6, 7, 1, 8, 2, 9, 3, 10, 4, 11]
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
      dsimp only [X, Y] at h0000 h0300 h0002 h0301
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0000, h0300, h0002, h0301]
    · change |y 5 - (node 1).1| < 1 / 20 ∧ |x 5 - (node 1).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0020 h0310 h0311 h0023
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0020, h0310, h0311, h0023]
    · change |y 6 - (node 2).1| < 1 / 20 ∧ |x 6 - (node 2).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0024 h0312 h0026 h0313
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0024, h0312, h0026, h0313]
    · change |y 7 - (node 3).1| < 1 / 20 ∧ |x 7 - (node 3).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0314 h0315 h0316 h0031
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0314, h0315, h0316, h0031]
    · change |y 1 - (node 4).1| < 1 / 20 ∧ |x 1 - (node 4).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0302 h0077 h0006 h0303
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0302, h0077, h0006, h0303]
    · change |y 8 - (node 5).1| < 1 / 20 ∧ |x 8 - (node 5).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0317 h0090 h0034 h0318
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0317, h0090, h0034, h0318]
    · change |y 2 - (node 6).1| < 1 / 20 ∧ |x 2 - (node 6).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0304 h0058 h0305 h0011
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0304, h0058, h0305, h0011]
    · change |y 9 - (node 7).1| < 1 / 20 ∧ |x 9 - (node 7).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0319 h0055 h0320 h0039
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0319, h0055, h0320, h0039]
    · change |y 3 - (node 8).1| < 1 / 20 ∧ |x 3 - (node 8).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0306 h0013 h0014 h0307
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0306, h0013, h0014, h0307]
    · change |y 10 - (node 9).1| < 1 / 20 ∧ |x 10 - (node 9).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0321 h0041 h0042 h0322
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0321, h0041, h0042, h0322]
    · change |y 4 - (node 10).1| < 1 / 20 ∧ |x 4 - (node 10).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0308 h0017 h0309 h0019
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0308, h0017, h0309, h0019]
    · change |y 11 - (node 11).1| < 1 / 20 ∧ |x 11 - (node 11).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0323 h0045 h0324 h0047
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0323, h0045, h0324, h0047]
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

/-- Closed corner boxes for `122 / 300 / 122` force a six-point strip. -/
theorem grid_pattern_122300122 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 0, 0, 1, 2, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact case_122300122 x y fit sep

private theorem cut_133201202_01 (X Y : Fin 12 → ℝ)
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
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    : False := by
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
  have h0052 : Y 2 ≤ 16 := by
    linarith only [h0051, h0015]
  have h0053 : 84 ≤ Y 3 := by
    linarith only [h0051, h0010]
  have h0059 : 59 < (Y 8 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 8 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 8 (by decide : (6 : Fin 12) ≠ 8))
    · linarith only [h0027, h0034]
    · linarith only [h0050, h0025, h0032, h0049]
    · linarith only [h0050, h0025, h0032, h0049]
    · norm_num
  have h0060 : Y 6 ≤ 181 := by
    linarith only [h0059, h0035]
  have h0062 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0052, h0053, h0015]
    · linarith only [h0010, h0052, h0053, h0015]
    · norm_num
  have h0063 : X 2 ≤ 181 := by
    linarith only [h0062, h0013]
  have h0083 : 83 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0052, h0006]
    · linarith only [h0008, h0063, h0004, h0005]
    · linarith only [h0008, h0063, h0004, h0005]
    · norm_num
  have h0084 : 83 ≤ Y 1 := by
    linarith only [h0083, h0010]
  have h0085 : False := by
    apply box_conflict (a := 56) (b := 98) (dp 1 6 (by decide))
    · linarith only [h0004, h0005, h0084, h0007, h0050, h0025, h0026, h0060]
    · linarith only [h0004, h0005, h0084, h0007, h0050, h0025, h0026, h0060]
    · linarith only [h0004, h0005, h0084, h0007, h0050, h0025, h0026, h0060]
    · linarith only [h0004, h0005, h0084, h0007, h0050, h0025, h0026, h0060]
    · norm_num
  exact h0085

private theorem case_133201202 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p8 : (0 : ℝ) ≤ x 8 ∧ x 8 ≤ 2 ∧ (10 : ℝ) ≤ y 8 ∧ y 8 ≤ 12 := by
    have h := fit 8
    change ((0 : ℕ) : ℝ) ≤ x 8 ∧ x 8 ≤ ((2 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 8 ∧ y 8 ≤ ((12 : ℕ) : ℝ) at h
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
  have h0085 :=
    cut_133201202_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0024 h0025 h0026 h0027 h0032 h0033 h0034 h0035
  exact h0085

/-- Closed corner boxes for `133 / 201 / 202` force a six-point strip. -/
theorem grid_pattern_133201202 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133201202 x y fit sep).elim

private theorem cut_133201203_01 (X Y : Fin 12 → ℝ)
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
  have h0051 : 84 < (Y 3 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 3 - X 2)) (b := 80) (by simpa only [add_comm] using dp 2 3 (by decide : (2 : Fin 12) ≠ 3))
    · linarith only [h0011, h0014]
    · linarith only [h0008, h0009, h0012, h0013]
    · linarith only [h0008, h0009, h0012, h0013]
    · norm_num
  have h0053 : 84 ≤ Y 3 := by
    linarith only [h0051, h0010]
  have h0054 : 59 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 100) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0030]
    · linarith only [h0012, h0013, h0028, h0029]
    · linarith only [h0012, h0013, h0028, h0029]
    · norm_num
  have h0055 : 143 ≤ Y 7 := by
    linarith only [h0054, h0053]
  have h0056 : 64 < (X 11 - X 7) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 7)) (b := 97) (dp 7 11 (by decide))
    · linarith only [h0029, h0044]
    · linarith only [h0055, h0031, h0046, h0047]
    · linarith only [h0055, h0031, h0046, h0047]
    · norm_num
  have h0057 : X 7 ≤ 236 := by
    linarith only [h0056, h0045]
  have h0059 : 109 < (Y 7 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 7 - X 3)) (b := 40) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0055]
    · linarith only [h0012, h0013, h0028, h0057]
    · linarith only [h0012, h0013, h0028, h0057]
    · norm_num
  have h0061 : 193 ≤ Y 7 := by
    linarith only [h0059, h0053]
  have h0062 : False := by
    apply box_conflict (a := 40) (b := 107) (dp 7 10 (by decide))
    · linarith only [h0028, h0057, h0061, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0028, h0057, h0061, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0028, h0057, h0061, h0031, h0040, h0041, h0042, h0043]
    · linarith only [h0028, h0057, h0061, h0031, h0040, h0041, h0042, h0043]
    · norm_num
  exact h0062

private theorem case_133201203 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
  have h0062 :=
    cut_133201203_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0028 h0029 h0030 h0031
      h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047
  exact h0062

/-- Closed corner boxes for `133 / 201 / 203` force a six-point strip. -/
theorem grid_pattern_133201203 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133201203 x y fit sep).elim

private theorem cut_212011213l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212011213l_02 (X Y : Fin 12 → ℝ)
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

private theorem cut_212011213l_03 (X Y : Fin 12 → ℝ)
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
    : 95 ≤ Y 1 ∧ X 5 ≤ 120 ∧ 99 < (Y 5 - Y 1) := by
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
  have h0093 : 99 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 60) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0089]
    · linarith only [h0004, h0056, h0020, h0091]
    · linarith only [h0004, h0056, h0020, h0091]
    · norm_num
  exact ⟨h0080, h0091, h0093⟩

private theorem cut_212011213l_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 100 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 260 ≤ Y 10)
    (h0043 : Y 10 ≤ 300)
    (h0080 : 95 ≤ Y 1)
    (h0091 : X 5 ≤ 120)
    (h0093 : 99 < (Y 5 - Y 1))
    : False := by
  have h0094 : 194 ≤ Y 5 := by
    linarith only [h0093, h0080]
  have h0095 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0091, h0036, h0037]
    · linarith only [h0020, h0091, h0036, h0037]
    · norm_num
  have h0096 : 253 ≤ Y 9 := by
    linarith only [h0095, h0094]
  have h0097 : 106 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 47) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0096, h0039, h0042, h0043]
    · linarith only [h0096, h0039, h0042, h0043]
    · norm_num
  have h0098 : X 9 ≤ 134 := by
    linarith only [h0097, h0041]
  have h0100 : False := by
    apply box_conflict (a := 34) (b := 106) (dp 5 9 (by decide))
    · linarith only [h0020, h0091, h0094, h0023, h0036, h0098, h0096, h0039]
    · linarith only [h0020, h0091, h0094, h0023, h0036, h0098, h0096, h0039]
    · linarith only [h0020, h0091, h0094, h0023, h0036, h0098, h0096, h0039]
    · linarith only [h0020, h0091, h0094, h0023, h0036, h0098, h0096, h0039]
    · norm_num
  exact h0100

private theorem case_212011213l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0053, h0054, h0056, h0057, h0060, h0063, h0064⟩ :=
    cut_212011213l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012
      h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0048
  obtain ⟨h0067, h0069, h0071, h0075, h0077⟩ :=
    cut_212011213l_02 X Y dp
      h0010 h0013 h0014 h0016 h0017 h0019 h0024 h0025 h0026 h0027 h0044 h0045
      h0046 h0047 h0050 h0053 h0054 h0057 h0063 h0064
  obtain ⟨h0080, h0091, h0093⟩ :=
    cut_212011213l_03 X Y dp
      h0004 h0007 h0010 h0017 h0019 h0020 h0021 h0022 h0023 h0024 h0027 h0044
      h0045 h0046 h0047 h0050 h0056 h0057 h0060 h0067 h0069 h0071 h0075 h0077
  have h0100 :=
    cut_212011213l_04 X Y dp
      h0020 h0023 h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0080 h0091
      h0093
  exact h0100

private theorem cut_212011213r_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212011213r_02 (X Y : Fin 12 → ℝ)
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
  have h0072 : 97 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 64) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0071, h0039, h0042, h0043]
    · linarith only [h0071, h0039, h0042, h0043]
    · norm_num
  have h0073 : X 9 ≤ 143 := by
    linarith only [h0072, h0041]
  have h0074 : False := by
    apply box_conflict (a := 83) (b := 64) (dp 8 9 (by decide))
    · linarith only [h0032, h0033, h0034, h0035, h0036, h0073, h0071, h0039]
    · linarith only [h0032, h0033, h0034, h0035, h0036, h0073, h0071, h0039]
    · linarith only [h0032, h0033, h0034, h0035, h0036, h0073, h0071, h0039]
    · linarith only [h0032, h0033, h0034, h0035, h0036, h0073, h0071, h0039]
    · norm_num
  exact h0074

private theorem case_212011213r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0051, h0053, h0055, h0056, h0058, h0059, h0062⟩ :=
    cut_212011213r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0048
  have h0074 :=
    cut_212011213r_02 X Y dp
      h0004 h0007 h0011 h0013 h0014 h0020 h0021 h0023 h0032 h0033 h0034 h0035
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0050 h0051 h0053 h0055
      h0056 h0058 h0059 h0062
  exact h0074

/-- Closed corner boxes for `212 / 011 / 213` force a six-point strip. -/
theorem grid_pattern_212011213 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212011213l x y fit sep h0).elim
  · exact (case_212011213r x y fit sep h0).elim

private theorem cut_212012211_01 (X Y : Fin 12 → ℝ)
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
  have h0053 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0050, h0017, h0024, h0049]
    · linarith only [h0050, h0017, h0024, h0049]
    · norm_num
  have h0054 : Y 4 ≤ 81 := by
    linarith only [h0053, h0027]
  have h0062 : 83 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 81) (dp 3 4 (by decide))
    · linarith only [h0013, h0050]
    · linarith only [h0014, h0015, h0018, h0054]
    · linarith only [h0014, h0015, h0018, h0054]
    · norm_num
  have h0063 : X 3 ≤ 217 := by
    linarith only [h0062, h0017]
  have h0064 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0065 : X 2 ≤ 158 := by
    linarith only [h0064, h0063]
  have h0066 : 63 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 98) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0065, h0004, h0005]
    · linarith only [h0008, h0065, h0004, h0005]
    · norm_num
  have h0067 : Y 2 ≤ 37 := by
    linarith only [h0066, h0007]
  have h0069 : 109 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 40) (dp 2 3 (by decide))
    · linarith only [h0065, h0012]
    · linarith only [h0010, h0067, h0014, h0015]
    · linarith only [h0010, h0067, h0014, h0015]
    · norm_num
  have h0070 : X 2 ≤ 108 := by
    linarith only [h0069, h0063]
  exact ⟨h0067, h0070⟩

private theorem cut_212012211_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0067 : Y 2 ≤ 37)
    (h0070 : X 2 ≤ 108)
    : False := by
  have h0072 : False := by
    apply box_conflict (a := 108) (b := 40) (dp 0 2 (by decide))
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0070, h0010, h0067]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0070, h0010, h0067]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0070, h0010, h0067]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0070, h0010, h0067]
    · norm_num
  exact h0072

private theorem case_212012211 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 2, 2, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0067, h0070⟩ :=
    cut_212012211_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027
  have h0072 :=
    cut_212012211_02 X Y dp
      h0000 h0001 h0002 h0003 h0008 h0010 h0067 h0070
  exact h0072

/-- Closed corner boxes for `212 / 012 / 211` force a six-point strip. -/
theorem grid_pattern_212012211 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 2, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212012211 x y fit sep).elim

private theorem cut_212012311_01 (X Y : Fin 12 → ℝ)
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
    : Y 5 ≤ 176 ∧ X 5 ≤ 115 ∧ 162 ≤ Y 5 := by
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
  have h0061 : 102 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 55) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0005, h0020, h0059]
    · linarith only [h0004, h0005, h0020, h0059]
    · norm_num
  have h0063 : 162 ≤ Y 5 := by
    linarith only [h0061, h0006]
  exact ⟨h0057, h0059, h0063⟩

private theorem cut_212012311_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0020 : 100 ≤ X 5)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0057 : Y 5 ≤ 176)
    (h0059 : X 5 ≤ 115)
    (h0063 : 162 ≤ Y 5)
    : False := by
  have h0064 : False := by
    apply box_conflict (a := 55) (b := 78) (dp 5 9 (by decide))
    · linarith only [h0020, h0059, h0063, h0057, h0036, h0037, h0038, h0039]
    · linarith only [h0020, h0059, h0063, h0057, h0036, h0037, h0038, h0039]
    · linarith only [h0020, h0059, h0063, h0057, h0036, h0037, h0038, h0039]
    · linarith only [h0020, h0059, h0063, h0057, h0036, h0037, h0038, h0039]
    · norm_num
  exact h0064

private theorem case_212012311 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 2, 3, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0057, h0059, h0063⟩ :=
    cut_212012311_01 X Y dp
      h0004 h0005 h0006 h0007 h0016 h0017 h0018 h0019 h0020 h0021 h0022 h0023
      h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039
  have h0064 :=
    cut_212012311_02 X Y dp
      h0020 h0036 h0037 h0038 h0039 h0057 h0059 h0063
  exact h0064

/-- Closed corner boxes for `212 / 012 / 311` force a six-point strip. -/
theorem grid_pattern_212012311 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 1, 2, 3, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212012311 x y fit sep).elim

private theorem cut_212031202_01 (X Y : Fin 12 → ℝ)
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
    : X 3 ≤ 216 ∧ Y 2 ≤ 36 ∧ 109 < (X 3 - X 2) := by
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
  have h0063 : 64 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 97) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0011, h0006]
    · linarith only [h0008, h0062, h0004, h0005]
    · linarith only [h0008, h0062, h0004, h0005]
    · norm_num
  have h0064 : Y 2 ≤ 36 := by
    linarith only [h0063, h0007]
  have h0066 : 109 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 40) (dp 2 3 (by decide))
    · linarith only [h0062, h0012]
    · linarith only [h0010, h0064, h0014, h0015]
    · linarith only [h0010, h0064, h0014, h0015]
    · norm_num
  exact ⟨h0059, h0064, h0066⟩

private theorem cut_212031202_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0008 : 100 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0059 : X 3 ≤ 216)
    (h0064 : Y 2 ≤ 36)
    (h0066 : 109 < (X 3 - X 2))
    : False := by
  have h0067 : X 2 ≤ 107 := by
    linarith only [h0066, h0059]
  have h0069 : False := by
    apply box_conflict (a := 107) (b := 40) (dp 0 2 (by decide))
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0067, h0010, h0064]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0067, h0010, h0064]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0067, h0010, h0064]
    · linarith only [h0000, h0001, h0002, h0003, h0008, h0067, h0010, h0064]
    · norm_num
  exact h0069

private theorem case_212031202 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 3, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0059, h0064, h0066⟩ :=
    cut_212031202_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031
      h0040 h0041 h0042 h0043
  have h0069 :=
    cut_212031202_02 X Y dp
      h0000 h0001 h0002 h0003 h0008 h0010 h0059 h0064 h0066
  exact h0069

/-- Closed corner boxes for `212 / 031 / 202` force a six-point strip. -/
theorem grid_pattern_212031202 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 0, 3, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212031202 x y fit sep).elim

private theorem cut_212110122_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0005 : X 1 ≤ 500)
    (h0006 : 300 ≤ Y 1)
    (h0007 : Y 1 ≤ 500)
    (h0024 : 500 ≤ X 6)
    (h0025 : X 6 ≤ 1000)
    (h0026 : 500 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 500 ≤ X 8)
    (h0033 : X 8 ≤ 700)
    (h0034 : 1000 ≤ Y 8)
    (h0035 : Y 8 ≤ 1200)
    (h0036 : 800 ≤ X 9)
    (h0037 : X 9 ≤ 1000)
    (h0038 : 1300 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0046 : 1300 ≤ Y 11)
    : Y 10 ≤ 1076 ∧ 1424 ≤ Y 9 ∧ X 9 ≤ 901 ∧ 1099 ≤ X 10 ∧ 1423 ≤ Y 11 ∧ Y 8 ≤ 1077 ∧ Y 6 ≤ 778 ∧ 333 < (X 6 - X 1) := by
  have h0048 : 424 < (Y 9 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 9 - X 10)) (b := 400) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0038]
    · linarith only [h0040, h0041, h0036, h0037]
    · linarith only [h0040, h0041, h0036, h0037]
    · norm_num
  have h0049 : Y 10 ≤ 1076 := by
    linarith only [h0048, h0039]
  have h0050 : 1424 ≤ Y 9 := by
    linarith only [h0048, h0042]
  have h0051 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0050, h0039, h0042, h0049]
    · linarith only [h0050, h0039, h0042, h0049]
    · norm_num
  have h0052 : X 9 ≤ 901 := by
    linarith only [h0051, h0041]
  have h0053 : 1099 ≤ X 10 := by
    linarith only [h0051, h0036]
  have h0054 : 423 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 401) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0049, h0046]
    · linarith only [h0053, h0041, h0044, h0045]
    · linarith only [h0053, h0041, h0044, h0045]
    · norm_num
  have h0055 : 1423 ≤ Y 11 := by
    linarith only [h0054, h0042]
  have h0056 : 423 < (Y 9 - Y 8) := by
    apply directed_gap (s := 100) (v := (X 9 - X 8)) (b := 401) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0035, h0050]
    · linarith only [h0032, h0033, h0036, h0052]
    · linarith only [h0032, h0033, h0036, h0052]
    · norm_num
  have h0057 : Y 8 ≤ 1077 := by
    linarith only [h0056, h0039]
  have h0058 : 299 < (Y 8 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 8 - X 6)) (b := 500) (by simpa only [add_comm] using dp 6 8 (by decide : (6 : Fin 12) ≠ 8))
    · linarith only [h0027, h0034]
    · linarith only [h0024, h0025, h0032, h0033]
    · linarith only [h0024, h0025, h0032, h0033]
    · norm_num
  have h0059 : Y 6 ≤ 778 := by
    linarith only [h0058, h0057]
  have h0060 : 333 < (X 6 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 1)) (b := 478) (dp 1 6 (by decide))
    · linarith only [h0005, h0024]
    · linarith only [h0006, h0007, h0026, h0059]
    · linarith only [h0006, h0007, h0026, h0059]
    · norm_num
  exact ⟨h0049, h0050, h0052, h0053, h0055, h0057, h0059, h0060⟩

private theorem cut_212110122_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0005 : X 1 ≤ 500)
    (h0006 : 300 ≤ Y 1)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 500 ≤ X 2)
    (h0009 : X 2 ≤ 1000)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 500)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 200)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 500)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 1000)
    (h0025 : X 6 ≤ 1000)
    (h0026 : 500 ≤ Y 6)
    (h0029 : X 7 ≤ 500)
    (h0030 : 1000 ≤ Y 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 500 ≤ X 8)
    (h0033 : X 8 ≤ 700)
    (h0034 : 1000 ≤ Y 8)
    (h0057 : Y 8 ≤ 1077)
    (h0059 : Y 6 ≤ 778)
    (h0060 : 333 < (X 6 - X 1))
    : 633 ≤ X 6 ∧ X 7 ≤ 401 ∧ X 2 ≤ 901 ∧ 599 ≤ Y 5 ∧ X 5 ≤ 367 ∧ 599 ≤ X 2 ∧ Y 2 ≤ 355 := by
  have h0061 : 633 ≤ X 6 := by
    linarith only [h0060, h0004]
  have h0062 : 299 < (X 8 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 7)) (b := 500) (dp 7 8 (by decide))
    · linarith only [h0029, h0032]
    · linarith only [h0030, h0031, h0034, h0057]
    · linarith only [h0030, h0031, h0034, h0057]
    · norm_num
  have h0063 : X 7 ≤ 401 := by
    linarith only [h0062, h0033]
  have h0064 : 299 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 500) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0011, h0014, h0015]
    · linarith only [h0010, h0011, h0014, h0015]
    · norm_num
  have h0065 : X 2 ≤ 901 := by
    linarith only [h0064, h0013]
  have h0066 : 299 < (Y 5 - Y 1) := by
    apply directed_gap (s := 100) (v := (X 5 - X 1)) (b := 500) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0005, h0020, h0021]
    · linarith only [h0004, h0005, h0020, h0021]
    · norm_num
  have h0067 : 599 ≤ Y 5 := by
    linarith only [h0066, h0006]
  have h0068 : 333 < (X 8 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 5)) (b := 478) (dp 5 8 (by decide))
    · linarith only [h0021, h0032]
    · linarith only [h0067, h0023, h0034, h0057]
    · linarith only [h0067, h0023, h0034, h0057]
    · norm_num
  have h0069 : X 5 ≤ 367 := by
    linarith only [h0068, h0033]
  have h0070 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0007, h0010, h0011]
    · linarith only [h0006, h0007, h0010, h0011]
    · norm_num
  have h0071 : 599 ≤ X 2 := by
    linarith only [h0070, h0004]
  have h0072 : 423 < (Y 6 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 6 - X 2)) (b := 401) (by simpa only [add_comm] using dp 2 6 (by decide : (2 : Fin 12) ≠ 6))
    · linarith only [h0011, h0026]
    · linarith only [h0071, h0065, h0061, h0025]
    · linarith only [h0071, h0065, h0061, h0025]
    · norm_num
  have h0073 : Y 2 ≤ 355 := by
    linarith only [h0072, h0059]
  exact ⟨h0061, h0063, h0065, h0067, h0069, h0071, h0073⟩

private theorem cut_212110122_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0005 : X 1 ≤ 500)
    (h0006 : 300 ≤ Y 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0015 : Y 3 ≤ 200)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 300 ≤ Y 4)
    (h0019 : Y 4 ≤ 500)
    (h0065 : X 2 ≤ 901)
    (h0071 : 599 ≤ X 2)
    (h0073 : Y 2 ≤ 355)
    : X 2 ≤ 653 ∧ 1146 ≤ X 3 ∧ Y 3 ≤ 37 ∧ 463 ≤ Y 4 ∧ 464 < (Y 1 - Y 2) := by
  have h0074 : 462 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 355) (dp 2 3 (by decide))
    · linarith only [h0065, h0012]
    · linarith only [h0010, h0073, h0014, h0015]
    · linarith only [h0010, h0073, h0014, h0015]
    · norm_num
  have h0075 : X 2 ≤ 738 := by
    linarith only [h0074, h0013]
  have h0076 : 1061 ≤ X 3 := by
    linarith only [h0074, h0071]
  have h0077 : 384 < (Y 1 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 1 - X 2)) (b := 438) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0073, h0006]
    · linarith only [h0071, h0075, h0004, h0005]
    · linarith only [h0071, h0075, h0004, h0005]
    · norm_num
  have h0078 : Y 2 ≤ 116 := by
    linarith only [h0077, h0007]
  have h0079 : 384 ≤ Y 1 := by
    linarith only [h0077, h0010]
  have h0080 : 547 < (X 3 - X 2) := by
    apply directed_gap (s := 100) (v := (Y 3 - Y 2)) (b := 200) (dp 2 3 (by decide))
    · linarith only [h0075, h0076]
    · linarith only [h0010, h0078, h0014, h0015]
    · linarith only [h0010, h0078, h0014, h0015]
    · norm_num
  have h0081 : X 2 ≤ 653 := by
    linarith only [h0080, h0013]
  have h0082 : 1146 ≤ X 3 := by
    linarith only [h0080, h0071]
  have h0083 : 463 < (Y 4 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 4 - X 3)) (b := 354) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0015, h0018]
    · linarith only [h0082, h0013, h0016, h0017]
    · linarith only [h0082, h0013, h0016, h0017]
    · norm_num
  have h0084 : Y 3 ≤ 37 := by
    linarith only [h0083, h0019]
  have h0085 : 463 ≤ Y 4 := by
    linarith only [h0083, h0014]
  have h0086 : 464 < (Y 1 - Y 2) := by
    apply directed_gap (s := 100) (v := (X 1 - X 2)) (b := 353) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0078, h0079]
    · linarith only [h0071, h0081, h0004, h0005]
    · linarith only [h0071, h0081, h0004, h0005]
    · norm_num
  exact ⟨h0081, h0082, h0084, h0085, h0086⟩

private theorem cut_212110122_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 200)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 200)
    (h0004 : 300 ≤ X 1)
    (h0005 : X 1 ≤ 500)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0025 : X 6 ≤ 1000)
    (h0026 : 500 ≤ Y 6)
    (h0028 : 0 ≤ X 7)
    (h0030 : 1000 ≤ Y 7)
    (h0032 : 500 ≤ X 8)
    (h0033 : X 8 ≤ 700)
    (h0034 : 1000 ≤ Y 8)
    (h0057 : Y 8 ≤ 1077)
    (h0059 : Y 6 ≤ 778)
    (h0061 : 633 ≤ X 6)
    (h0063 : X 7 ≤ 401)
    (h0067 : 599 ≤ Y 5)
    (h0069 : X 5 ≤ 367)
    (h0071 : 599 ≤ X 2)
    (h0081 : X 2 ≤ 653)
    (h0086 : 464 < (Y 1 - Y 2))
    : Y 2 ≤ 36 ∧ 464 ≤ Y 1 ∧ 763 ≤ Y 5 ∧ 1186 ≤ Y 7 ∧ X 5 ≤ 209 ∧ 522000 ≤ 600 * (X 1 - X 0) + 764 * (Y 1 - Y 0) ∧ 593347 ≤ 1052 * (X 2 - X 0) + (-164 : ℝ) * (Y 2 - Y 0) ∧ 588947 ≤ 452 * (X 2 - X 1) + (-928 : ℝ) * (Y 2 - Y 1) ∧ 526468 ≤ (-591 : ℝ) * (X 5 - X 1) + 799 * (Y 5 - Y 1) ∧ 433100 ≤ 833 * (X 6 - X 1) + 314 * (Y 6 - Y 1) := by
  have h0087 : Y 2 ≤ 36 := by
    linarith only [h0086, h0007]
  have h0088 : 464 ≤ Y 1 := by
    linarith only [h0086, h0010]
  have h0089 : 299 < (Y 5 - Y 1) := by
    apply directed_gap (s := 100) (v := (X 5 - X 1)) (b := 500) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0067]
    · linarith only [h0004, h0005, h0020, h0069]
    · linarith only [h0004, h0005, h0020, h0069]
    · norm_num
  have h0090 : 763 ≤ Y 5 := by
    linarith only [h0089, h0088]
  have h0091 : 423 < (Y 7 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 7 - X 5)) (b := 401) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0030]
    · linarith only [h0020, h0069, h0028, h0063]
    · linarith only [h0020, h0069, h0028, h0063]
    · norm_num
  have h0092 : 1186 ≤ Y 7 := by
    linarith only [h0091, h0090]
  have h0093 : 491 < (X 8 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 5)) (b := 314) (dp 5 8 (by decide))
    · linarith only [h0069, h0032]
    · linarith only [h0090, h0023, h0034, h0057]
    · linarith only [h0090, h0023, h0034, h0057]
    · norm_num
  have h0094 : X 5 ≤ 209 := by
    linarith only [h0093, h0033]
  have h0095 : 522000 ≤ 600 * (X 1 - X 0) + 764 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 100) (b := 500) (c := 264) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0088, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0088, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0088, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0088, h0007])
    linarith only [step]
  have h0096 : 593347 ≤ 1052 * (X 2 - X 0) + (-164 : ℝ) * (Y 2 - Y 0) := by
    have step := scaled_secant (a := 399) (b := 653) (c := (-200 : ℝ)) (d := 36)
      (dp 0 2 (by decide))
      (by linarith only [h0000, h0001, h0002, h0003, h0071, h0081, h0010, h0087])
      (by linarith only [h0000, h0001, h0002, h0003, h0071, h0081, h0010, h0087])
      (by linarith only [h0000, h0001, h0002, h0003, h0071, h0081, h0010, h0087])
      (by linarith only [h0000, h0001, h0002, h0003, h0071, h0081, h0010, h0087])
    linarith only [step]
  have h0106 : 588947 ≤ 452 * (X 2 - X 1) + (-928 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 99) (b := 353) (c := (-500 : ℝ)) (d := (-428 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0005, h0088, h0007, h0071, h0081, h0010, h0087])
      (by linarith only [h0004, h0005, h0088, h0007, h0071, h0081, h0010, h0087])
      (by linarith only [h0004, h0005, h0088, h0007, h0071, h0081, h0010, h0087])
      (by linarith only [h0004, h0005, h0088, h0007, h0071, h0081, h0010, h0087])
    linarith only [step]
  have h0109 : 526468 ≤ (-591 : ℝ) * (X 5 - X 1) + 799 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-500 : ℝ)) (b := (-91 : ℝ)) (c := 263) (d := 536)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0005, h0088, h0007, h0020, h0094, h0090, h0023])
      (by linarith only [h0004, h0005, h0088, h0007, h0020, h0094, h0090, h0023])
      (by linarith only [h0004, h0005, h0088, h0007, h0020, h0094, h0090, h0023])
      (by linarith only [h0004, h0005, h0088, h0007, h0020, h0094, h0090, h0023])
    linarith only [step]
  have h0110 : 433100 ≤ 833 * (X 6 - X 1) + 314 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 133) (b := 700) (c := 0) (d := 314)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0005, h0088, h0007, h0061, h0025, h0026, h0059])
      (by linarith only [h0004, h0005, h0088, h0007, h0061, h0025, h0026, h0059])
      (by linarith only [h0004, h0005, h0088, h0007, h0061, h0025, h0026, h0059])
      (by linarith only [h0004, h0005, h0088, h0007, h0061, h0025, h0026, h0059])
    linarith only [step]
  exact ⟨h0087, h0088, h0090, h0092, h0094, h0095, h0096, h0106, h0109, h0110⟩

private theorem cut_212110122_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0005 : X 1 ≤ 500)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0025 : X 6 ≤ 1000)
    (h0026 : 500 ≤ Y 6)
    (h0028 : 0 ≤ X 7)
    (h0031 : Y 7 ≤ 1500)
    (h0032 : 500 ≤ X 8)
    (h0033 : X 8 ≤ 700)
    (h0034 : 1000 ≤ Y 8)
    (h0036 : 800 ≤ X 9)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0044 : 1300 ≤ X 11)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0049 : Y 10 ≤ 1076)
    (h0050 : 1424 ≤ Y 9)
    (h0052 : X 9 ≤ 901)
    (h0053 : 1099 ≤ X 10)
    (h0055 : 1423 ≤ Y 11)
    (h0057 : Y 8 ≤ 1077)
    (h0059 : Y 6 ≤ 778)
    (h0061 : 633 ≤ X 6)
    (h0063 : X 7 ≤ 401)
    (h0071 : 599 ≤ X 2)
    (h0081 : X 2 ≤ 653)
    (h0082 : 1146 ≤ X 3)
    (h0084 : Y 3 ≤ 37)
    (h0085 : 463 ≤ Y 4)
    (h0087 : Y 2 ≤ 36)
    (h0088 : 464 ≤ Y 1)
    (h0090 : 763 ≤ Y 5)
    (h0092 : 1186 ≤ Y 7)
    (h0094 : X 5 ≤ 209)
    (h0095 : 522000 ≤ 600 * (X 1 - X 0) + 764 * (Y 1 - Y 0))
    (h0096 : 593347 ≤ 1052 * (X 2 - X 0) + (-164 : ℝ) * (Y 2 - Y 0))
    (h0106 : 588947 ≤ 452 * (X 2 - X 1) + (-928 : ℝ) * (Y 2 - Y 1))
    : 646500 ≤ 400 * (X 8 - X 1) + 1113 * (Y 8 - Y 1) ∧ 634961 ≤ 1094 * (X 3 - X 2) + 1 * (Y 3 - Y 2) ∧ 588400 ≤ 454 * (X 4 - X 3) + 926 * (Y 4 - Y 3) ∧ 393273 ≤ 192 * (X 7 - X 5) + 923 * (Y 7 - Y 5) ∧ 543700 ≤ 991 * (X 8 - X 5) + 314 * (Y 8 - Y 5) ∧ 434594 ≤ (-433 : ℝ) * (X 8 - X 6) + 799 * (Y 8 - Y 6) ∧ 524005 ≤ 666 * (X 10 - X 6) + 798 * (Y 10 - Y 6) ∧ 463800 ≤ 799 * (X 8 - X 7) + (-609 : ℝ) * (Y 8 - Y 7) ∧ 675635 ≤ 1300 * (X 9 - X 7) + 238 * (Y 9 - Y 7) ∧ 553600 ≤ 501 * (X 9 - X 8) + 847 * (Y 9 - Y 8) ∧ 593200 ≤ 598 * (X 10 - X 9) + (-848 : ℝ) * (Y 10 - Y 9) ∧ 553600 ≤ 501 * (X 11 - X 10) + 847 * (Y 11 - Y 10) ∧ X 0 ≤ 62 := by
  have h0112 : 646500 ≤ 400 * (X 8 - X 1) + 1113 * (Y 8 - Y 1) := by
    have step := scaled_secant (a := 0) (b := 400) (c := 500) (d := 613)
      (dp 1 8 (by decide))
      (by linarith only [h0004, h0005, h0088, h0007, h0032, h0033, h0034, h0057])
      (by linarith only [h0004, h0005, h0088, h0007, h0032, h0033, h0034, h0057])
      (by linarith only [h0004, h0005, h0088, h0007, h0032, h0033, h0034, h0057])
      (by linarith only [h0004, h0005, h0088, h0007, h0032, h0033, h0034, h0057])
    linarith only [step]
  have h0116 : 634961 ≤ 1094 * (X 3 - X 2) + 1 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 493) (b := 601) (c := (-36 : ℝ)) (d := 37)
      (dp 2 3 (by decide))
      (by linarith only [h0071, h0081, h0010, h0087, h0082, h0013, h0014, h0084])
      (by linarith only [h0071, h0081, h0010, h0087, h0082, h0013, h0014, h0084])
      (by linarith only [h0071, h0081, h0010, h0087, h0082, h0013, h0014, h0084])
      (by linarith only [h0071, h0081, h0010, h0087, h0082, h0013, h0014, h0084])
    linarith only [step]
  have h0125 : 588400 ≤ 454 * (X 4 - X 3) + 926 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 100) (b := 354) (c := 426) (d := 500)
      (dp 3 4 (by decide))
      (by linarith only [h0082, h0013, h0014, h0084, h0016, h0017, h0085, h0019])
      (by linarith only [h0082, h0013, h0014, h0084, h0016, h0017, h0085, h0019])
      (by linarith only [h0082, h0013, h0014, h0084, h0016, h0017, h0085, h0019])
      (by linarith only [h0082, h0013, h0014, h0084, h0016, h0017, h0085, h0019])
    linarith only [step]
  have h0141 : 393273 ≤ 192 * (X 7 - X 5) + 923 * (Y 7 - Y 5) := by
    have step := scaled_secant (a := (-209 : ℝ)) (b := 401) (c := 186) (d := 737)
      (dp 5 7 (by decide))
      (by linarith only [h0020, h0094, h0090, h0023, h0028, h0063, h0092, h0031])
      (by linarith only [h0020, h0094, h0090, h0023, h0028, h0063, h0092, h0031])
      (by linarith only [h0020, h0094, h0090, h0023, h0028, h0063, h0092, h0031])
      (by linarith only [h0020, h0094, h0090, h0023, h0028, h0063, h0092, h0031])
    linarith only [step]
  have h0142 : 543700 ≤ 991 * (X 8 - X 5) + 314 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := 291) (b := 700) (c := 0) (d := 314)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0094, h0090, h0023, h0032, h0033, h0034, h0057])
      (by linarith only [h0020, h0094, h0090, h0023, h0032, h0033, h0034, h0057])
      (by linarith only [h0020, h0094, h0090, h0023, h0032, h0033, h0034, h0057])
      (by linarith only [h0020, h0094, h0090, h0023, h0032, h0033, h0034, h0057])
    linarith only [step]
  have h0147 : 434594 ≤ (-433 : ℝ) * (X 8 - X 6) + 799 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := (-500 : ℝ)) (b := 67) (c := 222) (d := 577)
      (dp 6 8 (by decide))
      (by linarith only [h0061, h0025, h0026, h0059, h0032, h0033, h0034, h0057])
      (by linarith only [h0061, h0025, h0026, h0059, h0032, h0033, h0034, h0057])
      (by linarith only [h0061, h0025, h0026, h0059, h0032, h0033, h0034, h0057])
      (by linarith only [h0061, h0025, h0026, h0059, h0032, h0033, h0034, h0057])
    linarith only [step]
  have h0149 : 524005 ≤ 666 * (X 10 - X 6) + 798 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 99) (b := 567) (c := 222) (d := 576)
      (dp 6 10 (by decide))
      (by linarith only [h0061, h0025, h0026, h0059, h0053, h0041, h0042, h0049])
      (by linarith only [h0061, h0025, h0026, h0059, h0053, h0041, h0042, h0049])
      (by linarith only [h0061, h0025, h0026, h0059, h0053, h0041, h0042, h0049])
      (by linarith only [h0061, h0025, h0026, h0059, h0053, h0041, h0042, h0049])
    linarith only [step]
  have h0151 : 463800 ≤ 799 * (X 8 - X 7) + (-609 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 99) (b := 700) (c := (-500 : ℝ)) (d := (-109 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0063, h0092, h0031, h0032, h0033, h0034, h0057])
      (by linarith only [h0028, h0063, h0092, h0031, h0032, h0033, h0034, h0057])
      (by linarith only [h0028, h0063, h0092, h0031, h0032, h0033, h0034, h0057])
      (by linarith only [h0028, h0063, h0092, h0031, h0032, h0033, h0034, h0057])
    linarith only [step]
  have h0152 : 675635 ≤ 1300 * (X 9 - X 7) + 238 * (Y 9 - Y 7) := by
    have step := scaled_secant (a := 399) (b := 901) (c := (-76 : ℝ)) (d := 314)
      (dp 7 9 (by decide))
      (by linarith only [h0028, h0063, h0092, h0031, h0036, h0052, h0050, h0039])
      (by linarith only [h0028, h0063, h0092, h0031, h0036, h0052, h0050, h0039])
      (by linarith only [h0028, h0063, h0092, h0031, h0036, h0052, h0050, h0039])
      (by linarith only [h0028, h0063, h0092, h0031, h0036, h0052, h0050, h0039])
    linarith only [step]
  have h0155 : 553600 ≤ 501 * (X 9 - X 8) + 847 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 100) (b := 401) (c := 347) (d := 500)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0033, h0034, h0057, h0036, h0052, h0050, h0039])
      (by linarith only [h0032, h0033, h0034, h0057, h0036, h0052, h0050, h0039])
      (by linarith only [h0032, h0033, h0034, h0057, h0036, h0052, h0050, h0039])
      (by linarith only [h0032, h0033, h0034, h0057, h0036, h0052, h0050, h0039])
    linarith only [step]
  have h0158 : 593200 ≤ 598 * (X 10 - X 9) + (-848 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 198) (b := 400) (c := (-500 : ℝ)) (d := (-348 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0052, h0050, h0039, h0053, h0041, h0042, h0049])
      (by linarith only [h0036, h0052, h0050, h0039, h0053, h0041, h0042, h0049])
      (by linarith only [h0036, h0052, h0050, h0039, h0053, h0041, h0042, h0049])
      (by linarith only [h0036, h0052, h0050, h0039, h0053, h0041, h0042, h0049])
    linarith only [step]
  have h0160 : 553600 ≤ 501 * (X 11 - X 10) + 847 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 401) (c := 347) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0053, h0041, h0042, h0049, h0044, h0045, h0055, h0047])
      (by linarith only [h0053, h0041, h0042, h0049, h0044, h0045, h0055, h0047])
      (by linarith only [h0053, h0041, h0042, h0049, h0044, h0045, h0055, h0047])
      (by linarith only [h0053, h0041, h0042, h0049, h0044, h0045, h0055, h0047])
    linarith only [step]
  have h0161 : X 0 ≤ 62 := by
    linarith only [h0007, h0010, h0013, h0017, h0019, h0095, h0096, h0106, h0116, h0125]
  exact ⟨h0112, h0116, h0125, h0141, h0142, h0147, h0149, h0151, h0152, h0155, h0158, h0160, h0161⟩

private theorem cut_212110122_06 (X Y : Fin 12 → ℝ)
    (h0000 : 0 ≤ X 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0032 : 500 ≤ X 8)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0052 : X 9 ≤ 901)
    (h0057 : Y 8 ≤ 1077)
    (h0071 : 599 ≤ X 2)
    (h0095 : 522000 ≤ 600 * (X 1 - X 0) + 764 * (Y 1 - Y 0))
    (h0106 : 588947 ≤ 452 * (X 2 - X 1) + (-928 : ℝ) * (Y 2 - Y 1))
    (h0109 : 526468 ≤ (-591 : ℝ) * (X 5 - X 1) + 799 * (Y 5 - Y 1))
    (h0110 : 433100 ≤ 833 * (X 6 - X 1) + 314 * (Y 6 - Y 1))
    (h0116 : 634961 ≤ 1094 * (X 3 - X 2) + 1 * (Y 3 - Y 2))
    (h0125 : 588400 ≤ 454 * (X 4 - X 3) + 926 * (Y 4 - Y 3))
    (h0142 : 543700 ≤ 991 * (X 8 - X 5) + 314 * (Y 8 - Y 5))
    (h0147 : 434594 ≤ (-433 : ℝ) * (X 8 - X 6) + 799 * (Y 8 - Y 6))
    (h0149 : 524005 ≤ 666 * (X 10 - X 6) + 798 * (Y 10 - Y 6))
    (h0155 : 553600 ≤ 501 * (X 9 - X 8) + 847 * (Y 9 - Y 8))
    (h0158 : 593200 ≤ 598 * (X 10 - X 9) + (-848 : ℝ) * (Y 10 - Y 9))
    : Y 0 ≤ 87 ∧ X 1 ≤ 344 ∧ 478 ≤ Y 1 ∧ X 2 ≤ 620 ∧ Y 2 ≤ 22 ∧ 1179 ≤ X 3 ∧ Y 3 ≤ 22 ∧ 1455 ≤ X 4 ∧ 478 ≤ Y 4 ∧ X 5 ≤ 100 ∧ 905 ≤ Y 5 ∧ 748 ≤ X 6 ∧ Y 6 ≤ 696 := by
  have h0162 : Y 0 ≤ 87 := by
    linarith only [h0000, h0007, h0010, h0013, h0017, h0019, h0095, h0106, h0116, h0125]
  have h0163 : X 1 ≤ 344 := by
    linarith only [h0007, h0010, h0013, h0017, h0019, h0106, h0116, h0125]
  have h0164 : 478 ≤ Y 1 := by
    linarith only [h0004, h0010, h0013, h0017, h0019, h0106, h0116, h0125]
  have h0165 : X 2 ≤ 620 := by
    linarith only [h0010, h0013, h0017, h0019, h0116, h0125]
  have h0166 : Y 2 ≤ 22 := by
    linarith only [h0004, h0007, h0013, h0017, h0019, h0106, h0116, h0125]
  have h0167 : 1179 ≤ X 3 := by
    linarith only [h0071, h0010, h0017, h0019, h0116, h0125]
  have h0168 : Y 3 ≤ 22 := by
    linarith only [h0071, h0010, h0017, h0019, h0116, h0125]
  have h0169 : 1455 ≤ X 4 := by
    linarith only [h0071, h0010, h0014, h0019, h0116, h0125]
  have h0170 : 478 ≤ Y 4 := by
    linarith only [h0071, h0010, h0014, h0017, h0116, h0125]
  have h0171 : X 5 ≤ 100 := by
    linarith only [h0007, h0010, h0013, h0017, h0019, h0034, h0052, h0039, h0106, h0109, h0116, h0125, h0142, h0155]
  have h0172 : 905 ≤ Y 5 := by
    linarith only [h0007, h0010, h0013, h0017, h0019, h0020, h0106, h0109, h0116, h0125]
  have h0173 : 748 ≤ X 6 := by
    linarith only [h0004, h0010, h0013, h0017, h0019, h0032, h0057, h0106, h0110, h0116, h0125, h0147]
  have h0174 : Y 6 ≤ 696 := by
    linarith only [h0032, h0057, h0039, h0041, h0147, h0149, h0155, h0158]
  exact ⟨h0162, h0163, h0164, h0165, h0166, h0167, h0168, h0169, h0170, h0171, h0172, h0173, h0174⟩

private theorem cut_212110122_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0025 : X 6 ≤ 1000)
    (h0026 : 500 ≤ Y 6)
    (h0032 : 500 ≤ X 8)
    (h0034 : 1000 ≤ Y 8)
    (h0036 : 800 ≤ X 9)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0052 : X 9 ≤ 901)
    (h0053 : 1099 ≤ X 10)
    (h0057 : Y 8 ≤ 1077)
    (h0106 : 588947 ≤ 452 * (X 2 - X 1) + (-928 : ℝ) * (Y 2 - Y 1))
    (h0109 : 526468 ≤ (-591 : ℝ) * (X 5 - X 1) + 799 * (Y 5 - Y 1))
    (h0112 : 646500 ≤ 400 * (X 8 - X 1) + 1113 * (Y 8 - Y 1))
    (h0116 : 634961 ≤ 1094 * (X 3 - X 2) + 1 * (Y 3 - Y 2))
    (h0125 : 588400 ≤ 454 * (X 4 - X 3) + 926 * (Y 4 - Y 3))
    (h0141 : 393273 ≤ 192 * (X 7 - X 5) + 923 * (Y 7 - Y 5))
    (h0142 : 543700 ≤ 991 * (X 8 - X 5) + 314 * (Y 8 - Y 5))
    (h0151 : 463800 ≤ 799 * (X 8 - X 7) + (-609 : ℝ) * (Y 8 - Y 7))
    (h0152 : 675635 ≤ 1300 * (X 9 - X 7) + 238 * (Y 9 - Y 7))
    (h0155 : 553600 ≤ 501 * (X 9 - X 8) + 847 * (Y 9 - Y 8))
    (h0158 : 593200 ≤ 598 * (X 10 - X 9) + (-848 : ℝ) * (Y 10 - Y 9))
    (h0160 : 553600 ≤ 501 * (X 11 - X 10) + 847 * (Y 11 - Y 10))
    (h0163 : X 1 ≤ 344)
    (h0164 : 478 ≤ Y 1)
    (h0171 : X 5 ≤ 100)
    (h0172 : 905 ≤ Y 5)
    (h0173 : 748 ≤ X 6)
    (h0174 : Y 6 ≤ 696)
    : X 7 ≤ 394 ∧ 1274 ≤ Y 7 ∧ X 8 ≤ 642 ∧ 1455 ≤ Y 9 ∧ Y 10 ≤ 1051 ∧ 1358 ≤ X 11 ∧ 840 ≤ X 6 ∧ Y 6 ≤ 593 ∧ X 5 ≤ 85 ∧ 557 ≤ X 8 := by
  have h0175 : X 7 ≤ 394 := by
    linarith only [h0034, h0052, h0039, h0151, h0152, h0155]
  have h0176 : 1274 ≤ Y 7 := by
    linarith only [h0007, h0010, h0013, h0017, h0019, h0020, h0034, h0052, h0039, h0106, h0109, h0116, h0125, h0141, h0151, h0155]
  have h0177 : X 8 ≤ 642 := by
    linarith only [h0034, h0052, h0039, h0155]
  have h0178 : 1455 ≤ Y 9 := by
    linarith only [h0010, h0013, h0017, h0019, h0020, h0034, h0041, h0042, h0106, h0109, h0112, h0116, h0125, h0142, h0155, h0158]
  have h0179 : Y 10 ≤ 1051 := by
    linarith only [h0036, h0039, h0045, h0047, h0158, h0160]
  have h0180 : 1358 ≤ X 11 := by
    linarith only [h0053, h0042, h0047, h0160]
  have h0181 : 540 < (X 6 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 1)) (b := 218) (dp 1 6 (by decide))
    · linarith only [h0163, h0173]
    · linarith only [h0164, h0007, h0026, h0174]
    · linarith only [h0164, h0007, h0026, h0174]
    · norm_num
  have h0182 : 840 ≤ X 6 := by
    linarith only [h0181, h0004]
  have h0183 : 458 < (Y 10 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 10 - X 6)) (b := 360) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0174, h0042]
    · linarith only [h0182, h0025, h0053, h0041]
    · linarith only [h0182, h0025, h0053, h0041]
    · norm_num
  have h0184 : Y 6 ≤ 593 := by
    linarith only [h0183, h0179]
  have h0185 : 557 < (X 8 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 5)) (b := 172) (dp 5 8 (by decide))
    · linarith only [h0171, h0032]
    · linarith only [h0172, h0023, h0034, h0057]
    · linarith only [h0172, h0023, h0034, h0057]
    · norm_num
  have h0186 : X 5 ≤ 85 := by
    linarith only [h0185, h0177]
  have h0187 : 557 ≤ X 8 := by
    linarith only [h0185, h0020]
  exact ⟨h0175, h0176, h0177, h0178, h0179, h0180, h0182, h0184, h0186, h0187⟩

private theorem cut_212110122_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0025 : X 6 ≤ 1000)
    (h0026 : 500 ≤ Y 6)
    (h0028 : 0 ≤ X 7)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0036 : 800 ≤ X 9)
    (h0039 : Y 9 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0052 : X 9 ≤ 901)
    (h0055 : 1423 ≤ Y 11)
    (h0057 : Y 8 ≤ 1077)
    (h0169 : 1455 ≤ X 4)
    (h0170 : 478 ≤ Y 4)
    (h0172 : 905 ≤ Y 5)
    (h0175 : X 7 ≤ 394)
    (h0176 : 1274 ≤ Y 7)
    (h0177 : X 8 ≤ 642)
    (h0178 : 1455 ≤ Y 9)
    (h0180 : 1358 ≤ X 11)
    (h0184 : Y 6 ≤ 593)
    (h0186 : X 5 ≤ 85)
    (h0187 : 557 ≤ X 8)
    : X 8 ≤ 602 ∧ 856 ≤ X 9 ∧ X 7 ≤ 303 ∧ 1403 ≤ Y 7 ∧ 1433 ≤ X 11 ∧ X 6 ≤ 929 ∧ 470 < (Y 9 - Y 8) ∧ Y 8 ≤ 1030 := by
  have h0188 : 299 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 500) (dp 8 9 (by decide))
    · linarith only [h0177, h0036]
    · linarith only [h0034, h0057, h0178, h0039]
    · linarith only [h0034, h0057, h0178, h0039]
    · norm_num
  have h0189 : X 8 ≤ 602 := by
    linarith only [h0188, h0052]
  have h0190 : 856 ≤ X 9 := by
    linarith only [h0188, h0187]
  have h0191 : 299 < (X 8 - X 7) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 7)) (b := 500) (dp 7 8 (by decide))
    · linarith only [h0175, h0187]
    · linarith only [h0176, h0031, h0034, h0057]
    · linarith only [h0176, h0031, h0034, h0057]
    · norm_num
  have h0192 : X 7 ≤ 303 := by
    linarith only [h0191, h0189]
  have h0193 : 498 < (Y 7 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 7 - X 5)) (b := 303) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0176]
    · linarith only [h0020, h0186, h0028, h0192]
    · linarith only [h0020, h0186, h0028, h0192]
    · norm_num
  have h0194 : 1403 ≤ Y 7 := by
    linarith only [h0193, h0172]
  have h0195 : 577 < (X 11 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 9)) (b := 77) (dp 9 11 (by decide))
    · linarith only [h0052, h0180]
    · linarith only [h0178, h0039, h0055, h0047]
    · linarith only [h0178, h0039, h0055, h0047]
    · norm_num
  have h0196 : 1433 ≤ X 11 := by
    linarith only [h0195, h0190]
  have h0197 : 571 < (X 4 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 6)) (b := 115) (dp 6 4 (by decide))
    · linarith only [h0025, h0169]
    · linarith only [h0026, h0184, h0170, h0019]
    · linarith only [h0026, h0184, h0170, h0019]
    · norm_num
  have h0198 : X 6 ≤ 929 := by
    linarith only [h0197, h0017]
  have h0199 : 470 < (Y 9 - Y 8) := by
    apply directed_gap (s := 100) (v := (X 9 - X 8)) (b := 344) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0057, h0178]
    · linarith only [h0187, h0189, h0190, h0052]
    · linarith only [h0187, h0189, h0190, h0052]
    · norm_num
  have h0200 : Y 8 ≤ 1030 := by
    linarith only [h0199, h0039]
  exact ⟨h0189, h0190, h0192, h0194, h0196, h0198, h0199, h0200⟩

private theorem cut_212110122_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0052 : X 9 ≤ 901)
    (h0053 : 1099 ≤ X 10)
    (h0055 : 1423 ≤ Y 11)
    (h0161 : X 0 ≤ 62)
    (h0162 : Y 0 ≤ 87)
    (h0163 : X 1 ≤ 344)
    (h0164 : 478 ≤ Y 1)
    (h0172 : 905 ≤ Y 5)
    (h0179 : Y 10 ≤ 1051)
    (h0186 : X 5 ≤ 85)
    (h0187 : 557 ≤ X 8)
    (h0189 : X 8 ≤ 602)
    (h0190 : 856 ≤ X 9)
    (h0196 : 1433 ≤ X 11)
    (h0199 : 470 < (Y 9 - Y 8))
    (h0200 : Y 8 ≤ 1030)
    : 1470 ≤ Y 9 ∧ X 5 ≤ 33 ∧ 569 ≤ X 8 ∧ Y 0 ≤ 30 ∧ 1155 ≤ X 10 ∧ Y 10 ≤ 1030 ∧ 1470 ≤ Y 11 ∧ 948 ≤ Y 5 := by
  have h0201 : 1470 ≤ Y 9 := by
    linarith only [h0199, h0034]
  have h0202 : 569 < (X 8 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 5)) (b := 125) (dp 5 8 (by decide))
    · linarith only [h0186, h0187]
    · linarith only [h0172, h0023, h0034, h0200]
    · linarith only [h0172, h0023, h0034, h0200]
    · norm_num
  have h0203 : X 5 ≤ 33 := by
    linarith only [h0202, h0189]
  have h0204 : 569 ≤ X 8 := by
    linarith only [h0202, h0020]
  have h0205 : 470 < (Y 1 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 1 - X 0)) (b := 344) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0162, h0164]
    · linarith only [h0000, h0161, h0004, h0163]
    · linarith only [h0000, h0161, h0004, h0163]
    · norm_num
  have h0206 : Y 0 ≤ 30 := by
    linarith only [h0205, h0007]
  have h0207 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0052, h0053]
    · linarith only [h0201, h0039, h0042, h0179]
    · linarith only [h0201, h0039, h0042, h0179]
    · norm_num
  have h0208 : 1155 ≤ X 10 := by
    linarith only [h0207, h0190]
  have h0209 : 470 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 345) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0179, h0055]
    · linarith only [h0208, h0041, h0196, h0045]
    · linarith only [h0208, h0041, h0196, h0045]
    · norm_num
  have h0210 : Y 10 ≤ 1030 := by
    linarith only [h0209, h0047]
  have h0211 : 1470 ≤ Y 11 := by
    linarith only [h0209, h0042]
  have h0212 : 470 < (Y 5 - Y 1) := by
    apply directed_gap (s := 100) (v := (X 5 - X 1)) (b := 344) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0172]
    · linarith only [h0004, h0163, h0020, h0203]
    · linarith only [h0004, h0163, h0020, h0203]
    · norm_num
  have h0213 : 948 ≤ Y 5 := by
    linarith only [h0212, h0164]
  exact ⟨h0201, h0203, h0204, h0206, h0208, h0210, h0211, h0213⟩

private theorem cut_212110122_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0026 : 500 ≤ Y 6)
    (h0028 : 0 ≤ X 7)
    (h0031 : Y 7 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0071 : 599 ≤ X 2)
    (h0161 : X 0 ≤ 62)
    (h0163 : X 1 ≤ 344)
    (h0164 : 478 ≤ Y 1)
    (h0165 : X 2 ≤ 620)
    (h0166 : Y 2 ≤ 22)
    (h0167 : 1179 ≤ X 3)
    (h0168 : Y 3 ≤ 22)
    (h0169 : 1455 ≤ X 4)
    (h0170 : 478 ≤ Y 4)
    (h0182 : 840 ≤ X 6)
    (h0184 : Y 6 ≤ 593)
    (h0192 : X 7 ≤ 303)
    (h0194 : 1403 ≤ Y 7)
    (h0198 : X 6 ≤ 929)
    (h0203 : X 5 ≤ 33)
    (h0206 : Y 0 ≤ 30)
    (h0208 : 1155 ≤ X 10)
    (h0210 : Y 10 ≤ 1030)
    (h0213 : 948 ≤ Y 5)
    : 187 ≤ X 7 ∧ 1446 ≤ Y 7 ∧ 871 ≤ X 6 ∧ Y 6 ≤ 549 ∧ 1478 ≤ X 4 ∧ 654128 ≤ 606 * (X 1 - X 0) + 948 * (Y 1 - Y 0) := by
  have h0214 : 187 < (X 7 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 5)) (b := 552) (dp 5 7 (by decide))
    · linarith only [h0203, h0028]
    · linarith only [h0213, h0023, h0194, h0031]
    · linarith only [h0213, h0023, h0194, h0031]
    · norm_num
  have h0215 : 187 ≤ X 7 := by
    linarith only [h0214, h0020]
  have h0216 : 498 < (Y 7 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 7 - X 5)) (b := 303) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0194]
    · linarith only [h0020, h0203, h0215, h0192]
    · linarith only [h0020, h0203, h0215, h0192]
    · norm_num
  have h0217 : 1446 ≤ Y 7 := by
    linarith only [h0216, h0213]
  have h0218 : 571 < (X 6 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 1)) (b := 115) (dp 1 6 (by decide))
    · linarith only [h0163, h0182]
    · linarith only [h0164, h0007, h0026, h0184]
    · linarith only [h0164, h0007, h0026, h0184]
    · norm_num
  have h0219 : 871 ≤ X 6 := by
    linarith only [h0218, h0004]
  have h0220 : 481 < (Y 10 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 10 - X 6)) (b := 329) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0184, h0042]
    · linarith only [h0219, h0198, h0208, h0041]
    · linarith only [h0219, h0198, h0208, h0041]
    · norm_num
  have h0221 : Y 6 ≤ 549 := by
    linarith only [h0220, h0210]
  have h0222 : 582 < (X 2 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 0)) (b := 30) (dp 0 2 (by decide))
    · linarith only [h0161, h0071]
    · linarith only [h0002, h0206, h0010, h0166]
    · linarith only [h0002, h0206, h0010, h0166]
    · norm_num
  have h0223 : X 0 ≤ 38 := by
    linarith only [h0222, h0165]
  have h0224 : 299 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 500) (dp 3 4 (by decide))
    · linarith only [h0013, h0169]
    · linarith only [h0014, h0168, h0170, h0019]
    · linarith only [h0014, h0168, h0170, h0019]
    · norm_num
  have h0225 : 1478 ≤ X 4 := by
    linarith only [h0224, h0167]
  have h0226 : 654128 ≤ 606 * (X 1 - X 0) + 948 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 262) (b := 344) (c := 448) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0223, h0002, h0206, h0004, h0163, h0164, h0007])
      (by linarith only [h0000, h0223, h0002, h0206, h0004, h0163, h0164, h0007])
      (by linarith only [h0000, h0223, h0002, h0206, h0004, h0163, h0164, h0007])
      (by linarith only [h0000, h0223, h0002, h0206, h0004, h0163, h0164, h0007])
    linarith only [step]
  exact ⟨h0215, h0217, h0219, h0221, h0225, h0226⟩

private theorem cut_212110122_11 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0071 : 599 ≤ X 2)
    (h0163 : X 1 ≤ 344)
    (h0164 : 478 ≤ Y 1)
    (h0165 : X 2 ≤ 620)
    (h0166 : Y 2 ≤ 22)
    (h0167 : 1179 ≤ X 3)
    (h0168 : Y 3 ≤ 22)
    (h0170 : 478 ≤ Y 4)
    (h0189 : X 8 ≤ 602)
    (h0192 : X 7 ≤ 303)
    (h0198 : X 6 ≤ 929)
    (h0200 : Y 8 ≤ 1030)
    (h0203 : X 5 ≤ 33)
    (h0204 : 569 ≤ X 8)
    (h0208 : 1155 ≤ X 10)
    (h0210 : Y 10 ≤ 1030)
    (h0213 : 948 ≤ Y 5)
    (h0215 : 187 ≤ X 7)
    (h0217 : 1446 ≤ Y 7)
    (h0219 : 871 ≤ X 6)
    (h0221 : Y 6 ≤ 549)
    (h0225 : 1478 ≤ X 4)
    : 649600 ≤ 575 * (X 2 - X 1) + (-956 : ℝ) * (Y 2 - Y 1) ∧ 665704 ≤ (-611 : ℝ) * (X 5 - X 1) + 970 * (Y 5 - Y 1) ∧ 671483 ≤ 1156 * (X 6 - X 1) + 71 * (Y 6 - Y 1) ∧ 683950 ≤ 527 * (X 8 - X 1) + 1052 * (Y 8 - Y 1) ∧ 675475 ≤ 1160 * (X 3 - X 2) + 0 * (Y 3 - Y 2) ∧ 685252 ≤ 581 * (X 6 - X 2) + 1027 * (Y 6 - Y 2) ∧ 657238 ≤ 599 * (X 4 - X 3) + 956 * (Y 4 - Y 3) ∧ 684672 ≤ (-579 : ℝ) * (X 6 - X 3) + 1027 * (Y 6 - Y 3) ∧ 711910 ≤ (-623 : ℝ) * (X 10 - X 4) + 1052 * (Y 10 - Y 4) ∧ 632854 ≤ 457 * (X 7 - X 5) + 998 * (Y 7 - Y 5) ∧ 662672 ≤ 1138 * (X 8 - X 5) + 82 * (Y 8 - Y 5) ∧ 675870 ≤ (-629 : ℝ) * (X 8 - X 6) + 981 * (Y 8 - Y 6) ∧ 653384 ≤ 555 * (X 10 - X 6) + 981 * (Y 10 - Y 6) := by
  have h0237 : 649600 ≤ 575 * (X 2 - X 1) + (-956 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 255) (b := 320) (c := (-500 : ℝ)) (d := (-456 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0163, h0164, h0007, h0071, h0165, h0010, h0166])
      (by linarith only [h0004, h0163, h0164, h0007, h0071, h0165, h0010, h0166])
      (by linarith only [h0004, h0163, h0164, h0007, h0071, h0165, h0010, h0166])
      (by linarith only [h0004, h0163, h0164, h0007, h0071, h0165, h0010, h0166])
    linarith only [step]
  have h0240 : 665704 ≤ (-611 : ℝ) * (X 5 - X 1) + 970 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-344 : ℝ)) (b := (-267 : ℝ)) (c := 448) (d := 522)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0163, h0164, h0007, h0020, h0203, h0213, h0023])
      (by linarith only [h0004, h0163, h0164, h0007, h0020, h0203, h0213, h0023])
      (by linarith only [h0004, h0163, h0164, h0007, h0020, h0203, h0213, h0023])
      (by linarith only [h0004, h0163, h0164, h0007, h0020, h0203, h0213, h0023])
    linarith only [step]
  have h0241 : 671483 ≤ 1156 * (X 6 - X 1) + 71 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 527) (b := 629) (c := 0) (d := 71)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0163, h0164, h0007, h0219, h0198, h0026, h0221])
      (by linarith only [h0004, h0163, h0164, h0007, h0219, h0198, h0026, h0221])
      (by linarith only [h0004, h0163, h0164, h0007, h0219, h0198, h0026, h0221])
      (by linarith only [h0004, h0163, h0164, h0007, h0219, h0198, h0026, h0221])
    linarith only [step]
  have h0243 : 683950 ≤ 527 * (X 8 - X 1) + 1052 * (Y 8 - Y 1) := by
    have step := scaled_secant (a := 225) (b := 302) (c := 500) (d := 552)
      (dp 1 8 (by decide))
      (by linarith only [h0004, h0163, h0164, h0007, h0204, h0189, h0034, h0200])
      (by linarith only [h0004, h0163, h0164, h0007, h0204, h0189, h0034, h0200])
      (by linarith only [h0004, h0163, h0164, h0007, h0204, h0189, h0034, h0200])
      (by linarith only [h0004, h0163, h0164, h0007, h0204, h0189, h0034, h0200])
    linarith only [step]
  have h0247 : 675475 ≤ 1160 * (X 3 - X 2) + 0 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 559) (b := 601) (c := (-22 : ℝ)) (d := 22)
      (dp 2 3 (by decide))
      (by linarith only [h0071, h0165, h0010, h0166, h0167, h0013, h0014, h0168])
      (by linarith only [h0071, h0165, h0010, h0166, h0167, h0013, h0014, h0168])
      (by linarith only [h0071, h0165, h0010, h0166, h0167, h0013, h0014, h0168])
      (by linarith only [h0071, h0165, h0010, h0166, h0167, h0013, h0014, h0168])
    linarith only [step]
  have h0250 : 685252 ≤ 581 * (X 6 - X 2) + 1027 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := 251) (b := 330) (c := 478) (d := 549)
      (dp 2 6 (by decide))
      (by linarith only [h0071, h0165, h0010, h0166, h0219, h0198, h0026, h0221])
      (by linarith only [h0071, h0165, h0010, h0166, h0219, h0198, h0026, h0221])
      (by linarith only [h0071, h0165, h0010, h0166, h0219, h0198, h0026, h0221])
      (by linarith only [h0071, h0165, h0010, h0166, h0219, h0198, h0026, h0221])
    linarith only [step]
  have h0256 : 657238 ≤ 599 * (X 4 - X 3) + 956 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 278) (b := 321) (c := 456) (d := 500)
      (dp 3 4 (by decide))
      (by linarith only [h0167, h0013, h0014, h0168, h0225, h0017, h0170, h0019])
      (by linarith only [h0167, h0013, h0014, h0168, h0225, h0017, h0170, h0019])
      (by linarith only [h0167, h0013, h0014, h0168, h0225, h0017, h0170, h0019])
      (by linarith only [h0167, h0013, h0014, h0168, h0225, h0017, h0170, h0019])
    linarith only [step]
  have h0258 : 684672 ≤ (-579 : ℝ) * (X 6 - X 3) + 1027 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-329 : ℝ)) (b := (-250 : ℝ)) (c := 478) (d := 549)
      (dp 3 6 (by decide))
      (by linarith only [h0167, h0013, h0014, h0168, h0219, h0198, h0026, h0221])
      (by linarith only [h0167, h0013, h0014, h0168, h0219, h0198, h0026, h0221])
      (by linarith only [h0167, h0013, h0014, h0168, h0219, h0198, h0026, h0221])
      (by linarith only [h0167, h0013, h0014, h0168, h0219, h0198, h0026, h0221])
    linarith only [step]
  have h0269 : 711910 ≤ (-623 : ℝ) * (X 10 - X 4) + 1052 * (Y 10 - Y 4) := by
    have step := scaled_secant (a := (-345 : ℝ)) (b := (-278 : ℝ)) (c := 500) (d := 552)
      (dp 4 10 (by decide))
      (by linarith only [h0225, h0017, h0170, h0019, h0208, h0041, h0042, h0210])
      (by linarith only [h0225, h0017, h0170, h0019, h0208, h0041, h0042, h0210])
      (by linarith only [h0225, h0017, h0170, h0019, h0208, h0041, h0042, h0210])
      (by linarith only [h0225, h0017, h0170, h0019, h0208, h0041, h0042, h0210])
    linarith only [step]
  have h0272 : 632854 ≤ 457 * (X 7 - X 5) + 998 * (Y 7 - Y 5) := by
    have step := scaled_secant (a := 154) (b := 303) (c := 446) (d := 552)
      (dp 5 7 (by decide))
      (by linarith only [h0020, h0203, h0213, h0023, h0215, h0192, h0217, h0031])
      (by linarith only [h0020, h0203, h0213, h0023, h0215, h0192, h0217, h0031])
      (by linarith only [h0020, h0203, h0213, h0023, h0215, h0192, h0217, h0031])
      (by linarith only [h0020, h0203, h0213, h0023, h0215, h0192, h0217, h0031])
    linarith only [step]
  have h0273 : 662672 ≤ 1138 * (X 8 - X 5) + 82 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := 536) (b := 602) (c := 0) (d := 82)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0203, h0213, h0023, h0204, h0189, h0034, h0200])
      (by linarith only [h0020, h0203, h0213, h0023, h0204, h0189, h0034, h0200])
      (by linarith only [h0020, h0203, h0213, h0023, h0204, h0189, h0034, h0200])
      (by linarith only [h0020, h0203, h0213, h0023, h0204, h0189, h0034, h0200])
    linarith only [step]
  have h0278 : 675870 ≤ (-629 : ℝ) * (X 8 - X 6) + 981 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := (-360 : ℝ)) (b := (-269 : ℝ)) (c := 451) (d := 530)
      (dp 6 8 (by decide))
      (by linarith only [h0219, h0198, h0026, h0221, h0204, h0189, h0034, h0200])
      (by linarith only [h0219, h0198, h0026, h0221, h0204, h0189, h0034, h0200])
      (by linarith only [h0219, h0198, h0026, h0221, h0204, h0189, h0034, h0200])
      (by linarith only [h0219, h0198, h0026, h0221, h0204, h0189, h0034, h0200])
    linarith only [step]
  have h0280 : 653384 ≤ 555 * (X 10 - X 6) + 981 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 226) (b := 329) (c := 451) (d := 530)
      (dp 6 10 (by decide))
      (by linarith only [h0219, h0198, h0026, h0221, h0208, h0041, h0042, h0210])
      (by linarith only [h0219, h0198, h0026, h0221, h0208, h0041, h0042, h0210])
      (by linarith only [h0219, h0198, h0026, h0221, h0208, h0041, h0042, h0210])
      (by linarith only [h0219, h0198, h0026, h0221, h0208, h0041, h0042, h0210])
    linarith only [step]
  exact ⟨h0237, h0240, h0241, h0243, h0247, h0250, h0256, h0258, h0269, h0272, h0273, h0278, h0280⟩

private theorem cut_212110122_12 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0052 : X 9 ≤ 901)
    (h0071 : 599 ≤ X 2)
    (h0189 : X 8 ≤ 602)
    (h0190 : 856 ≤ X 9)
    (h0192 : X 7 ≤ 303)
    (h0196 : 1433 ≤ X 11)
    (h0200 : Y 8 ≤ 1030)
    (h0201 : 1470 ≤ Y 9)
    (h0204 : 569 ≤ X 8)
    (h0208 : 1155 ≤ X 10)
    (h0210 : Y 10 ≤ 1030)
    (h0211 : 1470 ≤ Y 11)
    (h0215 : 187 ≤ X 7)
    (h0217 : 1446 ≤ Y 7)
    (h0226 : 654128 ≤ 606 * (X 1 - X 0) + 948 * (Y 1 - Y 0))
    (h0237 : 649600 ≤ 575 * (X 2 - X 1) + (-956 : ℝ) * (Y 2 - Y 1))
    (h0240 : 665704 ≤ (-611 : ℝ) * (X 5 - X 1) + 970 * (Y 5 - Y 1))
    (h0241 : 671483 ≤ 1156 * (X 6 - X 1) + 71 * (Y 6 - Y 1))
    (h0243 : 683950 ≤ 527 * (X 8 - X 1) + 1052 * (Y 8 - Y 1))
    (h0247 : 675475 ≤ 1160 * (X 3 - X 2) + 0 * (Y 3 - Y 2))
    (h0250 : 685252 ≤ 581 * (X 6 - X 2) + 1027 * (Y 6 - Y 2))
    (h0256 : 657238 ≤ 599 * (X 4 - X 3) + 956 * (Y 4 - Y 3))
    (h0258 : 684672 ≤ (-579 : ℝ) * (X 6 - X 3) + 1027 * (Y 6 - Y 3))
    (h0269 : 711910 ≤ (-623 : ℝ) * (X 10 - X 4) + 1052 * (Y 10 - Y 4))
    (h0272 : 632854 ≤ 457 * (X 7 - X 5) + 998 * (Y 7 - Y 5))
    (h0273 : 662672 ≤ 1138 * (X 8 - X 5) + 82 * (Y 8 - Y 5))
    (h0278 : 675870 ≤ (-629 : ℝ) * (X 8 - X 6) + 981 * (Y 8 - Y 6))
    (h0280 : 653384 ≤ 555 * (X 10 - X 6) + 981 * (Y 10 - Y 6))
    : 658390 ≤ 681 * (X 8 - X 7) + (-916 : ℝ) * (Y 8 - Y 7) ∧ 644328 ≤ 586 * (X 9 - X 8) + 940 * (Y 9 - Y 8) ∧ 647376 ≤ 598 * (X 10 - X 9) + (-940 : ℝ) * (Y 10 - Y 9) ∧ 640385 ≤ 578 * (X 11 - X 10) + 940 * (Y 11 - Y 10) ∧ X 0 ≤ 13 ∧ Y 0 ≤ 9 ∧ X 1 ≤ 313 ∧ 493 ≤ Y 1 ∧ X 2 ≤ 617 ∧ Y 2 ≤ 6 ∧ 1181 ≤ X 3 ∧ Y 3 ≤ 11 ∧ 1484 ≤ X 4 := by
  have h0282 : 658390 ≤ 681 * (X 8 - X 7) + (-916 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 266) (b := 415) (c := (-500 : ℝ)) (d := (-416 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0215, h0192, h0217, h0031, h0204, h0189, h0034, h0200])
      (by linarith only [h0215, h0192, h0217, h0031, h0204, h0189, h0034, h0200])
      (by linarith only [h0215, h0192, h0217, h0031, h0204, h0189, h0034, h0200])
      (by linarith only [h0215, h0192, h0217, h0031, h0204, h0189, h0034, h0200])
    linarith only [step]
  have h0286 : 644328 ≤ 586 * (X 9 - X 8) + 940 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 254) (b := 332) (c := 440) (d := 500)
      (dp 8 9 (by decide))
      (by linarith only [h0204, h0189, h0034, h0200, h0190, h0052, h0201, h0039])
      (by linarith only [h0204, h0189, h0034, h0200, h0190, h0052, h0201, h0039])
      (by linarith only [h0204, h0189, h0034, h0200, h0190, h0052, h0201, h0039])
      (by linarith only [h0204, h0189, h0034, h0200, h0190, h0052, h0201, h0039])
    linarith only [step]
  have h0289 : 647376 ≤ 598 * (X 10 - X 9) + (-940 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 254) (b := 344) (c := (-500 : ℝ)) (d := (-440 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0190, h0052, h0201, h0039, h0208, h0041, h0042, h0210])
      (by linarith only [h0190, h0052, h0201, h0039, h0208, h0041, h0042, h0210])
      (by linarith only [h0190, h0052, h0201, h0039, h0208, h0041, h0042, h0210])
      (by linarith only [h0190, h0052, h0201, h0039, h0208, h0041, h0042, h0210])
    linarith only [step]
  have h0291 : 640385 ≤ 578 * (X 11 - X 10) + 940 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 233) (b := 345) (c := 440) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0208, h0041, h0042, h0210, h0196, h0045, h0211, h0047])
      (by linarith only [h0208, h0041, h0042, h0210, h0196, h0045, h0211, h0047])
      (by linarith only [h0208, h0041, h0042, h0210, h0196, h0045, h0211, h0047])
      (by linarith only [h0208, h0041, h0042, h0210, h0196, h0045, h0211, h0047])
    linarith only [step]
  have h0292 : X 0 ≤ 13 := by
    linarith only [h0002, h0010, h0020, h0052, h0039, h0041, h0226, h0237, h0240, h0241, h0243, h0250, h0273, h0280, h0286, h0289]
  have h0293 : Y 0 ≤ 9 := by
    linarith only [h0000, h0010, h0020, h0052, h0039, h0041, h0226, h0237, h0240, h0241, h0243, h0250, h0273, h0280, h0286, h0289]
  have h0294 : X 1 ≤ 313 := by
    linarith only [h0010, h0020, h0039, h0041, h0045, h0047, h0237, h0240, h0241, h0243, h0250, h0273, h0280, h0286, h0289, h0291]
  have h0295 : 493 ≤ Y 1 := by
    linarith only [h0000, h0002, h0010, h0020, h0039, h0045, h0047, h0226, h0237, h0240, h0243, h0250, h0273, h0278, h0280, h0286, h0289, h0291]
  have h0296 : X 2 ≤ 617 := by
    linarith only [h0000, h0002, h0010, h0020, h0039, h0045, h0047, h0226, h0237, h0240, h0243, h0250, h0273, h0278, h0280, h0286, h0289, h0291]
  have h0297 : Y 2 ≤ 6 := by
    linarith only [h0004, h0007, h0020, h0031, h0039, h0045, h0047, h0237, h0240, h0243, h0250, h0272, h0278, h0280, h0282, h0286, h0289, h0291]
  have h0298 : 1181 ≤ X 3 := by
    linarith only [h0071, h0247]
  have h0299 : Y 3 ≤ 11 := by
    linarith only [h0007, h0010, h0017, h0019, h0020, h0031, h0052, h0039, h0041, h0237, h0240, h0247, h0256, h0258, h0272, h0278, h0280, h0282, h0286, h0289]
  have h0300 : 1484 ≤ X 4 := by
    linarith only [h0000, h0002, h0004, h0010, h0014, h0020, h0031, h0039, h0045, h0047, h0226, h0237, h0240, h0243, h0247, h0256, h0269, h0272, h0282, h0286, h0289, h0291]
  exact ⟨h0282, h0286, h0289, h0291, h0292, h0293, h0294, h0295, h0296, h0297, h0298, h0299, h0300⟩

private theorem cut_212110122_13 (X Y : Fin 12 → ℝ)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0020 : 0 ≤ X 5)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0052 : X 9 ≤ 901)
    (h0071 : 599 ≤ X 2)
    (h0192 : X 7 ≤ 303)
    (h0226 : 654128 ≤ 606 * (X 1 - X 0) + 948 * (Y 1 - Y 0))
    (h0237 : 649600 ≤ 575 * (X 2 - X 1) + (-956 : ℝ) * (Y 2 - Y 1))
    (h0240 : 665704 ≤ (-611 : ℝ) * (X 5 - X 1) + 970 * (Y 5 - Y 1))
    (h0241 : 671483 ≤ 1156 * (X 6 - X 1) + 71 * (Y 6 - Y 1))
    (h0243 : 683950 ≤ 527 * (X 8 - X 1) + 1052 * (Y 8 - Y 1))
    (h0247 : 675475 ≤ 1160 * (X 3 - X 2) + 0 * (Y 3 - Y 2))
    (h0250 : 685252 ≤ 581 * (X 6 - X 2) + 1027 * (Y 6 - Y 2))
    (h0256 : 657238 ≤ 599 * (X 4 - X 3) + 956 * (Y 4 - Y 3))
    (h0258 : 684672 ≤ (-579 : ℝ) * (X 6 - X 3) + 1027 * (Y 6 - Y 3))
    (h0272 : 632854 ≤ 457 * (X 7 - X 5) + 998 * (Y 7 - Y 5))
    (h0273 : 662672 ≤ 1138 * (X 8 - X 5) + 82 * (Y 8 - Y 5))
    (h0278 : 675870 ≤ (-629 : ℝ) * (X 8 - X 6) + 981 * (Y 8 - Y 6))
    (h0280 : 653384 ≤ 555 * (X 10 - X 6) + 981 * (Y 10 - Y 6))
    (h0282 : 658390 ≤ 681 * (X 8 - X 7) + (-916 : ℝ) * (Y 8 - Y 7))
    (h0286 : 644328 ≤ 586 * (X 9 - X 8) + 940 * (Y 9 - Y 8))
    (h0289 : 647376 ≤ 598 * (X 10 - X 9) + (-940 : ℝ) * (Y 10 - Y 9))
    (h0291 : 640385 ≤ 578 * (X 11 - X 10) + 940 * (Y 11 - Y 10))
    : 487 ≤ Y 4 ∧ X 5 ≤ 18 ∧ 985 ≤ Y 5 ∧ 881 ≤ X 6 ∧ X 6 ≤ 909 ∧ Y 6 ≤ 517 ∧ 262 ≤ X 7 ∧ 1487 ≤ Y 7 ∧ 580 ≤ X 8 ∧ Y 8 ≤ 1015 ∧ 888 ≤ X 9 ∧ 1495 ≤ Y 9 ∧ 1189 ≤ X 10 := by
  have h0301 : 487 ≤ Y 4 := by
    linarith only [h0071, h0014, h0017, h0247, h0256]
  have h0302 : X 5 ≤ 18 := by
    linarith only [h0010, h0192, h0031, h0034, h0039, h0045, h0047, h0237, h0240, h0243, h0250, h0272, h0273, h0278, h0280, h0286, h0289, h0291]
  have h0303 : 985 ≤ Y 5 := by
    linarith only [h0000, h0002, h0010, h0020, h0039, h0045, h0047, h0226, h0237, h0240, h0243, h0250, h0273, h0278, h0280, h0286, h0289, h0291]
  have h0304 : 881 ≤ X 6 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0052, h0039, h0226, h0237, h0240, h0241, h0250, h0272, h0278, h0282, h0286]
  have h0305 : X 6 ≤ 909 := by
    linarith only [h0000, h0002, h0010, h0013, h0014, h0020, h0039, h0045, h0047, h0226, h0237, h0240, h0243, h0250, h0258, h0273, h0280, h0286, h0289, h0291]
  have h0306 : Y 6 ≤ 517 := by
    linarith only [h0000, h0002, h0020, h0031, h0039, h0045, h0047, h0226, h0240, h0241, h0272, h0273, h0278, h0280, h0282, h0286, h0289, h0291]
  have h0307 : 262 ≤ X 7 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0226, h0237, h0240, h0243, h0250, h0272, h0273, h0278, h0280, h0286, h0289, h0291]
  have h0308 : 1487 ≤ Y 7 := by
    linarith only [h0010, h0020, h0034, h0039, h0041, h0045, h0047, h0237, h0240, h0243, h0250, h0272, h0278, h0280, h0282, h0286, h0289, h0291]
  have h0309 : 580 ≤ X 8 := by
    linarith only [h0010, h0020, h0039, h0041, h0045, h0047, h0237, h0240, h0241, h0243, h0250, h0273, h0280, h0286, h0289, h0291]
  have h0310 : Y 8 ≤ 1015 := by
    linarith only [h0010, h0020, h0052, h0039, h0041, h0237, h0240, h0241, h0243, h0250, h0273, h0280, h0286, h0289]
  have h0311 : 888 ≤ X 9 := by
    linarith only [h0000, h0002, h0010, h0020, h0039, h0045, h0047, h0226, h0237, h0240, h0243, h0250, h0273, h0278, h0280, h0286, h0289, h0291]
  have h0312 : 1495 ≤ Y 9 := by
    linarith only [h0000, h0002, h0010, h0020, h0041, h0042, h0226, h0237, h0240, h0243, h0250, h0273, h0278, h0280, h0286, h0289]
  have h0313 : 1189 ≤ X 10 := by
    linarith only [h0000, h0002, h0004, h0010, h0020, h0031, h0039, h0226, h0237, h0240, h0243, h0250, h0272, h0278, h0280, h0282, h0286, h0289]
  exact ⟨h0301, h0302, h0303, h0304, h0305, h0306, h0307, h0308, h0309, h0310, h0311, h0312, h0313⟩

private theorem cut_212110122_14 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0052 : X 9 ≤ 901)
    (h0189 : X 8 ≤ 602)
    (h0226 : 654128 ≤ 606 * (X 1 - X 0) + 948 * (Y 1 - Y 0))
    (h0237 : 649600 ≤ 575 * (X 2 - X 1) + (-956 : ℝ) * (Y 2 - Y 1))
    (h0240 : 665704 ≤ (-611 : ℝ) * (X 5 - X 1) + 970 * (Y 5 - Y 1))
    (h0243 : 683950 ≤ 527 * (X 8 - X 1) + 1052 * (Y 8 - Y 1))
    (h0250 : 685252 ≤ 581 * (X 6 - X 2) + 1027 * (Y 6 - Y 2))
    (h0272 : 632854 ≤ 457 * (X 7 - X 5) + 998 * (Y 7 - Y 5))
    (h0273 : 662672 ≤ 1138 * (X 8 - X 5) + 82 * (Y 8 - Y 5))
    (h0278 : 675870 ≤ (-629 : ℝ) * (X 8 - X 6) + 981 * (Y 8 - Y 6))
    (h0280 : 653384 ≤ 555 * (X 10 - X 6) + 981 * (Y 10 - Y 6))
    (h0282 : 658390 ≤ 681 * (X 8 - X 7) + (-916 : ℝ) * (Y 8 - Y 7))
    (h0286 : 644328 ≤ 586 * (X 9 - X 8) + 940 * (Y 9 - Y 8))
    (h0289 : 647376 ≤ 598 * (X 10 - X 9) + (-940 : ℝ) * (Y 10 - Y 9))
    (h0291 : 640385 ≤ 578 * (X 11 - X 10) + 940 * (Y 11 - Y 10))
    (h0302 : X 5 ≤ 18)
    (h0303 : 985 ≤ Y 5)
    (h0307 : 262 ≤ X 7)
    (h0308 : 1487 ≤ Y 7)
    (h0309 : 580 ≤ X 8)
    (h0310 : Y 8 ≤ 1015)
    (h0311 : 888 ≤ X 9)
    (h0312 : 1495 ≤ Y 9)
    (h0313 : 1189 ≤ X 10)
    : Y 10 ≤ 1007 ∧ 273 ≤ X 7 ∧ 1488 ≤ X 11 ∧ 1493 ≤ Y 11 ∧ 582 ≤ X 8 ∧ Y 8 ≤ 1012 := by
  have h0314 : Y 10 ≤ 1007 := by
    linarith only [h0000, h0002, h0010, h0020, h0039, h0045, h0047, h0226, h0237, h0240, h0243, h0250, h0273, h0278, h0280, h0286, h0289, h0291]
  have h0315 : 1484 ≤ X 11 := by
    linarith only [h0004, h0010, h0020, h0031, h0039, h0042, h0047, h0237, h0240, h0243, h0250, h0272, h0278, h0280, h0282, h0286, h0289, h0291]
  have h0316 : 1490 ≤ Y 11 := by
    linarith only [h0004, h0010, h0020, h0031, h0039, h0042, h0045, h0237, h0240, h0243, h0250, h0272, h0278, h0280, h0282, h0286, h0289, h0291]
  have h0317 : 273 < (X 7 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 5)) (b := 515) (dp 5 7 (by decide))
    · linarith only [h0302, h0307]
    · linarith only [h0303, h0023, h0308, h0031]
    · linarith only [h0303, h0023, h0308, h0031]
    · norm_num
  have h0318 : 273 ≤ X 7 := by
    linarith only [h0317, h0020]
  have h0319 : 299 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 500) (dp 10 11 (by decide))
    · linarith only [h0041, h0315]
    · linarith only [h0042, h0314, h0316, h0047]
    · linarith only [h0042, h0314, h0316, h0047]
    · norm_num
  have h0320 : 1488 ≤ X 11 := by
    linarith only [h0319, h0313]
  have h0321 : 493 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 311) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0314, h0316]
    · linarith only [h0313, h0041, h0320, h0045]
    · linarith only [h0313, h0041, h0320, h0045]
    · norm_num
  have h0322 : 1493 ≤ Y 11 := by
    linarith only [h0321, h0042]
  have h0323 : 582 < (X 8 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 8 - Y 5)) (b := 30) (dp 5 8 (by decide))
    · linarith only [h0302, h0309]
    · linarith only [h0303, h0023, h0034, h0310]
    · linarith only [h0303, h0023, h0034, h0310]
    · norm_num
  have h0324 : 582 ≤ X 8 := by
    linarith only [h0323, h0020]
  have h0325 : 488 < (Y 9 - Y 8) := by
    apply directed_gap (s := 100) (v := (X 9 - X 8)) (b := 319) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0310, h0312]
    · linarith only [h0324, h0189, h0311, h0052]
    · linarith only [h0324, h0189, h0311, h0052]
    · norm_num
  have h0326 : Y 8 ≤ 1012 := by
    linarith only [h0325, h0039]
  exact ⟨h0314, h0318, h0320, h0322, h0324, h0326⟩

private theorem cut_212110122_15 (X Y : Fin 12 → ℝ)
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
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0071 : 599 ≤ X 2)
    (h0189 : X 8 ≤ 602)
    (h0192 : X 7 ≤ 303)
    (h0292 : X 0 ≤ 13)
    (h0293 : Y 0 ≤ 9)
    (h0294 : X 1 ≤ 313)
    (h0295 : 493 ≤ Y 1)
    (h0296 : X 2 ≤ 617)
    (h0297 : Y 2 ≤ 6)
    (h0298 : 1181 ≤ X 3)
    (h0299 : Y 3 ≤ 11)
    (h0300 : 1484 ≤ X 4)
    (h0301 : 487 ≤ Y 4)
    (h0302 : X 5 ≤ 18)
    (h0303 : 985 ≤ Y 5)
    (h0304 : 881 ≤ X 6)
    (h0305 : X 6 ≤ 909)
    (h0306 : Y 6 ≤ 517)
    (h0308 : 1487 ≤ Y 7)
    (h0313 : 1189 ≤ X 10)
    (h0314 : Y 10 ≤ 1007)
    (h0318 : 273 ≤ X 7)
    (h0324 : 582 ≤ X 8)
    (h0326 : Y 8 ≤ 1012)
    : 882 ≤ X 6 ∧ 671831 ≤ 600 * (X 1 - X 0) + 984 * (Y 1 - Y 0) ∧ 674162 ≤ 603 * (X 2 - X 1) + (-987 : ℝ) * (Y 2 - Y 1) ∧ 674161 ≤ (-595 : ℝ) * (X 5 - X 1) + 992 * (Y 5 - Y 1) ∧ 680738 ≤ 571 * (X 8 - X 1) + 1019 * (Y 8 - Y 1) ∧ 677548 ≤ 575 * (X 6 - X 2) + 1011 * (Y 6 - Y 2) ∧ 669096 ≤ 603 * (X 4 - X 3) + 977 * (Y 4 - Y 3) ∧ 679309 ≤ (-590 : ℝ) * (X 6 - X 3) + 1006 * (Y 6 - Y 3) ∧ 687824 ≤ (-595 : ℝ) * (X 10 - X 4) + 1019 * (Y 10 - Y 4) ∧ 668070 ≤ 558 * (X 7 - X 5) + 1002 * (Y 7 - Y 5) := by
  have h0327 : 488 < (Y 4 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 4 - X 3)) (b := 319) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0299, h0301]
    · linarith only [h0298, h0013, h0300, h0017]
    · linarith only [h0298, h0013, h0300, h0017]
    · norm_num
  have h0328 : 488 ≤ Y 4 := by
    linarith only [h0327, h0014]
  have h0329 : 582 < (X 6 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 1)) (b := 24) (dp 1 6 (by decide))
    · linarith only [h0294, h0304]
    · linarith only [h0295, h0007, h0026, h0306]
    · linarith only [h0295, h0007, h0026, h0306]
    · norm_num
  have h0330 : 882 ≤ X 6 := by
    linarith only [h0329, h0004]
  have h0331 : 671831 ≤ 600 * (X 1 - X 0) + 984 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 287) (b := 313) (c := 484) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0292, h0002, h0293, h0004, h0294, h0295, h0007])
      (by linarith only [h0000, h0292, h0002, h0293, h0004, h0294, h0295, h0007])
      (by linarith only [h0000, h0292, h0002, h0293, h0004, h0294, h0295, h0007])
      (by linarith only [h0000, h0292, h0002, h0293, h0004, h0294, h0295, h0007])
    linarith only [step]
  have h0342 : 674162 ≤ 603 * (X 2 - X 1) + (-987 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 286) (b := 317) (c := (-500 : ℝ)) (d := (-487 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0294, h0295, h0007, h0071, h0296, h0010, h0297])
      (by linarith only [h0004, h0294, h0295, h0007, h0071, h0296, h0010, h0297])
      (by linarith only [h0004, h0294, h0295, h0007, h0071, h0296, h0010, h0297])
      (by linarith only [h0004, h0294, h0295, h0007, h0071, h0296, h0010, h0297])
    linarith only [step]
  have h0345 : 674161 ≤ (-595 : ℝ) * (X 5 - X 1) + 992 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-313 : ℝ)) (b := (-282 : ℝ)) (c := 485) (d := 507)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0294, h0295, h0007, h0020, h0302, h0303, h0023])
      (by linarith only [h0004, h0294, h0295, h0007, h0020, h0302, h0303, h0023])
      (by linarith only [h0004, h0294, h0295, h0007, h0020, h0302, h0303, h0023])
      (by linarith only [h0004, h0294, h0295, h0007, h0020, h0302, h0303, h0023])
    linarith only [step]
  have h0348 : 680738 ≤ 571 * (X 8 - X 1) + 1019 * (Y 8 - Y 1) := by
    have step := scaled_secant (a := 269) (b := 302) (c := 500) (d := 519)
      (dp 1 8 (by decide))
      (by linarith only [h0004, h0294, h0295, h0007, h0324, h0189, h0034, h0326])
      (by linarith only [h0004, h0294, h0295, h0007, h0324, h0189, h0034, h0326])
      (by linarith only [h0004, h0294, h0295, h0007, h0324, h0189, h0034, h0326])
      (by linarith only [h0004, h0294, h0295, h0007, h0324, h0189, h0034, h0326])
    linarith only [step]
  have h0355 : 677548 ≤ 575 * (X 6 - X 2) + 1011 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := 265) (b := 310) (c := 494) (d := 517)
      (dp 2 6 (by decide))
      (by linarith only [h0071, h0296, h0010, h0297, h0330, h0305, h0026, h0306])
      (by linarith only [h0071, h0296, h0010, h0297, h0330, h0305, h0026, h0306])
      (by linarith only [h0071, h0296, h0010, h0297, h0330, h0305, h0026, h0306])
      (by linarith only [h0071, h0296, h0010, h0297, h0330, h0305, h0026, h0306])
    linarith only [step]
  have h0361 : 669096 ≤ 603 * (X 4 - X 3) + 977 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 284) (b := 319) (c := 477) (d := 500)
      (dp 3 4 (by decide))
      (by linarith only [h0298, h0013, h0014, h0299, h0300, h0017, h0328, h0019])
      (by linarith only [h0298, h0013, h0014, h0299, h0300, h0017, h0328, h0019])
      (by linarith only [h0298, h0013, h0014, h0299, h0300, h0017, h0328, h0019])
      (by linarith only [h0298, h0013, h0014, h0299, h0300, h0017, h0328, h0019])
    linarith only [step]
  have h0363 : 679309 ≤ (-590 : ℝ) * (X 6 - X 3) + 1006 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-318 : ℝ)) (b := (-272 : ℝ)) (c := 489) (d := 517)
      (dp 3 6 (by decide))
      (by linarith only [h0298, h0013, h0014, h0299, h0330, h0305, h0026, h0306])
      (by linarith only [h0298, h0013, h0014, h0299, h0330, h0305, h0026, h0306])
      (by linarith only [h0298, h0013, h0014, h0299, h0330, h0305, h0026, h0306])
      (by linarith only [h0298, h0013, h0014, h0299, h0330, h0305, h0026, h0306])
    linarith only [step]
  have h0374 : 687824 ≤ (-595 : ℝ) * (X 10 - X 4) + 1019 * (Y 10 - Y 4) := by
    have step := scaled_secant (a := (-311 : ℝ)) (b := (-284 : ℝ)) (c := 500) (d := 519)
      (dp 4 10 (by decide))
      (by linarith only [h0300, h0017, h0328, h0019, h0313, h0041, h0042, h0314])
      (by linarith only [h0300, h0017, h0328, h0019, h0313, h0041, h0042, h0314])
      (by linarith only [h0300, h0017, h0328, h0019, h0313, h0041, h0042, h0314])
      (by linarith only [h0300, h0017, h0328, h0019, h0313, h0041, h0042, h0314])
    linarith only [step]
  have h0377 : 668070 ≤ 558 * (X 7 - X 5) + 1002 * (Y 7 - Y 5) := by
    have step := scaled_secant (a := 255) (b := 303) (c := 487) (d := 515)
      (dp 5 7 (by decide))
      (by linarith only [h0020, h0302, h0303, h0023, h0318, h0192, h0308, h0031])
      (by linarith only [h0020, h0302, h0303, h0023, h0318, h0192, h0308, h0031])
      (by linarith only [h0020, h0302, h0303, h0023, h0318, h0192, h0308, h0031])
      (by linarith only [h0020, h0302, h0303, h0023, h0318, h0192, h0308, h0031])
    linarith only [step]
  exact ⟨h0330, h0331, h0342, h0345, h0348, h0355, h0361, h0363, h0374, h0377⟩

private theorem cut_212110122_16 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0014 : 0 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0052 : X 9 ≤ 901)
    (h0189 : X 8 ≤ 602)
    (h0192 : X 7 ≤ 303)
    (h0305 : X 6 ≤ 909)
    (h0306 : Y 6 ≤ 517)
    (h0308 : 1487 ≤ Y 7)
    (h0311 : 888 ≤ X 9)
    (h0312 : 1495 ≤ Y 9)
    (h0313 : 1189 ≤ X 10)
    (h0314 : Y 10 ≤ 1007)
    (h0318 : 273 ≤ X 7)
    (h0320 : 1488 ≤ X 11)
    (h0322 : 1493 ≤ Y 11)
    (h0324 : 582 ≤ X 8)
    (h0326 : Y 8 ≤ 1012)
    (h0330 : 882 ≤ X 6)
    (h0331 : 671831 ≤ 600 * (X 1 - X 0) + 984 * (Y 1 - Y 0))
    (h0342 : 674162 ≤ 603 * (X 2 - X 1) + (-987 : ℝ) * (Y 2 - Y 1))
    (h0345 : 674161 ≤ (-595 : ℝ) * (X 5 - X 1) + 992 * (Y 5 - Y 1))
    (h0348 : 680738 ≤ 571 * (X 8 - X 1) + 1019 * (Y 8 - Y 1))
    (h0355 : 677548 ≤ 575 * (X 6 - X 2) + 1011 * (Y 6 - Y 2))
    (h0363 : 679309 ≤ (-590 : ℝ) * (X 6 - X 3) + 1006 * (Y 6 - Y 3))
    (h0377 : 668070 ≤ 558 * (X 7 - X 5) + 1002 * (Y 7 - Y 5))
    : 678856 ≤ (-607 : ℝ) * (X 8 - X 6) + 995 * (Y 8 - Y 6) ∧ 673921 ≤ 598 * (X 10 - X 6) + 990 * (Y 10 - Y 6) ∧ 669291 ≤ 608 * (X 8 - X 7) + (-975 : ℝ) * (Y 8 - Y 7) ∧ 672734 ≤ 605 * (X 9 - X 8) + 983 * (Y 9 - Y 8) ∧ 673856 ≤ 600 * (X 10 - X 9) + (-988 : ℝ) * (Y 10 - Y 9) ∧ 672568 ≤ 599 * (X 11 - X 10) + 986 * (Y 11 - Y 10) ∧ X 0 ≤ 2 ∧ Y 0 ≤ 1 ∧ X 1 ≤ 302 ∧ 499 ≤ Y 1 ∧ X 2 ≤ 603 ∧ Y 2 ≤ 1 ∧ 1192 ≤ X 3 := by
  have h0383 : 678856 ≤ (-607 : ℝ) * (X 8 - X 6) + 995 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := (-327 : ℝ)) (b := (-280 : ℝ)) (c := 483) (d := 512)
      (dp 6 8 (by decide))
      (by linarith only [h0330, h0305, h0026, h0306, h0324, h0189, h0034, h0326])
      (by linarith only [h0330, h0305, h0026, h0306, h0324, h0189, h0034, h0326])
      (by linarith only [h0330, h0305, h0026, h0306, h0324, h0189, h0034, h0326])
      (by linarith only [h0330, h0305, h0026, h0306, h0324, h0189, h0034, h0326])
    linarith only [step]
  have h0385 : 673921 ≤ 598 * (X 10 - X 6) + 990 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 280) (b := 318) (c := 483) (d := 507)
      (dp 6 10 (by decide))
      (by linarith only [h0330, h0305, h0026, h0306, h0313, h0041, h0042, h0314])
      (by linarith only [h0330, h0305, h0026, h0306, h0313, h0041, h0042, h0314])
      (by linarith only [h0330, h0305, h0026, h0306, h0313, h0041, h0042, h0314])
      (by linarith only [h0330, h0305, h0026, h0306, h0313, h0041, h0042, h0314])
    linarith only [step]
  have h0387 : 669291 ≤ 608 * (X 8 - X 7) + (-975 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 279) (b := 329) (c := (-500 : ℝ)) (d := (-475 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0318, h0192, h0308, h0031, h0324, h0189, h0034, h0326])
      (by linarith only [h0318, h0192, h0308, h0031, h0324, h0189, h0034, h0326])
      (by linarith only [h0318, h0192, h0308, h0031, h0324, h0189, h0034, h0326])
      (by linarith only [h0318, h0192, h0308, h0031, h0324, h0189, h0034, h0326])
    linarith only [step]
  have h0391 : 672734 ≤ 605 * (X 9 - X 8) + 983 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 286) (b := 319) (c := 483) (d := 500)
      (dp 8 9 (by decide))
      (by linarith only [h0324, h0189, h0034, h0326, h0311, h0052, h0312, h0039])
      (by linarith only [h0324, h0189, h0034, h0326, h0311, h0052, h0312, h0039])
      (by linarith only [h0324, h0189, h0034, h0326, h0311, h0052, h0312, h0039])
      (by linarith only [h0324, h0189, h0034, h0326, h0311, h0052, h0312, h0039])
    linarith only [step]
  have h0394 : 673856 ≤ 600 * (X 10 - X 9) + (-988 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 288) (b := 312) (c := (-500 : ℝ)) (d := (-488 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0311, h0052, h0312, h0039, h0313, h0041, h0042, h0314])
      (by linarith only [h0311, h0052, h0312, h0039, h0313, h0041, h0042, h0314])
      (by linarith only [h0311, h0052, h0312, h0039, h0313, h0041, h0042, h0314])
      (by linarith only [h0311, h0052, h0312, h0039, h0313, h0041, h0042, h0314])
    linarith only [step]
  have h0396 : 672568 ≤ 599 * (X 11 - X 10) + 986 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 288) (b := 311) (c := 486) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0313, h0041, h0042, h0314, h0320, h0045, h0322, h0047])
      (by linarith only [h0313, h0041, h0042, h0314, h0320, h0045, h0322, h0047])
      (by linarith only [h0313, h0041, h0042, h0314, h0320, h0045, h0322, h0047])
      (by linarith only [h0313, h0041, h0042, h0314, h0320, h0045, h0322, h0047])
    linarith only [step]
  have h0397 : X 0 ≤ 2 := by
    linarith only [h0002, h0010, h0020, h0031, h0039, h0041, h0042, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394]
  have h0398 : Y 0 ≤ 1 := by
    linarith only [h0000, h0010, h0020, h0031, h0039, h0041, h0042, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394]
  have h0399 : X 1 ≤ 302 := by
    linarith only [h0010, h0020, h0031, h0039, h0041, h0045, h0047, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0400 : 499 ≤ Y 1 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0401 : X 2 ≤ 603 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0402 : Y 2 ≤ 1 := by
    linarith only [h0004, h0007, h0020, h0031, h0039, h0045, h0047, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0403 : 1192 ≤ X 3 := by
    linarith only [h0000, h0002, h0010, h0014, h0020, h0031, h0039, h0041, h0045, h0047, h0331, h0342, h0345, h0355, h0363, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  exact ⟨h0383, h0385, h0387, h0391, h0394, h0396, h0397, h0398, h0399, h0400, h0401, h0402, h0403⟩

private theorem cut_212110122_17 (X Y : Fin 12 → ℝ)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0331 : 671831 ≤ 600 * (X 1 - X 0) + 984 * (Y 1 - Y 0))
    (h0342 : 674162 ≤ 603 * (X 2 - X 1) + (-987 : ℝ) * (Y 2 - Y 1))
    (h0345 : 674161 ≤ (-595 : ℝ) * (X 5 - X 1) + 992 * (Y 5 - Y 1))
    (h0348 : 680738 ≤ 571 * (X 8 - X 1) + 1019 * (Y 8 - Y 1))
    (h0355 : 677548 ≤ 575 * (X 6 - X 2) + 1011 * (Y 6 - Y 2))
    (h0361 : 669096 ≤ 603 * (X 4 - X 3) + 977 * (Y 4 - Y 3))
    (h0363 : 679309 ≤ (-590 : ℝ) * (X 6 - X 3) + 1006 * (Y 6 - Y 3))
    (h0374 : 687824 ≤ (-595 : ℝ) * (X 10 - X 4) + 1019 * (Y 10 - Y 4))
    (h0377 : 668070 ≤ 558 * (X 7 - X 5) + 1002 * (Y 7 - Y 5))
    (h0383 : 678856 ≤ (-607 : ℝ) * (X 8 - X 6) + 995 * (Y 8 - Y 6))
    (h0385 : 673921 ≤ 598 * (X 10 - X 6) + 990 * (Y 10 - Y 6))
    (h0387 : 669291 ≤ 608 * (X 8 - X 7) + (-975 : ℝ) * (Y 8 - Y 7))
    (h0391 : 672734 ≤ 605 * (X 9 - X 8) + 983 * (Y 9 - Y 8))
    (h0394 : 673856 ≤ 600 * (X 10 - X 9) + (-988 : ℝ) * (Y 10 - Y 9))
    (h0396 : 672568 ≤ 599 * (X 11 - X 10) + 986 * (Y 11 - Y 10))
    : Y 3 ≤ 3 ∧ 1495 ≤ X 4 ∧ 495 ≤ Y 4 ∧ X 5 ≤ 3 ∧ 998 ≤ Y 5 ∧ 897 ≤ X 6 ∧ X 6 ≤ 902 ∧ Y 6 ≤ 503 ∧ 296 ≤ X 7 ∧ X 7 ≤ 302 ∧ 1498 ≤ Y 7 ∧ 597 ≤ X 8 ∧ X 8 ≤ 601 := by
  have h0404 : Y 3 ≤ 3 := by
    linarith only [h0000, h0002, h0010, h0017, h0019, h0020, h0031, h0039, h0041, h0045, h0047, h0331, h0342, h0345, h0355, h0361, h0363, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0405 : 1495 ≤ X 4 := by
    linarith only [h0000, h0002, h0010, h0014, h0020, h0031, h0039, h0045, h0047, h0331, h0342, h0345, h0348, h0355, h0361, h0363, h0374, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0406 : 495 ≤ Y 4 := by
    linarith only [h0000, h0002, h0010, h0014, h0017, h0020, h0031, h0039, h0041, h0045, h0047, h0331, h0342, h0345, h0355, h0361, h0363, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0407 : X 5 ≤ 3 := by
    linarith only [h0000, h0002, h0010, h0031, h0034, h0039, h0041, h0045, h0047, h0331, h0342, h0345, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0408 : 998 ≤ Y 5 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0409 : 897 ≤ X 6 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0041, h0045, h0047, h0331, h0342, h0345, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0410 : X 6 ≤ 902 := by
    linarith only [h0000, h0002, h0010, h0020, h0026, h0031, h0039, h0045, h0047, h0331, h0342, h0345, h0348, h0355, h0377, h0385, h0387, h0391, h0394, h0396]
  have h0411 : Y 6 ≤ 503 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0041, h0045, h0047, h0331, h0342, h0345, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0412 : 296 ≤ X 7 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0413 : X 7 ≤ 302 := by
    linarith only [h0031, h0034, h0039, h0041, h0042, h0387, h0391, h0394]
  have h0414 : 1498 ≤ Y 7 := by
    linarith only [h0000, h0002, h0010, h0020, h0034, h0039, h0041, h0045, h0047, h0331, h0342, h0345, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0415 : 597 ≤ X 8 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0416 : X 8 ≤ 601 := by
    linarith only [h0034, h0039, h0041, h0042, h0391, h0394]
  exact ⟨h0404, h0405, h0406, h0407, h0408, h0409, h0410, h0411, h0412, h0413, h0414, h0415, h0416⟩

private theorem cut_212110122_18 (X Y : Fin 12 → ℝ)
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
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0071 : 599 ≤ X 2)
    (h0331 : 671831 ≤ 600 * (X 1 - X 0) + 984 * (Y 1 - Y 0))
    (h0342 : 674162 ≤ 603 * (X 2 - X 1) + (-987 : ℝ) * (Y 2 - Y 1))
    (h0345 : 674161 ≤ (-595 : ℝ) * (X 5 - X 1) + 992 * (Y 5 - Y 1))
    (h0348 : 680738 ≤ 571 * (X 8 - X 1) + 1019 * (Y 8 - Y 1))
    (h0355 : 677548 ≤ 575 * (X 6 - X 2) + 1011 * (Y 6 - Y 2))
    (h0377 : 668070 ≤ 558 * (X 7 - X 5) + 1002 * (Y 7 - Y 5))
    (h0383 : 678856 ≤ (-607 : ℝ) * (X 8 - X 6) + 995 * (Y 8 - Y 6))
    (h0385 : 673921 ≤ 598 * (X 10 - X 6) + 990 * (Y 10 - Y 6))
    (h0387 : 669291 ≤ 608 * (X 8 - X 7) + (-975 : ℝ) * (Y 8 - Y 7))
    (h0391 : 672734 ≤ 605 * (X 9 - X 8) + 983 * (Y 9 - Y 8))
    (h0394 : 673856 ≤ 600 * (X 10 - X 9) + (-988 : ℝ) * (Y 10 - Y 9))
    (h0396 : 672568 ≤ 599 * (X 11 - X 10) + 986 * (Y 11 - Y 10))
    (h0397 : X 0 ≤ 2)
    (h0398 : Y 0 ≤ 1)
    (h0399 : X 1 ≤ 302)
    (h0400 : 499 ≤ Y 1)
    (h0401 : X 2 ≤ 603)
    (h0402 : Y 2 ≤ 1)
    (h0403 : 1192 ≤ X 3)
    (h0404 : Y 3 ≤ 3)
    (h0405 : 1495 ≤ X 4)
    (h0406 : 495 ≤ Y 4)
    (h0407 : X 5 ≤ 3)
    (h0408 : 998 ≤ Y 5)
    (h0409 : 897 ≤ X 6)
    (h0410 : X 6 ≤ 902)
    (h0411 : Y 6 ≤ 503)
    (h0415 : 597 ≤ X 8)
    (h0416 : X 8 ≤ 601)
    : Y 8 ≤ 1002 ∧ 898 ≤ X 9 ∧ 1499 ≤ Y 9 ∧ 1198 ≤ X 10 ∧ Y 10 ≤ 1001 ∧ 1498 ≤ X 11 ∧ 1499 ≤ Y 11 ∧ 678996 ≤ 600 * (X 1 - X 0) + 998 * (Y 1 - Y 0) ∧ 678991 ≤ 600 * (X 2 - X 1) + (-998 : ℝ) * (Y 2 - Y 1) ∧ 679192 ≤ (-599 : ℝ) * (X 5 - X 1) + 999 * (Y 5 - Y 1) ∧ 680295 ≤ 596 * (X 8 - X 1) + 1003 * (Y 8 - Y 1) ∧ 680079 ≤ 597 * (X 6 - X 2) + 1002 * (Y 6 - Y 2) ∧ 676860 ≤ 603 * (X 4 - X 3) + 992 * (Y 4 - Y 3) := by
  have h0417 : Y 8 ≤ 1002 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0041, h0045, h0047, h0331, h0342, h0345, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0418 : 898 ≤ X 9 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0419 : 1499 ≤ Y 9 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0041, h0042, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394]
  have h0420 : 1198 ≤ X 10 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0042, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394]
  have h0421 : Y 10 ≤ 1001 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0422 : 1498 ≤ X 11 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0042, h0047, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0423 : 1499 ≤ Y 11 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0042, h0045, h0331, h0342, h0345, h0348, h0355, h0377, h0383, h0385, h0387, h0391, h0394, h0396]
  have h0424 : 678996 ≤ 600 * (X 1 - X 0) + 998 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 298) (b := 302) (c := 498) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0397, h0002, h0398, h0004, h0399, h0400, h0007])
      (by linarith only [h0000, h0397, h0002, h0398, h0004, h0399, h0400, h0007])
      (by linarith only [h0000, h0397, h0002, h0398, h0004, h0399, h0400, h0007])
      (by linarith only [h0000, h0397, h0002, h0398, h0004, h0399, h0400, h0007])
    linarith only [step]
  have h0435 : 678991 ≤ 600 * (X 2 - X 1) + (-998 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 297) (b := 303) (c := (-500 : ℝ)) (d := (-498 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0399, h0400, h0007, h0071, h0401, h0010, h0402])
      (by linarith only [h0004, h0399, h0400, h0007, h0071, h0401, h0010, h0402])
      (by linarith only [h0004, h0399, h0400, h0007, h0071, h0401, h0010, h0402])
      (by linarith only [h0004, h0399, h0400, h0007, h0071, h0401, h0010, h0402])
    linarith only [step]
  have h0438 : 679192 ≤ (-599 : ℝ) * (X 5 - X 1) + 999 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-297 : ℝ)) (c := 498) (d := 501)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0399, h0400, h0007, h0020, h0407, h0408, h0023])
      (by linarith only [h0004, h0399, h0400, h0007, h0020, h0407, h0408, h0023])
      (by linarith only [h0004, h0399, h0400, h0007, h0020, h0407, h0408, h0023])
      (by linarith only [h0004, h0399, h0400, h0007, h0020, h0407, h0408, h0023])
    linarith only [step]
  have h0441 : 680295 ≤ 596 * (X 8 - X 1) + 1003 * (Y 8 - Y 1) := by
    have step := scaled_secant (a := 295) (b := 301) (c := 500) (d := 503)
      (dp 1 8 (by decide))
      (by linarith only [h0004, h0399, h0400, h0007, h0415, h0416, h0034, h0417])
      (by linarith only [h0004, h0399, h0400, h0007, h0415, h0416, h0034, h0417])
      (by linarith only [h0004, h0399, h0400, h0007, h0415, h0416, h0034, h0417])
      (by linarith only [h0004, h0399, h0400, h0007, h0415, h0416, h0034, h0417])
    linarith only [step]
  have h0448 : 680079 ≤ 597 * (X 6 - X 2) + 1002 * (Y 6 - Y 2) := by
    have step := scaled_secant (a := 294) (b := 303) (c := 499) (d := 503)
      (dp 2 6 (by decide))
      (by linarith only [h0071, h0401, h0010, h0402, h0409, h0410, h0026, h0411])
      (by linarith only [h0071, h0401, h0010, h0402, h0409, h0410, h0026, h0411])
      (by linarith only [h0071, h0401, h0010, h0402, h0409, h0410, h0026, h0411])
      (by linarith only [h0071, h0401, h0010, h0402, h0409, h0410, h0026, h0411])
    linarith only [step]
  have h0454 : 676860 ≤ 603 * (X 4 - X 3) + 992 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 295) (b := 308) (c := 492) (d := 500)
      (dp 3 4 (by decide))
      (by linarith only [h0403, h0013, h0014, h0404, h0405, h0017, h0406, h0019])
      (by linarith only [h0403, h0013, h0014, h0404, h0405, h0017, h0406, h0019])
      (by linarith only [h0403, h0013, h0014, h0404, h0405, h0017, h0406, h0019])
      (by linarith only [h0403, h0013, h0014, h0404, h0405, h0017, h0406, h0019])
    linarith only [step]
  exact ⟨h0417, h0418, h0419, h0420, h0421, h0422, h0423, h0424, h0435, h0438, h0441, h0448, h0454⟩

private theorem cut_212110122_19 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0052 : X 9 ≤ 901)
    (h0403 : 1192 ≤ X 3)
    (h0404 : Y 3 ≤ 3)
    (h0405 : 1495 ≤ X 4)
    (h0406 : 495 ≤ Y 4)
    (h0407 : X 5 ≤ 3)
    (h0408 : 998 ≤ Y 5)
    (h0409 : 897 ≤ X 6)
    (h0410 : X 6 ≤ 902)
    (h0411 : Y 6 ≤ 503)
    (h0412 : 296 ≤ X 7)
    (h0413 : X 7 ≤ 302)
    (h0414 : 1498 ≤ Y 7)
    (h0415 : 597 ≤ X 8)
    (h0416 : X 8 ≤ 601)
    (h0417 : Y 8 ≤ 1002)
    (h0418 : 898 ≤ X 9)
    (h0419 : 1499 ≤ Y 9)
    (h0420 : 1198 ≤ X 10)
    (h0421 : Y 10 ≤ 1001)
    (h0422 : 1498 ≤ X 11)
    (h0423 : 1499 ≤ Y 11)
    (h0424 : 678996 ≤ 600 * (X 1 - X 0) + 998 * (Y 1 - Y 0))
    (h0435 : 678991 ≤ 600 * (X 2 - X 1) + (-998 : ℝ) * (Y 2 - Y 1))
    (h0438 : 679192 ≤ (-599 : ℝ) * (X 5 - X 1) + 999 * (Y 5 - Y 1))
    (h0441 : 680295 ≤ 596 * (X 8 - X 1) + 1003 * (Y 8 - Y 1))
    (h0448 : 680079 ≤ 597 * (X 6 - X 2) + 1002 * (Y 6 - Y 2))
    : 677861 ≤ (-593 : ℝ) * (X 6 - X 3) + 1000 * (Y 6 - Y 3) ∧ 682090 ≤ (-597 : ℝ) * (X 10 - X 4) + 1006 * (Y 10 - Y 4) ∧ 678482 ≤ 595 * (X 7 - X 5) + 1000 * (Y 7 - Y 5) ∧ 679774 ≤ (-601 : ℝ) * (X 8 - X 6) + 999 * (Y 8 - Y 6) ∧ 678685 ≤ 599 * (X 10 - X 6) + 998 * (Y 10 - Y 6) ∧ 677975 ≤ 600 * (X 8 - X 7) + (-996 : ℝ) * (Y 8 - Y 7) ∧ 678788 ≤ 601 * (X 9 - X 8) + 997 * (Y 9 - Y 8) ∧ 678694 ≤ 599 * (X 10 - X 9) + (-998 : ℝ) * (Y 10 - Y 9) ∧ 678996 ≤ 600 * (X 11 - X 10) + 998 * (Y 11 - Y 10) ∧ X 0 ≤ 1 ∧ X 1 ≤ 301 ∧ X 2 ≤ 601 ∧ 1199 ≤ X 3 := by
  have h0456 : 677861 ≤ (-593 : ℝ) * (X 6 - X 3) + 1000 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-303 : ℝ)) (b := (-290 : ℝ)) (c := 497) (d := 503)
      (dp 3 6 (by decide))
      (by linarith only [h0403, h0013, h0014, h0404, h0409, h0410, h0026, h0411])
      (by linarith only [h0403, h0013, h0014, h0404, h0409, h0410, h0026, h0411])
      (by linarith only [h0403, h0013, h0014, h0404, h0409, h0410, h0026, h0411])
      (by linarith only [h0403, h0013, h0014, h0404, h0409, h0410, h0026, h0411])
    linarith only [step]
  have h0467 : 682090 ≤ (-597 : ℝ) * (X 10 - X 4) + 1006 * (Y 10 - Y 4) := by
    have step := scaled_secant (a := (-302 : ℝ)) (b := (-295 : ℝ)) (c := 500) (d := 506)
      (dp 4 10 (by decide))
      (by linarith only [h0405, h0017, h0406, h0019, h0420, h0041, h0042, h0421])
      (by linarith only [h0405, h0017, h0406, h0019, h0420, h0041, h0042, h0421])
      (by linarith only [h0405, h0017, h0406, h0019, h0420, h0041, h0042, h0421])
      (by linarith only [h0405, h0017, h0406, h0019, h0420, h0041, h0042, h0421])
    linarith only [step]
  have h0470 : 678482 ≤ 595 * (X 7 - X 5) + 1000 * (Y 7 - Y 5) := by
    have step := scaled_secant (a := 293) (b := 302) (c := 498) (d := 502)
      (dp 5 7 (by decide))
      (by linarith only [h0020, h0407, h0408, h0023, h0412, h0413, h0414, h0031])
      (by linarith only [h0020, h0407, h0408, h0023, h0412, h0413, h0414, h0031])
      (by linarith only [h0020, h0407, h0408, h0023, h0412, h0413, h0414, h0031])
      (by linarith only [h0020, h0407, h0408, h0023, h0412, h0413, h0414, h0031])
    linarith only [step]
  have h0476 : 679774 ≤ (-601 : ℝ) * (X 8 - X 6) + 999 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := (-305 : ℝ)) (b := (-296 : ℝ)) (c := 497) (d := 502)
      (dp 6 8 (by decide))
      (by linarith only [h0409, h0410, h0026, h0411, h0415, h0416, h0034, h0417])
      (by linarith only [h0409, h0410, h0026, h0411, h0415, h0416, h0034, h0417])
      (by linarith only [h0409, h0410, h0026, h0411, h0415, h0416, h0034, h0417])
      (by linarith only [h0409, h0410, h0026, h0411, h0415, h0416, h0034, h0417])
    linarith only [step]
  have h0478 : 678685 ≤ 599 * (X 10 - X 6) + 998 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 296) (b := 303) (c := 497) (d := 501)
      (dp 6 10 (by decide))
      (by linarith only [h0409, h0410, h0026, h0411, h0420, h0041, h0042, h0421])
      (by linarith only [h0409, h0410, h0026, h0411, h0420, h0041, h0042, h0421])
      (by linarith only [h0409, h0410, h0026, h0411, h0420, h0041, h0042, h0421])
      (by linarith only [h0409, h0410, h0026, h0411, h0420, h0041, h0042, h0421])
    linarith only [step]
  have h0480 : 677975 ≤ 600 * (X 8 - X 7) + (-996 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 295) (b := 305) (c := (-500 : ℝ)) (d := (-496 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0412, h0413, h0414, h0031, h0415, h0416, h0034, h0417])
      (by linarith only [h0412, h0413, h0414, h0031, h0415, h0416, h0034, h0417])
      (by linarith only [h0412, h0413, h0414, h0031, h0415, h0416, h0034, h0417])
      (by linarith only [h0412, h0413, h0414, h0031, h0415, h0416, h0034, h0417])
    linarith only [step]
  have h0484 : 678788 ≤ 601 * (X 9 - X 8) + 997 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 297) (b := 304) (c := 497) (d := 500)
      (dp 8 9 (by decide))
      (by linarith only [h0415, h0416, h0034, h0417, h0418, h0052, h0419, h0039])
      (by linarith only [h0415, h0416, h0034, h0417, h0418, h0052, h0419, h0039])
      (by linarith only [h0415, h0416, h0034, h0417, h0418, h0052, h0419, h0039])
      (by linarith only [h0415, h0416, h0034, h0417, h0418, h0052, h0419, h0039])
    linarith only [step]
  have h0487 : 678694 ≤ 599 * (X 10 - X 9) + (-998 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 297) (b := 302) (c := (-500 : ℝ)) (d := (-498 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0418, h0052, h0419, h0039, h0420, h0041, h0042, h0421])
      (by linarith only [h0418, h0052, h0419, h0039, h0420, h0041, h0042, h0421])
      (by linarith only [h0418, h0052, h0419, h0039, h0420, h0041, h0042, h0421])
      (by linarith only [h0418, h0052, h0419, h0039, h0420, h0041, h0042, h0421])
    linarith only [step]
  have h0489 : 678996 ≤ 600 * (X 11 - X 10) + 998 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 298) (b := 302) (c := 498) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0420, h0041, h0042, h0421, h0422, h0045, h0423, h0047])
      (by linarith only [h0420, h0041, h0042, h0421, h0422, h0045, h0423, h0047])
      (by linarith only [h0420, h0041, h0042, h0421, h0422, h0045, h0423, h0047])
      (by linarith only [h0420, h0041, h0042, h0421, h0422, h0045, h0423, h0047])
    linarith only [step]
  have h0490 : X 0 ≤ 1 := by
    linarith only [h0002, h0010, h0020, h0031, h0039, h0041, h0042, h0424, h0435, h0438, h0441, h0448, h0470, h0476, h0478, h0480, h0484, h0487]
  have h0491 : X 1 ≤ 301 := by
    linarith only [h0010, h0020, h0031, h0039, h0041, h0045, h0047, h0435, h0438, h0441, h0448, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0492 : X 2 ≤ 601 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0424, h0435, h0438, h0441, h0448, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0493 : 1199 ≤ X 3 := by
    linarith only [h0000, h0002, h0010, h0014, h0020, h0031, h0039, h0045, h0047, h0424, h0435, h0438, h0441, h0448, h0456, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  exact ⟨h0456, h0467, h0470, h0476, h0478, h0480, h0484, h0487, h0489, h0490, h0491, h0492, h0493⟩

private theorem cut_212110122_20 (X Y : Fin 12 → ℝ)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0014 : 0 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0019 : Y 4 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0026 : 500 ≤ Y 6)
    (h0031 : Y 7 ≤ 1500)
    (h0034 : 1000 ≤ Y 8)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0424 : 678996 ≤ 600 * (X 1 - X 0) + 998 * (Y 1 - Y 0))
    (h0435 : 678991 ≤ 600 * (X 2 - X 1) + (-998 : ℝ) * (Y 2 - Y 1))
    (h0438 : 679192 ≤ (-599 : ℝ) * (X 5 - X 1) + 999 * (Y 5 - Y 1))
    (h0441 : 680295 ≤ 596 * (X 8 - X 1) + 1003 * (Y 8 - Y 1))
    (h0448 : 680079 ≤ 597 * (X 6 - X 2) + 1002 * (Y 6 - Y 2))
    (h0454 : 676860 ≤ 603 * (X 4 - X 3) + 992 * (Y 4 - Y 3))
    (h0456 : 677861 ≤ (-593 : ℝ) * (X 6 - X 3) + 1000 * (Y 6 - Y 3))
    (h0467 : 682090 ≤ (-597 : ℝ) * (X 10 - X 4) + 1006 * (Y 10 - Y 4))
    (h0470 : 678482 ≤ 595 * (X 7 - X 5) + 1000 * (Y 7 - Y 5))
    (h0476 : 679774 ≤ (-601 : ℝ) * (X 8 - X 6) + 999 * (Y 8 - Y 6))
    (h0478 : 678685 ≤ 599 * (X 10 - X 6) + 998 * (Y 10 - Y 6))
    (h0480 : 677975 ≤ 600 * (X 8 - X 7) + (-996 : ℝ) * (Y 8 - Y 7))
    (h0484 : 678788 ≤ 601 * (X 9 - X 8) + 997 * (Y 9 - Y 8))
    (h0487 : 678694 ≤ 599 * (X 10 - X 9) + (-998 : ℝ) * (Y 10 - Y 9))
    (h0489 : 678996 ≤ 600 * (X 11 - X 10) + 998 * (Y 11 - Y 10))
    : Y 3 ≤ 1 ∧ 1499 ≤ X 4 ∧ 499 ≤ Y 4 ∧ X 5 ≤ 1 ∧ 999 ≤ Y 5 ∧ 899 ≤ X 6 ∧ X 6 ≤ 901 ∧ Y 6 ≤ 501 ∧ 299 ≤ X 7 ∧ X 7 ≤ 301 ∧ 1499 ≤ Y 7 ∧ 599 ≤ X 8 ∧ Y 8 ≤ 1001 := by
  have h0494 : Y 3 ≤ 1 := by
    linarith only [h0000, h0002, h0010, h0017, h0019, h0020, h0031, h0039, h0045, h0047, h0424, h0435, h0438, h0441, h0448, h0454, h0456, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0495 : 1499 ≤ X 4 := by
    linarith only [h0000, h0002, h0010, h0014, h0020, h0031, h0039, h0045, h0047, h0424, h0435, h0438, h0441, h0448, h0454, h0456, h0467, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0496 : 499 ≤ Y 4 := by
    linarith only [h0000, h0002, h0010, h0014, h0017, h0020, h0031, h0039, h0045, h0047, h0424, h0435, h0438, h0441, h0448, h0454, h0456, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0497 : X 5 ≤ 1 := by
    linarith only [h0000, h0002, h0010, h0031, h0034, h0039, h0041, h0045, h0047, h0424, h0435, h0438, h0448, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0498 : 999 ≤ Y 5 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0424, h0435, h0438, h0441, h0448, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0499 : 899 ≤ X 6 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0041, h0045, h0047, h0424, h0435, h0438, h0448, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0500 : X 6 ≤ 901 := by
    linarith only [h0000, h0002, h0010, h0020, h0026, h0031, h0039, h0045, h0047, h0424, h0435, h0438, h0441, h0448, h0470, h0478, h0480, h0484, h0487, h0489]
  have h0501 : Y 6 ≤ 501 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0424, h0435, h0438, h0441, h0448, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0502 : 299 ≤ X 7 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0424, h0435, h0438, h0441, h0448, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0503 : X 7 ≤ 301 := by
    linarith only [h0031, h0034, h0039, h0041, h0042, h0480, h0484, h0487]
  have h0504 : 1499 ≤ Y 7 := by
    linarith only [h0000, h0002, h0010, h0020, h0034, h0039, h0041, h0045, h0047, h0424, h0435, h0438, h0448, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0505 : 599 ≤ X 8 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0424, h0435, h0438, h0441, h0448, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0506 : Y 8 ≤ 1001 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0041, h0045, h0047, h0424, h0435, h0438, h0448, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  exact ⟨h0494, h0495, h0496, h0497, h0498, h0499, h0500, h0501, h0502, h0503, h0504, h0505, h0506⟩

private theorem cut_212110122_21 (X Y : Fin 12 → ℝ)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0031 : Y 7 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0424 : 678996 ≤ 600 * (X 1 - X 0) + 998 * (Y 1 - Y 0))
    (h0435 : 678991 ≤ 600 * (X 2 - X 1) + (-998 : ℝ) * (Y 2 - Y 1))
    (h0438 : 679192 ≤ (-599 : ℝ) * (X 5 - X 1) + 999 * (Y 5 - Y 1))
    (h0441 : 680295 ≤ 596 * (X 8 - X 1) + 1003 * (Y 8 - Y 1))
    (h0448 : 680079 ≤ 597 * (X 6 - X 2) + 1002 * (Y 6 - Y 2))
    (h0470 : 678482 ≤ 595 * (X 7 - X 5) + 1000 * (Y 7 - Y 5))
    (h0476 : 679774 ≤ (-601 : ℝ) * (X 8 - X 6) + 999 * (Y 8 - Y 6))
    (h0478 : 678685 ≤ 599 * (X 10 - X 6) + 998 * (Y 10 - Y 6))
    (h0480 : 677975 ≤ 600 * (X 8 - X 7) + (-996 : ℝ) * (Y 8 - Y 7))
    (h0484 : 678788 ≤ 601 * (X 9 - X 8) + 997 * (Y 9 - Y 8))
    (h0487 : 678694 ≤ 599 * (X 10 - X 9) + (-998 : ℝ) * (Y 10 - Y 9))
    (h0489 : 678996 ≤ 600 * (X 11 - X 10) + 998 * (Y 11 - Y 10))
    : 899 ≤ X 9 ∧ 1199 ≤ X 10 ∧ 1499 ≤ X 11 := by
  have h0507 : 899 ≤ X 9 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0045, h0047, h0424, h0435, h0438, h0441, h0448, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  have h0508 : 1199 ≤ X 10 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0042, h0424, h0435, h0438, h0441, h0448, h0470, h0476, h0478, h0480, h0484, h0487]
  have h0509 : 1499 ≤ X 11 := by
    linarith only [h0000, h0002, h0010, h0020, h0031, h0039, h0042, h0047, h0424, h0435, h0438, h0441, h0448, h0470, h0476, h0478, h0480, h0484, h0487, h0489]
  exact ⟨h0507, h0508, h0509⟩

private theorem case_212110122 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 1, 2, 2] x y) (sep : SeparatedAt 1 x y)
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
  have p7 : (0 : ℝ) ≤ x 7 ∧ x 7 ≤ 5 ∧ (10 : ℝ) ≤ y 7 ∧ y 7 ≤ 15 := by
    have h := fit 7
    change ((0 : ℕ) : ℝ) ≤ x 7 ∧ x 7 ≤ ((5 : ℕ) : ℝ) ∧ ((10 : ℕ) : ℝ) ≤ y 7 ∧ y 7 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0020 : 0 ≤ X 5 := by
    dsimp only [X]
    linarith only [p5.1]
  have h0021 : X 5 ≤ 500 := by
    dsimp only [X]
    linarith only [p5.2.1]
  have h0022 : 500 ≤ Y 5 := by
    dsimp only [Y]
    linarith only [p5.2.2.1]
  have h0023 : Y 5 ≤ 1000 := by
    dsimp only [Y]
    linarith only [p5.2.2.2]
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
  have h0034 : 1000 ≤ Y 8 := by
    dsimp only [Y]
    linarith only [p8.2.2.1]
  have h0035 : Y 8 ≤ 1200 := by
    dsimp only [Y]
    linarith only [p8.2.2.2]
  have h0036 : 800 ≤ X 9 := by
    dsimp only [X]
    linarith only [p9.1]
  have h0037 : X 9 ≤ 1000 := by
    dsimp only [X]
    linarith only [p9.2.1]
  have h0038 : 1300 ≤ Y 9 := by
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
  obtain ⟨h0049, h0050, h0052, h0053, h0055, h0057, h0059, h0060⟩ :=
    cut_212110122_01 X Y dp
      h0005 h0006 h0007 h0024 h0025 h0026 h0027 h0032 h0033 h0034 h0035 h0036
      h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0044 h0045 h0046
  obtain ⟨h0061, h0063, h0065, h0067, h0069, h0071, h0073⟩ :=
    cut_212110122_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0020 h0021 h0022 h0023 h0025 h0026 h0029 h0030 h0031 h0032 h0033 h0034
      h0057 h0059 h0060
  obtain ⟨h0081, h0082, h0084, h0085, h0086⟩ :=
    cut_212110122_03 X Y dp
      h0004 h0005 h0006 h0007 h0010 h0012 h0013 h0014 h0015 h0016 h0017 h0018
      h0019 h0065 h0071 h0073
  obtain ⟨h0087, h0088, h0090, h0092, h0094, h0095, h0096, h0106, h0109, h0110⟩ :=
    cut_212110122_04 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0007 h0010 h0020 h0023 h0025 h0026
      h0028 h0030 h0032 h0033 h0034 h0057 h0059 h0061 h0063 h0067 h0069 h0071
      h0081 h0086
  obtain ⟨h0112, h0116, h0125, h0141, h0142, h0147, h0149, h0151, h0152, h0155, h0158, h0160, h0161⟩ :=
    cut_212110122_05 X Y dp
      h0004 h0005 h0007 h0010 h0013 h0014 h0016 h0017 h0019 h0020 h0023 h0025
      h0026 h0028 h0031 h0032 h0033 h0034 h0036 h0039 h0041 h0042 h0044 h0045
      h0047 h0049 h0050 h0052 h0053 h0055 h0057 h0059 h0061 h0063 h0071 h0081
      h0082 h0084 h0085 h0087 h0088 h0090 h0092 h0094 h0095 h0096 h0106
  obtain ⟨h0162, h0163, h0164, h0165, h0166, h0167, h0168, h0169, h0170, h0171, h0172, h0173, h0174⟩ :=
    cut_212110122_06 X Y
      h0000 h0004 h0007 h0010 h0013 h0014 h0017 h0019 h0020 h0032 h0034 h0039
      h0041 h0052 h0057 h0071 h0095 h0106 h0109 h0110 h0116 h0125 h0142 h0147
      h0149 h0155 h0158
  obtain ⟨h0175, h0176, h0177, h0178, h0179, h0180, h0182, h0184, h0186, h0187⟩ :=
    cut_212110122_07 X Y dp
      h0004 h0007 h0010 h0013 h0017 h0019 h0020 h0023 h0025 h0026 h0032 h0034
      h0036 h0039 h0041 h0042 h0045 h0047 h0052 h0053 h0057 h0106 h0109 h0112
      h0116 h0125 h0141 h0142 h0151 h0152 h0155 h0158 h0160 h0163 h0164 h0171
      h0172 h0173 h0174
  obtain ⟨h0189, h0190, h0192, h0194, h0196, h0198, h0199, h0200⟩ :=
    cut_212110122_08 X Y dp
      h0017 h0019 h0020 h0023 h0025 h0026 h0028 h0031 h0034 h0036 h0039 h0047
      h0052 h0055 h0057 h0169 h0170 h0172 h0175 h0176 h0177 h0178 h0180 h0184
      h0186 h0187
  obtain ⟨h0201, h0203, h0204, h0206, h0208, h0210, h0211, h0213⟩ :=
    cut_212110122_09 X Y dp
      h0000 h0004 h0007 h0020 h0023 h0034 h0039 h0041 h0042 h0045 h0047 h0052
      h0053 h0055 h0161 h0162 h0163 h0164 h0172 h0179 h0186 h0187 h0189 h0190
      h0196 h0199 h0200
  obtain ⟨h0215, h0217, h0219, h0221, h0225, h0226⟩ :=
    cut_212110122_10 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0013 h0014 h0019 h0020 h0023 h0026 h0028
      h0031 h0041 h0042 h0071 h0161 h0163 h0164 h0165 h0166 h0167 h0168 h0169
      h0170 h0182 h0184 h0192 h0194 h0198 h0203 h0206 h0208 h0210 h0213
  obtain ⟨h0237, h0240, h0241, h0243, h0247, h0250, h0256, h0258, h0269, h0272, h0273, h0278, h0280⟩ :=
    cut_212110122_11 X Y dp
      h0004 h0007 h0010 h0013 h0014 h0017 h0019 h0020 h0023 h0026 h0031 h0034
      h0041 h0042 h0071 h0163 h0164 h0165 h0166 h0167 h0168 h0170 h0189 h0192
      h0198 h0200 h0203 h0204 h0208 h0210 h0213 h0215 h0217 h0219 h0221 h0225
  obtain ⟨h0282, h0286, h0289, h0291, h0292, h0293, h0294, h0295, h0296, h0297, h0298, h0299, h0300⟩ :=
    cut_212110122_12 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0014 h0017 h0019 h0020 h0031 h0034 h0039
      h0041 h0042 h0045 h0047 h0052 h0071 h0189 h0190 h0192 h0196 h0200 h0201
      h0204 h0208 h0210 h0211 h0215 h0217 h0226 h0237 h0240 h0241 h0243 h0247
      h0250 h0256 h0258 h0269 h0272 h0273 h0278 h0280
  obtain ⟨h0301, h0302, h0303, h0304, h0305, h0306, h0307, h0308, h0309, h0310, h0311, h0312, h0313⟩ :=
    cut_212110122_13 X Y
      h0000 h0002 h0004 h0010 h0013 h0014 h0017 h0020 h0031 h0034 h0039 h0041
      h0042 h0045 h0047 h0052 h0071 h0192 h0226 h0237 h0240 h0241 h0243 h0247
      h0250 h0256 h0258 h0272 h0273 h0278 h0280 h0282 h0286 h0289 h0291
  obtain ⟨h0314, h0318, h0320, h0322, h0324, h0326⟩ :=
    cut_212110122_14 X Y dp
      h0000 h0002 h0004 h0010 h0020 h0023 h0031 h0034 h0039 h0041 h0042 h0045
      h0047 h0052 h0189 h0226 h0237 h0240 h0243 h0250 h0272 h0273 h0278 h0280
      h0282 h0286 h0289 h0291 h0302 h0303 h0307 h0308 h0309 h0310 h0311 h0312
      h0313
  obtain ⟨h0330, h0331, h0342, h0345, h0348, h0355, h0361, h0363, h0374, h0377⟩ :=
    cut_212110122_15 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0013 h0014 h0017 h0019 h0020 h0023 h0026
      h0031 h0034 h0041 h0042 h0071 h0189 h0192 h0292 h0293 h0294 h0295 h0296
      h0297 h0298 h0299 h0300 h0301 h0302 h0303 h0304 h0305 h0306 h0308 h0313
      h0314 h0318 h0324 h0326
  obtain ⟨h0383, h0385, h0387, h0391, h0394, h0396, h0397, h0398, h0399, h0400, h0401, h0402, h0403⟩ :=
    cut_212110122_16 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0014 h0020 h0026 h0031 h0034 h0039 h0041
      h0042 h0045 h0047 h0052 h0189 h0192 h0305 h0306 h0308 h0311 h0312 h0313
      h0314 h0318 h0320 h0322 h0324 h0326 h0330 h0331 h0342 h0345 h0348 h0355
      h0363 h0377
  obtain ⟨h0404, h0405, h0406, h0407, h0408, h0409, h0410, h0411, h0412, h0413, h0414, h0415, h0416⟩ :=
    cut_212110122_17 X Y
      h0000 h0002 h0010 h0014 h0017 h0019 h0020 h0026 h0031 h0034 h0039 h0041
      h0042 h0045 h0047 h0331 h0342 h0345 h0348 h0355 h0361 h0363 h0374 h0377
      h0383 h0385 h0387 h0391 h0394 h0396
  obtain ⟨h0417, h0418, h0419, h0420, h0421, h0422, h0423, h0424, h0435, h0438, h0441, h0448, h0454⟩ :=
    cut_212110122_18 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0013 h0014 h0017 h0019 h0020 h0023 h0026
      h0031 h0034 h0039 h0041 h0042 h0045 h0047 h0071 h0331 h0342 h0345 h0348
      h0355 h0377 h0383 h0385 h0387 h0391 h0394 h0396 h0397 h0398 h0399 h0400
      h0401 h0402 h0403 h0404 h0405 h0406 h0407 h0408 h0409 h0410 h0411 h0415
      h0416
  obtain ⟨h0456, h0467, h0470, h0476, h0478, h0480, h0484, h0487, h0489, h0490, h0491, h0492, h0493⟩ :=
    cut_212110122_19 X Y dp
      h0000 h0002 h0010 h0013 h0014 h0017 h0019 h0020 h0023 h0026 h0031 h0034
      h0039 h0041 h0042 h0045 h0047 h0052 h0403 h0404 h0405 h0406 h0407 h0408
      h0409 h0410 h0411 h0412 h0413 h0414 h0415 h0416 h0417 h0418 h0419 h0420
      h0421 h0422 h0423 h0424 h0435 h0438 h0441 h0448
  obtain ⟨h0494, h0495, h0496, h0497, h0498, h0499, h0500, h0501, h0502, h0503, h0504, h0505, h0506⟩ :=
    cut_212110122_20 X Y
      h0000 h0002 h0010 h0014 h0017 h0019 h0020 h0026 h0031 h0034 h0039 h0041
      h0042 h0045 h0047 h0424 h0435 h0438 h0441 h0448 h0454 h0456 h0467 h0470
      h0476 h0478 h0480 h0484 h0487 h0489
  obtain ⟨h0507, h0508, h0509⟩ :=
    cut_212110122_21 X Y
      h0000 h0002 h0010 h0020 h0031 h0039 h0042 h0045 h0047 h0424 h0435 h0438
      h0441 h0448 h0470 h0476 h0478 h0480 h0484 h0487 h0489
  let order : Fin 12 → Fin 12 := ![0, 5, 1, 7, 2, 8, 6, 9, 3, 10, 4, 11]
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
      dsimp only [X, Y] at h0000 h0490 h0002 h0398
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0000, h0490, h0002, h0398]
    · change |y 5 - (node 1).1| < 1 / 20 ∧ |x 5 - (node 1).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0020 h0497 h0498 h0023
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0020, h0497, h0498, h0023]
    · change |y 1 - (node 2).1| < 1 / 20 ∧ |x 1 - (node 2).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0004 h0491 h0400 h0007
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0004, h0491, h0400, h0007]
    · change |y 7 - (node 3).1| < 1 / 20 ∧ |x 7 - (node 3).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0502 h0503 h0504 h0031
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0502, h0503, h0504, h0031]
    · change |y 2 - (node 4).1| < 1 / 20 ∧ |x 2 - (node 4).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0071 h0492 h0010 h0402
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0071, h0492, h0010, h0402]
    · change |y 8 - (node 5).1| < 1 / 20 ∧ |x 8 - (node 5).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0505 h0416 h0034 h0506
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0505, h0416, h0034, h0506]
    · change |y 6 - (node 6).1| < 1 / 20 ∧ |x 6 - (node 6).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0499 h0500 h0026 h0501
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0499, h0500, h0026, h0501]
    · change |y 9 - (node 7).1| < 1 / 20 ∧ |x 9 - (node 7).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0507 h0052 h0419 h0039
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0507, h0052, h0419, h0039]
    · change |y 3 - (node 8).1| < 1 / 20 ∧ |x 3 - (node 8).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0493 h0013 h0014 h0494
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0493, h0013, h0014, h0494]
    · change |y 10 - (node 9).1| < 1 / 20 ∧ |x 10 - (node 9).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0508 h0041 h0042 h0421
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0508, h0041, h0042, h0421]
    · change |y 4 - (node 10).1| < 1 / 20 ∧ |x 4 - (node 10).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0495 h0017 h0496 h0019
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0495, h0017, h0496, h0019]
    · change |y 11 - (node 11).1| < 1 / 20 ∧ |x 11 - (node 11).2| < 1 / 20
      norm_num [node, Fin.isValue, abs_lt]
      dsimp only [X, Y] at h0509 h0045 h0423 h0047
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0509, h0045, h0423, h0047]
  have hpin := local_unique u v hw hsep hnear
  refine Or.inr ⟨{0, 1, 2, 6, 3, 4}, 0, by decide, ?_⟩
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
  · have hc : y 6 = (node 6).1 := (hpin 6).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : y 3 = (node 8).1 := (hpin 8).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]
  · have hc : y 4 = (node 10).1 := (hpin 10).1
    norm_num [node, Fin.isValue] at hc
    constructor <;> linarith only [hc]

/-- Closed corner boxes for `212 / 110 / 122` force a six-point strip. -/
theorem grid_pattern_212110122 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 0, 1, 2, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact case_212110122 x y fit sep

private theorem cut_212111303l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212111303l_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212111303l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 3, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_212111303l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0036 h0037 h0038 h0039 h0048
  have h0067 :=
    cut_212111303l_02 X Y dp
      h0004 h0007 h0020 h0023 h0036 h0037 h0038 h0039 h0053 h0055 h0060 h0064
  exact h0067

private theorem cut_212111303r_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212111303r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 3, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_212111303r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0036 h0037 h0038 h0039 h0048
  exact h0065

/-- Closed corner boxes for `212 / 111 / 303` force a six-point strip. -/
theorem grid_pattern_212111303 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 1, 1, 3, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212111303l x y fit sep h0).elim
  · exact (case_212111303r x y fit sep h0).elim

private theorem cut_212130203_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212130203_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212130203 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 3, 0, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_212130203_01 X Y dp
      h0004 h0005 h0006 h0007 h0020 h0021 h0022 h0023 h0024 h0025 h0026 h0027
      h0032 h0033 h0034 h0035
  have h0068 :=
    cut_212130203_02 X Y dp
      h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0062
  exact h0068

/-- Closed corner boxes for `212 / 130 / 203` force a six-point strip. -/
theorem grid_pattern_212130203 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 3, 0, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212130203 x y fit sep).elim

private theorem cut_212200133_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212200133 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 0, 0, 1, 3, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_212200133_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0020 h0021 h0022 h0023
  exact h0062

/-- Closed corner boxes for `212 / 200 / 133` force a six-point strip. -/
theorem grid_pattern_212200133 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 2, 0, 0, 1, 3, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212200133 x y fit sep).elim

private theorem cut_213103121_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_213103121_02 (X Y : Fin 12 → ℝ)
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
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0054 : Y 2 ≤ 36)
    (h0055 : 64 ≤ Y 1)
    (h0060 : X 2 ≤ 133)
    : Y 2 ≤ 10 ∧ 90 ≤ Y 1 ∧ X 1 ≤ 74 ∧ 119 ≤ X 2 ∧ X 5 ≤ 36 ∧ 90 < (Y 5 - Y 1) := by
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
  have h0066 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0063, h0007, h0010, h0062]
    · linarith only [h0063, h0007, h0010, h0062]
    · norm_num
  have h0067 : X 1 ≤ 74 := by
    linarith only [h0066, h0060]
  have h0068 : 119 ≤ X 2 := by
    linarith only [h0066, h0004]
  have h0069 : 72 < (X 9 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 5)) (b := 91) (dp 5 9 (by decide))
    · linarith only [h0021, h0036]
    · linarith only [h0065, h0023, h0038, h0039]
    · linarith only [h0065, h0023, h0038, h0039]
    · norm_num
  have h0070 : X 5 ≤ 68 := by
    linarith only [h0069, h0037]
  have h0071 : 38 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 110) (dp 5 1 (by decide))
    · linarith only [h0070, h0004]
    · linarith only [h0065, h0023, h0063, h0007]
    · linarith only [h0065, h0023, h0063, h0007]
    · norm_num
  have h0072 : X 5 ≤ 36 := by
    linarith only [h0071, h0067]
  have h0073 : 90 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 74) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0065]
    · linarith only [h0004, h0067, h0020, h0072]
    · linarith only [h0004, h0067, h0020, h0072]
    · norm_num
  exact ⟨h0062, h0063, h0067, h0068, h0072, h0073⟩

private theorem cut_213103121_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 200 ≤ X 3)
    (h0014 : 60 ≤ Y 3)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0025 : X 6 ≤ 240)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 140)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0049 : X 3 ≤ 216)
    (h0050 : 284 ≤ X 7)
    (h0057 : Y 3 ≤ 81)
    (h0058 : 119 ≤ Y 7)
    (h0060 : X 2 ≤ 133)
    (h0062 : Y 2 ≤ 10)
    (h0063 : 90 ≤ Y 1)
    (h0067 : X 1 ≤ 74)
    (h0068 : 119 ≤ X 2)
    (h0072 : X 5 ≤ 36)
    (h0073 : 90 < (Y 5 - Y 1))
    : 180 ≤ Y 5 ∧ X 6 ≤ 217 ∧ X 8 ≤ 81 ∧ 263 ≤ Y 8 ∧ 24885 ≤ 118 * (X 2 - X 1) + (-180 : ℝ) * (Y 2 - Y 1) ∧ 24176 ≤ (-98 : ℝ) * (X 5 - X 1) + 190 * (Y 5 - Y 1) ∧ 24149 ≤ 164 * (X 3 - X 2) + 131 * (Y 3 - Y 2) ∧ 23440 ≤ 168 * (X 7 - X 3) + 118 * (Y 7 - Y 3) := by
  have h0074 : 180 ≤ Y 5 := by
    linarith only [h0073, h0063]
  have h0075 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0072, h0032, h0033]
    · linarith only [h0020, h0072, h0032, h0033]
    · norm_num
  have h0076 : 239 ≤ Y 8 := by
    linarith only [h0075, h0074]
  have h0081 : 83 < (X 7 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 6)) (b := 81) (dp 6 7 (by decide))
    · linarith only [h0025, h0050]
    · linarith only [h0026, h0027, h0058, h0031]
    · linarith only [h0026, h0027, h0058, h0031]
    · norm_num
  have h0082 : X 6 ≤ 217 := by
    linarith only [h0081, h0029]
  have h0087 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0076, h0035, h0038, h0039]
    · linarith only [h0076, h0035, h0038, h0039]
    · norm_num
  have h0088 : X 8 ≤ 81 := by
    linarith only [h0087, h0037]
  have h0089 : 83 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0076]
    · linarith only [h0020, h0072, h0032, h0088]
    · linarith only [h0020, h0072, h0032, h0088]
    · norm_num
  have h0090 : 263 ≤ Y 8 := by
    linarith only [h0089, h0074]
  have h0104 : 24885 ≤ 118 * (X 2 - X 1) + (-180 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 45) (b := 73) (c := (-100 : ℝ)) (d := (-80 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0067, h0063, h0007, h0068, h0060, h0010, h0062])
      (by linarith only [h0004, h0067, h0063, h0007, h0068, h0060, h0010, h0062])
      (by linarith only [h0004, h0067, h0063, h0007, h0068, h0060, h0010, h0062])
      (by linarith only [h0004, h0067, h0063, h0007, h0068, h0060, h0010, h0062])
    linarith only [step]
  have h0107 : 24176 ≤ (-98 : ℝ) * (X 5 - X 1) + 190 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-74 : ℝ)) (b := (-24 : ℝ)) (c := 80) (d := 110)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0067, h0063, h0007, h0020, h0072, h0074, h0023])
      (by linarith only [h0004, h0067, h0063, h0007, h0020, h0072, h0074, h0023])
      (by linarith only [h0004, h0067, h0063, h0007, h0020, h0072, h0074, h0023])
      (by linarith only [h0004, h0067, h0063, h0007, h0020, h0072, h0074, h0023])
    linarith only [step]
  have h0114 : 24149 ≤ 164 * (X 3 - X 2) + 131 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 67) (b := 97) (c := 50) (d := 81)
      (dp 2 3 (by decide))
      (by linarith only [h0068, h0060, h0010, h0062, h0012, h0049, h0014, h0057])
      (by linarith only [h0068, h0060, h0010, h0062, h0012, h0049, h0014, h0057])
      (by linarith only [h0068, h0060, h0010, h0062, h0012, h0049, h0014, h0057])
      (by linarith only [h0068, h0060, h0010, h0062, h0012, h0049, h0014, h0057])
    linarith only [step]
  have h0126 : 23440 ≤ 168 * (X 7 - X 3) + 118 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 68) (b := 100) (c := 38) (d := 80)
      (dp 3 7 (by decide))
      (by linarith only [h0012, h0049, h0014, h0057, h0050, h0029, h0058, h0031])
      (by linarith only [h0012, h0049, h0014, h0057, h0050, h0029, h0058, h0031])
      (by linarith only [h0012, h0049, h0014, h0057, h0050, h0029, h0058, h0031])
      (by linarith only [h0012, h0049, h0014, h0057, h0050, h0029, h0058, h0031])
    linarith only [step]
  exact ⟨h0074, h0082, h0088, h0090, h0104, h0107, h0114, h0126⟩

private theorem cut_213103121_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 140)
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
    (h0050 : 284 ≤ X 7)
    (h0057 : Y 3 ≤ 81)
    (h0058 : 119 ≤ Y 7)
    (h0068 : 119 ≤ X 2)
    (h0072 : X 5 ≤ 36)
    (h0074 : 180 ≤ Y 5)
    (h0082 : X 6 ≤ 217)
    (h0088 : X 8 ≤ 81)
    (h0090 : 263 ≤ Y 8)
    (h0104 : 24885 ≤ 118 * (X 2 - X 1) + (-180 : ℝ) * (Y 2 - Y 1))
    (h0107 : 24176 ≤ (-98 : ℝ) * (X 5 - X 1) + 190 * (Y 5 - Y 1))
    (h0114 : 24149 ≤ 164 * (X 3 - X 2) + 131 * (Y 3 - Y 2))
    (h0126 : 23440 ≤ 168 * (X 7 - X 3) + 118 * (Y 7 - Y 3))
    : False := by
  have h0140 : 18244 ≤ 45 * (X 8 - X 5) + 183 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-36 : ℝ)) (b := 81) (c := 63) (d := 120)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0072, h0074, h0023, h0032, h0088, h0090, h0035])
      (by linarith only [h0020, h0072, h0074, h0023, h0032, h0088, h0090, h0035])
      (by linarith only [h0020, h0072, h0074, h0023, h0032, h0088, h0090, h0035])
      (by linarith only [h0020, h0072, h0074, h0023, h0032, h0088, h0090, h0035])
    linarith only [step]
  have h0141 : 22560 ≤ 204 * (X 9 - X 5) + 60 * (Y 9 - Y 5) := by
    have step := scaled_secant (a := 64) (b := 140) (c := 0) (d := 60)
      (dp 5 9 (by decide))
      (by linarith only [h0020, h0072, h0074, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0072, h0074, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0072, h0074, h0023, h0036, h0037, h0038, h0039])
      (by linarith only [h0020, h0072, h0074, h0023, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0144 : 21920 ≤ 167 * (X 7 - X 6) + (-101 : ℝ) * (Y 7 - Y 6) := by
    have step := scaled_secant (a := 67) (b := 100) (c := (-81 : ℝ)) (d := (-20 : ℝ))
      (dp 6 7 (by decide))
      (by linarith only [h0024, h0082, h0026, h0027, h0050, h0029, h0058, h0031])
      (by linarith only [h0024, h0082, h0026, h0027, h0050, h0029, h0058, h0031])
      (by linarith only [h0024, h0082, h0026, h0027, h0050, h0029, h0058, h0031])
      (by linarith only [h0024, h0082, h0026, h0027, h0050, h0029, h0058, h0031])
    linarith only [step]
  have h0146 : 20620 ≤ (-177 : ℝ) * (X 9 - X 6) + 80 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-117 : ℝ)) (b := (-60 : ℝ)) (c := 0) (d := 80)
      (dp 6 9 (by decide))
      (by linarith only [h0024, h0082, h0026, h0027, h0036, h0037, h0038, h0039])
      (by linarith only [h0024, h0082, h0026, h0027, h0036, h0037, h0038, h0039])
      (by linarith only [h0024, h0082, h0026, h0027, h0036, h0037, h0038, h0039])
      (by linarith only [h0024, h0082, h0026, h0027, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0147 : 22000 ≤ (-57 : ℝ) * (X 10 - X 6) + 200 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-57 : ℝ)) (b := 0) (c := 60) (d := 140)
      (dp 6 10 (by decide))
      (by linarith only [h0024, h0082, h0026, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0024, h0082, h0026, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0024, h0082, h0026, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0024, h0082, h0026, h0027, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0153 : 18560 ≤ 159 * (X 9 - X 8) + (-123 : ℝ) * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 19) (b := 140) (c := (-100 : ℝ)) (d := (-23 : ℝ))
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0088, h0090, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0088, h0090, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0088, h0090, h0035, h0036, h0037, h0038, h0039])
      (by linarith only [h0032, h0088, h0090, h0035, h0036, h0037, h0038, h0039])
    linarith only [step]
  have h0156 : 17600 ≤ 120 * (X 10 - X 9) + 120 * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0037, h0038, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0169 : X 5 ≤ 8 := by
    linarith only [h0004, h0068, h0010, h0057, h0029, h0039, h0043, h0104, h0107, h0114, h0126, h0141, h0144, h0146, h0147, h0156]
  have h0170 : 195 ≤ Y 5 := by
    linarith only [h0004, h0010, h0057, h0020, h0029, h0031, h0104, h0107, h0114, h0126]
  have h0176 : X 8 ≤ 41 := by
    linarith only [h0004, h0068, h0010, h0057, h0020, h0029, h0035, h0043, h0104, h0107, h0114, h0126, h0141, h0144, h0146, h0147, h0153, h0156]
  have h0177 : 287 ≤ Y 8 := by
    linarith only [h0004, h0010, h0057, h0020, h0029, h0031, h0043, h0104, h0107, h0114, h0126, h0140, h0141, h0144, h0146, h0147, h0153, h0156]
  have h0185 : False := by
    apply box_conflict (a := 41) (b := 105) (dp 5 8 (by decide))
    · linarith only [h0020, h0169, h0170, h0023, h0032, h0176, h0177, h0035]
    · linarith only [h0020, h0169, h0170, h0023, h0032, h0176, h0177, h0035]
    · linarith only [h0020, h0169, h0170, h0023, h0032, h0176, h0177, h0035]
    · linarith only [h0020, h0169, h0170, h0023, h0032, h0176, h0177, h0035]
    · norm_num
  exact h0185

private theorem case_213103121 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 3, 1, 2, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0049, h0050, h0054, h0055, h0057, h0058, h0060⟩ :=
    cut_213103121_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0028 h0029 h0030 h0031
  obtain ⟨h0062, h0063, h0067, h0068, h0072, h0073⟩ :=
    cut_213103121_02 X Y dp
      h0004 h0005 h0007 h0008 h0010 h0020 h0021 h0022 h0023 h0036 h0037 h0038
      h0039 h0054 h0055 h0060
  obtain ⟨h0074, h0082, h0088, h0090, h0104, h0107, h0114, h0126⟩ :=
    cut_213103121_03 X Y dp
      h0004 h0007 h0010 h0012 h0014 h0020 h0023 h0025 h0026 h0027 h0029 h0031
      h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039 h0049 h0050 h0057 h0058
      h0060 h0062 h0063 h0067 h0068 h0072 h0073
  have h0185 :=
    cut_213103121_04 X Y dp
      h0004 h0010 h0020 h0023 h0024 h0026 h0027 h0029 h0031 h0032 h0035 h0036
      h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0050 h0057 h0058 h0068 h0072
      h0074 h0082 h0088 h0090 h0104 h0107 h0114 h0126
  exact h0185

/-- Closed corner boxes for `213 / 103 / 121` force a six-point strip. -/
theorem grid_pattern_213103121 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 3, 1, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_213103121 x y fit sep).elim

private theorem cut_213111203l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_213111203l_02 (X Y : Fin 12 → ℝ)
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

private theorem case_213111203l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_213111203l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0024
      h0025 h0026 h0027 h0032 h0033 h0034 h0035 h0048
  have h0072 :=
    cut_213111203l_02 X Y dp
      h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0023 h0025 h0026 h0063
      h0064
  exact h0072

private theorem cut_213111203r_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_213111203r_02 (X Y : Fin 12 → ℝ)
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

private theorem case_213111203r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_213111203r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027 h0028
      h0029 h0030 h0031 h0044 h0045 h0046 h0047 h0048
  have h0072 :=
    cut_213111203r_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0024 h0026 h0031 h0063
      h0064
  exact h0072

/-- Closed corner boxes for `213 / 111 / 203` force a six-point strip. -/
theorem grid_pattern_213111203 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 2, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_213111203l x y fit sep h0).elim
  · exact (case_213111203r x y fit sep h0).elim

private theorem cut_312012220_01 (X Y : Fin 12 → ℝ)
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
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 100 ≤ X 10)
    (h0041 : X 10 ≤ 140)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : Y 10 ≤ 216 ∧ 209 ≤ Y 10 ∧ 132 ≤ X 10 := by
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
  have h0059 : 109 < (Y 10 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 10 - X 5)) (b := 40) (by simpa only [add_comm] using dp 5 10 (by decide : (5 : Fin 12) ≠ 10))
    · linarith only [h0055, h0042]
    · linarith only [h0020, h0057, h0040, h0041]
    · linarith only [h0020, h0057, h0040, h0041]
    · norm_num
  have h0061 : 209 ≤ Y 10 := by
    linarith only [h0059, h0022]
  have h0062 : 72 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 91) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0050, h0039, h0061, h0049]
    · linarith only [h0050, h0039, h0061, h0049]
    · norm_num
  have h0064 : 132 ≤ X 10 := by
    linarith only [h0062, h0036]
  exact ⟨h0049, h0061, h0064⟩

private theorem cut_312012220_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0041 : X 10 ≤ 140)
    (h0044 : 160 ≤ X 11)
    (h0045 : X 11 ≤ 200)
    (h0046 : 260 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0049 : Y 10 ≤ 216)
    (h0061 : 209 ≤ Y 10)
    (h0064 : 132 ≤ X 10)
    : False := by
  have h0065 : False := by
    apply box_conflict (a := 68) (b := 91) (dp 10 11 (by decide))
    · linarith only [h0064, h0041, h0061, h0049, h0044, h0045, h0046, h0047]
    · linarith only [h0064, h0041, h0061, h0049, h0044, h0045, h0046, h0047]
    · linarith only [h0064, h0041, h0061, h0049, h0044, h0045, h0046, h0047]
    · linarith only [h0064, h0041, h0061, h0049, h0044, h0045, h0046, h0047]
    · norm_num
  exact h0065

private theorem case_312012220 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 2, 2, 2, 0] x y) (sep : SeparatedAt 1 x y)
    : False := by
  let X (i : Fin 12) := (20 : ℝ) * x i
  let Y (i : Fin 12) := (20 : ℝ) * y i
  have dp : SeparatedAt 20 X Y := scale_sep 20 sep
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
  have p11 : (8 : ℝ) ≤ x 11 ∧ x 11 ≤ 10 ∧ (13 : ℝ) ≤ y 11 ∧ y 11 ≤ 15 := by
    have h := fit 11
    change ((8 : ℕ) : ℝ) ≤ x 11 ∧ x 11 ≤ ((10 : ℕ) : ℝ) ∧ ((13 : ℕ) : ℝ) ≤ y 11 ∧ y 11 ≤ ((15 : ℕ) : ℝ) at h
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
  have h0044 : 160 ≤ X 11 := by
    dsimp only [X]
    linarith only [p11.1]
  have h0045 : X 11 ≤ 200 := by
    dsimp only [X]
    linarith only [p11.2.1]
  have h0046 : 260 ≤ Y 11 := by
    dsimp only [Y]
    linarith only [p11.2.2.1]
  have h0047 : Y 11 ≤ 300 := by
    dsimp only [Y]
    linarith only [p11.2.2.2]
  obtain ⟨h0049, h0061, h0064⟩ :=
    cut_312012220_01 X Y dp
      h0016 h0017 h0018 h0019 h0020 h0021 h0022 h0023 h0024 h0025 h0026 h0027
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0065 :=
    cut_312012220_02 X Y dp
      h0041 h0044 h0045 h0046 h0047 h0049 h0061 h0064
  exact h0065

/-- Closed corner boxes for `312 / 012 / 220` force a six-point strip. -/
theorem grid_pattern_312012220 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 0, 1, 2, 2, 2, 0] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312012220 x y fit sep).elim

private theorem cut_312101133_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_312101133_02 (X Y : Fin 12 → ℝ)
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

private theorem case_312101133 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 1, 1, 3, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_312101133_01 X Y dp
      h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043 h0044 h0045 h0046 h0047
  have h0069 :=
    cut_312101133_02 X Y dp
      h0017 h0018 h0019 h0024 h0026 h0036 h0038 h0049 h0052 h0057 h0059 h0060
  exact h0069

/-- Closed corner boxes for `312 / 101 / 133` force a six-point strip. -/
theorem grid_pattern_312101133 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 1, 1, 3, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312101133 x y fit sep).elim

private theorem cut_312102330_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 60 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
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
  have h0054 : 59 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0023, h0038]
    · linarith only [h0020, h0021, h0036, h0037]
    · linarith only [h0020, h0021, h0036, h0037]
    · norm_num
  have h0055 : Y 5 ≤ 157 := by
    linarith only [h0054, h0049]
  have h0056 : 64 < (X 5 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 0)) (b := 97) (dp 0 5 (by decide))
    · linarith only [h0001, h0020]
    · linarith only [h0002, h0003, h0022, h0055]
    · linarith only [h0002, h0003, h0022, h0055]
    · norm_num
  have h0057 : X 0 ≤ 36 := by
    linarith only [h0056, h0021]
  have h0058 : 64 ≤ X 5 := by
    linarith only [h0056, h0000]
  have h0059 : 109 < (Y 9 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 9 - X 5)) (b := 40) (by simpa only [add_comm] using dp 5 9 (by decide : (5 : Fin 12) ≠ 9))
    · linarith only [h0055, h0038]
    · linarith only [h0058, h0021, h0036, h0037]
    · linarith only [h0058, h0021, h0036, h0037]
    · norm_num
  have h0060 : Y 5 ≤ 107 := by
    linarith only [h0059, h0049]
  have h0062 : False := by
    apply box_conflict (a := 100) (b := 47) (dp 0 5 (by decide))
    · linarith only [h0000, h0057, h0002, h0003, h0058, h0021, h0022, h0060]
    · linarith only [h0000, h0057, h0002, h0003, h0058, h0021, h0022, h0060]
    · linarith only [h0000, h0057, h0002, h0003, h0058, h0021, h0022, h0060]
    · linarith only [h0000, h0057, h0002, h0003, h0058, h0021, h0022, h0060]
    · norm_num
  exact h0062

private theorem case_312102330 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 2, 3, 3, 0] x y) (sep : SeparatedAt 1 x y)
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
  have h0062 :=
    cut_312102330_01 X Y dp
      h0000 h0001 h0002 h0003 h0020 h0021 h0022 h0023 h0036 h0037 h0038 h0039
      h0040 h0041 h0042 h0043
  exact h0062

/-- Closed corner boxes for `312 / 102 / 330` force a six-point strip. -/
theorem grid_pattern_312102330 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 0, 2, 3, 3, 0] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_312102330 x y fit sep).elim

def gridPatterns06 : List Pattern := [
  ![1, 2, 2, 1, 1, 0, 3, 1, 3],
  ![1, 2, 2, 1, 1, 1, 3, 1, 1],
  ![1, 2, 2, 3, 0, 0, 1, 2, 2],
  ![1, 3, 3, 2, 0, 1, 2, 0, 2],
  ![1, 3, 3, 2, 0, 1, 2, 0, 3],
  ![2, 1, 2, 0, 1, 1, 2, 1, 3],
  ![2, 1, 2, 0, 1, 2, 2, 1, 1],
  ![2, 1, 2, 0, 1, 2, 3, 1, 1],
  ![2, 1, 2, 0, 3, 1, 2, 0, 2],
  ![2, 1, 2, 1, 1, 0, 1, 2, 2],
  ![2, 1, 2, 1, 1, 1, 3, 0, 3],
  ![2, 1, 2, 1, 3, 0, 2, 0, 3],
  ![2, 1, 2, 2, 0, 0, 1, 3, 3],
  ![2, 1, 3, 1, 0, 3, 1, 2, 1],
  ![2, 1, 3, 1, 1, 1, 2, 0, 3],
  ![3, 1, 2, 0, 1, 2, 2, 2, 0],
  ![3, 1, 2, 1, 0, 1, 1, 3, 3],
  ![3, 1, 2, 1, 0, 2, 3, 3, 0]
]

theorem gridPatterns06_forces_strip {p : Pattern} (hp : p ∈ gridPatterns06)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  simp only [gridPatterns06, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_pattern_122110313 x y fit sep
  · exact grid_pattern_122111311 x y fit sep
  · exact grid_pattern_122300122 x y fit sep
  · exact grid_pattern_133201202 x y fit sep
  · exact grid_pattern_133201203 x y fit sep
  · exact grid_pattern_212011213 x y fit sep
  · exact grid_pattern_212012211 x y fit sep
  · exact grid_pattern_212012311 x y fit sep
  · exact grid_pattern_212031202 x y fit sep
  · exact grid_pattern_212110122 x y fit sep
  · exact grid_pattern_212111303 x y fit sep
  · exact grid_pattern_212130203 x y fit sep
  · exact grid_pattern_212200133 x y fit sep
  · exact grid_pattern_213103121 x y fit sep
  · exact grid_pattern_213111203 x y fit sep
  · exact grid_pattern_312012220 x y fit sep
  · exact grid_pattern_312101133 x y fit sep
  · exact grid_pattern_312102330 x y fit sep

end PackingResearch.Twelve.BottomGrid

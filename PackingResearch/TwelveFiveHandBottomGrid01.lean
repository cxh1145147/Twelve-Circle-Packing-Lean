import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

private theorem cut_122101331_01 (X Y : Fin 12 → ℝ)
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
    (h0021 : X 5 ≤ 100)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 60 ≤ X 8)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 260 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    : Y 8 ≤ 216 ∧ 284 ≤ Y 9 ∧ Y 3 ≤ 16 ∧ 84 ≤ Y 2 ∧ Y 5 ≤ 157 ∧ X 8 ≤ 81 ∧ 119 ≤ X 9 ∧ 59 < (X 3 - X 2) ∧ X 2 ≤ 181 := by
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
  have h0054 : 59 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0021, h0032, h0033]
    · linarith only [h0020, h0021, h0032, h0033]
    · norm_num
  have h0055 : Y 5 ≤ 157 := by
    linarith only [h0054, h0049]
  have h0056 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0049, h0050, h0039]
    · linarith only [h0034, h0049, h0050, h0039]
    · norm_num
  have h0057 : X 8 ≤ 81 := by
    linarith only [h0056, h0037]
  have h0058 : 119 ≤ X 9 := by
    linarith only [h0056, h0032]
  have h0059 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0053, h0011, h0014, h0052]
    · linarith only [h0053, h0011, h0014, h0052]
    · norm_num
  have h0060 : X 2 ≤ 181 := by
    linarith only [h0059, h0013]
  exact ⟨h0049, h0050, h0052, h0053, h0055, h0057, h0058, h0059, h0060⟩

private theorem cut_122101331_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 100)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 100)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 160 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0032 : 60 ≤ X 8)
    (h0034 : 200 ≤ Y 8)
    (h0049 : Y 8 ≤ 216)
    (h0053 : 84 ≤ Y 2)
    (h0055 : Y 5 ≤ 157)
    (h0057 : X 8 ≤ 81)
    (h0059 : 59 < (X 3 - X 2))
    (h0060 : X 2 ≤ 181)
    : 219 ≤ X 3 ∧ Y 5 ≤ 133 ∧ X 5 ≤ 76 ∧ Y 0 ≤ 45 ∧ 107 < (X 1 - X 0) ∧ X 0 ≤ 33 := by
  have h0061 : 219 ≤ X 3 := by
    linarith only [h0059, h0008]
  have h0062 : 83 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 81) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0055, h0034]
    · linarith only [h0020, h0021, h0032, h0057]
    · linarith only [h0020, h0021, h0032, h0057]
    · norm_num
  have h0063 : Y 5 ≤ 133 := by
    linarith only [h0062, h0049]
  have h0064 : 59 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 100) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0003, h0022]
    · linarith only [h0000, h0001, h0020, h0021]
    · linarith only [h0000, h0001, h0020, h0021]
    · norm_num
  have h0065 : Y 0 ≤ 74 := by
    linarith only [h0064, h0063]
  have h0066 : 90 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 74) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0065, h0006, h0007]
    · linarith only [h0002, h0065, h0006, h0007]
    · norm_num
  have h0067 : X 0 ≤ 50 := by
    linarith only [h0066, h0005]
  have h0068 : 105 < (X 2 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 5)) (b := 49) (dp 5 2 (by decide))
    · linarith only [h0021, h0008]
    · linarith only [h0022, h0063, h0053, h0011]
    · linarith only [h0022, h0063, h0053, h0011]
    · norm_num
  have h0069 : X 5 ≤ 76 := by
    linarith only [h0068, h0060]
  have h0070 : 88 < (Y 5 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 5 - X 0)) (b := 76) (by simpa only [add_comm] using dp 0 5 (by decide : (0 : Fin 12) ≠ 5))
    · linarith only [h0065, h0022]
    · linarith only [h0000, h0067, h0020, h0069]
    · linarith only [h0000, h0067, h0020, h0069]
    · norm_num
  have h0071 : Y 0 ≤ 45 := by
    linarith only [h0070, h0063]
  have h0072 : 107 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 45) (dp 0 1 (by decide))
    · linarith only [h0067, h0004]
    · linarith only [h0002, h0071, h0006, h0007]
    · linarith only [h0002, h0071, h0006, h0007]
    · norm_num
  have h0073 : X 0 ≤ 33 := by
    linarith only [h0072, h0005]
  exact ⟨h0061, h0063, h0069, h0071, h0072, h0073⟩

private theorem cut_122101331_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0005 : X 1 ≤ 140)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 160 ≤ X 2)
    (h0011 : Y 2 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 60 ≤ Y 4)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0030 : 260 ≤ Y 7)
    (h0032 : 60 ≤ X 8)
    (h0034 : 200 ≤ Y 8)
    (h0037 : X 9 ≤ 140)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0043 : Y 10 ≤ 240)
    (h0049 : Y 8 ≤ 216)
    (h0050 : 284 ≤ Y 9)
    (h0052 : Y 3 ≤ 16)
    (h0053 : 84 ≤ Y 2)
    (h0057 : X 8 ≤ 81)
    (h0058 : 119 ≤ X 9)
    (h0060 : X 2 ≤ 181)
    (h0061 : 219 ≤ X 3)
    (h0072 : 107 < (X 1 - X 0))
    : 107 ≤ X 1 ∧ Y 1 ≤ 10 ∧ 90 ≤ Y 2 ∧ X 1 ≤ 122 ∧ 166 ≤ X 2 ∧ Y 10 ≤ 217 ∧ 283 ≤ Y 7 ∧ 83 ≤ Y 4 := by
  have h0074 : 107 ≤ X 1 := by
    linarith only [h0072, h0000]
  have h0075 : 90 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 74) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0053]
    · linarith only [h0074, h0005, h0008, h0060]
    · linarith only [h0074, h0005, h0008, h0060]
    · norm_num
  have h0076 : Y 1 ≤ 10 := by
    linarith only [h0075, h0011]
  have h0077 : 90 ≤ Y 2 := by
    linarith only [h0075, h0006]
  have h0078 : 59 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 100) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0076, h0077, h0011]
    · linarith only [h0006, h0076, h0077, h0011]
    · norm_num
  have h0079 : X 1 ≤ 122 := by
    linarith only [h0078, h0060]
  have h0080 : 166 ≤ X 2 := by
    linarith only [h0078, h0074]
  have h0081 : 83 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 81) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0050]
    · linarith only [h0040, h0041, h0058, h0037]
    · linarith only [h0040, h0041, h0058, h0037]
    · norm_num
  have h0082 : Y 10 ≤ 217 := by
    linarith only [h0081, h0039]
  have h0083 : 83 < (Y 7 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 7 - X 8)) (b := 81) (by simpa only [add_comm] using dp 8 7 (by decide : (8 : Fin 12) ≠ 7))
    · linarith only [h0049, h0030]
    · linarith only [h0032, h0057, h0028, h0029]
    · linarith only [h0032, h0057, h0028, h0029]
    · norm_num
  have h0084 : 283 ≤ Y 7 := by
    linarith only [h0083, h0034]
  have h0085 : 83 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0052, h0018]
    · linarith only [h0061, h0013, h0016, h0017]
    · linarith only [h0061, h0013, h0016, h0017]
    · norm_num
  have h0086 : 83 ≤ Y 4 := by
    linarith only [h0085, h0014]
  exact ⟨h0074, h0076, h0077, h0079, h0080, h0082, h0084, h0086⟩

private theorem cut_122101331_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 100)
    (h0013 : X 3 ≤ 240)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0019 : Y 4 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0022 : 100 ≤ Y 5)
    (h0024 : 200 ≤ X 6)
    (h0025 : X 6 ≤ 300)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0052 : Y 3 ≤ 16)
    (h0060 : X 2 ≤ 181)
    (h0061 : 219 ≤ X 3)
    (h0063 : Y 5 ≤ 133)
    (h0069 : X 5 ≤ 76)
    (h0071 : Y 0 ≤ 45)
    (h0073 : X 0 ≤ 33)
    (h0074 : 107 ≤ X 1)
    (h0076 : Y 1 ≤ 10)
    (h0077 : 90 ≤ Y 2)
    (h0079 : X 1 ≤ 122)
    (h0080 : 166 ≤ X 2)
    (h0082 : Y 10 ≤ 217)
    (h0086 : 83 ≤ Y 4)
    : 249 ≤ X 6 ∧ Y 4 ≤ 96 ∧ 187 ≤ Y 6 ∧ 22178 ≤ 196 * (X 1 - X 0) + (-35 : ℝ) * (Y 1 - Y 0) ∧ 18407 ≤ 43 * (X 5 - X 0) + 188 * (Y 5 - Y 0) ∧ 24856 ≤ 118 * (X 2 - X 1) + 180 * (Y 2 - Y 1) ∧ 23812 ≤ 112 * (X 3 - X 2) + (-174 : ℝ) * (Y 3 - Y 2) ∧ 25586 ≤ 13 * (X 10 - X 2) + 227 * (Y 10 - Y 2) ∧ 21652 ≤ 101 * (X 4 - X 3) + 163 * (Y 4 - Y 3) := by
  have h0087 : 59 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0026]
    · linarith only [h0016, h0017, h0024, h0025]
    · linarith only [h0016, h0017, h0024, h0025]
    · norm_num
  have h0088 : 142 ≤ Y 6 := by
    linarith only [h0087, h0086]
  have h0089 : 89 < (X 6 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 10)) (b := 75) (dp 10 6 (by decide))
    · linarith only [h0041, h0024]
    · linarith only [h0042, h0082, h0088, h0027]
    · linarith only [h0042, h0082, h0088, h0027]
    · norm_num
  have h0090 : 249 ≤ X 6 := by
    linarith only [h0089, h0040]
  have h0091 : 104 < (Y 6 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 6 - X 4)) (b := 51) (by simpa only [add_comm] using dp 4 6 (by decide : (4 : Fin 12) ≠ 6))
    · linarith only [h0019, h0088]
    · linarith only [h0016, h0017, h0090, h0025]
    · linarith only [h0016, h0017, h0090, h0025]
    · norm_num
  have h0092 : Y 4 ≤ 96 := by
    linarith only [h0091, h0027]
  have h0093 : 187 ≤ Y 6 := by
    linarith only [h0091, h0086]
  have h0096 : 22178 ≤ 196 * (X 1 - X 0) + (-35 : ℝ) * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 74) (b := 122) (c := (-45 : ℝ)) (d := 10)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0073, h0002, h0071, h0074, h0079, h0006, h0076])
      (by linarith only [h0000, h0073, h0002, h0071, h0074, h0079, h0006, h0076])
      (by linarith only [h0000, h0073, h0002, h0071, h0074, h0079, h0006, h0076])
      (by linarith only [h0000, h0073, h0002, h0071, h0074, h0079, h0006, h0076])
    linarith only [step]
  have h0100 : 18407 ≤ 43 * (X 5 - X 0) + 188 * (Y 5 - Y 0) := by
    have step := scaled_secant (a := (-33 : ℝ)) (b := 76) (c := 55) (d := 133)
      (dp 0 5 (by decide))
      (by linarith only [h0000, h0073, h0002, h0071, h0020, h0069, h0022, h0063])
      (by linarith only [h0000, h0073, h0002, h0071, h0020, h0069, h0022, h0063])
      (by linarith only [h0000, h0073, h0002, h0071, h0020, h0069, h0022, h0063])
      (by linarith only [h0000, h0073, h0002, h0071, h0020, h0069, h0022, h0063])
    linarith only [step]
  have h0107 : 24856 ≤ 118 * (X 2 - X 1) + 180 * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 44) (b := 74) (c := 80) (d := 100)
      (dp 1 2 (by decide))
      (by linarith only [h0074, h0079, h0006, h0076, h0080, h0060, h0077, h0011])
      (by linarith only [h0074, h0079, h0006, h0076, h0080, h0060, h0077, h0011])
      (by linarith only [h0074, h0079, h0006, h0076, h0080, h0060, h0077, h0011])
      (by linarith only [h0074, h0079, h0006, h0076, h0080, h0060, h0077, h0011])
    linarith only [step]
  have h0117 : 23812 ≤ 112 * (X 3 - X 2) + (-174 : ℝ) * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 38) (b := 74) (c := (-100 : ℝ)) (d := (-74 : ℝ))
      (dp 2 3 (by decide))
      (by linarith only [h0080, h0060, h0077, h0011, h0061, h0013, h0014, h0052])
      (by linarith only [h0080, h0060, h0077, h0011, h0061, h0013, h0014, h0052])
      (by linarith only [h0080, h0060, h0077, h0011, h0061, h0013, h0014, h0052])
      (by linarith only [h0080, h0060, h0077, h0011, h0061, h0013, h0014, h0052])
    linarith only [step]
  have h0124 : 25586 ≤ 13 * (X 10 - X 2) + 227 * (Y 10 - Y 2) := by
    have step := scaled_secant (a := (-21 : ℝ)) (b := 34) (c := 100) (d := 127)
      (dp 2 10 (by decide))
      (by linarith only [h0080, h0060, h0077, h0011, h0040, h0041, h0042, h0082])
      (by linarith only [h0080, h0060, h0077, h0011, h0040, h0041, h0042, h0082])
      (by linarith only [h0080, h0060, h0077, h0011, h0040, h0041, h0042, h0082])
      (by linarith only [h0080, h0060, h0077, h0011, h0040, h0041, h0042, h0082])
    linarith only [step]
  have h0126 : 21652 ≤ 101 * (X 4 - X 3) + 163 * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 20) (b := 81) (c := 67) (d := 96)
      (dp 3 4 (by decide))
      (by linarith only [h0061, h0013, h0014, h0052, h0016, h0017, h0086, h0092])
      (by linarith only [h0061, h0013, h0014, h0052, h0016, h0017, h0086, h0092])
      (by linarith only [h0061, h0013, h0014, h0052, h0016, h0017, h0086, h0092])
      (by linarith only [h0061, h0013, h0014, h0052, h0016, h0017, h0086, h0092])
    linarith only [step]
  exact ⟨h0090, h0092, h0093, h0096, h0100, h0107, h0117, h0124, h0126⟩

private theorem cut_122101331_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0006 : 0 ≤ Y 1)
    (h0011 : Y 2 ≤ 100)
    (h0014 : 0 ≤ Y 3)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0020 : 0 ≤ X 5)
    (h0022 : 100 ≤ Y 5)
    (h0025 : X 6 ≤ 300)
    (h0027 : Y 6 ≤ 200)
    (h0028 : 0 ≤ X 7)
    (h0029 : X 7 ≤ 40)
    (h0031 : Y 7 ≤ 300)
    (h0032 : 60 ≤ X 8)
    (h0034 : 200 ≤ Y 8)
    (h0037 : X 9 ≤ 140)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 160 ≤ X 10)
    (h0041 : X 10 ≤ 200)
    (h0042 : 200 ≤ Y 10)
    (h0049 : Y 8 ≤ 216)
    (h0050 : 284 ≤ Y 9)
    (h0057 : X 8 ≤ 81)
    (h0058 : 119 ≤ X 9)
    (h0063 : Y 5 ≤ 133)
    (h0069 : X 5 ≤ 76)
    (h0082 : Y 10 ≤ 217)
    (h0084 : 283 ≤ Y 7)
    (h0086 : 83 ≤ Y 4)
    (h0090 : 249 ≤ X 6)
    (h0092 : Y 4 ≤ 96)
    (h0093 : 187 ≤ Y 6)
    (h0096 : 22178 ≤ 196 * (X 1 - X 0) + (-35 : ℝ) * (Y 1 - Y 0))
    (h0100 : 18407 ≤ 43 * (X 5 - X 0) + 188 * (Y 5 - Y 0))
    (h0107 : 24856 ≤ 118 * (X 2 - X 1) + 180 * (Y 2 - Y 1))
    (h0117 : 23812 ≤ 112 * (X 3 - X 2) + (-174 : ℝ) * (Y 3 - Y 2))
    (h0124 : 25586 ≤ 13 * (X 10 - X 2) + 227 * (Y 10 - Y 2))
    (h0126 : 21652 ≤ 101 * (X 4 - X 3) + 163 * (Y 4 - Y 3))
    : False := by
  have h0135 : 22207 ≤ (-11 : ℝ) * (X 6 - X 4) + 208 * (Y 6 - Y 4) := by
    have step := scaled_secant (a := (-51 : ℝ)) (b := 40) (c := 91) (d := 117)
      (dp 4 6 (by decide))
      (by linarith only [h0016, h0017, h0086, h0092, h0090, h0025, h0093, h0027])
      (by linarith only [h0016, h0017, h0086, h0092, h0090, h0025, h0093, h0027])
      (by linarith only [h0016, h0017, h0086, h0092, h0090, h0025, h0093, h0027])
      (by linarith only [h0016, h0017, h0086, h0092, h0090, h0025, h0093, h0027])
    linarith only [step]
  have h0143 : 20076 ≤ 65 * (X 8 - X 5) + 183 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-16 : ℝ)) (b := 81) (c := 67) (d := 116)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0069, h0022, h0063, h0032, h0057, h0034, h0049])
      (by linarith only [h0020, h0069, h0022, h0063, h0032, h0057, h0034, h0049])
      (by linarith only [h0020, h0069, h0022, h0063, h0032, h0057, h0034, h0049])
      (by linarith only [h0020, h0069, h0022, h0063, h0032, h0057, h0034, h0049])
    linarith only [step]
  have h0150 : 20460 ≤ (-189 : ℝ) * (X 10 - X 6) + 30 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := (-140 : ℝ)) (b := (-49 : ℝ)) (c := 0) (d := 30)
      (dp 6 10 (by decide))
      (by linarith only [h0090, h0025, h0093, h0027, h0040, h0041, h0042, h0082])
      (by linarith only [h0090, h0025, h0093, h0027, h0040, h0041, h0042, h0082])
      (by linarith only [h0090, h0025, h0093, h0027, h0040, h0041, h0042, h0082])
      (by linarith only [h0090, h0025, h0093, h0027, h0040, h0041, h0042, h0082])
    linarith only [step]
  have h0152 : 21920 ≤ 101 * (X 8 - X 7) + (-167 : ℝ) * (Y 8 - Y 7) := by
    have step := scaled_secant (a := 20) (b := 81) (c := (-100 : ℝ)) (d := (-67 : ℝ))
      (dp 7 8 (by decide))
      (by linarith only [h0028, h0029, h0084, h0031, h0032, h0057, h0034, h0049])
      (by linarith only [h0028, h0029, h0084, h0031, h0032, h0057, h0034, h0049])
      (by linarith only [h0028, h0029, h0084, h0031, h0032, h0057, h0034, h0049])
      (by linarith only [h0028, h0029, h0084, h0031, h0032, h0057, h0034, h0049])
    linarith only [step]
  have h0156 : 23440 ≤ 118 * (X 9 - X 8) + 168 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 38) (b := 80) (c := 68) (d := 100)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0057, h0034, h0049, h0058, h0037, h0050, h0039])
      (by linarith only [h0032, h0057, h0034, h0049, h0058, h0037, h0050, h0039])
      (by linarith only [h0032, h0057, h0034, h0049, h0058, h0037, h0050, h0039])
      (by linarith only [h0032, h0057, h0034, h0049, h0058, h0037, h0050, h0039])
    linarith only [step]
  have h0159 : 21920 ≤ 101 * (X 10 - X 9) + (-167 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 20) (b := 81) (c := (-100 : ℝ)) (d := (-67 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0058, h0037, h0050, h0039, h0040, h0041, h0042, h0082])
      (by linarith only [h0058, h0037, h0050, h0039, h0040, h0041, h0042, h0082])
      (by linarith only [h0058, h0037, h0050, h0039, h0040, h0041, h0042, h0082])
      (by linarith only [h0058, h0037, h0050, h0039, h0040, h0041, h0042, h0082])
    linarith only [step]
  have h0172 : 289 ≤ X 4 := by
    linarith only [h0000, h0006, h0011, h0014, h0020, h0025, h0027, h0032, h0039, h0096, h0100, h0107, h0117, h0124, h0126, h0135, h0143, h0150, h0156, h0159]
  have h0173 : 86 ≤ Y 4 := by
    linarith only [h0000, h0006, h0011, h0014, h0017, h0020, h0025, h0028, h0031, h0039, h0096, h0100, h0107, h0117, h0124, h0126, h0135, h0143, h0150, h0152, h0156, h0159]
  have h0174 : Y 4 ≤ 94 := by
    linarith only [h0000, h0006, h0014, h0017, h0020, h0027, h0032, h0058, h0039, h0096, h0100, h0107, h0117, h0124, h0126, h0135, h0143, h0150, h0156, h0159]
  have h0177 : 291 ≤ X 6 := by
    linarith only [h0000, h0006, h0014, h0017, h0020, h0027, h0032, h0058, h0039, h0096, h0100, h0107, h0117, h0124, h0126, h0135, h0143, h0150, h0156, h0159]
  have h0178 : 193 ≤ Y 6 := by
    linarith only [h0000, h0006, h0011, h0014, h0017, h0020, h0025, h0028, h0031, h0039, h0096, h0100, h0107, h0117, h0124, h0126, h0135, h0143, h0150, h0152, h0156, h0159]
  have h0191 : False := by
    apply box_conflict (a := 11) (b := 114) (dp 4 6 (by decide))
    · linarith only [h0172, h0017, h0173, h0174, h0177, h0025, h0178, h0027]
    · linarith only [h0172, h0017, h0173, h0174, h0177, h0025, h0178, h0027]
    · linarith only [h0172, h0017, h0173, h0174, h0177, h0025, h0178, h0027]
    · linarith only [h0172, h0017, h0173, h0174, h0177, h0025, h0178, h0027]
    · norm_num
  exact h0191

private theorem case_122101331 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 0, 1, 3, 3, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0049, h0050, h0052, h0053, h0055, h0057, h0058, h0059, h0060⟩ :=
    cut_122101331_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0023 h0032
      h0033 h0034 h0035 h0036 h0037 h0038 h0039
  obtain ⟨h0061, h0063, h0069, h0071, h0072, h0073⟩ :=
    cut_122101331_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0011 h0020 h0021
      h0022 h0032 h0034 h0049 h0053 h0055 h0057 h0059 h0060
  obtain ⟨h0074, h0076, h0077, h0079, h0080, h0082, h0084, h0086⟩ :=
    cut_122101331_03 X Y dp
      h0000 h0005 h0006 h0007 h0008 h0011 h0013 h0014 h0016 h0017 h0018 h0028
      h0029 h0030 h0032 h0034 h0037 h0039 h0040 h0041 h0043 h0049 h0050 h0052
      h0053 h0057 h0058 h0060 h0061 h0072
  obtain ⟨h0090, h0092, h0093, h0096, h0100, h0107, h0117, h0124, h0126⟩ :=
    cut_122101331_04 X Y dp
      h0000 h0002 h0006 h0011 h0013 h0014 h0016 h0017 h0019 h0020 h0022 h0024
      h0025 h0026 h0027 h0040 h0041 h0042 h0052 h0060 h0061 h0063 h0069 h0071
      h0073 h0074 h0076 h0077 h0079 h0080 h0082 h0086
  have h0191 :=
    cut_122101331_05 X Y dp
      h0000 h0006 h0011 h0014 h0016 h0017 h0020 h0022 h0025 h0027 h0028 h0029
      h0031 h0032 h0034 h0037 h0039 h0040 h0041 h0042 h0049 h0050 h0057 h0058
      h0063 h0069 h0082 h0084 h0086 h0090 h0092 h0093 h0096 h0100 h0107 h0117
      h0124 h0126
  exact h0191

/-- Closed corner boxes for `122 / 101 / 331` force a six-point strip. -/
theorem grid_pattern_122101331 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 0, 1, 3, 3, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122101331 x y fit sep).elim

private theorem cut_122111202_01 (X Y : Fin 12 → ℝ)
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
  have h0053 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0050, h0011, h0014, h0049]
    · linarith only [h0050, h0011, h0014, h0049]
    · norm_num
  have h0055 : 219 ≤ X 3 := by
    linarith only [h0053, h0008]
  have h0062 : 83 < (Y 4 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 4 - X 3)) (b := 81) (by simpa only [add_comm] using dp 3 4 (by decide : (3 : Fin 12) ≠ 4))
    · linarith only [h0049, h0018]
    · linarith only [h0055, h0013, h0016, h0017]
    · linarith only [h0055, h0013, h0016, h0017]
    · norm_num
  have h0063 : 83 ≤ Y 4 := by
    linarith only [h0062, h0014]
  have h0064 : 59 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 100) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0030]
    · linarith only [h0016, h0017, h0028, h0029]
    · linarith only [h0016, h0017, h0028, h0029]
    · norm_num
  have h0065 : 142 ≤ Y 7 := by
    linarith only [h0064, h0063]
  have h0066 : 63 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 98) (dp 10 7 (by decide))
    · linarith only [h0041, h0028]
    · linarith only [h0042, h0043, h0065, h0031]
    · linarith only [h0042, h0043, h0065, h0031]
    · norm_num
  have h0067 : X 10 ≤ 237 := by
    linarith only [h0066, h0029]
  have h0068 : 263 ≤ X 7 := by
    linarith only [h0066, h0040]
  have h0069 : 109 < (Y 7 - Y 4) := by
    apply directed_gap (s := 20) (v := (X 7 - X 4)) (b := 40) (by simpa only [add_comm] using dp 4 7 (by decide : (4 : Fin 12) ≠ 7))
    · linarith only [h0019, h0065]
    · linarith only [h0016, h0017, h0068, h0029]
    · linarith only [h0016, h0017, h0068, h0029]
    · norm_num
  exact ⟨h0063, h0067, h0068, h0069⟩

private theorem cut_122111202_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0029 : X 7 ≤ 300)
    (h0031 : Y 7 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0063 : 83 ≤ Y 4)
    (h0067 : X 10 ≤ 237)
    (h0068 : 263 ≤ X 7)
    (h0069 : 109 < (Y 7 - Y 4))
    : False := by
  have h0071 : 192 ≤ Y 7 := by
    linarith only [h0069, h0063]
  have h0072 : False := by
    apply box_conflict (a := 100) (b := 48) (dp 7 10 (by decide))
    · linarith only [h0068, h0029, h0071, h0031, h0040, h0067, h0042, h0043]
    · linarith only [h0068, h0029, h0071, h0031, h0040, h0067, h0042, h0043]
    · linarith only [h0068, h0029, h0071, h0031, h0040, h0067, h0042, h0043]
    · linarith only [h0068, h0029, h0071, h0031, h0040, h0067, h0042, h0043]
    · norm_num
  exact h0072

private theorem case_122111202 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0063, h0067, h0068, h0069⟩ :=
    cut_122111202_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019
      h0028 h0029 h0030 h0031 h0040 h0041 h0042 h0043
  have h0072 :=
    cut_122111202_02 X Y dp
      h0029 h0031 h0040 h0042 h0043 h0063 h0067 h0068 h0069
  exact h0072

/-- Closed corner boxes for `122 / 111 / 202` force a six-point strip. -/
theorem grid_pattern_122111202 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 1, 1, 1, 2, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122111202 x y fit sep).elim

private theorem cut_122200213_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_122200213_02 (X Y : Fin 12 → ℝ)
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

private theorem case_122200213 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_122200213_01 X Y dp
      h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0075 :=
    cut_122200213_02 X Y dp
      h0025 h0026 h0037 h0038 h0040 h0041 h0043 h0050 h0055 h0063 h0065 h0066
  exact h0075

/-- Closed corner boxes for `122 / 200 / 213` force a six-point strip. -/
theorem grid_pattern_122200213 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 0, 0, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122200213 x y fit sep).elim

private theorem cut_122210112_01 (X Y : Fin 12 → ℝ)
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
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    : False := by
  have h0048 : 84 < (Y 2 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 2 - X 3)) (b := 80) (by simpa only [add_comm] using dp 3 2 (by decide : (3 : Fin 12) ≠ 2))
    · linarith only [h0015, h0010]
    · linarith only [h0012, h0013, h0008, h0009]
    · linarith only [h0012, h0013, h0008, h0009]
    · norm_num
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
  have h0056 : 85 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 79) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0055, h0029, h0040, h0041]
    · linarith only [h0055, h0029, h0040, h0041]
    · norm_num
  have h0057 : Y 7 ≤ 155 := by
    linarith only [h0056, h0043]
  have h0059 : False := by
    apply box_conflict (a := 40) (b := 71) (dp 2 7 (by decide))
    · linarith only [h0008, h0009, h0050, h0011, h0055, h0029, h0052, h0057]
    · linarith only [h0008, h0009, h0050, h0011, h0055, h0029, h0052, h0057]
    · linarith only [h0008, h0009, h0050, h0011, h0055, h0029, h0052, h0057]
    · linarith only [h0008, h0009, h0050, h0011, h0055, h0029, h0052, h0057]
    · norm_num
  exact h0059

private theorem case_122210112 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 1, 0, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_122210112_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027
      h0028 h0029 h0030 h0031 h0040 h0041 h0042 h0043
  exact h0059

/-- Closed corner boxes for `122 / 210 / 112` force a six-point strip. -/
theorem grid_pattern_122210112 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 2, 1, 0, 1, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122210112 x y fit sep).elim

private theorem cut_122310303_01 (X Y : Fin 12 → ℝ)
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
    : 84 ≤ X 9 ∧ 84 ≤ Y 2 ∧ 148 ≤ X 7 ∧ Y 2 ≤ 96 ∧ 188 ≤ Y 7 ∧ 66 < (X 3 - X 2) := by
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
  have h0052 : Y 3 ≤ 16 := by
    linarith only [h0051, h0011]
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
  have h0059 : Y 2 ≤ 96 := by
    linarith only [h0058, h0031]
  have h0060 : 188 ≤ Y 7 := by
    linarith only [h0058, h0053]
  have h0061 : 66 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 96) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0053, h0059, h0014, h0052]
    · linarith only [h0053, h0059, h0014, h0052]
    · norm_num
  exact ⟨h0050, h0053, h0057, h0059, h0060, h0061⟩

private theorem cut_122310303_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 100 ≤ X 1)
    (h0005 : X 1 ≤ 140)
    (h0006 : 0 ≤ Y 1)
    (h0007 : Y 1 ≤ 40)
    (h0008 : 160 ≤ X 2)
    (h0013 : X 3 ≤ 240)
    (h0029 : X 7 ≤ 200)
    (h0031 : Y 7 ≤ 200)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0050 : 84 ≤ X 9)
    (h0053 : 84 ≤ Y 2)
    (h0057 : 148 ≤ X 7)
    (h0059 : Y 2 ≤ 96)
    (h0060 : 188 ≤ Y 7)
    (h0061 : 66 < (X 3 - X 2))
    : False := by
  have h0062 : X 2 ≤ 174 := by
    linarith only [h0061, h0013]
  have h0064 : 104 < (X 7 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 9)) (b := 52) (dp 9 7 (by decide))
    · linarith only [h0037, h0057]
    · linarith only [h0038, h0039, h0060, h0031]
    · linarith only [h0038, h0039, h0060, h0031]
    · norm_num
  have h0066 : 188 ≤ X 7 := by
    linarith only [h0064, h0050]
  have h0073 : 90 < (Y 2 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 2 - X 1)) (b := 74) (by simpa only [add_comm] using dp 1 2 (by decide : (1 : Fin 12) ≠ 2))
    · linarith only [h0007, h0053]
    · linarith only [h0004, h0005, h0008, h0062]
    · linarith only [h0004, h0005, h0008, h0062]
    · norm_num
  have h0074 : Y 1 ≤ 6 := by
    linarith only [h0073, h0059]
  have h0075 : 90 ≤ Y 2 := by
    linarith only [h0073, h0006]
  have h0079 : 66 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 96) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0006, h0074, h0075, h0059]
    · linarith only [h0006, h0074, h0075, h0059]
    · norm_num
  have h0081 : 166 ≤ X 2 := by
    linarith only [h0079, h0004]
  have h0082 : False := by
    apply box_conflict (a := 34) (b := 110) (dp 2 7 (by decide))
    · linarith only [h0081, h0062, h0075, h0059, h0066, h0029, h0060, h0031]
    · linarith only [h0081, h0062, h0075, h0059, h0066, h0029, h0060, h0031]
    · linarith only [h0081, h0062, h0075, h0059, h0066, h0029, h0060, h0031]
    · linarith only [h0081, h0062, h0075, h0059, h0066, h0029, h0060, h0031]
    · norm_num
  exact h0082

private theorem case_122310303 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 1, 0, 3, 0, 3] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0053, h0057, h0059, h0060, h0061⟩ :=
    cut_122310303_01 X Y dp
      h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0020 h0021 h0022 h0023
      h0028 h0029 h0030 h0031 h0036 h0037 h0038 h0039
  have h0082 :=
    cut_122310303_02 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0013 h0029 h0031 h0037 h0038 h0039 h0050
      h0053 h0057 h0059 h0060 h0061
  exact h0082

/-- Closed corner boxes for `122 / 310 / 303` force a six-point strip. -/
theorem grid_pattern_122310303 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 2, 2, 3, 1, 0, 3, 0, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_122310303 x y fit sep).elim

private theorem cut_133200212_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_133200212_02 (X Y : Fin 12 → ℝ)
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

private theorem case_133200212 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 0, 2, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_133200212_01 X Y dp
      h0024 h0025 h0026 h0027 h0028 h0029 h0030 h0031 h0032 h0033 h0034 h0035
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  have h0070 :=
    cut_133200212_02 X Y dp
      h0037 h0039 h0040 h0041 h0042 h0061 h0065 h0066 h0067
  exact h0070

/-- Closed corner boxes for `133 / 200 / 212` force a six-point strip. -/
theorem grid_pattern_133200212 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 0, 2, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133200212 x y fit sep).elim

private theorem cut_133201211_01 (X Y : Fin 12 → ℝ)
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
  have h0056 : 59 < (Y 8 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 8 - X 6)) (b := 100) (by simpa only [add_comm] using dp 6 8 (by decide : (6 : Fin 12) ≠ 8))
    · linarith only [h0027, h0034]
    · linarith only [h0050, h0025, h0032, h0049]
    · linarith only [h0050, h0025, h0032, h0049]
    · norm_num
  have h0057 : Y 6 ≤ 181 := by
    linarith only [h0056, h0035]
  have h0059 : 59 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 100) (dp 2 3 (by decide))
    · linarith only [h0009, h0012]
    · linarith only [h0010, h0052, h0053, h0015]
    · linarith only [h0010, h0052, h0053, h0015]
    · norm_num
  have h0060 : X 2 ≤ 181 := by
    linarith only [h0059, h0013]
  have h0074 : 83 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 81) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0052, h0006]
    · linarith only [h0008, h0060, h0004, h0005]
    · linarith only [h0008, h0060, h0004, h0005]
    · norm_num
  have h0075 : 83 ≤ Y 1 := by
    linarith only [h0074, h0010]
  have h0076 : False := by
    apply box_conflict (a := 56) (b := 98) (dp 1 6 (by decide))
    · linarith only [h0004, h0005, h0075, h0007, h0050, h0025, h0026, h0057]
    · linarith only [h0004, h0005, h0075, h0007, h0050, h0025, h0026, h0057]
    · linarith only [h0004, h0005, h0075, h0007, h0050, h0025, h0026, h0057]
    · linarith only [h0004, h0005, h0075, h0007, h0050, h0025, h0026, h0057]
    · norm_num
  exact h0076

private theorem case_133201211 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  have h0076 :=
    cut_133201211_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0024 h0025 h0026 h0027 h0032 h0033 h0034 h0035
  exact h0076

/-- Closed corner boxes for `133 / 201 / 211` force a six-point strip. -/
theorem grid_pattern_133201211 (x y : Fin 12 → ℝ)
    (fit : Fits ![1, 3, 3, 2, 0, 1, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_133201211 x y fit sep).elim

private theorem cut_212101122_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212101122 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 1, 2, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_212101122_01 X Y dp
      h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0024 h0025 h0026 h0027
      h0036 h0037 h0038 h0039 h0040 h0041 h0042 h0043
  exact h0059

/-- Closed corner boxes for `212 / 101 / 122` force a six-point strip. -/
theorem grid_pattern_212101122 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 1, 2, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212101122 x y fit sep).elim

private theorem cut_212101213l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212101213l_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212101213l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_212101213l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0028
      h0029 h0030 h0031 h0048
  have h0065 :=
    cut_212101213l_02 X Y dp
      h0004 h0005 h0021 h0031 h0051 h0057 h0058 h0061 h0062
  exact h0065

private theorem cut_212101213r_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212101213r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y)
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
    cut_212101213r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0028 h0029 h0030 h0031 h0048
  exact h0063

/-- Closed corner boxes for `212 / 101 / 213` force a six-point strip. -/
theorem grid_pattern_212101213 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 2, 1, 3] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212101213l x y fit sep h0).elim
  · exact (case_212101213r x y fit sep h0).elim

private theorem cut_212101221_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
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
    (h0033 : X 8 ≤ 100)
    (h0034 : 260 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0037 : X 9 ≤ 140)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    : X 5 ≤ 37 ∧ Y 5 ≤ 108 := by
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
  have h0051 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0050, h0035, h0038, h0049]
    · linarith only [h0050, h0035, h0038, h0049]
    · norm_num
  have h0052 : X 8 ≤ 81 := by
    linarith only [h0051, h0037]
  have h0056 : 83 < (Y 8 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 8 - X 7)) (b := 81) (by simpa only [add_comm] using dp 7 8 (by decide : (7 : Fin 12) ≠ 8))
    · linarith only [h0031, h0050]
    · linarith only [h0028, h0029, h0032, h0052]
    · linarith only [h0028, h0029, h0032, h0052]
    · norm_num
  have h0057 : Y 7 ≤ 217 := by
    linarith only [h0056, h0035]
  have h0058 : 59 < (Y 7 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 7 - X 5)) (b := 100) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0023, h0030]
    · linarith only [h0020, h0021, h0028, h0029]
    · linarith only [h0020, h0021, h0028, h0029]
    · norm_num
  have h0059 : Y 5 ≤ 158 := by
    linarith only [h0058, h0057]
  have h0060 : 63 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 98) (dp 5 1 (by decide))
    · linarith only [h0021, h0004]
    · linarith only [h0022, h0059, h0006, h0007]
    · linarith only [h0022, h0059, h0006, h0007]
    · norm_num
  have h0061 : X 5 ≤ 37 := by
    linarith only [h0060, h0005]
  have h0063 : 109 < (Y 7 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 7 - X 5)) (b := 40) (by simpa only [add_comm] using dp 5 7 (by decide : (5 : Fin 12) ≠ 7))
    · linarith only [h0059, h0030]
    · linarith only [h0020, h0061, h0028, h0029]
    · linarith only [h0020, h0061, h0028, h0029]
    · norm_num
  have h0064 : Y 5 ≤ 108 := by
    linarith only [h0063, h0057]
  exact ⟨h0061, h0064⟩

private theorem cut_212101221_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0020 : 0 ≤ X 5)
    (h0022 : 100 ≤ Y 5)
    (h0061 : X 5 ≤ 37)
    (h0064 : Y 5 ≤ 108)
    : False := by
  have h0066 : False := by
    apply box_conflict (a := 40) (b := 108) (dp 0 5 (by decide))
    · linarith only [h0000, h0001, h0002, h0003, h0020, h0061, h0022, h0064]
    · linarith only [h0000, h0001, h0002, h0003, h0020, h0061, h0022, h0064]
    · linarith only [h0000, h0001, h0002, h0003, h0020, h0061, h0022, h0064]
    · linarith only [h0000, h0001, h0002, h0003, h0020, h0061, h0022, h0064]
    · norm_num
  exact h0066

private theorem case_212101221 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 2, 2, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0061, h0064⟩ :=
    cut_212101221_01 X Y dp
      h0004 h0005 h0006 h0007 h0020 h0021 h0022 h0023 h0028 h0029 h0030 h0031
      h0032 h0033 h0034 h0035 h0036 h0037 h0038 h0039
  have h0066 :=
    cut_212101221_02 X Y dp
      h0000 h0001 h0002 h0003 h0020 h0022 h0061 h0064
  exact h0066

/-- Closed corner boxes for `212 / 101 / 221` force a six-point strip. -/
theorem grid_pattern_212101221 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 2, 2, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_212101221 x y fit sep).elim

private theorem cut_212101312l_01 (X Y : Fin 12 → ℝ)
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

private theorem cut_212101312l_02 (X Y : Fin 12 → ℝ)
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

private theorem case_212101312l (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_212101312l_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0048
  have h0067 :=
    cut_212101312l_02 X Y dp
      h0004 h0007 h0020 h0023 h0032 h0033 h0034 h0035 h0053 h0055 h0060 h0064
  exact h0067

private theorem cut_212101312r_01 (X Y : Fin 12 → ℝ)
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

private theorem case_212101312r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_212101312r_01 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0009 h0010 h0011 h0012
      h0013 h0014 h0015 h0020 h0021 h0022 h0023 h0032 h0033 h0034 h0035 h0048
  exact h0063

/-- Closed corner boxes for `212 / 101 / 312` force a six-point strip. -/
theorem grid_pattern_212101312 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 2, 1, 0, 1, 3, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_212101312l x y fit sep h0).elim
  · exact (case_212101312r x y fit sep h0).elim

private theorem cut_213013311_01 (X Y : Fin 12 → ℝ)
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
    : 284 ≤ X 7 ∧ Y 2 ≤ 36 ∧ 64 ≤ Y 1 ∧ 119 ≤ Y 7 ∧ X 2 ≤ 133 := by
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
  exact ⟨h0050, h0054, h0055, h0058, h0060⟩

private theorem cut_213013311_02 (X Y : Fin 12 → ℝ)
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
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0050 : 284 ≤ X 7)
    (h0054 : Y 2 ≤ 36)
    (h0055 : 64 ≤ Y 1)
    (h0058 : 119 ≤ Y 7)
    (h0060 : X 2 ≤ 133)
    : X 6 ≤ 217 ∧ X 5 ≤ 158 ∧ 153 ≤ Y 5 ∧ 137 ≤ X 5 := by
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
  have h0077 : 77 < (X 5 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 9)) (b := 87) (dp 9 5 (by decide))
    · linarith only [h0037, h0020]
    · linarith only [h0038, h0039, h0076, h0023]
    · linarith only [h0038, h0039, h0076, h0023]
    · norm_num
  have h0079 : 137 ≤ X 5 := by
    linarith only [h0077, h0036]
  exact ⟨h0072, h0074, h0076, h0079⟩

private theorem cut_213013311_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 200 ≤ X 6)
    (h0026 : 160 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0072 : X 6 ≤ 217)
    (h0074 : X 5 ≤ 158)
    (h0076 : 153 ≤ Y 5)
    (h0079 : 137 ≤ X 5)
    : False := by
  have h0080 : False := by
    apply box_conflict (a := 80) (b := 47) (dp 5 6 (by decide))
    · linarith only [h0079, h0074, h0076, h0023, h0024, h0072, h0026, h0027]
    · linarith only [h0079, h0074, h0076, h0023, h0024, h0072, h0026, h0027]
    · linarith only [h0079, h0074, h0076, h0023, h0024, h0072, h0026, h0027]
    · linarith only [h0079, h0074, h0076, h0023, h0024, h0072, h0026, h0027]
    · norm_num
  exact h0080

private theorem case_213013311 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 3, 3, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  obtain ⟨h0050, h0054, h0055, h0058, h0060⟩ :=
    cut_213013311_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0028 h0029 h0030 h0031
  obtain ⟨h0072, h0074, h0076, h0079⟩ :=
    cut_213013311_02 X Y dp
      h0004 h0005 h0007 h0008 h0010 h0020 h0021 h0022 h0023 h0024 h0025 h0026
      h0027 h0029 h0031 h0036 h0037 h0038 h0039 h0050 h0054 h0055 h0058 h0060
  have h0080 :=
    cut_213013311_03 X Y dp
      h0023 h0024 h0026 h0027 h0072 h0074 h0076 h0079
  exact h0080

/-- Closed corner boxes for `213 / 013 / 311` force a six-point strip. -/
theorem grid_pattern_213013311 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 0, 1, 3, 3, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_213013311 x y fit sep).elim

private theorem cut_213103211_01 (X Y : Fin 12 → ℝ)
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
    : 90 < (Y 1 - Y 2) := by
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
  have h0059 : 83 < (X 3 - X 2) := by
    apply directed_gap (s := 20) (v := (Y 3 - Y 2)) (b := 81) (dp 2 3 (by decide))
    · linarith only [h0052, h0012]
    · linarith only [h0010, h0054, h0014, h0057]
    · linarith only [h0010, h0054, h0014, h0057]
    · norm_num
  have h0060 : X 2 ≤ 133 := by
    linarith only [h0059, h0049]
  have h0061 : 90 < (Y 1 - Y 2) := by
    apply directed_gap (s := 20) (v := (X 1 - X 2)) (b := 73) (by simpa only [add_comm] using dp 2 1 (by decide : (2 : Fin 12) ≠ 1))
    · linarith only [h0054, h0055]
    · linarith only [h0008, h0060, h0004, h0005]
    · linarith only [h0008, h0060, h0004, h0005]
    · norm_num
  exact h0061

private theorem cut_213103211_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0022 : 100 ≤ Y 5)
    (h0023 : Y 5 ≤ 200)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 40)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 240)
    (h0061 : 90 < (Y 1 - Y 2))
    : False := by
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
  have h0066 : 72 < (X 5 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 8)) (b := 91) (dp 8 5 (by decide))
    · linarith only [h0033, h0020]
    · linarith only [h0034, h0035, h0065, h0023]
    · linarith only [h0034, h0035, h0065, h0023]
    · norm_num
  have h0068 : 72 ≤ X 5 := by
    linarith only [h0066, h0032]
  have h0069 : 38 < (X 5 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 5 - Y 1)) (b := 110) (dp 1 5 (by decide))
    · linarith only [h0005, h0068]
    · linarith only [h0063, h0007, h0065, h0023]
    · linarith only [h0063, h0007, h0065, h0023]
    · norm_num
  have h0070 : X 1 ≤ 62 := by
    linarith only [h0069, h0021]
  have h0071 : 98 ≤ X 5 := by
    linarith only [h0069, h0004]
  have h0072 : 109 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 40) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0065]
    · linarith only [h0004, h0070, h0071, h0021]
    · linarith only [h0004, h0070, h0071, h0021]
    · norm_num
  have h0073 : Y 1 ≤ 91 := by
    linarith only [h0072, h0023]
  have h0075 : False := by
    apply box_conflict (a := 62) (b := 91) (dp 0 1 (by decide))
    · linarith only [h0000, h0001, h0002, h0003, h0004, h0070, h0063, h0073]
    · linarith only [h0000, h0001, h0002, h0003, h0004, h0070, h0063, h0073]
    · linarith only [h0000, h0001, h0002, h0003, h0004, h0070, h0063, h0073]
    · linarith only [h0000, h0001, h0002, h0003, h0004, h0070, h0063, h0073]
    · norm_num
  exact h0075

private theorem case_213103211 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 3, 2, 1, 1] x y) (sep : SeparatedAt 1 x y)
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
  have h0061 :=
    cut_213103211_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0009 h0010 h0011 h0012 h0013 h0014 h0015
      h0028 h0029 h0030 h0031
  have h0075 :=
    cut_213103211_02 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0007 h0010 h0020 h0021 h0022 h0023
      h0032 h0033 h0034 h0035 h0061
  exact h0075

/-- Closed corner boxes for `213 / 103 / 211` force a six-point strip. -/
theorem grid_pattern_213103211 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 0, 3, 2, 1, 1] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  exact (case_213103211 x y fit sep).elim

private theorem cut_213111112ll_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0004 : 300 ≤ X 1)
    (h0005 : X 1 ≤ 500)
    (h0006 : 300 ≤ Y 1)
    (h0007 : Y 1 ≤ 500)
    (h0008 : 500 ≤ X 2)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 500)
    (h0022 : 500 ≤ Y 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 500 ≤ X 6)
    (h0026 : 500 ≤ Y 6)
    (h0027 : Y 6 ≤ 1000)
    (h0037 : X 9 ≤ 1000)
    (h0038 : 1000 ≤ Y 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 6 ≤ 750)
    : Y 2 ≤ 130 ∧ 370 ≤ Y 1 ∧ 740 ≤ Y 6 ∧ 669 ≤ Y 5 ∧ X 5 ≤ 270 ∧ X 1 ≤ 451 ∧ 599 ≤ X 2 ∧ 299 < (X 10 - X 9) := by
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
  have h0053 : 370 < (Y 6 - Y 1) := by
    apply directed_gap (s := 100) (v := (X 6 - X 1)) (b := 450) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0026]
    · linarith only [h0004, h0005, h0024, h0049]
    · linarith only [h0004, h0005, h0024, h0049]
    · norm_num
  have h0054 : 740 ≤ Y 6 := by
    linarith only [h0053, h0052]
  have h0055 : 299 < (Y 5 - Y 1) := by
    apply directed_gap (s := 100) (v := (X 5 - X 1)) (b := 500) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0022]
    · linarith only [h0004, h0005, h0020, h0021]
    · linarith only [h0004, h0005, h0020, h0021]
    · norm_num
  have h0056 : 669 ≤ Y 5 := by
    linarith only [h0055, h0052]
  have h0057 : 480 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 331) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0056, h0023, h0054, h0027]
    · linarith only [h0056, h0023, h0054, h0027]
    · norm_num
  have h0058 : X 5 ≤ 270 := by
    linarith only [h0057, h0049]
  have h0059 : 299 < (X 2 - X 1) := by
    apply directed_gap (s := 100) (v := (Y 2 - Y 1)) (b := 500) (dp 1 2 (by decide))
    · linarith only [h0005, h0008]
    · linarith only [h0052, h0007, h0010, h0051]
    · linarith only [h0052, h0007, h0010, h0051]
    · norm_num
  have h0060 : X 1 ≤ 451 := by
    linarith only [h0059, h0048]
  have h0061 : 599 ≤ X 2 := by
    linarith only [h0059, h0004]
  have h0062 : 299 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 500) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  exact ⟨h0051, h0052, h0054, h0056, h0058, h0060, h0061, h0062⟩

private theorem cut_213111112ll_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 200)
    (h0003 : Y 0 ≤ 200)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0024 : 500 ≤ X 6)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0030 : 500 ≤ Y 7)
    (h0031 : Y 7 ≤ 1000)
    (h0036 : 500 ≤ X 9)
    (h0038 : 1000 ≤ Y 9)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0049 : X 6 ≤ 750)
    (h0052 : 370 ≤ Y 1)
    (h0054 : 740 ≤ Y 6)
    (h0056 : 669 ≤ Y 5)
    (h0058 : X 5 ≤ 270)
    (h0060 : X 1 ≤ 451)
    (h0062 : 299 < (X 10 - X 9))
    : X 9 ≤ 901 ∧ 1163 ≤ Y 9 ∧ Y 7 ≤ 901 ∧ 599 ≤ Y 7 ∧ 739 ≤ Y 5 ∧ Y 0 ≤ 131 ∧ 521 < (X 6 - X 5) ∧ X 5 ≤ 229 := by
  have h0063 : X 9 ≤ 901 := by
    linarith only [h0062, h0041]
  have h0064 : 423 < (Y 9 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 9 - X 6)) (b := 401) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0038]
    · linarith only [h0024, h0049, h0036, h0063]
    · linarith only [h0024, h0049, h0036, h0063]
    · norm_num
  have h0065 : 1163 ≤ Y 9 := by
    linarith only [h0064, h0054]
  have h0066 : 299 < (Y 10 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 10 - X 7)) (b := 500) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0028, h0029, h0040, h0041]
    · linarith only [h0028, h0029, h0040, h0041]
    · norm_num
  have h0067 : Y 7 ≤ 901 := by
    linarith only [h0066, h0043]
  have h0068 : 299 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0030]
    · linarith only [h0012, h0013, h0028, h0029]
    · linarith only [h0012, h0013, h0028, h0029]
    · norm_num
  have h0069 : 599 ≤ Y 7 := by
    linarith only [h0068, h0014]
  have h0070 : 369 < (Y 5 - Y 1) := by
    apply directed_gap (s := 100) (v := (X 5 - X 1)) (b := 451) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0056]
    · linarith only [h0004, h0060, h0020, h0058]
    · linarith only [h0004, h0060, h0020, h0058]
    · norm_num
  have h0071 : 739 ≤ Y 5 := by
    linarith only [h0070, h0052]
  have h0072 : 369 < (Y 1 - Y 0) := by
    apply directed_gap (s := 100) (v := (X 1 - X 0)) (b := 451) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0052]
    · linarith only [h0000, h0001, h0004, h0060]
    · linarith only [h0000, h0001, h0004, h0060]
    · norm_num
  have h0073 : Y 0 ≤ 131 := by
    linarith only [h0072, h0007]
  have h0074 : 521 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 261) (dp 5 6 (by decide))
    · linarith only [h0058, h0024]
    · linarith only [h0071, h0023, h0054, h0027]
    · linarith only [h0071, h0023, h0054, h0027]
    · norm_num
  have h0075 : X 5 ≤ 229 := by
    linarith only [h0074, h0049]
  exact ⟨h0063, h0065, h0067, h0069, h0071, h0073, h0074, h0075⟩

private theorem cut_213111112ll_03 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 200)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0034 : 1000 ≤ Y 8)
    (h0036 : 500 ≤ X 9)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 6 ≤ 750)
    (h0051 : Y 2 ≤ 130)
    (h0052 : 370 ≤ Y 1)
    (h0054 : 740 ≤ Y 6)
    (h0060 : X 1 ≤ 451)
    (h0061 : 599 ≤ X 2)
    (h0063 : X 9 ≤ 901)
    (h0065 : 1163 ≤ Y 9)
    (h0071 : 739 ≤ Y 5)
    (h0073 : Y 0 ≤ 131)
    (h0074 : 521 < (X 6 - X 5))
    (h0075 : X 5 ≤ 229)
    : 521 ≤ X 6 ∧ X 0 ≤ 152 ∧ 1038 ≤ Y 8 ∧ 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0) ∧ 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1) ∧ 522591 ≤ (-522 : ℝ) * (X 5 - X 1) + 869 * (Y 5 - Y 1) ∧ 522700 ≤ 520 * (X 6 - X 1) + 870 * (Y 6 - Y 1) ∧ 383320 ≤ 130 * (X 9 - X 6) + 942 * (Y 9 - Y 6) ∧ 400300 ≤ 799 * (X 10 - X 9) + (-482 : ℝ) * (Y 10 - Y 9) := by
  have h0076 : 521 ≤ X 6 := by
    linarith only [h0074, h0020]
  have h0077 : 299 < (X 1 - X 0) := by
    apply directed_gap (s := 100) (v := (Y 1 - Y 0)) (b := 500) (dp 0 1 (by decide))
    · linarith only [h0001, h0004]
    · linarith only [h0002, h0073, h0052, h0007]
    · linarith only [h0002, h0073, h0052, h0007]
    · norm_num
  have h0078 : X 0 ≤ 152 := by
    linarith only [h0077, h0060]
  have h0079 : 299 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 500) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0075, h0032, h0033]
    · linarith only [h0020, h0075, h0032, h0033]
    · norm_num
  have h0080 : 1038 ≤ Y 8 := by
    linarith only [h0079, h0071]
  have h0081 : 442 < (Y 9 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 9 - X 6)) (b := 380) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0065]
    · linarith only [h0076, h0049, h0036, h0063]
    · linarith only [h0076, h0049, h0036, h0063]
    · norm_num
  have h0082 : 1182 ≤ Y 9 := by
    linarith only [h0081, h0054]
  have h0083 : 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 239) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0052, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0052, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0052, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0052, h0007])
    linarith only [step]
  have h0094 : 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-240 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0060, h0052, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0052, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0052, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0052, h0007, h0061, h0048, h0010, h0051])
    linarith only [step]
  have h0097 : 522591 ≤ (-522 : ℝ) * (X 5 - X 1) + 869 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-451 : ℝ)) (b := (-71 : ℝ)) (c := 239) (d := 630)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0060, h0052, h0007, h0020, h0075, h0071, h0023])
      (by linarith only [h0004, h0060, h0052, h0007, h0020, h0075, h0071, h0023])
      (by linarith only [h0004, h0060, h0052, h0007, h0020, h0075, h0071, h0023])
      (by linarith only [h0004, h0060, h0052, h0007, h0020, h0075, h0071, h0023])
    linarith only [step]
  have h0098 : 522700 ≤ 520 * (X 6 - X 1) + 870 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 70) (b := 450) (c := 240) (d := 630)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0060, h0052, h0007, h0076, h0049, h0054, h0027])
      (by linarith only [h0004, h0060, h0052, h0007, h0076, h0049, h0054, h0027])
      (by linarith only [h0004, h0060, h0052, h0007, h0076, h0049, h0054, h0027])
      (by linarith only [h0004, h0060, h0052, h0007, h0076, h0049, h0054, h0027])
    linarith only [step]
  have h0136 : 383320 ≤ 130 * (X 9 - X 6) + 942 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-250 : ℝ)) (b := 380) (c := 182) (d := 760)
      (dp 6 9 (by decide))
      (by linarith only [h0076, h0049, h0054, h0027, h0036, h0063, h0082, h0039])
      (by linarith only [h0076, h0049, h0054, h0027, h0036, h0063, h0082, h0039])
      (by linarith only [h0076, h0049, h0054, h0027, h0036, h0063, h0082, h0039])
      (by linarith only [h0076, h0049, h0054, h0027, h0036, h0063, h0082, h0039])
    linarith only [step]
  have h0146 : 400300 ≤ 799 * (X 10 - X 9) + (-482 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 99) (b := 700) (c := (-500 : ℝ)) (d := 18)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0063, h0082, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0063, h0082, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0063, h0082, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0036, h0063, h0082, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  exact ⟨h0076, h0078, h0080, h0083, h0094, h0097, h0098, h0136, h0146⟩

private theorem cut_213111112ll_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0036 : 500 ≤ X 9)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 6 ≤ 750)
    (h0063 : X 9 ≤ 901)
    (h0075 : X 5 ≤ 229)
    (h0076 : 521 ≤ X 6)
    (h0080 : 1038 ≤ Y 8)
    (h0083 : 526248 ≤ 599 * (X 1 - X 0) + 739 * (Y 1 - Y 0))
    (h0094 : 526600 ≤ 598 * (X 2 - X 1) + (-740 : ℝ) * (Y 2 - Y 1))
    (h0097 : 522591 ≤ (-522 : ℝ) * (X 5 - X 1) + 869 * (Y 5 - Y 1))
    (h0098 : 522700 ≤ 520 * (X 6 - X 1) + 870 * (Y 6 - Y 1))
    (h0136 : 383320 ≤ 130 * (X 9 - X 6) + 942 * (Y 9 - Y 6))
    (h0146 : 400300 ≤ 799 * (X 10 - X 9) + (-482 : ℝ) * (Y 10 - Y 9))
    : 408 ≤ Y 1 ∧ 784 ≤ Y 5 ∧ 784 ≤ Y 6 ∧ 1083 ≤ Y 8 ∧ X 5 ≤ 209 ∧ 541 ≤ X 6 ∧ 1242 ≤ Y 9 := by
  have h0149 : 408 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0083, h0094]
  have h0150 : 784 ≤ Y 5 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0083, h0094, h0097]
  have h0151 : 784 ≤ Y 6 := by
    linarith only [h0000, h0002, h0048, h0010, h0049, h0083, h0094, h0098]
  have h0152 : 1183 ≤ Y 9 := by
    linarith only [h0000, h0002, h0048, h0010, h0049, h0041, h0042, h0083, h0094, h0098, h0136, h0146]
  have h0153 : 299 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 500) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0080]
    · linarith only [h0020, h0075, h0032, h0033]
    · linarith only [h0020, h0075, h0032, h0033]
    · norm_num
  have h0154 : 1083 ≤ Y 8 := by
    linarith only [h0153, h0150]
  have h0155 : 442 < (Y 9 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 9 - X 6)) (b := 380) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0152]
    · linarith only [h0076, h0049, h0036, h0063]
    · linarith only [h0076, h0049, h0036, h0063]
    · norm_num
  have h0156 : 1226 ≤ Y 9 := by
    linarith only [h0155, h0151]
  have h0157 : 541 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 216) (dp 5 6 (by decide))
    · linarith only [h0075, h0076]
    · linarith only [h0150, h0023, h0151, h0027]
    · linarith only [h0150, h0023, h0151, h0027]
    · norm_num
  have h0158 : X 5 ≤ 209 := by
    linarith only [h0157, h0049]
  have h0159 : 541 ≤ X 6 := by
    linarith only [h0157, h0020]
  have h0160 : 458 < (Y 9 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 9 - X 6)) (b := 360) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0156]
    · linarith only [h0159, h0049, h0036, h0063]
    · linarith only [h0159, h0049, h0036, h0063]
    · norm_num
  have h0161 : 1242 ≤ Y 9 := by
    linarith only [h0160, h0151]
  exact ⟨h0149, h0150, h0151, h0154, h0158, h0159, h0161⟩

private theorem cut_213111112ll_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0033 : X 8 ≤ 500)
    (h0035 : Y 8 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0039 : Y 9 ≤ 1500)
    (h0063 : X 9 ≤ 901)
    (h0150 : 784 ≤ Y 5)
    (h0154 : 1083 ≤ Y 8)
    (h0158 : X 5 ≤ 209)
    (h0161 : 1242 ≤ Y 9)
    : 1130 ≤ Y 8 ∧ 450 < (X 9 - X 8) := by
  have h0162 : 407 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 417) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0154, h0035, h0161, h0039]
    · linarith only [h0154, h0035, h0161, h0039]
    · norm_num
  have h0163 : X 8 ≤ 494 := by
    linarith only [h0162, h0063]
  have h0164 : 309 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 494) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0154]
    · linarith only [h0020, h0158, h0032, h0163]
    · linarith only [h0020, h0158, h0032, h0163]
    · norm_num
  have h0165 : 1093 ≤ Y 8 := by
    linarith only [h0164, h0150]
  have h0166 : 417 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 407) (dp 8 9 (by decide))
    · linarith only [h0163, h0036]
    · linarith only [h0165, h0035, h0161, h0039]
    · linarith only [h0165, h0035, h0161, h0039]
    · norm_num
  have h0167 : X 8 ≤ 484 := by
    linarith only [h0166, h0063]
  have h0168 : 325 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 484) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0165]
    · linarith only [h0020, h0158, h0032, h0167]
    · linarith only [h0020, h0158, h0032, h0167]
    · norm_num
  have h0169 : 1109 ≤ Y 8 := by
    linarith only [h0168, h0150]
  have h0170 : 432 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 391) (dp 8 9 (by decide))
    · linarith only [h0167, h0036]
    · linarith only [h0169, h0035, h0161, h0039]
    · linarith only [h0169, h0035, h0161, h0039]
    · norm_num
  have h0171 : X 8 ≤ 469 := by
    linarith only [h0170, h0063]
  have h0172 : 346 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 469) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0169]
    · linarith only [h0020, h0158, h0032, h0171]
    · linarith only [h0020, h0158, h0032, h0171]
    · norm_num
  have h0173 : 1130 ≤ Y 8 := by
    linarith only [h0172, h0150]
  have h0174 : 450 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 370) (dp 8 9 (by decide))
    · linarith only [h0171, h0036]
    · linarith only [h0173, h0035, h0161, h0039]
    · linarith only [h0173, h0035, h0161, h0039]
    · norm_num
  exact ⟨h0173, h0174⟩

private theorem cut_213111112ll_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0039 : Y 9 ≤ 1500)
    (h0063 : X 9 ≤ 901)
    (h0150 : 784 ≤ Y 5)
    (h0158 : X 5 ≤ 209)
    (h0161 : 1242 ≤ Y 9)
    (h0173 : 1130 ≤ Y 8)
    (h0174 : 450 < (X 9 - X 8))
    : 1190 ≤ Y 8 ∧ X 8 ≤ 408 := by
  have h0175 : X 8 ≤ 451 := by
    linarith only [h0174, h0063]
  have h0176 : 369 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 451) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0173]
    · linarith only [h0020, h0158, h0032, h0175]
    · linarith only [h0020, h0158, h0032, h0175]
    · norm_num
  have h0177 : 1153 ≤ Y 8 := by
    linarith only [h0176, h0150]
  have h0178 : 468 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 347) (dp 8 9 (by decide))
    · linarith only [h0175, h0036]
    · linarith only [h0177, h0035, h0161, h0039]
    · linarith only [h0177, h0035, h0161, h0039]
    · norm_num
  have h0179 : X 8 ≤ 433 := by
    linarith only [h0178, h0063]
  have h0180 : 390 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 433) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0177]
    · linarith only [h0020, h0158, h0032, h0179]
    · linarith only [h0020, h0158, h0032, h0179]
    · norm_num
  have h0181 : 1174 ≤ Y 8 := by
    linarith only [h0180, h0150]
  have h0182 : 483 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 326) (dp 8 9 (by decide))
    · linarith only [h0179, h0036]
    · linarith only [h0181, h0035, h0161, h0039]
    · linarith only [h0181, h0035, h0161, h0039]
    · norm_num
  have h0183 : X 8 ≤ 418 := by
    linarith only [h0182, h0063]
  have h0184 : 406 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 418) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0181]
    · linarith only [h0020, h0158, h0032, h0183]
    · linarith only [h0020, h0158, h0032, h0183]
    · norm_num
  have h0185 : 1190 ≤ Y 8 := by
    linarith only [h0184, h0150]
  have h0186 : 493 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 310) (dp 8 9 (by decide))
    · linarith only [h0183, h0036]
    · linarith only [h0185, h0035, h0161, h0039]
    · linarith only [h0185, h0035, h0161, h0039]
    · norm_num
  have h0187 : X 8 ≤ 408 := by
    linarith only [h0186, h0063]
  exact ⟨h0185, h0187⟩

private theorem cut_213111112ll_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0036 : 500 ≤ X 9)
    (h0039 : Y 9 ≤ 1500)
    (h0063 : X 9 ≤ 901)
    (h0150 : 784 ≤ Y 5)
    (h0158 : X 5 ≤ 209)
    (h0161 : 1242 ≤ Y 9)
    (h0185 : 1190 ≤ Y 8)
    (h0187 : X 8 ≤ 408)
    : 1210 ≤ Y 8 ∧ 505 < (X 9 - X 8) ∧ X 8 ≤ 396 := by
  have h0188 : 416 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 408) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0185]
    · linarith only [h0020, h0158, h0032, h0187]
    · linarith only [h0020, h0158, h0032, h0187]
    · norm_num
  have h0189 : 1200 ≤ Y 8 := by
    linarith only [h0188, h0150]
  have h0190 : 499 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 300) (dp 8 9 (by decide))
    · linarith only [h0187, h0036]
    · linarith only [h0189, h0035, h0161, h0039]
    · linarith only [h0189, h0035, h0161, h0039]
    · norm_num
  have h0191 : X 8 ≤ 402 := by
    linarith only [h0190, h0063]
  have h0192 : 422 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 402) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0189]
    · linarith only [h0020, h0158, h0032, h0191]
    · linarith only [h0020, h0158, h0032, h0191]
    · norm_num
  have h0193 : 1206 ≤ Y 8 := by
    linarith only [h0192, h0150]
  have h0194 : 503 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 294) (dp 8 9 (by decide))
    · linarith only [h0191, h0036]
    · linarith only [h0193, h0035, h0161, h0039]
    · linarith only [h0193, h0035, h0161, h0039]
    · norm_num
  have h0195 : X 8 ≤ 398 := by
    linarith only [h0194, h0063]
  have h0196 : 503 ≤ X 9 := by
    linarith only [h0194, h0032]
  have h0197 : 426 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 398) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0193]
    · linarith only [h0020, h0158, h0032, h0195]
    · linarith only [h0020, h0158, h0032, h0195]
    · norm_num
  have h0198 : 1210 ≤ Y 8 := by
    linarith only [h0197, h0150]
  have h0199 : 505 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 290) (dp 8 9 (by decide))
    · linarith only [h0195, h0196]
    · linarith only [h0198, h0035, h0161, h0039]
    · linarith only [h0198, h0035, h0161, h0039]
    · norm_num
  have h0200 : X 8 ≤ 396 := by
    linarith only [h0199, h0063]
  exact ⟨h0198, h0199, h0200⟩

private theorem cut_213111112ll_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 6 ≤ 750)
    (h0051 : Y 2 ≤ 130)
    (h0060 : X 1 ≤ 451)
    (h0061 : 599 ≤ X 2)
    (h0063 : X 9 ≤ 901)
    (h0073 : Y 0 ≤ 131)
    (h0078 : X 0 ≤ 152)
    (h0149 : 408 ≤ Y 1)
    (h0150 : 784 ≤ Y 5)
    (h0151 : 784 ≤ Y 6)
    (h0158 : X 5 ≤ 209)
    (h0159 : 541 ≤ X 6)
    (h0161 : 1242 ≤ Y 9)
    (h0198 : 1210 ≤ Y 8)
    (h0199 : 505 < (X 9 - X 8))
    (h0200 : X 8 ≤ 396)
    : 505 ≤ X 9 ∧ 1211 ≤ Y 8 ∧ 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0) ∧ 545600 ≤ 598 * (X 2 - X 1) + (-778 : ℝ) * (Y 2 - Y 1) ∧ 548628 ≤ 540 * (X 6 - X 1) + 876 * (Y 6 - Y 1) ∧ 425072 ≤ 115 * (X 9 - X 6) + 958 * (Y 9 - Y 6) ∧ 504750 ≤ 909 * (X 10 - X 6) + 416 * (Y 10 - Y 6) ∧ 429805 ≤ 794 * (X 10 - X 9) + (-542 : ℝ) * (Y 10 - Y 9) ∧ 412 ≤ Y 1 ∧ 807 ≤ Y 5 ∧ 807 ≤ Y 6 := by
  have h0201 : 505 ≤ X 9 := by
    linarith only [h0199, h0032]
  have h0202 : 427 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 396) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0198]
    · linarith only [h0020, h0158, h0032, h0200]
    · linarith only [h0020, h0158, h0032, h0200]
    · norm_num
  have h0203 : 1211 ≤ Y 8 := by
    linarith only [h0202, h0150]
  have h0204 : 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 277) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0149, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0149, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0149, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0149, h0007])
    linarith only [step]
  have h0215 : 545600 ≤ 598 * (X 2 - X 1) + (-778 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-278 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0060, h0149, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0149, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0149, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0149, h0007, h0061, h0048, h0010, h0051])
    linarith only [step]
  have h0218 : 549169 ≤ (-542 : ℝ) * (X 5 - X 1) + 876 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-451 : ℝ)) (b := (-91 : ℝ)) (c := 284) (d := 592)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0060, h0149, h0007, h0020, h0158, h0150, h0023])
      (by linarith only [h0004, h0060, h0149, h0007, h0020, h0158, h0150, h0023])
      (by linarith only [h0004, h0060, h0149, h0007, h0020, h0158, h0150, h0023])
      (by linarith only [h0004, h0060, h0149, h0007, h0020, h0158, h0150, h0023])
    linarith only [step]
  have h0219 : 548628 ≤ 540 * (X 6 - X 1) + 876 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 90) (b := 450) (c := 284) (d := 592)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0060, h0149, h0007, h0159, h0049, h0151, h0027])
      (by linarith only [h0004, h0060, h0149, h0007, h0159, h0049, h0151, h0027])
      (by linarith only [h0004, h0060, h0149, h0007, h0159, h0049, h0151, h0027])
      (by linarith only [h0004, h0060, h0149, h0007, h0159, h0049, h0151, h0027])
    linarith only [step]
  have h0257 : 425072 ≤ 115 * (X 9 - X 6) + 958 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-245 : ℝ)) (b := 360) (c := 242) (d := 716)
      (dp 6 9 (by decide))
      (by linarith only [h0159, h0049, h0151, h0027, h0201, h0063, h0161, h0039])
      (by linarith only [h0159, h0049, h0151, h0027, h0201, h0063, h0161, h0039])
      (by linarith only [h0159, h0049, h0151, h0027, h0201, h0063, h0161, h0039])
      (by linarith only [h0159, h0049, h0151, h0027, h0201, h0063, h0161, h0039])
    linarith only [step]
  have h0258 : 504750 ≤ 909 * (X 10 - X 6) + 416 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 250) (b := 659) (c := 0) (d := 416)
      (dp 6 10 (by decide))
      (by linarith only [h0159, h0049, h0151, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0159, h0049, h0151, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0159, h0049, h0151, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0159, h0049, h0151, h0027, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0267 : 429805 ≤ 794 * (X 10 - X 9) + (-542 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 99) (b := 695) (c := (-500 : ℝ)) (d := (-42 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0201, h0063, h0161, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0201, h0063, h0161, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0201, h0063, h0161, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0201, h0063, h0161, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0270 : 412 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0204, h0215]
  have h0271 : 807 ≤ Y 5 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0204, h0215, h0218]
  have h0272 : 807 ≤ Y 6 := by
    linarith only [h0000, h0002, h0048, h0010, h0049, h0204, h0215, h0219]
  exact ⟨h0201, h0203, h0204, h0215, h0219, h0257, h0258, h0267, h0270, h0271, h0272⟩

private theorem cut_213111112ll_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 6 ≤ 750)
    (h0063 : X 9 ≤ 901)
    (h0158 : X 5 ≤ 209)
    (h0159 : 541 ≤ X 6)
    (h0200 : X 8 ≤ 396)
    (h0201 : 505 ≤ X 9)
    (h0203 : 1211 ≤ Y 8)
    (h0204 : 545248 ≤ 599 * (X 1 - X 0) + 777 * (Y 1 - Y 0))
    (h0215 : 545600 ≤ 598 * (X 2 - X 1) + (-778 : ℝ) * (Y 2 - Y 1))
    (h0219 : 548628 ≤ 540 * (X 6 - X 1) + 876 * (Y 6 - Y 1))
    (h0257 : 425072 ≤ 115 * (X 9 - X 6) + 958 * (Y 9 - Y 6))
    (h0258 : 504750 ≤ 909 * (X 10 - X 6) + 416 * (Y 10 - Y 6))
    (h0267 : 429805 ≤ 794 * (X 10 - X 9) + (-542 : ℝ) * (Y 10 - Y 9))
    (h0271 : 807 ≤ Y 5)
    (h0272 : 807 ≤ Y 6)
    : X 8 ≤ 383 ∧ 518 ≤ X 9 ∧ 1265 ≤ Y 9 ∧ X 5 ≤ 200 ∧ 550 ≤ X 6 ∧ 1246 ≤ Y 8 := by
  have h0273 : 1245 ≤ Y 9 := by
    linarith only [h0000, h0002, h0048, h0010, h0049, h0041, h0204, h0215, h0219, h0257, h0258, h0267]
  have h0274 : 427 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 396) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0203]
    · linarith only [h0020, h0158, h0032, h0200]
    · linarith only [h0020, h0158, h0032, h0200]
    · norm_num
  have h0275 : 1234 ≤ Y 8 := by
    linarith only [h0274, h0271]
  have h0276 : 518 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 266) (dp 8 9 (by decide))
    · linarith only [h0200, h0201]
    · linarith only [h0275, h0035, h0273, h0039]
    · linarith only [h0275, h0035, h0273, h0039]
    · norm_num
  have h0277 : X 8 ≤ 383 := by
    linarith only [h0276, h0063]
  have h0278 : 518 ≤ X 9 := by
    linarith only [h0276, h0032]
  have h0279 : 458 < (Y 9 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 9 - X 6)) (b := 360) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0273]
    · linarith only [h0159, h0049, h0278, h0063]
    · linarith only [h0159, h0049, h0278, h0063]
    · norm_num
  have h0280 : 1265 ≤ Y 9 := by
    linarith only [h0279, h0272]
  have h0281 : 550 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 193) (dp 5 6 (by decide))
    · linarith only [h0158, h0159]
    · linarith only [h0271, h0023, h0272, h0027]
    · linarith only [h0271, h0023, h0272, h0027]
    · norm_num
  have h0282 : X 5 ≤ 200 := by
    linarith only [h0281, h0049]
  have h0283 : 550 ≤ X 6 := by
    linarith only [h0281, h0020]
  have h0284 : 439 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 383) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0275]
    · linarith only [h0020, h0282, h0032, h0277]
    · linarith only [h0020, h0282, h0032, h0277]
    · norm_num
  have h0285 : 1246 ≤ Y 8 := by
    linarith only [h0284, h0271]
  exact ⟨h0277, h0278, h0280, h0282, h0283, h0285⟩

private theorem cut_213111112ll_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0049 : X 6 ≤ 750)
    (h0063 : X 9 ≤ 901)
    (h0271 : 807 ≤ Y 5)
    (h0272 : 807 ≤ Y 6)
    (h0277 : X 8 ≤ 383)
    (h0278 : 518 ≤ X 9)
    (h0280 : 1265 ≤ Y 9)
    (h0282 : X 5 ≤ 200)
    (h0283 : 550 ≤ X 6)
    (h0285 : 1246 ≤ Y 8)
    : 1272 ≤ Y 9 ∧ 1254 ≤ Y 8 ∧ 528 < (X 9 - X 8) := by
  have h0286 : 524 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 254) (dp 8 9 (by decide))
    · linarith only [h0277, h0278]
    · linarith only [h0285, h0035, h0280, h0039]
    · linarith only [h0285, h0035, h0280, h0039]
    · norm_num
  have h0287 : X 8 ≤ 377 := by
    linarith only [h0286, h0063]
  have h0288 : 524 ≤ X 9 := by
    linarith only [h0286, h0032]
  have h0289 : 465 < (Y 9 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 9 - X 6)) (b := 351) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0280]
    · linarith only [h0283, h0049, h0288, h0063]
    · linarith only [h0283, h0049, h0288, h0063]
    · norm_num
  have h0290 : 1272 ≤ Y 9 := by
    linarith only [h0289, h0272]
  have h0291 : 444 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 377) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0285]
    · linarith only [h0020, h0282, h0032, h0287]
    · linarith only [h0020, h0282, h0032, h0287]
    · norm_num
  have h0292 : 1251 ≤ Y 8 := by
    linarith only [h0291, h0271]
  have h0293 : 527 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 249) (dp 8 9 (by decide))
    · linarith only [h0287, h0288]
    · linarith only [h0292, h0035, h0290, h0039]
    · linarith only [h0292, h0035, h0290, h0039]
    · norm_num
  have h0294 : X 8 ≤ 374 := by
    linarith only [h0293, h0063]
  have h0295 : 527 ≤ X 9 := by
    linarith only [h0293, h0032]
  have h0296 : 447 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 374) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0292]
    · linarith only [h0020, h0282, h0032, h0294]
    · linarith only [h0020, h0282, h0032, h0294]
    · norm_num
  have h0297 : 1254 ≤ Y 8 := by
    linarith only [h0296, h0271]
  have h0298 : 528 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 246) (dp 8 9 (by decide))
    · linarith only [h0294, h0295]
    · linarith only [h0297, h0035, h0290, h0039]
    · linarith only [h0297, h0035, h0290, h0039]
    · norm_num
  exact ⟨h0290, h0297, h0298⟩

private theorem cut_213111112ll_11 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 6 ≤ 750)
    (h0051 : Y 2 ≤ 130)
    (h0060 : X 1 ≤ 451)
    (h0061 : 599 ≤ X 2)
    (h0063 : X 9 ≤ 901)
    (h0073 : Y 0 ≤ 131)
    (h0078 : X 0 ≤ 152)
    (h0270 : 412 ≤ Y 1)
    (h0271 : 807 ≤ Y 5)
    (h0272 : 807 ≤ Y 6)
    (h0282 : X 5 ≤ 200)
    (h0283 : 550 ≤ X 6)
    (h0290 : 1272 ≤ Y 9)
    (h0297 : 1254 ≤ Y 8)
    (h0298 : 528 < (X 9 - X 8))
    : X 8 ≤ 372 ∧ 529 ≤ X 9 ∧ 1256 ≤ Y 8 ∧ 547248 ≤ 599 * (X 1 - X 0) + 781 * (Y 1 - Y 0) ∧ 547600 ≤ 598 * (X 2 - X 1) + (-782 : ℝ) * (Y 2 - Y 1) ∧ 565616 ≤ (-551 : ℝ) * (X 5 - X 1) + 895 * (Y 5 - Y 1) ∧ 565066 ≤ 549 * (X 6 - X 1) + 895 * (Y 6 - Y 1) := by
  have h0299 : X 8 ≤ 373 := by
    linarith only [h0298, h0063]
  have h0300 : 528 ≤ X 9 := by
    linarith only [h0298, h0032]
  have h0301 : 448 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 373) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0297]
    · linarith only [h0020, h0282, h0032, h0299]
    · linarith only [h0020, h0282, h0032, h0299]
    · norm_num
  have h0302 : 1255 ≤ Y 8 := by
    linarith only [h0301, h0271]
  have h0303 : 529 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 245) (dp 8 9 (by decide))
    · linarith only [h0299, h0300]
    · linarith only [h0302, h0035, h0290, h0039]
    · linarith only [h0302, h0035, h0290, h0039]
    · norm_num
  have h0304 : X 8 ≤ 372 := by
    linarith only [h0303, h0063]
  have h0305 : 529 ≤ X 9 := by
    linarith only [h0303, h0032]
  have h0306 : 449 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 372) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0302]
    · linarith only [h0020, h0282, h0032, h0304]
    · linarith only [h0020, h0282, h0032, h0304]
    · norm_num
  have h0307 : 1256 ≤ Y 8 := by
    linarith only [h0306, h0271]
  have h0308 : 547248 ≤ 599 * (X 1 - X 0) + 781 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 281) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0270, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0270, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0270, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0270, h0007])
    linarith only [step]
  have h0319 : 547600 ≤ 598 * (X 2 - X 1) + (-782 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-282 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0060, h0270, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0270, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0270, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0270, h0007, h0061, h0048, h0010, h0051])
    linarith only [step]
  have h0322 : 565616 ≤ (-551 : ℝ) * (X 5 - X 1) + 895 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-451 : ℝ)) (b := (-100 : ℝ)) (c := 307) (d := 588)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0060, h0270, h0007, h0020, h0282, h0271, h0023])
      (by linarith only [h0004, h0060, h0270, h0007, h0020, h0282, h0271, h0023])
      (by linarith only [h0004, h0060, h0270, h0007, h0020, h0282, h0271, h0023])
      (by linarith only [h0004, h0060, h0270, h0007, h0020, h0282, h0271, h0023])
    linarith only [step]
  have h0323 : 565066 ≤ 549 * (X 6 - X 1) + 895 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 99) (b := 450) (c := 307) (d := 588)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0060, h0270, h0007, h0283, h0049, h0272, h0027])
      (by linarith only [h0004, h0060, h0270, h0007, h0283, h0049, h0272, h0027])
      (by linarith only [h0004, h0060, h0270, h0007, h0283, h0049, h0272, h0027])
      (by linarith only [h0004, h0060, h0270, h0007, h0283, h0049, h0272, h0027])
    linarith only [step]
  exact ⟨h0304, h0305, h0307, h0308, h0319, h0322, h0323⟩

private theorem cut_213111112ll_12 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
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
    (h0049 : X 6 ≤ 750)
    (h0063 : X 9 ≤ 901)
    (h0272 : 807 ≤ Y 6)
    (h0282 : X 5 ≤ 200)
    (h0283 : 550 ≤ X 6)
    (h0290 : 1272 ≤ Y 9)
    (h0304 : X 8 ≤ 372)
    (h0305 : 529 ≤ X 9)
    (h0307 : 1256 ≤ Y 8)
    (h0308 : 547248 ≤ 599 * (X 1 - X 0) + 781 * (Y 1 - Y 0))
    (h0319 : 547600 ≤ 598 * (X 2 - X 1) + (-782 : ℝ) * (Y 2 - Y 1))
    (h0322 : 565616 ≤ (-551 : ℝ) * (X 5 - X 1) + 895 * (Y 5 - Y 1))
    (h0323 : 565066 ≤ 549 * (X 6 - X 1) + 895 * (Y 6 - Y 1))
    : 413 ≤ Y 1 ∧ 814 ≤ Y 5 ∧ 814 ≤ Y 6 ∧ 1277 ≤ Y 9 ∧ 1314 ≤ X 11 ∧ 1314 ≤ Y 11 ∧ 1263 ≤ Y 8 ∧ 532 < (X 9 - X 8) := by
  have h0361 : 450925 ≤ 130 * (X 9 - X 6) + 965 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-221 : ℝ)) (b := 351) (c := 272) (d := 693)
      (dp 6 9 (by decide))
      (by linarith only [h0283, h0049, h0272, h0027, h0305, h0063, h0290, h0039])
      (by linarith only [h0283, h0049, h0272, h0027, h0305, h0063, h0290, h0039])
      (by linarith only [h0283, h0049, h0272, h0027, h0305, h0063, h0290, h0039])
      (by linarith only [h0283, h0049, h0272, h0027, h0305, h0063, h0290, h0039])
    linarith only [step]
  have h0362 : 502500 ≤ 900 * (X 10 - X 6) + 393 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 250) (b := 650) (c := 0) (d := 393)
      (dp 6 10 (by decide))
      (by linarith only [h0283, h0049, h0272, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0283, h0049, h0272, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0283, h0049, h0272, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0283, h0049, h0272, h0027, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0371 : 442429 ≤ 770 * (X 10 - X 9) + (-572 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 99) (b := 671) (c := (-500 : ℝ)) (d := (-72 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0305, h0063, h0290, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0305, h0063, h0290, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0305, h0063, h0290, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0305, h0063, h0290, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0373 : 440000 ≤ 600 * (X 11 - X 10) + 600 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 100) (b := 500) (c := 100) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0044, h0045, h0046, h0047])
    linarith only [step]
  have h0374 : 413 ≤ Y 1 := by
    linarith only [h0000, h0002, h0048, h0010, h0308, h0319]
  have h0375 : 814 ≤ Y 5 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0308, h0319, h0322]
  have h0376 : 814 ≤ Y 6 := by
    linarith only [h0000, h0002, h0048, h0010, h0049, h0308, h0319, h0323]
  have h0377 : 1277 ≤ Y 9 := by
    linarith only [h0000, h0002, h0048, h0010, h0049, h0041, h0308, h0319, h0323, h0361, h0362, h0371]
  have h0378 : 1314 ≤ X 11 := by
    linarith only [h0000, h0002, h0048, h0010, h0283, h0042, h0047, h0308, h0319, h0323, h0362, h0373]
  have h0379 : 1314 ≤ Y 11 := by
    linarith only [h0000, h0002, h0048, h0010, h0283, h0042, h0045, h0308, h0319, h0323, h0362, h0373]
  have h0380 : 449 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 372) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0307]
    · linarith only [h0020, h0282, h0032, h0304]
    · linarith only [h0020, h0282, h0032, h0304]
    · norm_num
  have h0381 : 1263 ≤ Y 8 := by
    linarith only [h0380, h0375]
  have h0382 : 532 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 237) (dp 8 9 (by decide))
    · linarith only [h0304, h0305]
    · linarith only [h0381, h0035, h0377, h0039]
    · linarith only [h0381, h0035, h0377, h0039]
    · norm_num
  exact ⟨h0374, h0375, h0376, h0377, h0378, h0379, h0381, h0382⟩

private theorem cut_213111112ll_13 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0049 : X 6 ≤ 750)
    (h0063 : X 9 ≤ 901)
    (h0282 : X 5 ≤ 200)
    (h0283 : 550 ≤ X 6)
    (h0375 : 814 ≤ Y 5)
    (h0376 : 814 ≤ Y 6)
    (h0377 : 1277 ≤ Y 9)
    (h0381 : 1263 ≤ Y 8)
    (h0382 : 532 < (X 9 - X 8))
    : X 5 ≤ 198 ∧ 552 ≤ X 6 ∧ 1281 ≤ Y 9 ∧ X 8 ≤ 368 ∧ 533 ≤ X 9 ∧ 452 < (Y 8 - Y 5) := by
  have h0383 : X 8 ≤ 369 := by
    linarith only [h0382, h0063]
  have h0384 : 532 ≤ X 9 := by
    linarith only [h0382, h0032]
  have h0385 : 552 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 186) (dp 5 6 (by decide))
    · linarith only [h0282, h0283]
    · linarith only [h0375, h0023, h0376, h0027]
    · linarith only [h0375, h0023, h0376, h0027]
    · norm_num
  have h0386 : X 5 ≤ 198 := by
    linarith only [h0385, h0049]
  have h0387 : 552 ≤ X 6 := by
    linarith only [h0385, h0020]
  have h0388 : 467 < (Y 9 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 9 - X 6)) (b := 349) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0377]
    · linarith only [h0387, h0049, h0384, h0063]
    · linarith only [h0387, h0049, h0384, h0063]
    · norm_num
  have h0389 : 1281 ≤ Y 9 := by
    linarith only [h0388, h0376]
  have h0390 : 451 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 369) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0381]
    · linarith only [h0020, h0386, h0032, h0383]
    · linarith only [h0020, h0386, h0032, h0383]
    · norm_num
  have h0391 : 1265 ≤ Y 8 := by
    linarith only [h0390, h0375]
  have h0392 : 533 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 235) (dp 8 9 (by decide))
    · linarith only [h0383, h0384]
    · linarith only [h0391, h0035, h0389, h0039]
    · linarith only [h0391, h0035, h0389, h0039]
    · norm_num
  have h0393 : X 8 ≤ 368 := by
    linarith only [h0392, h0063]
  have h0394 : 533 ≤ X 9 := by
    linarith only [h0392, h0032]
  have h0395 : 452 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 368) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0391]
    · linarith only [h0020, h0386, h0032, h0393]
    · linarith only [h0020, h0386, h0032, h0393]
    · norm_num
  exact ⟨h0386, h0387, h0389, h0393, h0394, h0395⟩

private theorem cut_213111112ll_14 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0048 : X 2 ≤ 750)
    (h0049 : X 6 ≤ 750)
    (h0051 : Y 2 ≤ 130)
    (h0060 : X 1 ≤ 451)
    (h0061 : 599 ≤ X 2)
    (h0063 : X 9 ≤ 901)
    (h0073 : Y 0 ≤ 131)
    (h0078 : X 0 ≤ 152)
    (h0374 : 413 ≤ Y 1)
    (h0375 : 814 ≤ Y 5)
    (h0376 : 814 ≤ Y 6)
    (h0386 : X 5 ≤ 198)
    (h0387 : 552 ≤ X 6)
    (h0389 : 1281 ≤ Y 9)
    (h0393 : X 8 ≤ 368)
    (h0394 : 533 ≤ X 9)
    (h0395 : 452 < (Y 8 - Y 5))
    : X 8 ≤ 367 ∧ 534 ≤ X 9 ∧ 1267 ≤ Y 8 ∧ 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1) ∧ 570320 ≤ (-553 : ℝ) * (X 5 - X 1) + 901 * (Y 5 - Y 1) ∧ 569768 ≤ 551 * (X 6 - X 1) + 901 * (Y 6 - Y 1) ∧ 457382 ≤ 133 * (X 9 - X 6) + 967 * (Y 9 - Y 6) ∧ 502000 ≤ 898 * (X 10 - X 6) + 386 * (Y 10 - Y 6) ∧ 446434 ≤ 765 * (X 10 - X 9) + (-581 : ℝ) * (Y 10 - Y 9) := by
  have h0396 : 1266 ≤ Y 8 := by
    linarith only [h0395, h0375]
  have h0397 : 534 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 234) (dp 8 9 (by decide))
    · linarith only [h0393, h0394]
    · linarith only [h0396, h0035, h0389, h0039]
    · linarith only [h0396, h0035, h0389, h0039]
    · norm_num
  have h0398 : X 8 ≤ 367 := by
    linarith only [h0397, h0063]
  have h0399 : 534 ≤ X 9 := by
    linarith only [h0397, h0032]
  have h0400 : 453 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 367) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0396]
    · linarith only [h0020, h0386, h0032, h0398]
    · linarith only [h0020, h0386, h0032, h0398]
    · norm_num
  have h0401 : 1267 ≤ Y 8 := by
    linarith only [h0400, h0375]
  have h0402 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
    linarith only [step]
  have h0413 : 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-283 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
    linarith only [step]
  have h0416 : 570320 ≤ (-553 : ℝ) * (X 5 - X 1) + 901 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-451 : ℝ)) (b := (-102 : ℝ)) (c := 314) (d := 587)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0386, h0375, h0023])
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0386, h0375, h0023])
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0386, h0375, h0023])
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0386, h0375, h0023])
    linarith only [step]
  have h0417 : 569768 ≤ 551 * (X 6 - X 1) + 901 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 101) (b := 450) (c := 314) (d := 587)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0060, h0374, h0007, h0387, h0049, h0376, h0027])
      (by linarith only [h0004, h0060, h0374, h0007, h0387, h0049, h0376, h0027])
      (by linarith only [h0004, h0060, h0374, h0007, h0387, h0049, h0376, h0027])
      (by linarith only [h0004, h0060, h0374, h0007, h0387, h0049, h0376, h0027])
    linarith only [step]
  have h0455 : 457382 ≤ 133 * (X 9 - X 6) + 967 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-216 : ℝ)) (b := 349) (c := 281) (d := 686)
      (dp 6 9 (by decide))
      (by linarith only [h0387, h0049, h0376, h0027, h0399, h0063, h0389, h0039])
      (by linarith only [h0387, h0049, h0376, h0027, h0399, h0063, h0389, h0039])
      (by linarith only [h0387, h0049, h0376, h0027, h0399, h0063, h0389, h0039])
      (by linarith only [h0387, h0049, h0376, h0027, h0399, h0063, h0389, h0039])
    linarith only [step]
  have h0456 : 502000 ≤ 898 * (X 10 - X 6) + 386 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 250) (b := 648) (c := 0) (d := 386)
      (dp 6 10 (by decide))
      (by linarith only [h0387, h0049, h0376, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0387, h0049, h0376, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0387, h0049, h0376, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0387, h0049, h0376, h0027, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0465 : 446434 ≤ 765 * (X 10 - X 9) + (-581 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 99) (b := 666) (c := (-500 : ℝ)) (d := (-81 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0399, h0063, h0389, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0399, h0063, h0389, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0399, h0063, h0389, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0399, h0063, h0389, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  exact ⟨h0398, h0399, h0401, h0402, h0413, h0416, h0417, h0455, h0456, h0465⟩

private theorem cut_213111112ll_15 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0378 : 1314 ≤ X 11)
    (h0379 : 1314 ≤ Y 11)
    (h0386 : X 5 ≤ 198)
    (h0387 : 552 ≤ X 6)
    (h0398 : X 8 ≤ 367)
    (h0399 : 534 ≤ X 9)
    (h0401 : 1267 ≤ Y 8)
    (h0402 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0413 : 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1))
    (h0416 : 570320 ≤ (-553 : ℝ) * (X 5 - X 1) + 901 * (Y 5 - Y 1))
    (h0417 : 569768 ≤ 551 * (X 6 - X 1) + 901 * (Y 6 - Y 1))
    (h0455 : 457382 ≤ 133 * (X 9 - X 6) + 967 * (Y 9 - Y 6))
    (h0456 : 502000 ≤ 898 * (X 10 - X 6) + 386 * (Y 10 - Y 6))
    (h0465 : 446434 ≤ 765 * (X 10 - X 9) + (-581 : ℝ) * (Y 10 - Y 9))
    : 816 ≤ Y 5 ∧ X 6 ≤ 745 ∧ 819 ≤ Y 6 ∧ 1286 ≤ Y 9 ∧ 1323 ≤ X 11 ∧ 1323 ≤ Y 11 ∧ X 5 ≤ 192 ∧ 553 ≤ X 6 ∧ 1269 ≤ Y 8 ∧ 535 < (X 9 - X 8) := by
  have h0467 : 454000 ≤ 614 * (X 11 - X 10) + 614 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 114) (b := 500) (c := 114) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0378, h0045, h0379, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0378, h0045, h0379, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0378, h0045, h0379, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0378, h0045, h0379, h0047])
    linarith only [step]
  have h0468 : 816 ≤ Y 5 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0402, h0413, h0416]
  have h0469 : X 6 ≤ 745 := by
    linarith only [h0000, h0002, h0048, h0010, h0041, h0045, h0047, h0402, h0413, h0417, h0456, h0467]
  have h0470 : 819 ≤ Y 6 := by
    linarith only [h0000, h0002, h0048, h0010, h0041, h0045, h0047, h0402, h0413, h0417, h0456, h0467]
  have h0471 : 1286 ≤ Y 9 := by
    linarith only [h0000, h0002, h0048, h0010, h0041, h0045, h0047, h0402, h0413, h0417, h0455, h0456, h0465, h0467]
  have h0472 : 1323 ≤ X 11 := by
    linarith only [h0000, h0002, h0048, h0010, h0387, h0042, h0047, h0402, h0413, h0417, h0456, h0467]
  have h0473 : 1323 ≤ Y 11 := by
    linarith only [h0000, h0002, h0048, h0010, h0387, h0042, h0045, h0402, h0413, h0417, h0456, h0467]
  have h0474 : 553 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 184) (dp 5 6 (by decide))
    · linarith only [h0386, h0387]
    · linarith only [h0468, h0023, h0470, h0027]
    · linarith only [h0468, h0023, h0470, h0027]
    · norm_num
  have h0475 : X 5 ≤ 192 := by
    linarith only [h0474, h0469]
  have h0476 : 553 ≤ X 6 := by
    linarith only [h0474, h0020]
  have h0477 : 453 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 367) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0401]
    · linarith only [h0020, h0475, h0032, h0398]
    · linarith only [h0020, h0475, h0032, h0398]
    · norm_num
  have h0478 : 1269 ≤ Y 8 := by
    linarith only [h0477, h0468]
  have h0479 : 535 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 231) (dp 8 9 (by decide))
    · linarith only [h0398, h0399]
    · linarith only [h0478, h0035, h0471, h0039]
    · linarith only [h0478, h0035, h0471, h0039]
    · norm_num
  exact ⟨h0468, h0469, h0470, h0471, h0472, h0473, h0475, h0476, h0478, h0479⟩

private theorem cut_213111112ll_16 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0032 : 0 ≤ X 8)
    (h0039 : Y 9 ≤ 1500)
    (h0040 : 1000 ≤ X 10)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0051 : Y 2 ≤ 130)
    (h0060 : X 1 ≤ 451)
    (h0061 : 599 ≤ X 2)
    (h0063 : X 9 ≤ 901)
    (h0073 : Y 0 ≤ 131)
    (h0078 : X 0 ≤ 152)
    (h0374 : 413 ≤ Y 1)
    (h0468 : 816 ≤ Y 5)
    (h0469 : X 6 ≤ 745)
    (h0470 : 819 ≤ Y 6)
    (h0471 : 1286 ≤ Y 9)
    (h0472 : 1323 ≤ X 11)
    (h0473 : 1323 ≤ Y 11)
    (h0475 : X 5 ≤ 192)
    (h0476 : 553 ≤ X 6)
    (h0479 : 535 < (X 9 - X 8))
    : X 8 ≤ 366 ∧ 535 ≤ X 9 ∧ 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1) ∧ 572643 ≤ 547 * (X 6 - X 1) + 906 * (Y 6 - Y 1) ∧ 461686 ≤ 138 * (X 9 - X 6) + 967 * (Y 9 - Y 6) ∧ 504985 ≤ 902 * (X 10 - X 6) + 381 * (Y 10 - Y 6) ∧ 448835 ≤ 764 * (X 10 - X 9) + (-586 : ℝ) * (Y 10 - Y 9) ∧ 463000 ≤ 623 * (X 11 - X 10) + 623 * (Y 11 - Y 10) ∧ 817 ≤ Y 5 ∧ X 6 ≤ 738 ∧ 826 ≤ Y 6 := by
  have h0480 : X 8 ≤ 366 := by
    linarith only [h0479, h0063]
  have h0481 : 535 ≤ X 9 := by
    linarith only [h0479, h0032]
  have h0482 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
    linarith only [step]
  have h0493 : 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-283 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
    linarith only [step]
  have h0496 : 574200 ≤ (-559 : ℝ) * (X 5 - X 1) + 903 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-451 : ℝ)) (b := (-108 : ℝ)) (c := 316) (d := 587)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0475, h0468, h0023])
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0475, h0468, h0023])
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0475, h0468, h0023])
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0475, h0468, h0023])
    linarith only [step]
  have h0497 : 572643 ≤ 547 * (X 6 - X 1) + 906 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 102) (b := 445) (c := 319) (d := 587)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0060, h0374, h0007, h0476, h0469, h0470, h0027])
      (by linarith only [h0004, h0060, h0374, h0007, h0476, h0469, h0470, h0027])
      (by linarith only [h0004, h0060, h0374, h0007, h0476, h0469, h0470, h0027])
      (by linarith only [h0004, h0060, h0374, h0007, h0476, h0469, h0470, h0027])
    linarith only [step]
  have h0535 : 461686 ≤ 138 * (X 9 - X 6) + 967 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-210 : ℝ)) (b := 348) (c := 286) (d := 681)
      (dp 6 9 (by decide))
      (by linarith only [h0476, h0469, h0470, h0027, h0481, h0063, h0471, h0039])
      (by linarith only [h0476, h0469, h0470, h0027, h0481, h0063, h0471, h0039])
      (by linarith only [h0476, h0469, h0470, h0027, h0481, h0063, h0471, h0039])
      (by linarith only [h0476, h0469, h0470, h0027, h0481, h0063, h0471, h0039])
    linarith only [step]
  have h0536 : 504985 ≤ 902 * (X 10 - X 6) + 381 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 255) (b := 647) (c := 0) (d := 381)
      (dp 6 10 (by decide))
      (by linarith only [h0476, h0469, h0470, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0476, h0469, h0470, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0476, h0469, h0470, h0027, h0040, h0041, h0042, h0043])
      (by linarith only [h0476, h0469, h0470, h0027, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0545 : 448835 ≤ 764 * (X 10 - X 9) + (-586 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 99) (b := 665) (c := (-500 : ℝ)) (d := (-86 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0481, h0063, h0471, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0481, h0063, h0471, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0481, h0063, h0471, h0039, h0040, h0041, h0042, h0043])
      (by linarith only [h0481, h0063, h0471, h0039, h0040, h0041, h0042, h0043])
    linarith only [step]
  have h0547 : 463000 ≤ 623 * (X 11 - X 10) + 623 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 123) (b := 500) (c := 123) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0041, h0042, h0043, h0472, h0045, h0473, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0472, h0045, h0473, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0472, h0045, h0473, h0047])
      (by linarith only [h0040, h0041, h0042, h0043, h0472, h0045, h0473, h0047])
    linarith only [step]
  have h0548 : 817 ≤ Y 5 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0482, h0493, h0496]
  have h0549 : X 6 ≤ 738 := by
    linarith only [h0000, h0002, h0048, h0010, h0041, h0045, h0047, h0482, h0493, h0497, h0536, h0547]
  have h0550 : 826 ≤ Y 6 := by
    linarith only [h0000, h0002, h0048, h0010, h0041, h0045, h0047, h0482, h0493, h0497, h0536, h0547]
  exact ⟨h0480, h0481, h0482, h0493, h0497, h0535, h0536, h0545, h0547, h0548, h0549, h0550⟩

private theorem cut_213111112ll_17 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0032 : 0 ≤ X 8)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0043 : Y 10 ≤ 1200)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0067 : Y 7 ≤ 901)
    (h0475 : X 5 ≤ 192)
    (h0476 : 553 ≤ X 6)
    (h0478 : 1269 ≤ Y 8)
    (h0480 : X 8 ≤ 366)
    (h0482 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0493 : 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1))
    (h0497 : 572643 ≤ 547 * (X 6 - X 1) + 906 * (Y 6 - Y 1))
    (h0535 : 461686 ≤ 138 * (X 9 - X 6) + 967 * (Y 9 - Y 6))
    (h0536 : 504985 ≤ 902 * (X 10 - X 6) + 381 * (Y 10 - Y 6))
    (h0545 : 448835 ≤ 764 * (X 10 - X 9) + (-586 : ℝ) * (Y 10 - Y 9))
    (h0547 : 463000 ≤ 623 * (X 11 - X 10) + 623 * (Y 11 - Y 10))
    (h0548 : 817 ≤ Y 5)
    (h0549 : X 6 ≤ 738)
    (h0550 : 826 ≤ Y 6)
    : 1295 ≤ Y 9 ∧ 1002 ≤ X 10 ∧ 1329 ≤ X 11 ∧ 1329 ≤ Y 11 ∧ X 5 ≤ 185 ∧ Y 10 ≤ 1197 ∧ Y 7 ≤ 894 ∧ 453 < (Y 8 - Y 5) := by
  have h0551 : 1295 ≤ Y 9 := by
    linarith only [h0000, h0002, h0048, h0010, h0041, h0045, h0047, h0482, h0493, h0497, h0535, h0536, h0545, h0547]
  have h0552 : 1002 ≤ X 10 := by
    linarith only [h0000, h0002, h0048, h0010, h0476, h0043, h0482, h0493, h0497, h0536]
  have h0553 : 1329 ≤ X 11 := by
    linarith only [h0000, h0002, h0048, h0010, h0476, h0042, h0047, h0482, h0493, h0497, h0536, h0547]
  have h0554 : 1329 ≤ Y 11 := by
    linarith only [h0000, h0002, h0048, h0010, h0476, h0042, h0045, h0482, h0493, h0497, h0536, h0547]
  have h0555 : 553 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 183) (dp 5 6 (by decide))
    · linarith only [h0475, h0476]
    · linarith only [h0548, h0023, h0550, h0027]
    · linarith only [h0548, h0023, h0550, h0027]
    · norm_num
  have h0556 : X 5 ≤ 185 := by
    linarith only [h0555, h0549]
  have h0557 : 303 < (Y 10 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 10 - X 7)) (b := 498) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0067, h0042]
    · linarith only [h0028, h0029, h0552, h0041]
    · linarith only [h0028, h0029, h0552, h0041]
    · norm_num
  have h0558 : Y 7 ≤ 897 := by
    linarith only [h0557, h0043]
  have h0559 : 303 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 498) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0554]
    · linarith only [h0552, h0041, h0553, h0045]
    · linarith only [h0552, h0041, h0553, h0045]
    · norm_num
  have h0560 : Y 10 ≤ 1197 := by
    linarith only [h0559, h0047]
  have h0561 : 303 < (Y 10 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 10 - X 7)) (b := 498) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0558, h0042]
    · linarith only [h0028, h0029, h0552, h0041]
    · linarith only [h0028, h0029, h0552, h0041]
    · norm_num
  have h0562 : Y 7 ≤ 894 := by
    linarith only [h0561, h0560]
  have h0563 : 453 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 366) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0478]
    · linarith only [h0020, h0556, h0032, h0480]
    · linarith only [h0020, h0556, h0032, h0480]
    · norm_num
  exact ⟨h0551, h0552, h0553, h0554, h0556, h0560, h0562, h0563⟩

private theorem cut_213111112ll_18 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0051 : Y 2 ≤ 130)
    (h0060 : X 1 ≤ 451)
    (h0061 : 599 ≤ X 2)
    (h0063 : X 9 ≤ 901)
    (h0073 : Y 0 ≤ 131)
    (h0078 : X 0 ≤ 152)
    (h0374 : 413 ≤ Y 1)
    (h0476 : 553 ≤ X 6)
    (h0481 : 535 ≤ X 9)
    (h0548 : 817 ≤ Y 5)
    (h0549 : X 6 ≤ 738)
    (h0550 : 826 ≤ Y 6)
    (h0551 : 1295 ≤ Y 9)
    (h0552 : 1002 ≤ X 10)
    (h0553 : 1329 ≤ X 11)
    (h0554 : 1329 ≤ Y 11)
    (h0556 : X 5 ≤ 185)
    (h0560 : Y 10 ≤ 1197)
    (h0563 : 453 < (Y 8 - Y 5))
    : 1270 ≤ Y 8 ∧ 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1) ∧ 576038 ≤ 540 * (X 6 - X 1) + 913 * (Y 6 - Y 1) ∧ 510808 ≤ 911 * (X 10 - X 6) + 371 * (Y 10 - Y 6) ∧ 470242 ≤ 627 * (X 11 - X 10) + 632 * (Y 11 - Y 10) ∧ 818 ≤ Y 5 ∧ X 6 ≤ 729 ∧ 835 ≤ Y 6 ∧ 1307 ≤ Y 9 := by
  have h0564 : 1270 ≤ Y 8 := by
    linarith only [h0563, h0548]
  have h0565 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
    linarith only [step]
  have h0576 : 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-283 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
    linarith only [step]
  have h0579 : 577944 ≤ (-566 : ℝ) * (X 5 - X 1) + 904 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-451 : ℝ)) (b := (-115 : ℝ)) (c := 317) (d := 587)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0556, h0548, h0023])
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0556, h0548, h0023])
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0556, h0548, h0023])
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0556, h0548, h0023])
    linarith only [step]
  have h0580 : 576038 ≤ 540 * (X 6 - X 1) + 913 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 102) (b := 438) (c := 326) (d := 587)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0060, h0374, h0007, h0476, h0549, h0550, h0027])
      (by linarith only [h0004, h0060, h0374, h0007, h0476, h0549, h0550, h0027])
      (by linarith only [h0004, h0060, h0374, h0007, h0476, h0549, h0550, h0027])
      (by linarith only [h0004, h0060, h0374, h0007, h0476, h0549, h0550, h0027])
    linarith only [step]
  have h0618 : 468186 ≤ 145 * (X 9 - X 6) + 969 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-203 : ℝ)) (b := 348) (c := 295) (d := 674)
      (dp 6 9 (by decide))
      (by linarith only [h0476, h0549, h0550, h0027, h0481, h0063, h0551, h0039])
      (by linarith only [h0476, h0549, h0550, h0027, h0481, h0063, h0551, h0039])
      (by linarith only [h0476, h0549, h0550, h0027, h0481, h0063, h0551, h0039])
      (by linarith only [h0476, h0549, h0550, h0027, h0481, h0063, h0551, h0039])
    linarith only [step]
  have h0619 : 510808 ≤ 911 * (X 10 - X 6) + 371 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 264) (b := 647) (c := 0) (d := 371)
      (dp 6 10 (by decide))
      (by linarith only [h0476, h0549, h0550, h0027, h0552, h0041, h0042, h0560])
      (by linarith only [h0476, h0549, h0550, h0027, h0552, h0041, h0042, h0560])
      (by linarith only [h0476, h0549, h0550, h0027, h0552, h0041, h0042, h0560])
      (by linarith only [h0476, h0549, h0550, h0027, h0552, h0041, h0042, h0560])
    linarith only [step]
  have h0628 : 456165 ≤ 766 * (X 10 - X 9) + (-598 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 101) (b := 665) (c := (-500 : ℝ)) (d := (-98 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0481, h0063, h0551, h0039, h0552, h0041, h0042, h0560])
      (by linarith only [h0481, h0063, h0551, h0039, h0552, h0041, h0042, h0560])
      (by linarith only [h0481, h0063, h0551, h0039, h0552, h0041, h0042, h0560])
      (by linarith only [h0481, h0063, h0551, h0039, h0552, h0041, h0042, h0560])
    linarith only [step]
  have h0630 : 470242 ≤ 627 * (X 11 - X 10) + 632 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 129) (b := 498) (c := 132) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0552, h0041, h0042, h0560, h0553, h0045, h0554, h0047])
      (by linarith only [h0552, h0041, h0042, h0560, h0553, h0045, h0554, h0047])
      (by linarith only [h0552, h0041, h0042, h0560, h0553, h0045, h0554, h0047])
      (by linarith only [h0552, h0041, h0042, h0560, h0553, h0045, h0554, h0047])
    linarith only [step]
  have h0631 : 818 ≤ Y 5 := by
    linarith only [h0000, h0002, h0048, h0010, h0020, h0565, h0576, h0579]
  have h0632 : X 6 ≤ 729 := by
    linarith only [h0000, h0002, h0048, h0010, h0041, h0045, h0047, h0565, h0576, h0580, h0619, h0630]
  have h0633 : 835 ≤ Y 6 := by
    linarith only [h0000, h0002, h0048, h0010, h0041, h0045, h0047, h0565, h0576, h0580, h0619, h0630]
  have h0634 : 1307 ≤ Y 9 := by
    linarith only [h0000, h0002, h0048, h0010, h0041, h0045, h0047, h0565, h0576, h0580, h0618, h0619, h0628, h0630]
  exact ⟨h0564, h0565, h0576, h0580, h0619, h0630, h0631, h0632, h0633, h0634⟩

private theorem cut_213111112ll_19 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0476 : 553 ≤ X 6)
    (h0560 : Y 10 ≤ 1197)
    (h0562 : Y 7 ≤ 894)
    (h0565 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0576 : 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1))
    (h0580 : 576038 ≤ 540 * (X 6 - X 1) + 913 * (Y 6 - Y 1))
    (h0619 : 510808 ≤ 911 * (X 10 - X 6) + 371 * (Y 10 - Y 6))
    (h0630 : 470242 ≤ 627 * (X 11 - X 10) + 632 * (Y 11 - Y 10))
    (h0632 : X 6 ≤ 729)
    (h0633 : 835 ≤ Y 6)
    : 1334 ≤ X 11 ∧ 1336 ≤ Y 11 ∧ 1017 ≤ X 10 ∧ Y 10 ≤ 1174 ∧ Y 7 ≤ 848 := by
  have h0635 : 1008 ≤ X 10 := by
    linarith only [h0000, h0002, h0048, h0010, h0476, h0560, h0565, h0576, h0580, h0619]
  have h0636 : 1334 ≤ X 11 := by
    linarith only [h0000, h0002, h0048, h0010, h0476, h0042, h0047, h0565, h0576, h0580, h0619, h0630]
  have h0637 : 1336 ≤ Y 11 := by
    linarith only [h0000, h0002, h0048, h0010, h0476, h0042, h0045, h0565, h0576, h0580, h0619, h0630]
  have h0638 : 312 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 492) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0560, h0637]
    · linarith only [h0635, h0041, h0636, h0045]
    · linarith only [h0635, h0041, h0636, h0045]
    · norm_num
  have h0639 : Y 10 ≤ 1188 := by
    linarith only [h0638, h0047]
  have h0640 : 312 < (Y 10 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 10 - X 7)) (b := 492) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0562, h0042]
    · linarith only [h0028, h0029, h0635, h0041]
    · linarith only [h0028, h0029, h0635, h0041]
    · norm_num
  have h0641 : Y 7 ≤ 876 := by
    linarith only [h0640, h0639]
  have h0642 : 464 < (X 10 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 6)) (b := 353) (dp 6 10 (by decide))
    · linarith only [h0632, h0635]
    · linarith only [h0633, h0027, h0042, h0639]
    · linarith only [h0633, h0027, h0042, h0639]
    · norm_num
  have h0643 : 1017 ≤ X 10 := by
    linarith only [h0642, h0476]
  have h0644 : 326 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 483) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0639, h0637]
    · linarith only [h0643, h0041, h0636, h0045]
    · linarith only [h0643, h0041, h0636, h0045]
    · norm_num
  have h0645 : Y 10 ≤ 1174 := by
    linarith only [h0644, h0047]
  have h0646 : 326 < (Y 10 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 10 - X 7)) (b := 483) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0641, h0042]
    · linarith only [h0028, h0029, h0643, h0041]
    · linarith only [h0028, h0029, h0643, h0041]
    · norm_num
  have h0647 : Y 7 ≤ 848 := by
    linarith only [h0646, h0645]
  exact ⟨h0636, h0637, h0643, h0645, h0647⟩

private theorem cut_213111112ll_20 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0027 : Y 6 ≤ 1000)
    (h0028 : 1000 ≤ X 7)
    (h0029 : X 7 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0069 : 599 ≤ Y 7)
    (h0476 : 553 ≤ X 6)
    (h0632 : X 6 ≤ 729)
    (h0633 : 835 ≤ Y 6)
    (h0636 : 1334 ≤ X 11)
    (h0637 : 1336 ≤ Y 11)
    (h0643 : 1017 ≤ X 10)
    (h0645 : Y 10 ≤ 1174)
    (h0647 : Y 7 ≤ 848)
    : Y 10 ≤ 1160 ∧ 1340 ≤ Y 11 ∧ Y 7 ≤ 820 ∧ 1263 ≤ X 7 ∧ X 6 ≤ 716 ∧ 1037 ≤ X 10 := by
  have h0648 : 474 < (X 10 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 6)) (b := 339) (dp 6 10 (by decide))
    · linarith only [h0632, h0643]
    · linarith only [h0633, h0027, h0042, h0645]
    · linarith only [h0633, h0027, h0042, h0645]
    · norm_num
  have h0649 : X 6 ≤ 726 := by
    linarith only [h0648, h0041]
  have h0650 : 1027 ≤ X 10 := by
    linarith only [h0648, h0476]
  have h0651 : 340 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 473) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0645, h0637]
    · linarith only [h0650, h0041, h0636, h0045]
    · linarith only [h0650, h0041, h0636, h0045]
    · norm_num
  have h0652 : Y 10 ≤ 1160 := by
    linarith only [h0651, h0047]
  have h0653 : 1340 ≤ Y 11 := by
    linarith only [h0651, h0042]
  have h0654 : 340 < (Y 10 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 10 - X 7)) (b := 473) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0647, h0042]
    · linarith only [h0028, h0029, h0650, h0041]
    · linarith only [h0028, h0029, h0650, h0041]
    · norm_num
  have h0655 : Y 7 ≤ 820 := by
    linarith only [h0654, h0652]
  have h0656 : 263 < (X 7 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 3)) (b := 520) (dp 3 7 (by decide))
    · linarith only [h0013, h0028]
    · linarith only [h0014, h0015, h0069, h0655]
    · linarith only [h0014, h0015, h0069, h0655]
    · norm_num
  have h0657 : 1263 ≤ X 7 := by
    linarith only [h0656, h0012]
  have h0658 : 484 < (X 10 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 6)) (b := 325) (dp 6 10 (by decide))
    · linarith only [h0649, h0650]
    · linarith only [h0633, h0027, h0042, h0652]
    · linarith only [h0633, h0027, h0042, h0652]
    · norm_num
  have h0659 : X 6 ≤ 716 := by
    linarith only [h0658, h0041]
  have h0660 : 1037 ≤ X 10 := by
    linarith only [h0658, h0476]
  exact ⟨h0652, h0653, h0655, h0657, h0659, h0660⟩

private theorem cut_213111112ll_21 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0012 : 1000 ≤ X 3)
    (h0013 : X 3 ≤ 1200)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0069 : 599 ≤ Y 7)
    (h0476 : 553 ≤ X 6)
    (h0556 : X 5 ≤ 185)
    (h0631 : 818 ≤ Y 5)
    (h0633 : 835 ≤ Y 6)
    (h0636 : 1334 ≤ X 11)
    (h0652 : Y 10 ≤ 1160)
    (h0653 : 1340 ≤ Y 11)
    (h0655 : Y 7 ≤ 820)
    (h0657 : 1263 ≤ X 7)
    (h0659 : X 6 ≤ 716)
    (h0660 : 1037 ≤ X 10)
    : Y 10 ≤ 1146 ∧ 1354 ≤ Y 11 ∧ Y 7 ≤ 792 ∧ X 3 ≤ 1188 ∧ 1312 ≤ X 7 ∧ X 5 ≤ 163 ∧ X 6 ≤ 707 ∧ 1046 ≤ X 10 := by
  have h0661 : 354 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 463) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0652, h0653]
    · linarith only [h0660, h0041, h0636, h0045]
    · linarith only [h0660, h0041, h0636, h0045]
    · norm_num
  have h0662 : Y 10 ≤ 1146 := by
    linarith only [h0661, h0047]
  have h0663 : 1354 ≤ Y 11 := by
    linarith only [h0661, h0042]
  have h0664 : 354 < (Y 10 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 10 - X 7)) (b := 463) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0655, h0042]
    · linarith only [h0657, h0029, h0660, h0041]
    · linarith only [h0657, h0029, h0660, h0041]
    · norm_num
  have h0665 : Y 7 ≤ 792 := by
    linarith only [h0664, h0662]
  have h0666 : 312 < (X 7 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 3)) (b := 492) (dp 3 7 (by decide))
    · linarith only [h0013, h0657]
    · linarith only [h0014, h0015, h0069, h0665]
    · linarith only [h0014, h0015, h0069, h0665]
    · norm_num
  have h0667 : X 3 ≤ 1188 := by
    linarith only [h0666, h0029]
  have h0668 : 1312 ≤ X 7 := by
    linarith only [h0666, h0012]
  have h0669 : 553 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 182) (dp 5 6 (by decide))
    · linarith only [h0556, h0476]
    · linarith only [h0631, h0023, h0633, h0027]
    · linarith only [h0631, h0023, h0633, h0027]
    · norm_num
  have h0670 : X 5 ≤ 163 := by
    linarith only [h0669, h0659]
  have h0671 : 493 < (X 10 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 6)) (b := 311) (dp 6 10 (by decide))
    · linarith only [h0659, h0660]
    · linarith only [h0633, h0027, h0042, h0662]
    · linarith only [h0633, h0027, h0042, h0662]
    · norm_num
  have h0672 : X 6 ≤ 707 := by
    linarith only [h0671, h0041]
  have h0673 : 1046 ≤ X 10 := by
    linarith only [h0671, h0476]
  exact ⟨h0662, h0663, h0665, h0667, h0668, h0670, h0672, h0673⟩

private theorem cut_213111112ll_22 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0012 : 1000 ≤ X 3)
    (h0014 : 300 ≤ Y 3)
    (h0015 : Y 3 ≤ 500)
    (h0016 : 1300 ≤ X 4)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 200)
    (h0029 : X 7 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0069 : 599 ≤ Y 7)
    (h0636 : 1334 ≤ X 11)
    (h0662 : Y 10 ≤ 1146)
    (h0663 : 1354 ≤ Y 11)
    (h0665 : Y 7 ≤ 792)
    (h0667 : X 3 ≤ 1188)
    (h0668 : 1312 ≤ X 7)
    (h0673 : 1046 ≤ X 10)
    : Y 10 ≤ 1135 ∧ 1365 ≤ Y 11 ∧ Y 7 ≤ 770 ∧ X 3 ≤ 1155 ∧ 1345 ≤ X 7 ∧ Y 3 ≤ 471 ∧ 1343 ≤ X 4 ∧ 299 < (Y 3 - Y 4) := by
  have h0674 : 365 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 454) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0662, h0663]
    · linarith only [h0673, h0041, h0636, h0045]
    · linarith only [h0673, h0041, h0636, h0045]
    · norm_num
  have h0675 : Y 10 ≤ 1135 := by
    linarith only [h0674, h0047]
  have h0676 : 1365 ≤ Y 11 := by
    linarith only [h0674, h0042]
  have h0677 : 365 < (Y 10 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 10 - X 7)) (b := 454) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0665, h0042]
    · linarith only [h0668, h0029, h0673, h0041]
    · linarith only [h0668, h0029, h0673, h0041]
    · norm_num
  have h0678 : Y 7 ≤ 770 := by
    linarith only [h0677, h0675]
  have h0679 : 345 < (X 7 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 7 - Y 3)) (b := 470) (dp 3 7 (by decide))
    · linarith only [h0667, h0668]
    · linarith only [h0014, h0015, h0069, h0678]
    · linarith only [h0014, h0015, h0069, h0678]
    · norm_num
  have h0680 : X 3 ≤ 1155 := by
    linarith only [h0679, h0029]
  have h0681 : 1345 ≤ X 7 := by
    linarith only [h0679, h0012]
  have h0682 : 299 < (Y 7 - Y 3) := by
    apply directed_gap (s := 100) (v := (X 7 - X 3)) (b := 500) (by simpa only [add_comm] using dp 3 7 (by decide : (3 : Fin 12) ≠ 7))
    · linarith only [h0015, h0069]
    · linarith only [h0012, h0680, h0681, h0029]
    · linarith only [h0012, h0680, h0681, h0029]
    · norm_num
  have h0683 : Y 3 ≤ 471 := by
    linarith only [h0682, h0678]
  have h0684 : 343 < (X 4 - X 3) := by
    apply directed_gap (s := 100) (v := (Y 4 - Y 3)) (b := 471) (dp 3 4 (by decide))
    · linarith only [h0680, h0016]
    · linarith only [h0014, h0683, h0018, h0019]
    · linarith only [h0014, h0683, h0018, h0019]
    · norm_num
  have h0685 : 1343 ≤ X 4 := by
    linarith only [h0684, h0012]
  have h0686 : 299 < (Y 3 - Y 4) := by
    apply directed_gap (s := 100) (v := (X 3 - X 4)) (b := 500) (by simpa only [add_comm] using dp 4 3 (by decide : (4 : Fin 12) ≠ 3))
    · linarith only [h0019, h0014]
    · linarith only [h0685, h0017, h0012, h0680]
    · linarith only [h0685, h0017, h0012, h0680]
    · norm_num
  exact ⟨h0675, h0676, h0678, h0680, h0681, h0683, h0685, h0686⟩

private theorem cut_213111112ll_23 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0007 : Y 1 ≤ 500)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0051 : Y 2 ≤ 130)
    (h0060 : X 1 ≤ 451)
    (h0061 : 599 ≤ X 2)
    (h0073 : Y 0 ≤ 131)
    (h0078 : X 0 ≤ 152)
    (h0374 : 413 ≤ Y 1)
    (h0476 : 553 ≤ X 6)
    (h0631 : 818 ≤ Y 5)
    (h0633 : 835 ≤ Y 6)
    (h0636 : 1334 ≤ X 11)
    (h0670 : X 5 ≤ 163)
    (h0672 : X 6 ≤ 707)
    (h0673 : 1046 ≤ X 10)
    (h0675 : Y 10 ≤ 1135)
    (h0676 : 1365 ≤ Y 11)
    (h0683 : Y 3 ≤ 471)
    (h0686 : 299 < (Y 3 - Y 4))
    : Y 4 ≤ 172 ∧ X 6 ≤ 701 ∧ 1052 ≤ X 10 ∧ 1351 ≤ X 11 ∧ Y 10 ≤ 1127 ∧ 1373 ≤ Y 11 ∧ 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) ∧ 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1) ∧ 588453 ≤ (-588 : ℝ) * (X 5 - X 1) + 905 * (Y 5 - Y 1) ∧ 577547 ≤ 503 * (X 6 - X 1) + 922 * (Y 6 - Y 1) := by
  have h0687 : Y 4 ≤ 172 := by
    linarith only [h0686, h0683]
  have h0688 : 499 < (X 10 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 6)) (b := 300) (dp 6 10 (by decide))
    · linarith only [h0672, h0673]
    · linarith only [h0633, h0027, h0042, h0675]
    · linarith only [h0633, h0027, h0042, h0675]
    · norm_num
  have h0689 : X 6 ≤ 701 := by
    linarith only [h0688, h0041]
  have h0690 : 1052 ≤ X 10 := by
    linarith only [h0688, h0476]
  have h0691 : 299 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 500) (dp 10 11 (by decide))
    · linarith only [h0041, h0636]
    · linarith only [h0042, h0675, h0676, h0047]
    · linarith only [h0042, h0675, h0676, h0047]
    · norm_num
  have h0692 : 1351 ≤ X 11 := by
    linarith only [h0691, h0690]
  have h0693 : 373 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 448) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0675, h0676]
    · linarith only [h0690, h0041, h0692, h0045]
    · linarith only [h0690, h0041, h0692, h0045]
    · norm_num
  have h0694 : Y 10 ≤ 1127 := by
    linarith only [h0693, h0047]
  have h0695 : 1373 ≤ Y 11 := by
    linarith only [h0693, h0042]
  have h0696 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 148) (b := 451) (c := 282) (d := 500)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
      (by linarith only [h0000, h0078, h0002, h0073, h0004, h0060, h0374, h0007])
    linarith only [step]
  have h0707 : 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 148) (b := 450) (c := (-500 : ℝ)) (d := (-283 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
      (by linarith only [h0004, h0060, h0374, h0007, h0061, h0048, h0010, h0051])
    linarith only [step]
  have h0710 : 588453 ≤ (-588 : ℝ) * (X 5 - X 1) + 905 * (Y 5 - Y 1) := by
    have step := scaled_secant (a := (-451 : ℝ)) (b := (-137 : ℝ)) (c := 318) (d := 587)
      (dp 1 5 (by decide))
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0670, h0631, h0023])
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0670, h0631, h0023])
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0670, h0631, h0023])
      (by linarith only [h0004, h0060, h0374, h0007, h0020, h0670, h0631, h0023])
    linarith only [step]
  have h0711 : 577547 ≤ 503 * (X 6 - X 1) + 922 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 102) (b := 401) (c := 335) (d := 587)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0060, h0374, h0007, h0476, h0689, h0633, h0027])
      (by linarith only [h0004, h0060, h0374, h0007, h0476, h0689, h0633, h0027])
      (by linarith only [h0004, h0060, h0374, h0007, h0476, h0689, h0633, h0027])
      (by linarith only [h0004, h0060, h0374, h0007, h0476, h0689, h0633, h0027])
    linarith only [step]
  exact ⟨h0687, h0689, h0690, h0692, h0694, h0695, h0696, h0707, h0710, h0711⟩

private theorem cut_213111112ll_24 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0012 : 1000 ≤ X 3)
    (h0014 : 300 ≤ Y 3)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0041 : X 10 ≤ 1200)
    (h0042 : 1000 ≤ Y 10)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0048 : X 2 ≤ 750)
    (h0051 : Y 2 ≤ 130)
    (h0061 : 599 ≤ X 2)
    (h0063 : X 9 ≤ 901)
    (h0069 : 599 ≤ Y 7)
    (h0476 : 553 ≤ X 6)
    (h0480 : X 8 ≤ 366)
    (h0481 : 535 ≤ X 9)
    (h0564 : 1270 ≤ Y 8)
    (h0631 : 818 ≤ Y 5)
    (h0633 : 835 ≤ Y 6)
    (h0634 : 1307 ≤ Y 9)
    (h0670 : X 5 ≤ 163)
    (h0678 : Y 7 ≤ 770)
    (h0680 : X 3 ≤ 1155)
    (h0681 : 1345 ≤ X 7)
    (h0683 : Y 3 ≤ 471)
    (h0685 : 1343 ≤ X 4)
    (h0687 : Y 4 ≤ 172)
    (h0689 : X 6 ≤ 701)
    (h0690 : 1052 ≤ X 10)
    (h0692 : 1351 ≤ X 11)
    (h0694 : Y 10 ≤ 1127)
    (h0695 : 1373 ≤ Y 11)
    (h0696 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0707 : 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1))
    (h0710 : 588453 ≤ (-588 : ℝ) * (X 5 - X 1) + 905 * (Y 5 - Y 1))
    (h0711 : 577547 ≤ 503 * (X 6 - X 1) + 922 * (Y 6 - Y 1))
    : 559070 ≤ 806 * (X 3 - X 2) + 641 * (Y 3 - Y 2) ∧ 494288 ≤ 688 * (X 4 - X 3) + (-599 : ℝ) * (Y 4 - Y 3) ∧ 495160 ≤ 690 * (X 7 - X 3) + 598 * (Y 7 - Y 3) ∧ 464482 ≤ 203 * (X 8 - X 5) + 952 * (Y 8 - Y 5) ∧ 650637 ≤ (-888 : ℝ) * (X 8 - X 6) + 935 * (Y 8 - Y 6) ∧ 486387 ≤ 182 * (X 9 - X 6) + 972 * (Y 9 - Y 6) ∧ 567097 ≤ 998 * (X 10 - X 6) + 292 * (Y 10 - Y 6) ∧ 526400 ≤ (-593 : ℝ) * (X 10 - X 7) + 758 * (Y 10 - Y 7) ∧ 530415 ≤ 816 * (X 10 - X 9) + (-680 : ℝ) * (Y 10 - Y 9) ∧ 530648 ≤ 599 * (X 11 - X 10) + 746 * (Y 11 - Y 10) ∧ X 5 ≤ 110 ∧ 835 ≤ Y 5 := by
  have h0717 : 559070 ≤ 806 * (X 3 - X 2) + 641 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 250) (b := 556) (c := 170) (d := 471)
      (dp 2 3 (by decide))
      (by linarith only [h0061, h0048, h0010, h0051, h0012, h0680, h0014, h0683])
      (by linarith only [h0061, h0048, h0010, h0051, h0012, h0680, h0014, h0683])
      (by linarith only [h0061, h0048, h0010, h0051, h0012, h0680, h0014, h0683])
      (by linarith only [h0061, h0048, h0010, h0051, h0012, h0680, h0014, h0683])
    linarith only [step]
  have h0726 : 494288 ≤ 688 * (X 4 - X 3) + (-599 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 188) (b := 500) (c := (-471 : ℝ)) (d := (-128 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0012, h0680, h0014, h0683, h0685, h0017, h0018, h0687])
      (by linarith only [h0012, h0680, h0014, h0683, h0685, h0017, h0018, h0687])
      (by linarith only [h0012, h0680, h0014, h0683, h0685, h0017, h0018, h0687])
      (by linarith only [h0012, h0680, h0014, h0683, h0685, h0017, h0018, h0687])
    linarith only [step]
  have h0729 : 495160 ≤ 690 * (X 7 - X 3) + 598 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 190) (b := 500) (c := 128) (d := 470)
      (dp 3 7 (by decide))
      (by linarith only [h0012, h0680, h0014, h0683, h0681, h0029, h0069, h0678])
      (by linarith only [h0012, h0680, h0014, h0683, h0681, h0029, h0069, h0678])
      (by linarith only [h0012, h0680, h0014, h0683, h0681, h0029, h0069, h0678])
      (by linarith only [h0012, h0680, h0014, h0683, h0681, h0029, h0069, h0678])
    linarith only [step]
  have h0741 : 583360 ≤ 1091 * (X 6 - X 5) + 17 * (Y 6 - Y 5) := by
    have step := scaled_secant (a := 390) (b := 701) (c := (-165 : ℝ)) (d := 182)
      (dp 5 6 (by decide))
      (by linarith only [h0020, h0670, h0631, h0023, h0476, h0689, h0633, h0027])
      (by linarith only [h0020, h0670, h0631, h0023, h0476, h0689, h0633, h0027])
      (by linarith only [h0020, h0670, h0631, h0023, h0476, h0689, h0633, h0027])
      (by linarith only [h0020, h0670, h0631, h0023, h0476, h0689, h0633, h0027])
    linarith only [step]
  have h0743 : 464482 ≤ 203 * (X 8 - X 5) + 952 * (Y 8 - Y 5) := by
    have step := scaled_secant (a := (-163 : ℝ)) (b := 366) (c := 270) (d := 682)
      (dp 5 8 (by decide))
      (by linarith only [h0020, h0670, h0631, h0023, h0032, h0480, h0564, h0035])
      (by linarith only [h0020, h0670, h0631, h0023, h0032, h0480, h0564, h0035])
      (by linarith only [h0020, h0670, h0631, h0023, h0032, h0480, h0564, h0035])
      (by linarith only [h0020, h0670, h0631, h0023, h0032, h0480, h0564, h0035])
    linarith only [step]
  have h0748 : 650637 ≤ (-888 : ℝ) * (X 8 - X 6) + 935 * (Y 8 - Y 6) := by
    have step := scaled_secant (a := (-701 : ℝ)) (b := (-187 : ℝ)) (c := 270) (d := 665)
      (dp 6 8 (by decide))
      (by linarith only [h0476, h0689, h0633, h0027, h0032, h0480, h0564, h0035])
      (by linarith only [h0476, h0689, h0633, h0027, h0032, h0480, h0564, h0035])
      (by linarith only [h0476, h0689, h0633, h0027, h0032, h0480, h0564, h0035])
      (by linarith only [h0476, h0689, h0633, h0027, h0032, h0480, h0564, h0035])
    linarith only [step]
  have h0749 : 486387 ≤ 182 * (X 9 - X 6) + 972 * (Y 9 - Y 6) := by
    have step := scaled_secant (a := (-166 : ℝ)) (b := 348) (c := 307) (d := 665)
      (dp 6 9 (by decide))
      (by linarith only [h0476, h0689, h0633, h0027, h0481, h0063, h0634, h0039])
      (by linarith only [h0476, h0689, h0633, h0027, h0481, h0063, h0634, h0039])
      (by linarith only [h0476, h0689, h0633, h0027, h0481, h0063, h0634, h0039])
      (by linarith only [h0476, h0689, h0633, h0027, h0481, h0063, h0634, h0039])
    linarith only [step]
  have h0750 : 567097 ≤ 998 * (X 10 - X 6) + 292 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 351) (b := 647) (c := 0) (d := 292)
      (dp 6 10 (by decide))
      (by linarith only [h0476, h0689, h0633, h0027, h0690, h0041, h0042, h0694])
      (by linarith only [h0476, h0689, h0633, h0027, h0690, h0041, h0042, h0694])
      (by linarith only [h0476, h0689, h0633, h0027, h0690, h0041, h0042, h0694])
      (by linarith only [h0476, h0689, h0633, h0027, h0690, h0041, h0042, h0694])
    linarith only [step]
  have h0754 : 526400 ≤ (-593 : ℝ) * (X 10 - X 7) + 758 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := (-448 : ℝ)) (b := (-145 : ℝ)) (c := 230) (d := 528)
      (dp 7 10 (by decide))
      (by linarith only [h0681, h0029, h0069, h0678, h0690, h0041, h0042, h0694])
      (by linarith only [h0681, h0029, h0069, h0678, h0690, h0041, h0042, h0694])
      (by linarith only [h0681, h0029, h0069, h0678, h0690, h0041, h0042, h0694])
      (by linarith only [h0681, h0029, h0069, h0678, h0690, h0041, h0042, h0694])
    linarith only [step]
  have h0759 : 530415 ≤ 816 * (X 10 - X 9) + (-680 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 151) (b := 665) (c := (-500 : ℝ)) (d := (-180 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0481, h0063, h0634, h0039, h0690, h0041, h0042, h0694])
      (by linarith only [h0481, h0063, h0634, h0039, h0690, h0041, h0042, h0694])
      (by linarith only [h0481, h0063, h0634, h0039, h0690, h0041, h0042, h0694])
      (by linarith only [h0481, h0063, h0634, h0039, h0690, h0041, h0042, h0694])
    linarith only [step]
  have h0761 : 530648 ≤ 599 * (X 11 - X 10) + 746 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 151) (b := 448) (c := 246) (d := 500)
      (dp 10 11 (by decide))
      (by linarith only [h0690, h0041, h0042, h0694, h0692, h0045, h0695, h0047])
      (by linarith only [h0690, h0041, h0042, h0694, h0692, h0045, h0695, h0047])
      (by linarith only [h0690, h0041, h0042, h0694, h0692, h0045, h0695, h0047])
      (by linarith only [h0690, h0041, h0042, h0694, h0692, h0045, h0695, h0047])
    linarith only [step]
  have h0770 : X 5 ≤ 110 := by
    linarith only [h0004, h0061, h0010, h0017, h0018, h0029, h0045, h0047, h0707, h0710, h0711, h0717, h0726, h0729, h0741, h0750, h0754, h0761]
  have h0771 : 835 ≤ Y 5 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0020, h0029, h0678, h0696, h0707, h0710, h0717, h0726, h0729]
  exact ⟨h0717, h0726, h0729, h0743, h0748, h0749, h0750, h0754, h0759, h0761, h0770, h0771⟩

private theorem cut_213111112ll_25 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 300 ≤ X 1)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 1500)
    (h0018 : 0 ≤ Y 4)
    (h0020 : 0 ≤ X 5)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0061 : 599 ≤ X 2)
    (h0476 : 553 ≤ X 6)
    (h0678 : Y 7 ≤ 770)
    (h0694 : Y 10 ≤ 1127)
    (h0696 : 547748 ≤ 599 * (X 1 - X 0) + 782 * (Y 1 - Y 0))
    (h0707 : 548100 ≤ 598 * (X 2 - X 1) + (-783 : ℝ) * (Y 2 - Y 1))
    (h0710 : 588453 ≤ (-588 : ℝ) * (X 5 - X 1) + 905 * (Y 5 - Y 1))
    (h0711 : 577547 ≤ 503 * (X 6 - X 1) + 922 * (Y 6 - Y 1))
    (h0717 : 559070 ≤ 806 * (X 3 - X 2) + 641 * (Y 3 - Y 2))
    (h0726 : 494288 ≤ 688 * (X 4 - X 3) + (-599 : ℝ) * (Y 4 - Y 3))
    (h0729 : 495160 ≤ 690 * (X 7 - X 3) + 598 * (Y 7 - Y 3))
    (h0743 : 464482 ≤ 203 * (X 8 - X 5) + 952 * (Y 8 - Y 5))
    (h0748 : 650637 ≤ (-888 : ℝ) * (X 8 - X 6) + 935 * (Y 8 - Y 6))
    (h0749 : 486387 ≤ 182 * (X 9 - X 6) + 972 * (Y 9 - Y 6))
    (h0750 : 567097 ≤ 998 * (X 10 - X 6) + 292 * (Y 10 - Y 6))
    (h0754 : 526400 ≤ (-593 : ℝ) * (X 10 - X 7) + 758 * (Y 10 - Y 7))
    (h0759 : 530415 ≤ 816 * (X 10 - X 9) + (-680 : ℝ) * (Y 10 - Y 9))
    (h0761 : 530648 ≤ 599 * (X 11 - X 10) + 746 * (Y 11 - Y 10))
    : 908 ≤ Y 6 ∧ 1420 ≤ X 7 ∧ 614 ≤ Y 7 ∧ 1284 ≤ Y 8 ∧ X 9 ≤ 896 ∧ 1381 ≤ Y 9 ∧ X 10 ≤ 1173 ∧ 1002 ≤ Y 10 ∧ 1375 ≤ X 11 ∧ 1399 ≤ Y 11 ∧ 540 < (X 10 - X 6) := by
  have h0772 : X 6 ≤ 646 := by
    linarith only [h0004, h0061, h0010, h0017, h0018, h0029, h0045, h0047, h0707, h0711, h0717, h0726, h0729, h0750, h0754, h0761]
  have h0773 : 908 ≤ Y 6 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0029, h0045, h0047, h0696, h0707, h0711, h0717, h0726, h0729, h0750, h0754, h0761]
  have h0774 : 1420 ≤ X 7 := by
    linarith only [h0004, h0061, h0010, h0017, h0018, h0476, h0694, h0707, h0711, h0717, h0726, h0729, h0750, h0754]
  have h0775 : 614 ≤ Y 7 := by
    linarith only [h0061, h0010, h0017, h0018, h0029, h0717, h0726, h0729]
  have h0776 : 1284 ≤ Y 8 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0020, h0029, h0678, h0694, h0696, h0707, h0710, h0711, h0717, h0726, h0729, h0743, h0748, h0750, h0754]
  have h0777 : X 9 ≤ 896 := by
    linarith only [h0061, h0010, h0017, h0018, h0029, h0039, h0045, h0047, h0717, h0726, h0729, h0754, h0759, h0761]
  have h0778 : 1381 ≤ Y 9 := by
    linarith only [h0000, h0002, h0004, h0010, h0017, h0018, h0029, h0045, h0047, h0696, h0707, h0711, h0717, h0726, h0729, h0749, h0750, h0754, h0759, h0761]
  have h0779 : 1067 ≤ X 10 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0476, h0029, h0678, h0694, h0696, h0707, h0711, h0717, h0726, h0729, h0750]
  have h0780 : X 10 ≤ 1173 := by
    linarith only [h0061, h0010, h0017, h0018, h0029, h0045, h0047, h0717, h0726, h0729, h0754, h0761]
  have h0781 : 1002 ≤ Y 10 := by
    linarith only [h0004, h0061, h0010, h0017, h0018, h0476, h0029, h0707, h0711, h0717, h0726, h0729, h0750, h0754]
  have h0782 : 1375 ≤ X 11 := by
    linarith only [h0004, h0061, h0010, h0017, h0018, h0476, h0029, h0047, h0707, h0711, h0717, h0726, h0729, h0750, h0754, h0761]
  have h0783 : 1399 ≤ Y 11 := by
    linarith only [h0004, h0061, h0010, h0017, h0018, h0476, h0029, h0045, h0707, h0711, h0717, h0726, h0729, h0750, h0754, h0761]
  have h0784 : 540 < (X 10 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 6)) (b := 219) (dp 6 10 (by decide))
    · linarith only [h0772, h0779]
    · linarith only [h0773, h0027, h0781, h0694]
    · linarith only [h0773, h0027, h0781, h0694]
    · norm_num
  exact ⟨h0773, h0774, h0775, h0776, h0777, h0778, h0780, h0781, h0782, h0783, h0784⟩

private theorem cut_213111112ll_26 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0029 : X 7 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0476 : 553 ≤ X 6)
    (h0678 : Y 7 ≤ 770)
    (h0694 : Y 10 ≤ 1127)
    (h0774 : 1420 ≤ X 7)
    (h0775 : 614 ≤ Y 7)
    (h0777 : X 9 ≤ 896)
    (h0778 : 1381 ≤ Y 9)
    (h0780 : X 10 ≤ 1173)
    (h0781 : 1002 ≤ Y 10)
    (h0782 : 1375 ≤ X 11)
    (h0783 : 1399 ≤ Y 11)
    (h0784 : 540 < (X 10 - X 6))
    : X 6 ≤ 633 ∧ 1093 ≤ X 10 ∧ Y 7 ≤ 710 ∧ 1031 ≤ Y 10 ∧ Y 10 ≤ 1083 ∧ 1448 ≤ Y 11 ∧ X 10 ≤ 1154 ∧ 1439 ≤ X 11 ∧ X 9 ≤ 808 := by
  have h0785 : X 6 ≤ 633 := by
    linarith only [h0784, h0780]
  have h0786 : 1093 ≤ X 10 := by
    linarith only [h0784, h0476]
  have h0787 : 417 < (Y 10 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 10 - X 7)) (b := 407) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0678, h0781]
    · linarith only [h0774, h0029, h0786, h0780]
    · linarith only [h0774, h0029, h0786, h0780]
    · norm_num
  have h0788 : Y 7 ≤ 710 := by
    linarith only [h0787, h0694]
  have h0789 : 1031 ≤ Y 10 := by
    linarith only [h0787, h0775]
  have h0790 : 417 < (Y 11 - Y 10) := by
    apply directed_gap (s := 100) (v := (X 11 - X 10)) (b := 407) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0694, h0783]
    · linarith only [h0786, h0780, h0782, h0045]
    · linarith only [h0786, h0780, h0782, h0045]
    · norm_num
  have h0791 : Y 10 ≤ 1083 := by
    linarith only [h0790, h0047]
  have h0792 : 1448 ≤ Y 11 := by
    linarith only [h0790, h0789]
  have h0793 : 346 < (X 11 - X 10) := by
    apply directed_gap (s := 100) (v := (Y 11 - Y 10)) (b := 469) (dp 10 11 (by decide))
    · linarith only [h0780, h0782]
    · linarith only [h0789, h0791, h0792, h0047]
    · linarith only [h0789, h0791, h0792, h0047]
    · norm_num
  have h0794 : X 10 ≤ 1154 := by
    linarith only [h0793, h0045]
  have h0795 : 1439 ≤ X 11 := by
    linarith only [h0793, h0786]
  have h0796 : 346 < (X 10 - X 9) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 9)) (b := 469) (dp 9 10 (by decide))
    · linarith only [h0777, h0786]
    · linarith only [h0778, h0039, h0789, h0791]
    · linarith only [h0778, h0039, h0789, h0791]
    · norm_num
  have h0797 : X 9 ≤ 808 := by
    linarith only [h0796, h0794]
  exact ⟨h0785, h0786, h0788, h0789, h0791, h0792, h0794, h0795, h0797⟩

private theorem cut_213111112ll_27 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 1000)
    (h0027 : Y 6 ≤ 1000)
    (h0029 : X 7 ≤ 1500)
    (h0032 : 0 ≤ X 8)
    (h0035 : Y 8 ≤ 1500)
    (h0039 : Y 9 ≤ 1500)
    (h0476 : 553 ≤ X 6)
    (h0480 : X 8 ≤ 366)
    (h0481 : 535 ≤ X 9)
    (h0770 : X 5 ≤ 110)
    (h0771 : 835 ≤ Y 5)
    (h0773 : 908 ≤ Y 6)
    (h0774 : 1420 ≤ X 7)
    (h0775 : 614 ≤ Y 7)
    (h0776 : 1284 ≤ Y 8)
    (h0778 : 1381 ≤ Y 9)
    (h0785 : X 6 ≤ 633)
    (h0786 : 1093 ≤ X 10)
    (h0788 : Y 7 ≤ 710)
    (h0789 : 1031 ≤ Y 10)
    (h0791 : Y 10 ≤ 1083)
    (h0794 : X 10 ≤ 1154)
    (h0797 : X 9 ≤ 808)
    : 1121 ≤ X 10 ∧ 1057 ≤ Y 10 := by
  have h0798 : 541 < (X 9 - X 8) := by
    apply directed_gap (s := 100) (v := (Y 9 - Y 8)) (b := 216) (dp 8 9 (by decide))
    · linarith only [h0480, h0481]
    · linarith only [h0776, h0035, h0778, h0039]
    · linarith only [h0776, h0035, h0778, h0039]
    · norm_num
  have h0799 : X 8 ≤ 267 := by
    linarith only [h0798, h0797]
  have h0800 : 541 ≤ X 9 := by
    linarith only [h0798, h0032]
  have h0801 : 518 < (Y 8 - Y 5) := by
    apply directed_gap (s := 100) (v := (X 8 - X 5)) (b := 267) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0776]
    · linarith only [h0020, h0770, h0032, h0799]
    · linarith only [h0020, h0770, h0032, h0799]
    · norm_num
  have h0802 : Y 5 ≤ 982 := by
    linarith only [h0801, h0035]
  have h0804 : 524 < (Y 9 - Y 6) := by
    apply directed_gap (s := 100) (v := (X 9 - X 6)) (b := 255) (by simpa only [add_comm] using dp 6 9 (by decide : (6 : Fin 12) ≠ 9))
    · linarith only [h0027, h0778]
    · linarith only [h0476, h0785, h0800, h0797]
    · linarith only [h0476, h0785, h0800, h0797]
    · norm_num
  have h0805 : Y 6 ≤ 976 := by
    linarith only [h0804, h0039]
  have h0818 : 565 < (X 6 - X 5) := by
    apply directed_gap (s := 100) (v := (Y 6 - Y 5)) (b := 141) (dp 5 6 (by decide))
    · linarith only [h0770, h0476]
    · linarith only [h0771, h0802, h0773, h0805]
    · linarith only [h0771, h0802, h0773, h0805]
    · norm_num
  have h0820 : 565 ≤ X 6 := by
    linarith only [h0818, h0020]
  have h0821 : 556 < (X 10 - X 6) := by
    apply directed_gap (s := 100) (v := (Y 10 - Y 6)) (b := 175) (dp 6 10 (by decide))
    · linarith only [h0785, h0786]
    · linarith only [h0773, h0805, h0789, h0791]
    · linarith only [h0773, h0805, h0789, h0791]
    · norm_num
  have h0823 : 1121 ≤ X 10 := by
    linarith only [h0821, h0820]
  have h0824 : 443 < (Y 10 - Y 7) := by
    apply directed_gap (s := 100) (v := (X 10 - X 7)) (b := 379) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0788, h0789]
    · linarith only [h0774, h0029, h0823, h0794]
    · linarith only [h0774, h0029, h0823, h0794]
    · norm_num
  have h0826 : 1057 ≤ Y 10 := by
    linarith only [h0824, h0775]
  exact ⟨h0823, h0826⟩

private theorem cut_213111112ll_28 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 100 X Y)
    (h0045 : X 11 ≤ 1500)
    (h0047 : Y 11 ≤ 1500)
    (h0791 : Y 10 ≤ 1083)
    (h0792 : 1448 ≤ Y 11)
    (h0794 : X 10 ≤ 1154)
    (h0795 : 1439 ≤ X 11)
    (h0823 : 1121 ≤ X 10)
    (h0826 : 1057 ≤ Y 10)
    : False := by
  have h0827 : False := by
    apply box_conflict (a := 379) (b := 443) (dp 10 11 (by decide))
    · linarith only [h0823, h0794, h0826, h0791, h0795, h0045, h0792, h0047]
    · linarith only [h0823, h0794, h0826, h0791, h0795, h0045, h0792, h0047]
    · linarith only [h0823, h0794, h0826, h0791, h0795, h0045, h0792, h0047]
    · linarith only [h0823, h0794, h0826, h0791, h0795, h0045, h0792, h0047]
    · norm_num
  exact h0827

private theorem case_213111112ll (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
    (outside0 : x 2 ≤ ((15 : ℝ) / 2))
    (outside1 : x 6 ≤ ((15 : ℝ) / 2))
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
  have h0048 : X 2 ≤ 750 := by
    dsimp only [X]
    linarith only [outside0]
  have h0049 : X 6 ≤ 750 := by
    dsimp only [X]
    linarith only [outside1]
  obtain ⟨h0051, h0052, h0054, h0056, h0058, h0060, h0061, h0062⟩ :=
    cut_213111112ll_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0020 h0021 h0022 h0023 h0024
      h0026 h0027 h0037 h0038 h0039 h0040 h0042 h0043 h0048 h0049
  obtain ⟨h0063, h0065, h0067, h0069, h0071, h0073, h0074, h0075⟩ :=
    cut_213111112ll_02 X Y dp
      h0000 h0001 h0003 h0004 h0007 h0012 h0013 h0014 h0015 h0020 h0023 h0024
      h0027 h0028 h0029 h0030 h0031 h0036 h0038 h0040 h0041 h0042 h0043 h0049
      h0052 h0054 h0056 h0058 h0060 h0062
  obtain ⟨h0076, h0078, h0080, h0083, h0094, h0097, h0098, h0136, h0146⟩ :=
    cut_213111112ll_03 X Y dp
      h0000 h0001 h0002 h0004 h0007 h0010 h0020 h0023 h0027 h0032 h0033 h0034
      h0036 h0039 h0040 h0041 h0042 h0043 h0048 h0049 h0051 h0052 h0054 h0060
      h0061 h0063 h0065 h0071 h0073 h0074 h0075
  obtain ⟨h0149, h0150, h0151, h0154, h0158, h0159, h0161⟩ :=
    cut_213111112ll_04 X Y dp
      h0000 h0002 h0010 h0020 h0023 h0027 h0032 h0033 h0036 h0041 h0042 h0048
      h0049 h0063 h0075 h0076 h0080 h0083 h0094 h0097 h0098 h0136 h0146
  obtain ⟨h0173, h0174⟩ :=
    cut_213111112ll_05 X Y dp
      h0020 h0023 h0032 h0033 h0035 h0036 h0039 h0063 h0150 h0154 h0158 h0161
  obtain ⟨h0185, h0187⟩ :=
    cut_213111112ll_06 X Y dp
      h0020 h0023 h0032 h0035 h0036 h0039 h0063 h0150 h0158 h0161 h0173 h0174
  obtain ⟨h0198, h0199, h0200⟩ :=
    cut_213111112ll_07 X Y dp
      h0020 h0023 h0032 h0035 h0036 h0039 h0063 h0150 h0158 h0161 h0185 h0187
  obtain ⟨h0201, h0203, h0204, h0215, h0219, h0257, h0258, h0267, h0270, h0271, h0272⟩ :=
    cut_213111112ll_08 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0020 h0023 h0027 h0032 h0039 h0040 h0041
      h0042 h0043 h0048 h0049 h0051 h0060 h0061 h0063 h0073 h0078 h0149 h0150
      h0151 h0158 h0159 h0161 h0198 h0199 h0200
  obtain ⟨h0277, h0278, h0280, h0282, h0283, h0285⟩ :=
    cut_213111112ll_09 X Y dp
      h0000 h0002 h0010 h0020 h0023 h0027 h0032 h0035 h0039 h0041 h0048 h0049
      h0063 h0158 h0159 h0200 h0201 h0203 h0204 h0215 h0219 h0257 h0258 h0267
      h0271 h0272
  obtain ⟨h0290, h0297, h0298⟩ :=
    cut_213111112ll_10 X Y dp
      h0020 h0023 h0027 h0032 h0035 h0039 h0049 h0063 h0271 h0272 h0277 h0278
      h0280 h0282 h0283 h0285
  obtain ⟨h0304, h0305, h0307, h0308, h0319, h0322, h0323⟩ :=
    cut_213111112ll_11 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0020 h0023 h0027 h0032 h0035 h0039 h0048
      h0049 h0051 h0060 h0061 h0063 h0073 h0078 h0270 h0271 h0272 h0282 h0283
      h0290 h0297 h0298
  obtain ⟨h0374, h0375, h0376, h0377, h0378, h0379, h0381, h0382⟩ :=
    cut_213111112ll_12 X Y dp
      h0000 h0002 h0010 h0020 h0023 h0027 h0032 h0035 h0039 h0040 h0041 h0042
      h0043 h0044 h0045 h0046 h0047 h0048 h0049 h0063 h0272 h0282 h0283 h0290
      h0304 h0305 h0307 h0308 h0319 h0322 h0323
  obtain ⟨h0386, h0387, h0389, h0393, h0394, h0395⟩ :=
    cut_213111112ll_13 X Y dp
      h0020 h0023 h0027 h0032 h0035 h0039 h0049 h0063 h0282 h0283 h0375 h0376
      h0377 h0381 h0382
  obtain ⟨h0398, h0399, h0401, h0402, h0413, h0416, h0417, h0455, h0456, h0465⟩ :=
    cut_213111112ll_14 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0020 h0023 h0027 h0032 h0035 h0039 h0040
      h0041 h0042 h0043 h0048 h0049 h0051 h0060 h0061 h0063 h0073 h0078 h0374
      h0375 h0376 h0386 h0387 h0389 h0393 h0394 h0395
  obtain ⟨h0468, h0469, h0470, h0471, h0472, h0473, h0475, h0476, h0478, h0479⟩ :=
    cut_213111112ll_15 X Y dp
      h0000 h0002 h0010 h0020 h0023 h0027 h0032 h0035 h0039 h0040 h0041 h0042
      h0043 h0045 h0047 h0048 h0378 h0379 h0386 h0387 h0398 h0399 h0401 h0402
      h0413 h0416 h0417 h0455 h0456 h0465
  obtain ⟨h0480, h0481, h0482, h0493, h0497, h0535, h0536, h0545, h0547, h0548, h0549, h0550⟩ :=
    cut_213111112ll_16 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0020 h0023 h0027 h0032 h0039 h0040 h0041
      h0042 h0043 h0045 h0047 h0048 h0051 h0060 h0061 h0063 h0073 h0078 h0374
      h0468 h0469 h0470 h0471 h0472 h0473 h0475 h0476 h0479
  obtain ⟨h0551, h0552, h0553, h0554, h0556, h0560, h0562, h0563⟩ :=
    cut_213111112ll_17 X Y dp
      h0000 h0002 h0010 h0020 h0023 h0027 h0028 h0029 h0032 h0041 h0042 h0043
      h0045 h0047 h0048 h0067 h0475 h0476 h0478 h0480 h0482 h0493 h0497 h0535
      h0536 h0545 h0547 h0548 h0549 h0550
  obtain ⟨h0564, h0565, h0576, h0580, h0619, h0630, h0631, h0632, h0633, h0634⟩ :=
    cut_213111112ll_18 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0020 h0023 h0027 h0039 h0041 h0042 h0045
      h0047 h0048 h0051 h0060 h0061 h0063 h0073 h0078 h0374 h0476 h0481 h0548
      h0549 h0550 h0551 h0552 h0553 h0554 h0556 h0560 h0563
  obtain ⟨h0636, h0637, h0643, h0645, h0647⟩ :=
    cut_213111112ll_19 X Y dp
      h0000 h0002 h0010 h0027 h0028 h0029 h0041 h0042 h0045 h0047 h0048 h0476
      h0560 h0562 h0565 h0576 h0580 h0619 h0630 h0632 h0633
  obtain ⟨h0652, h0653, h0655, h0657, h0659, h0660⟩ :=
    cut_213111112ll_20 X Y dp
      h0012 h0013 h0014 h0015 h0027 h0028 h0029 h0041 h0042 h0045 h0047 h0069
      h0476 h0632 h0633 h0636 h0637 h0643 h0645 h0647
  obtain ⟨h0662, h0663, h0665, h0667, h0668, h0670, h0672, h0673⟩ :=
    cut_213111112ll_21 X Y dp
      h0012 h0013 h0014 h0015 h0023 h0027 h0029 h0041 h0042 h0045 h0047 h0069
      h0476 h0556 h0631 h0633 h0636 h0652 h0653 h0655 h0657 h0659 h0660
  obtain ⟨h0675, h0676, h0678, h0680, h0681, h0683, h0685, h0686⟩ :=
    cut_213111112ll_22 X Y dp
      h0012 h0014 h0015 h0016 h0017 h0018 h0019 h0029 h0041 h0042 h0045 h0047
      h0069 h0636 h0662 h0663 h0665 h0667 h0668 h0673
  obtain ⟨h0687, h0689, h0690, h0692, h0694, h0695, h0696, h0707, h0710, h0711⟩ :=
    cut_213111112ll_23 X Y dp
      h0000 h0002 h0004 h0007 h0010 h0020 h0023 h0027 h0041 h0042 h0045 h0047
      h0048 h0051 h0060 h0061 h0073 h0078 h0374 h0476 h0631 h0633 h0636 h0670
      h0672 h0673 h0675 h0676 h0683 h0686
  obtain ⟨h0717, h0726, h0729, h0743, h0748, h0749, h0750, h0754, h0759, h0761, h0770, h0771⟩ :=
    cut_213111112ll_24 X Y dp
      h0000 h0002 h0004 h0010 h0012 h0014 h0017 h0018 h0020 h0023 h0027 h0029
      h0032 h0035 h0039 h0041 h0042 h0045 h0047 h0048 h0051 h0061 h0063 h0069
      h0476 h0480 h0481 h0564 h0631 h0633 h0634 h0670 h0678 h0680 h0681 h0683
      h0685 h0687 h0689 h0690 h0692 h0694 h0695 h0696 h0707 h0710 h0711
  obtain ⟨h0773, h0774, h0775, h0776, h0777, h0778, h0780, h0781, h0782, h0783, h0784⟩ :=
    cut_213111112ll_25 X Y dp
      h0000 h0002 h0004 h0010 h0017 h0018 h0020 h0027 h0029 h0039 h0045 h0047
      h0061 h0476 h0678 h0694 h0696 h0707 h0710 h0711 h0717 h0726 h0729 h0743
      h0748 h0749 h0750 h0754 h0759 h0761
  obtain ⟨h0785, h0786, h0788, h0789, h0791, h0792, h0794, h0795, h0797⟩ :=
    cut_213111112ll_26 X Y dp
      h0029 h0039 h0045 h0047 h0476 h0678 h0694 h0774 h0775 h0777 h0778 h0780
      h0781 h0782 h0783 h0784
  obtain ⟨h0823, h0826⟩ :=
    cut_213111112ll_27 X Y dp
      h0020 h0023 h0027 h0029 h0032 h0035 h0039 h0476 h0480 h0481 h0770 h0771
      h0773 h0774 h0775 h0776 h0778 h0785 h0786 h0788 h0789 h0791 h0794 h0797
  have h0827 :=
    cut_213111112ll_28 X Y dp
      h0045 h0047 h0791 h0792 h0794 h0795 h0823 h0826
  exact h0827

private theorem cut_213111112lr_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0016 : 260 ≤ X 4)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0019 : Y 4 ≤ 40)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 260 ≤ Y 11)
    (h0049 : 150 ≤ X 6)
    : Y 6 ≤ 166 ∧ 145 ≤ Y 6 ∧ X 6 ≤ 173 ∧ 217 ≤ X 10 ∧ 81 < (Y 11 - Y 10) := by
  have h0053 : 74 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 90) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0042]
    · linarith only [h0049, h0025, h0040, h0041]
    · linarith only [h0049, h0025, h0040, h0041]
    · norm_num
  have h0054 : Y 6 ≤ 166 := by
    linarith only [h0053, h0043]
  have h0055 : 74 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 90) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0015, h0026]
    · linarith only [h0012, h0013, h0049, h0025]
    · linarith only [h0012, h0013, h0049, h0025]
    · norm_num
  have h0056 : Y 3 ≤ 92 := by
    linarith only [h0055, h0054]
  have h0057 : 134 ≤ Y 6 := by
    linarith only [h0055, h0014]
  have h0065 : 71 < (X 4 - X 3) := by
    apply directed_gap (s := 20) (v := (Y 4 - Y 3)) (b := 92) (dp 3 4 (by decide))
    · linarith only [h0013, h0016]
    · linarith only [h0014, h0056, h0018, h0019]
    · linarith only [h0014, h0056, h0018, h0019]
    · norm_num
  have h0066 : X 3 ≤ 229 := by
    linarith only [h0065, h0017]
  have h0068 : 85 < (Y 6 - Y 3) := by
    apply directed_gap (s := 20) (v := (X 6 - X 3)) (b := 79) (by simpa only [add_comm] using dp 3 6 (by decide : (3 : Fin 12) ≠ 6))
    · linarith only [h0056, h0057]
    · linarith only [h0012, h0066, h0049, h0025]
    · linarith only [h0012, h0066, h0049, h0025]
    · norm_num
  have h0070 : 145 ≤ Y 6 := by
    linarith only [h0068, h0014]
  have h0071 : 67 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 95) (dp 6 10 (by decide))
    · linarith only [h0025, h0040]
    · linarith only [h0070, h0054, h0042, h0043]
    · linarith only [h0070, h0054, h0042, h0043]
    · norm_num
  have h0072 : X 6 ≤ 173 := by
    linarith only [h0071, h0041]
  have h0073 : 217 ≤ X 10 := by
    linarith only [h0071, h0049]
  have h0074 : 81 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 83) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0046]
    · linarith only [h0073, h0041, h0044, h0045]
    · linarith only [h0073, h0041, h0044, h0045]
    · norm_num
  exact ⟨h0054, h0070, h0072, h0073, h0074⟩

private theorem cut_213111112lr_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0047 : Y 11 ≤ 300)
    (h0049 : 150 ≤ X 6)
    (h0054 : Y 6 ≤ 166)
    (h0070 : 145 ≤ Y 6)
    (h0072 : X 6 ≤ 173)
    (h0073 : 217 ≤ X 10)
    (h0074 : 81 < (Y 11 - Y 10))
    : False := by
  have h0075 : Y 10 ≤ 219 := by
    linarith only [h0074, h0047]
  have h0077 : False := by
    apply box_conflict (a := 90) (b := 74) (dp 6 10 (by decide))
    · linarith only [h0049, h0072, h0070, h0054, h0073, h0041, h0042, h0075]
    · linarith only [h0049, h0072, h0070, h0054, h0073, h0041, h0042, h0075]
    · linarith only [h0049, h0072, h0070, h0054, h0073, h0041, h0042, h0075]
    · linarith only [h0049, h0072, h0070, h0054, h0073, h0041, h0042, h0075]
    · norm_num
  exact h0077

private theorem case_213111112lr (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
    (outside1 : ((15 : ℝ) / 2) ≤ x 6)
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
  have p6 : (5 : ℝ) ≤ x 6 ∧ x 6 ≤ 10 ∧ (5 : ℝ) ≤ y 6 ∧ y 6 ≤ 10 := by
    have h := fit 6
    change ((5 : ℕ) : ℝ) ≤ x 6 ∧ x 6 ≤ ((10 : ℕ) : ℝ) ∧ ((5 : ℕ) : ℝ) ≤ y 6 ∧ y 6 ≤ ((10 : ℕ) : ℝ) at h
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
  have h0025 : X 6 ≤ 200 := by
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
  have h0049 : 150 ≤ X 6 := by
    dsimp only [X]
    linarith only [outside1]
  obtain ⟨h0054, h0070, h0072, h0073, h0074⟩ :=
    cut_213111112lr_01 X Y dp
      h0012 h0013 h0014 h0015 h0016 h0017 h0018 h0019 h0025 h0026 h0027 h0040
      h0041 h0042 h0043 h0044 h0045 h0046 h0049
  have h0077 :=
    cut_213111112lr_02 X Y dp
      h0041 h0042 h0047 h0049 h0054 h0070 h0072 h0073 h0074
  exact h0077

private theorem cut_213111112r_01 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0009 : X 2 ≤ 200)
    (h0010 : 0 ≤ Y 2)
    (h0011 : Y 2 ≤ 100)
    (h0012 : 200 ≤ X 3)
    (h0013 : X 3 ≤ 240)
    (h0014 : 60 ≤ Y 3)
    (h0015 : Y 3 ≤ 100)
    (h0028 : 200 ≤ X 7)
    (h0029 : X 7 ≤ 300)
    (h0030 : 100 ≤ Y 7)
    (h0031 : Y 7 ≤ 200)
    (h0037 : X 9 ≤ 200)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : Y 2 ≤ 26 ∧ 74 ≤ Y 3 ∧ 133 ≤ Y 7 ∧ 246 ≤ X 7 ∧ X 2 ≤ 181 ∧ 209 ≤ X 3 ∧ X 9 ≤ 181 ∧ 59 < (Y 10 - Y 7) := by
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
  have h0059 : 59 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 100) (dp 9 10 (by decide))
    · linarith only [h0037, h0040]
    · linarith only [h0038, h0039, h0042, h0043]
    · linarith only [h0038, h0039, h0042, h0043]
    · norm_num
  have h0060 : X 9 ≤ 181 := by
    linarith only [h0059, h0041]
  have h0061 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0031, h0042]
    · linarith only [h0055, h0029, h0040, h0041]
    · linarith only [h0055, h0029, h0040, h0041]
    · norm_num
  exact ⟨h0050, h0051, h0053, h0055, h0057, h0058, h0060, h0061⟩

private theorem cut_213111112r_02 (X Y : Fin 12 → ℝ)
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
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0051 : 74 ≤ Y 3)
    (h0053 : 133 ≤ Y 7)
    (h0055 : 246 ≤ X 7)
    (h0058 : 209 ≤ X 3)
    (h0060 : X 9 ≤ 181)
    (h0061 : 59 < (Y 10 - Y 7))
    : Y 7 ≤ 181 ∧ 119 ≤ Y 5 ∧ 146 ≤ Y 7 ∧ X 10 ≤ 231 ∧ 269 ≤ X 7 ∧ Y 4 ≤ 28 ∧ X 9 ≤ 172 ∧ 59 < (X 4 - X 3) := by
  have h0062 : Y 7 ≤ 181 := by
    linarith only [h0061, h0043]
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
    · linarith only [h0042, h0043, h0066, h0062]
    · linarith only [h0042, h0043, h0066, h0062]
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

private theorem cut_213111112r_03 (X Y : Fin 12 → ℝ)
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
    (h0062 : Y 7 ≤ 181)
    (h0066 : 146 ≤ Y 7)
    (h0068 : X 10 ≤ 231)
    (h0069 : 269 ≤ X 7)
    (h0071 : Y 4 ≤ 28)
    (h0073 : X 9 ≤ 172)
    (h0074 : 59 < (X 4 - X 3))
    : 268 ≤ X 4 ∧ 205 ≤ Y 10 ∧ X 9 ≤ 164 ∧ 267 ≤ X 11 ∧ 264 ≤ Y 11 ∧ 20920 ≤ 118 * (X 3 - X 2) + 148 * (Y 3 - Y 2) ∧ 20748 ≤ 119 * (X 4 - X 3) + (-146 : ℝ) * (Y 4 - Y 3) ∧ 14860 ≤ (-149 : ℝ) * (X 6 - X 3) + 126 * (Y 6 - Y 3) ∧ 21161 ≤ 120 * (X 7 - X 3) + 153 * (Y 7 - Y 3) := by
  have h0075 : 268 ≤ X 4 := by
    linarith only [h0074, h0058]
  have h0076 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0062, h0042]
    · linarith only [h0069, h0029, h0040, h0068]
    · linarith only [h0069, h0029, h0040, h0068]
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
  have h0080 : 67 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 95) (dp 10 11 (by decide))
    · linarith only [h0068, h0044]
    · linarith only [h0077, h0043, h0046, h0047]
    · linarith only [h0077, h0043, h0046, h0047]
    · norm_num
  have h0081 : 267 ≤ X 11 := by
    linarith only [h0080, h0040]
  have h0082 : 59 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 100) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0046]
    · linarith only [h0040, h0068, h0081, h0045]
    · linarith only [h0040, h0068, h0081, h0045]
    · norm_num
  have h0083 : 264 ≤ Y 11 := by
    linarith only [h0082, h0077]
  have h0105 : 20920 ≤ 118 * (X 3 - X 2) + 148 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 28) (b := 90) (c := 48) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0048, h0057, h0010, h0050, h0058, h0013, h0051, h0015])
      (by linarith only [h0048, h0057, h0010, h0050, h0058, h0013, h0051, h0015])
      (by linarith only [h0048, h0057, h0010, h0050, h0058, h0013, h0051, h0015])
      (by linarith only [h0048, h0057, h0010, h0050, h0058, h0013, h0051, h0015])
    linarith only [step]
  have h0114 : 20748 ≤ 119 * (X 4 - X 3) + (-146 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 28) (b := 91) (c := (-100 : ℝ)) (d := (-46 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0058, h0013, h0051, h0015, h0075, h0017, h0018, h0071])
      (by linarith only [h0058, h0013, h0051, h0015, h0075, h0017, h0018, h0071])
      (by linarith only [h0058, h0013, h0051, h0015, h0075, h0017, h0018, h0071])
      (by linarith only [h0058, h0013, h0051, h0015, h0075, h0017, h0018, h0071])
    linarith only [step]
  have h0116 : 14860 ≤ (-149 : ℝ) * (X 6 - X 3) + 126 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-140 : ℝ)) (b := (-9 : ℝ)) (c := 0) (d := 126)
      (dp 3 6 (by decide))
      (by linarith only [h0058, h0013, h0051, h0015, h0024, h0025, h0026, h0027])
      (by linarith only [h0058, h0013, h0051, h0015, h0024, h0025, h0026, h0027])
      (by linarith only [h0058, h0013, h0051, h0015, h0024, h0025, h0026, h0027])
      (by linarith only [h0058, h0013, h0051, h0015, h0024, h0025, h0026, h0027])
    linarith only [step]
  have h0117 : 21161 ≤ 120 * (X 7 - X 3) + 153 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 29) (b := 91) (c := 46) (d := 107)
      (dp 3 7 (by decide))
      (by linarith only [h0058, h0013, h0051, h0015, h0069, h0029, h0066, h0062])
      (by linarith only [h0058, h0013, h0051, h0015, h0069, h0029, h0066, h0062])
      (by linarith only [h0058, h0013, h0051, h0015, h0069, h0029, h0066, h0062])
      (by linarith only [h0058, h0013, h0051, h0015, h0069, h0029, h0066, h0062])
    linarith only [step]
  exact ⟨h0075, h0077, h0079, h0081, h0083, h0105, h0114, h0116, h0117⟩

private theorem cut_213111112r_04 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0024 : 100 ≤ X 6)
    (h0025 : X 6 ≤ 200)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0062 : Y 7 ≤ 181)
    (h0066 : 146 ≤ Y 7)
    (h0068 : X 10 ≤ 231)
    (h0069 : 269 ≤ X 7)
    (h0077 : 205 ≤ Y 10)
    (h0079 : X 9 ≤ 164)
    (h0081 : 267 ≤ X 11)
    (h0083 : 264 ≤ Y 11)
    (h0105 : 20920 ≤ 118 * (X 3 - X 2) + 148 * (Y 3 - Y 2))
    (h0114 : 20748 ≤ 119 * (X 4 - X 3) + (-146 : ℝ) * (Y 4 - Y 3))
    (h0116 : 14860 ≤ (-149 : ℝ) * (X 6 - X 3) + 126 * (Y 6 - Y 3))
    (h0117 : 21161 ≤ 120 * (X 7 - X 3) + 153 * (Y 7 - Y 3))
    : 19656 ≤ (-138 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) ∧ 25359 ≤ (-2 : ℝ) * (X 11 - X 7) + 237 * (Y 11 - Y 7) ∧ 19480 ≤ 136 * (X 11 - X 10) + 119 * (Y 11 - Y 10) ∧ X 2 ≤ 176 ∧ Y 2 ≤ 21 ∧ X 3 ≤ 238 ∧ 81 ≤ Y 3 ∧ X 6 ≤ 193 ∧ 284 ≤ X 7 ∧ 161 ≤ Y 7 ∧ X 9 ≤ 154 := by
  have h0138 : 14300 ≤ 131 * (X 10 - X 6) + 145 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 0) (b := 131) (c := 5) (d := 140)
      (dp 6 10 (by decide))
      (by linarith only [h0024, h0025, h0026, h0027, h0040, h0068, h0077, h0043])
      (by linarith only [h0024, h0025, h0026, h0027, h0040, h0068, h0077, h0043])
      (by linarith only [h0024, h0025, h0026, h0027, h0040, h0068, h0077, h0043])
      (by linarith only [h0024, h0025, h0026, h0027, h0040, h0068, h0077, h0043])
    linarith only [step]
  have h0142 : 19656 ≤ (-138 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-38 : ℝ)) (c := 24) (d := 94)
      (dp 7 10 (by decide))
      (by linarith only [h0069, h0029, h0066, h0062, h0040, h0068, h0077, h0043])
      (by linarith only [h0069, h0029, h0066, h0062, h0040, h0068, h0077, h0043])
      (by linarith only [h0069, h0029, h0066, h0062, h0040, h0068, h0077, h0043])
      (by linarith only [h0069, h0029, h0066, h0062, h0040, h0068, h0077, h0043])
    linarith only [step]
  have h0143 : 25359 ≤ (-2 : ℝ) * (X 11 - X 7) + 237 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-33 : ℝ)) (b := 31) (c := 83) (d := 154)
      (dp 7 11 (by decide))
      (by linarith only [h0069, h0029, h0066, h0062, h0081, h0045, h0083, h0047])
      (by linarith only [h0069, h0029, h0066, h0062, h0081, h0045, h0083, h0047])
      (by linarith only [h0069, h0029, h0066, h0062, h0081, h0045, h0083, h0047])
      (by linarith only [h0069, h0029, h0066, h0062, h0081, h0045, h0083, h0047])
    linarith only [step]
  have h0147 : 14516 ≤ 167 * (X 10 - X 9) + (-55 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 36) (b := 131) (c := (-95 : ℝ)) (d := 40)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0079, h0038, h0039, h0040, h0068, h0077, h0043])
      (by linarith only [h0036, h0079, h0038, h0039, h0040, h0068, h0077, h0043])
      (by linarith only [h0036, h0079, h0038, h0039, h0040, h0068, h0077, h0043])
      (by linarith only [h0036, h0079, h0038, h0039, h0040, h0068, h0077, h0043])
    linarith only [step]
  have h0149 : 19480 ≤ 136 * (X 11 - X 10) + 119 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 36) (b := 100) (c := 24) (d := 95)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0068, h0077, h0043, h0081, h0045, h0083, h0047])
      (by linarith only [h0040, h0068, h0077, h0043, h0081, h0045, h0083, h0047])
      (by linarith only [h0040, h0068, h0077, h0043, h0081, h0045, h0083, h0047])
      (by linarith only [h0040, h0068, h0077, h0043, h0081, h0045, h0083, h0047])
    linarith only [step]
  have h0150 : X 2 ≤ 176 := by
    linarith only [h0010, h0017, h0018, h0029, h0062, h0105, h0114, h0117]
  have h0151 : Y 2 ≤ 21 := by
    linarith only [h0048, h0017, h0018, h0029, h0062, h0105, h0114, h0117]
  have h0152 : X 3 ≤ 238 := by
    linarith only [h0017, h0018, h0029, h0062, h0114, h0117]
  have h0153 : 81 ≤ Y 3 := by
    linarith only [h0048, h0010, h0017, h0018, h0105, h0114]
  have h0154 : X 6 ≤ 193 := by
    linarith only [h0017, h0018, h0029, h0043, h0045, h0047, h0114, h0116, h0117, h0138, h0142, h0149]
  have h0155 : 284 ≤ X 7 := by
    linarith only [h0048, h0010, h0017, h0018, h0040, h0043, h0105, h0114, h0117, h0142]
  have h0156 : 161 ≤ Y 7 := by
    linarith only [h0048, h0010, h0017, h0018, h0029, h0105, h0114, h0117]
  have h0157 : X 9 ≤ 154 := by
    linarith only [h0048, h0010, h0017, h0018, h0029, h0039, h0045, h0047, h0105, h0114, h0117, h0142, h0147, h0149]
  exact ⟨h0142, h0143, h0149, h0150, h0151, h0152, h0153, h0154, h0155, h0156, h0157⟩

private theorem cut_213111112r_05 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0010 : 0 ≤ Y 2)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0029 : X 7 ≤ 300)
    (h0033 : X 8 ≤ 100)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0062 : Y 7 ≤ 181)
    (h0081 : 267 ≤ X 11)
    (h0105 : 20920 ≤ 118 * (X 3 - X 2) + 148 * (Y 3 - Y 2))
    (h0114 : 20748 ≤ 119 * (X 4 - X 3) + (-146 : ℝ) * (Y 4 - Y 3))
    (h0117 : 21161 ≤ 120 * (X 7 - X 3) + 153 * (Y 7 - Y 3))
    (h0142 : 19656 ≤ (-138 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7))
    (h0143 : 25359 ≤ (-2 : ℝ) * (X 11 - X 7) + 237 * (Y 11 - Y 7))
    (h0149 : 19480 ≤ 136 * (X 11 - X 10) + 119 * (Y 11 - Y 10))
    (h0155 : 284 ≤ X 7)
    (h0156 : 161 ≤ Y 7)
    (h0157 : X 9 ≤ 154)
    : X 9 ≤ 144 ∧ X 8 ≤ 85 ∧ 220 ≤ Y 10 ∧ X 10 ≤ 216 ∧ 284 ≤ X 11 ∧ 59 < (Y 11 - Y 10) := by
  have h0158 : X 10 ≤ 218 := by
    linarith only [h0048, h0010, h0017, h0018, h0029, h0045, h0047, h0105, h0114, h0117, h0142, h0149]
  have h0159 : 210 ≤ Y 10 := by
    linarith only [h0048, h0010, h0017, h0018, h0029, h0040, h0105, h0114, h0117, h0142]
  have h0160 : 267 ≤ Y 11 := by
    linarith only [h0048, h0010, h0017, h0018, h0029, h0040, h0105, h0114, h0117, h0142, h0143, h0149]
  have h0161 : 74 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 90) (dp 9 10 (by decide))
    · linarith only [h0157, h0040]
    · linarith only [h0038, h0039, h0159, h0043]
    · linarith only [h0038, h0039, h0159, h0043]
    · norm_num
  have h0162 : X 9 ≤ 144 := by
    linarith only [h0161, h0158]
  have h0163 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0033, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0164 : X 8 ≤ 85 := by
    linarith only [h0163, h0162]
  have h0165 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0062, h0159]
    · linarith only [h0155, h0029, h0040, h0158]
    · linarith only [h0155, h0029, h0040, h0158]
    · norm_num
  have h0166 : 220 ≤ Y 10 := by
    linarith only [h0165, h0156]
  have h0167 : 84 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 80) (dp 10 11 (by decide))
    · linarith only [h0158, h0081]
    · linarith only [h0166, h0043, h0160, h0047]
    · linarith only [h0166, h0043, h0160, h0047]
    · norm_num
  have h0168 : X 10 ≤ 216 := by
    linarith only [h0167, h0045]
  have h0169 : 284 ≤ X 11 := by
    linarith only [h0167, h0040]
  have h0170 : 59 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 100) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0160]
    · linarith only [h0040, h0168, h0169, h0045]
    · linarith only [h0040, h0168, h0169, h0045]
    · norm_num
  exact ⟨h0162, h0164, h0166, h0168, h0169, h0170⟩

private theorem cut_213111112r_06 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0029 : X 7 ≤ 300)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0062 : Y 7 ≤ 181)
    (h0155 : 284 ≤ X 7)
    (h0156 : 161 ≤ Y 7)
    (h0162 : X 9 ≤ 144)
    (h0164 : X 8 ≤ 85)
    (h0166 : 220 ≤ Y 10)
    (h0168 : X 10 ≤ 216)
    (h0170 : 59 < (Y 11 - Y 10))
    : 279 ≤ Y 11 ∧ X 10 ≤ 215 ∧ 285 ≤ X 7 ∧ X 9 ≤ 131 ∧ X 8 ≤ 72 ∧ 17600 ≤ 120 * (X 1 - X 0) + 120 * (Y 1 - Y 0) := by
  have h0171 : 279 ≤ Y 11 := by
    linarith only [h0170, h0166]
  have h0172 : 84 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 80) (dp 9 10 (by decide))
    · linarith only [h0162, h0040]
    · linarith only [h0038, h0039, h0166, h0043]
    · linarith only [h0038, h0039, h0166, h0043]
    · norm_num
  have h0173 : X 9 ≤ 132 := by
    linarith only [h0172, h0168]
  have h0174 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0164, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0175 : X 8 ≤ 73 := by
    linarith only [h0174, h0173]
  have h0176 : 85 < (X 7 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 7 - Y 10)) (b := 79) (dp 10 7 (by decide))
    · linarith only [h0168, h0155]
    · linarith only [h0166, h0043, h0156, h0062]
    · linarith only [h0166, h0043, h0156, h0062]
    · norm_num
  have h0177 : X 10 ≤ 215 := by
    linarith only [h0176, h0029]
  have h0178 : 285 ≤ X 7 := by
    linarith only [h0176, h0040]
  have h0179 : 84 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 80) (dp 9 10 (by decide))
    · linarith only [h0173, h0040]
    · linarith only [h0038, h0039, h0166, h0043]
    · linarith only [h0038, h0039, h0166, h0043]
    · norm_num
  have h0180 : X 9 ≤ 131 := by
    linarith only [h0179, h0177]
  have h0181 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0175, h0036]
    · linarith only [h0034, h0035, h0038, h0039]
    · linarith only [h0034, h0035, h0038, h0039]
    · norm_num
  have h0182 : X 8 ≤ 72 := by
    linarith only [h0181, h0180]
  have h0183 : 17600 ≤ 120 * (X 1 - X 0) + 120 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 20) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0006, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0006, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0006, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0006, h0007])
    linarith only [step]
  exact ⟨h0171, h0177, h0178, h0180, h0182, h0183⟩

private theorem cut_213111112r_07 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0006 : 60 ≤ Y 1)
    (h0007 : Y 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0024 : 100 ≤ X 6)
    (h0026 : 100 ≤ Y 6)
    (h0027 : Y 6 ≤ 200)
    (h0029 : X 7 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0058 : 209 ≤ X 3)
    (h0062 : Y 7 ≤ 181)
    (h0071 : Y 4 ≤ 28)
    (h0075 : 268 ≤ X 4)
    (h0150 : X 2 ≤ 176)
    (h0151 : Y 2 ≤ 21)
    (h0152 : X 3 ≤ 238)
    (h0153 : 81 ≤ Y 3)
    (h0154 : X 6 ≤ 193)
    (h0156 : 161 ≤ Y 7)
    (h0166 : 220 ≤ Y 10)
    (h0169 : 284 ≤ X 11)
    (h0171 : 279 ≤ Y 11)
    (h0177 : X 10 ≤ 215)
    (h0178 : 285 ≤ X 7)
    (h0180 : X 9 ≤ 131)
    (h0183 : 17600 ≤ 120 * (X 1 - X 0) + 120 * (Y 1 - Y 0))
    : 23300 ≤ 166 * (X 2 - X 1) + (-139 : ℝ) * (Y 2 - Y 1) ∧ 13600 ≤ 133 * (X 6 - X 1) + 140 * (Y 6 - Y 1) ∧ 22504 ≤ 121 * (X 3 - X 2) + 160 * (Y 3 - Y 2) ∧ 21630 ≤ 121 * (X 4 - X 3) + (-153 : ℝ) * (Y 4 - Y 3) ∧ 15808 ≤ (-154 : ℝ) * (X 6 - X 3) + 119 * (Y 6 - Y 3) ∧ 23977 ≤ 138 * (X 7 - X 3) + 161 * (Y 7 - Y 3) ∧ 17205 ≤ 122 * (X 10 - X 6) + 160 * (Y 10 - Y 6) ∧ 23681 ≤ (-170 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) ∧ 26982 ≤ (-1 : ℝ) * (X 11 - X 7) + 237 * (Y 11 - Y 7) ∧ 18335 ≤ 184 * (X 10 - X 9) + (-40 : ℝ) * (Y 10 - Y 9) ∧ 23620 ≤ 169 * (X 11 - X 10) + 119 * (Y 11 - Y 10) ∧ 65 ≤ Y 1 ∧ X 2 ≤ 168 := by
  have h0194 : 23300 ≤ 166 * (X 2 - X 1) + (-139 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 50) (b := 116) (c := (-100 : ℝ)) (d := (-39 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0005, h0006, h0007, h0048, h0150, h0010, h0151])
      (by linarith only [h0004, h0005, h0006, h0007, h0048, h0150, h0010, h0151])
      (by linarith only [h0004, h0005, h0006, h0007, h0048, h0150, h0010, h0151])
      (by linarith only [h0004, h0005, h0006, h0007, h0048, h0150, h0010, h0151])
    linarith only [step]
  have h0198 : 13600 ≤ 133 * (X 6 - X 1) + 140 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 0) (b := 133) (c := 0) (d := 140)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0005, h0006, h0007, h0024, h0154, h0026, h0027])
      (by linarith only [h0004, h0005, h0006, h0007, h0024, h0154, h0026, h0027])
      (by linarith only [h0004, h0005, h0006, h0007, h0024, h0154, h0026, h0027])
      (by linarith only [h0004, h0005, h0006, h0007, h0024, h0154, h0026, h0027])
    linarith only [step]
  have h0204 : 22504 ≤ 121 * (X 3 - X 2) + 160 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 33) (b := 88) (c := 60) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0048, h0150, h0010, h0151, h0058, h0152, h0153, h0015])
      (by linarith only [h0048, h0150, h0010, h0151, h0058, h0152, h0153, h0015])
      (by linarith only [h0048, h0150, h0010, h0151, h0058, h0152, h0153, h0015])
      (by linarith only [h0048, h0150, h0010, h0151, h0058, h0152, h0153, h0015])
    linarith only [step]
  have h0213 : 21630 ≤ 121 * (X 4 - X 3) + (-153 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 30) (b := 91) (c := (-100 : ℝ)) (d := (-53 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0058, h0152, h0153, h0015, h0075, h0017, h0018, h0071])
      (by linarith only [h0058, h0152, h0153, h0015, h0075, h0017, h0018, h0071])
      (by linarith only [h0058, h0152, h0153, h0015, h0075, h0017, h0018, h0071])
      (by linarith only [h0058, h0152, h0153, h0015, h0075, h0017, h0018, h0071])
    linarith only [step]
  have h0215 : 15808 ≤ (-154 : ℝ) * (X 6 - X 3) + 119 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-138 : ℝ)) (b := (-16 : ℝ)) (c := 0) (d := 119)
      (dp 3 6 (by decide))
      (by linarith only [h0058, h0152, h0153, h0015, h0024, h0154, h0026, h0027])
      (by linarith only [h0058, h0152, h0153, h0015, h0024, h0154, h0026, h0027])
      (by linarith only [h0058, h0152, h0153, h0015, h0024, h0154, h0026, h0027])
      (by linarith only [h0058, h0152, h0153, h0015, h0024, h0154, h0026, h0027])
    linarith only [step]
  have h0216 : 23977 ≤ 138 * (X 7 - X 3) + 161 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 47) (b := 91) (c := 61) (d := 100)
      (dp 3 7 (by decide))
      (by linarith only [h0058, h0152, h0153, h0015, h0178, h0029, h0156, h0062])
      (by linarith only [h0058, h0152, h0153, h0015, h0178, h0029, h0156, h0062])
      (by linarith only [h0058, h0152, h0153, h0015, h0178, h0029, h0156, h0062])
      (by linarith only [h0058, h0152, h0153, h0015, h0178, h0029, h0156, h0062])
    linarith only [step]
  have h0237 : 17205 ≤ 122 * (X 10 - X 6) + 160 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 7) (b := 115) (c := 20) (d := 140)
      (dp 6 10 (by decide))
      (by linarith only [h0024, h0154, h0026, h0027, h0040, h0177, h0166, h0043])
      (by linarith only [h0024, h0154, h0026, h0027, h0040, h0177, h0166, h0043])
      (by linarith only [h0024, h0154, h0026, h0027, h0040, h0177, h0166, h0043])
      (by linarith only [h0024, h0154, h0026, h0027, h0040, h0177, h0166, h0043])
    linarith only [step]
  have h0241 : 23681 ≤ (-170 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-70 : ℝ)) (c := 39) (d := 79)
      (dp 7 10 (by decide))
      (by linarith only [h0178, h0029, h0156, h0062, h0040, h0177, h0166, h0043])
      (by linarith only [h0178, h0029, h0156, h0062, h0040, h0177, h0166, h0043])
      (by linarith only [h0178, h0029, h0156, h0062, h0040, h0177, h0166, h0043])
      (by linarith only [h0178, h0029, h0156, h0062, h0040, h0177, h0166, h0043])
    linarith only [step]
  have h0242 : 26982 ≤ (-1 : ℝ) * (X 11 - X 7) + 237 * (Y 11 - Y 7) := by
    have step := scaled_secant (a := (-16 : ℝ)) (b := 15) (c := 98) (d := 139)
      (dp 7 11 (by decide))
      (by linarith only [h0178, h0029, h0156, h0062, h0169, h0045, h0171, h0047])
      (by linarith only [h0178, h0029, h0156, h0062, h0169, h0045, h0171, h0047])
      (by linarith only [h0178, h0029, h0156, h0062, h0169, h0045, h0171, h0047])
      (by linarith only [h0178, h0029, h0156, h0062, h0169, h0045, h0171, h0047])
    linarith only [step]
  have h0246 : 18335 ≤ 184 * (X 10 - X 9) + (-40 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 69) (b := 115) (c := (-80 : ℝ)) (d := 40)
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0180, h0038, h0039, h0040, h0177, h0166, h0043])
      (by linarith only [h0036, h0180, h0038, h0039, h0040, h0177, h0166, h0043])
      (by linarith only [h0036, h0180, h0038, h0039, h0040, h0177, h0166, h0043])
      (by linarith only [h0036, h0180, h0038, h0039, h0040, h0177, h0166, h0043])
    linarith only [step]
  have h0248 : 23620 ≤ 169 * (X 11 - X 10) + 119 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 69) (b := 100) (c := 39) (d := 80)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0177, h0166, h0043, h0169, h0045, h0171, h0047])
      (by linarith only [h0040, h0177, h0166, h0043, h0169, h0045, h0171, h0047])
      (by linarith only [h0040, h0177, h0166, h0043, h0169, h0045, h0171, h0047])
      (by linarith only [h0040, h0177, h0166, h0043, h0169, h0045, h0171, h0047])
    linarith only [step]
  have h0249 : 65 ≤ Y 1 := by
    linarith only [h0000, h0002, h0010, h0015, h0029, h0062, h0183, h0194, h0204, h0216]
  have h0250 : X 2 ≤ 168 := by
    linarith only [h0010, h0015, h0029, h0062, h0204, h0216]
  exact ⟨h0194, h0198, h0204, h0213, h0215, h0216, h0237, h0241, h0242, h0246, h0248, h0249, h0250⟩

private theorem cut_213111112r_08 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0029 : X 7 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0058 : 209 ≤ X 3)
    (h0062 : Y 7 ≤ 181)
    (h0183 : 17600 ≤ 120 * (X 1 - X 0) + 120 * (Y 1 - Y 0))
    (h0194 : 23300 ≤ 166 * (X 2 - X 1) + (-139 : ℝ) * (Y 2 - Y 1))
    (h0198 : 13600 ≤ 133 * (X 6 - X 1) + 140 * (Y 6 - Y 1))
    (h0204 : 22504 ≤ 121 * (X 3 - X 2) + 160 * (Y 3 - Y 2))
    (h0213 : 21630 ≤ 121 * (X 4 - X 3) + (-153 : ℝ) * (Y 4 - Y 3))
    (h0215 : 15808 ≤ (-154 : ℝ) * (X 6 - X 3) + 119 * (Y 6 - Y 3))
    (h0216 : 23977 ≤ 138 * (X 7 - X 3) + 161 * (Y 7 - Y 3))
    (h0237 : 17205 ≤ 122 * (X 10 - X 6) + 160 * (Y 10 - Y 6))
    (h0241 : 23681 ≤ (-170 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7))
    (h0242 : 26982 ≤ (-1 : ℝ) * (X 11 - X 7) + 237 * (Y 11 - Y 7))
    (h0246 : 18335 ≤ 184 * (X 10 - X 9) + (-40 : ℝ) * (Y 10 - Y 9))
    (h0248 : 23620 ≤ 169 * (X 11 - X 10) + 119 * (Y 11 - Y 10))
    : Y 2 ≤ 13 ∧ X 3 ≤ 234 ∧ 83 ≤ Y 3 ∧ X 6 ≤ 179 ∧ 104 ≤ Y 6 ∧ 292 ≤ X 7 ∧ 166 ≤ Y 7 ∧ X 9 ≤ 122 ∧ X 10 ≤ 207 ∧ 223 ≤ Y 10 ∧ 285 ≤ X 11 ∧ 280 ≤ Y 11 ∧ 46 < (Y 9 - Y 10) := by
  have h0251 : Y 2 ≤ 13 := by
    linarith only [h0048, h0015, h0029, h0062, h0204, h0216]
  have h0252 : X 3 ≤ 234 := by
    linarith only [h0017, h0018, h0029, h0062, h0213, h0216]
  have h0253 : 83 ≤ Y 3 := by
    linarith only [h0048, h0010, h0017, h0018, h0204, h0213]
  have h0254 : X 6 ≤ 179 := by
    linarith only [h0017, h0018, h0029, h0043, h0045, h0047, h0213, h0215, h0216, h0237, h0241, h0248]
  have h0255 : 104 ≤ Y 6 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0029, h0062, h0183, h0194, h0198, h0204, h0213, h0215, h0216]
  have h0256 : 292 ≤ X 7 := by
    linarith only [h0048, h0010, h0058, h0040, h0043, h0204, h0216, h0241]
  have h0257 : 166 ≤ Y 7 := by
    linarith only [h0048, h0010, h0058, h0029, h0204, h0216]
  have h0258 : X 9 ≤ 122 := by
    linarith only [h0048, h0010, h0058, h0029, h0039, h0045, h0047, h0204, h0216, h0241, h0246, h0248]
  have h0259 : X 10 ≤ 207 := by
    linarith only [h0048, h0010, h0058, h0029, h0045, h0047, h0204, h0216, h0241, h0248]
  have h0260 : 223 ≤ Y 10 := by
    linarith only [h0048, h0010, h0058, h0029, h0040, h0204, h0216, h0241]
  have h0261 : 285 ≤ X 11 := by
    linarith only [h0048, h0010, h0058, h0029, h0040, h0047, h0204, h0216, h0241, h0248]
  have h0262 : 280 ≤ Y 11 := by
    linarith only [h0048, h0010, h0058, h0029, h0040, h0204, h0216, h0241, h0242, h0248]
  have h0263 : 46 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 107) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0038]
    · linarith only [h0040, h0259, h0036, h0258]
    · linarith only [h0040, h0259, h0036, h0258]
    · norm_num
  exact ⟨h0251, h0252, h0253, h0254, h0255, h0256, h0257, h0258, h0259, h0260, h0261, h0262, h0263⟩

private theorem cut_213111112r_09 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0021 : X 5 ≤ 100)
    (h0024 : 100 ≤ X 6)
    (h0027 : Y 6 ≤ 200)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0064 : 119 ≤ Y 5)
    (h0182 : X 8 ≤ 72)
    (h0249 : 65 ≤ Y 1)
    (h0254 : X 6 ≤ 179)
    (h0258 : X 9 ≤ 122)
    (h0259 : X 10 ≤ 207)
    (h0260 : 223 ≤ Y 10)
    (h0261 : 285 ≤ X 11)
    (h0262 : 280 ≤ Y 11)
    (h0263 : 46 < (Y 9 - Y 10))
    : 269 ≤ Y 9 ∧ X 8 ≤ 63 ∧ Y 6 ≤ 194 ∧ 124 ≤ Y 5 ∧ 282 ≤ Y 11 ∧ 287 ≤ X 11 ∧ X 9 ≤ 120 := by
  have h0264 : 269 ≤ Y 9 := by
    linarith only [h0263, h0260]
  have h0265 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0182, h0036]
    · linarith only [h0034, h0035, h0264, h0039]
    · linarith only [h0034, h0035, h0264, h0039]
    · norm_num
  have h0266 : X 8 ≤ 63 := by
    linarith only [h0265, h0258]
  have h0267 : 46 < (Y 10 - Y 6) := by
    apply directed_gap (s := 20) (v := (X 10 - X 6)) (b := 107) (by simpa only [add_comm] using dp 6 10 (by decide : (6 : Fin 12) ≠ 10))
    · linarith only [h0027, h0260]
    · linarith only [h0024, h0254, h0040, h0259]
    · linarith only [h0024, h0254, h0040, h0259]
    · norm_num
  have h0268 : Y 6 ≤ 194 := by
    linarith only [h0267, h0043]
  have h0269 : 59 < (Y 5 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 5 - X 1)) (b := 100) (by simpa only [add_comm] using dp 1 5 (by decide : (1 : Fin 12) ≠ 5))
    · linarith only [h0007, h0064]
    · linarith only [h0004, h0005, h0020, h0021]
    · linarith only [h0004, h0005, h0020, h0021]
    · norm_num
  have h0270 : 124 ≤ Y 5 := by
    linarith only [h0269, h0249]
  have h0271 : 59 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 100) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0262]
    · linarith only [h0040, h0259, h0261, h0045]
    · linarith only [h0040, h0259, h0261, h0045]
    · norm_num
  have h0272 : 282 ≤ Y 11 := by
    linarith only [h0271, h0260]
  have h0273 : 87 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 77) (dp 10 11 (by decide))
    · linarith only [h0259, h0261]
    · linarith only [h0260, h0043, h0272, h0047]
    · linarith only [h0260, h0043, h0272, h0047]
    · norm_num
  have h0274 : 287 ≤ X 11 := by
    linarith only [h0273, h0040]
  have h0275 : 87 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 77) (dp 9 10 (by decide))
    · linarith only [h0258, h0040]
    · linarith only [h0264, h0039, h0260, h0043]
    · linarith only [h0264, h0039, h0260, h0043]
    · norm_num
  have h0276 : X 9 ≤ 120 := by
    linarith only [h0275, h0259]
  exact ⟨h0264, h0266, h0268, h0270, h0272, h0274, h0276⟩

private theorem cut_213111112r_10 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0029 : X 7 ≤ 300)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0062 : Y 7 ≤ 181)
    (h0256 : 292 ≤ X 7)
    (h0257 : 166 ≤ Y 7)
    (h0259 : X 10 ≤ 207)
    (h0260 : 223 ≤ Y 10)
    (h0264 : 269 ≤ Y 9)
    (h0266 : X 8 ≤ 63)
    (h0272 : 282 ≤ Y 11)
    (h0274 : 287 ≤ X 11)
    (h0276 : X 9 ≤ 120)
    : 225 ≤ Y 10 ∧ 284 ≤ Y 11 ∧ 289 ≤ X 11 ∧ 271 ≤ Y 9 ∧ X 9 ≤ 118 ∧ 59 < (X 9 - X 8) := by
  have h0277 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0266, h0036]
    · linarith only [h0034, h0035, h0264, h0039]
    · linarith only [h0034, h0035, h0264, h0039]
    · norm_num
  have h0278 : X 8 ≤ 61 := by
    linarith only [h0277, h0276]
  have h0279 : 59 < (Y 10 - Y 7) := by
    apply directed_gap (s := 20) (v := (X 10 - X 7)) (b := 100) (by simpa only [add_comm] using dp 7 10 (by decide : (7 : Fin 12) ≠ 10))
    · linarith only [h0062, h0260]
    · linarith only [h0256, h0029, h0040, h0259]
    · linarith only [h0256, h0029, h0040, h0259]
    · norm_num
  have h0280 : 225 ≤ Y 10 := by
    linarith only [h0279, h0257]
  have h0281 : 59 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 100) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0272]
    · linarith only [h0040, h0259, h0274, h0045]
    · linarith only [h0040, h0259, h0274, h0045]
    · norm_num
  have h0282 : 284 ≤ Y 11 := by
    linarith only [h0281, h0280]
  have h0283 : 89 < (X 11 - X 10) := by
    apply directed_gap (s := 20) (v := (Y 11 - Y 10)) (b := 75) (dp 10 11 (by decide))
    · linarith only [h0259, h0274]
    · linarith only [h0280, h0043, h0282, h0047]
    · linarith only [h0280, h0043, h0282, h0047]
    · norm_num
  have h0284 : 289 ≤ X 11 := by
    linarith only [h0283, h0040]
  have h0285 : 46 < (Y 9 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 9 - X 10)) (b := 107) (by simpa only [add_comm] using dp 10 9 (by decide : (10 : Fin 12) ≠ 9))
    · linarith only [h0043, h0264]
    · linarith only [h0040, h0259, h0036, h0276]
    · linarith only [h0040, h0259, h0036, h0276]
    · norm_num
  have h0286 : 271 ≤ Y 9 := by
    linarith only [h0285, h0280]
  have h0287 : 89 < (X 10 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 9)) (b := 75) (dp 9 10 (by decide))
    · linarith only [h0276, h0040]
    · linarith only [h0286, h0039, h0280, h0043]
    · linarith only [h0286, h0039, h0280, h0043]
    · norm_num
  have h0288 : X 9 ≤ 118 := by
    linarith only [h0287, h0259]
  have h0289 : 59 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 100) (dp 8 9 (by decide))
    · linarith only [h0278, h0036]
    · linarith only [h0034, h0035, h0286, h0039]
    · linarith only [h0034, h0035, h0286, h0039]
    · norm_num
  exact ⟨h0280, h0282, h0284, h0286, h0288, h0289⟩

private theorem cut_213111112r_11 (X Y : Fin 12 → ℝ)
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
    (h0024 : 100 ≤ X 6)
    (h0029 : X 7 ≤ 300)
    (h0032 : 0 ≤ X 8)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0058 : 209 ≤ X 3)
    (h0062 : Y 7 ≤ 181)
    (h0071 : Y 4 ≤ 28)
    (h0075 : 268 ≤ X 4)
    (h0249 : 65 ≤ Y 1)
    (h0250 : X 2 ≤ 168)
    (h0251 : Y 2 ≤ 13)
    (h0252 : X 3 ≤ 234)
    (h0253 : 83 ≤ Y 3)
    (h0254 : X 6 ≤ 179)
    (h0255 : 104 ≤ Y 6)
    (h0256 : 292 ≤ X 7)
    (h0257 : 166 ≤ Y 7)
    (h0259 : X 10 ≤ 207)
    (h0268 : Y 6 ≤ 194)
    (h0280 : 225 ≤ Y 10)
    (h0282 : 284 ≤ Y 11)
    (h0284 : 289 ≤ X 11)
    (h0286 : 271 ≤ Y 9)
    (h0288 : X 9 ≤ 118)
    (h0289 : 59 < (X 9 - X 8))
    : 18100 ≤ 120 * (X 1 - X 0) + 125 * (Y 1 - Y 0) ∧ 24200 ≤ 158 * (X 2 - X 1) + (-152 : ℝ) * (Y 2 - Y 1) ∧ 14116 ≤ 119 * (X 6 - X 1) + 133 * (Y 6 - Y 1) ∧ 24044 ≤ 125 * (X 3 - X 2) + 170 * (Y 3 - Y 2) ∧ 22194 ≤ 125 * (X 4 - X 3) + (-155 : ℝ) * (Y 4 - Y 3) ∧ 18064 ≤ (-164 : ℝ) * (X 6 - X 3) + 115 * (Y 6 - Y 3) ∧ 25346 ≤ 149 * (X 7 - X 3) + 164 * (Y 7 - Y 3) ∧ 20063 ≤ 128 * (X 10 - X 6) + 167 * (Y 10 - Y 6) ∧ 25356 ≤ (-185 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) ∧ 15538 ≤ 159 * (X 9 - X 8) + 71 * (Y 9 - Y 8) ∧ 24699 ≤ 189 * (X 10 - X 9) + (-106 : ℝ) * (Y 10 - Y 9) ∧ 25100 ≤ 182 * (X 11 - X 10) + 119 * (Y 11 - Y 10) := by
  have h0290 : X 8 ≤ 59 := by
    linarith only [h0289, h0288]
  have h0291 : 18100 ≤ 120 * (X 1 - X 0) + 125 * (Y 1 - Y 0) := by
    have step := scaled_secant (a := 20) (b := 100) (c := 25) (d := 100)
      (dp 0 1 (by decide))
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0249, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0249, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0249, h0007])
      (by linarith only [h0000, h0001, h0002, h0003, h0004, h0005, h0249, h0007])
    linarith only [step]
  have h0302 : 24200 ≤ 158 * (X 2 - X 1) + (-152 : ℝ) * (Y 2 - Y 1) := by
    have step := scaled_secant (a := 50) (b := 108) (c := (-100 : ℝ)) (d := (-52 : ℝ))
      (dp 1 2 (by decide))
      (by linarith only [h0004, h0005, h0249, h0007, h0048, h0250, h0010, h0251])
      (by linarith only [h0004, h0005, h0249, h0007, h0048, h0250, h0010, h0251])
      (by linarith only [h0004, h0005, h0249, h0007, h0048, h0250, h0010, h0251])
      (by linarith only [h0004, h0005, h0249, h0007, h0048, h0250, h0010, h0251])
    linarith only [step]
  have h0306 : 14116 ≤ 119 * (X 6 - X 1) + 133 * (Y 6 - Y 1) := by
    have step := scaled_secant (a := 0) (b := 119) (c := 4) (d := 129)
      (dp 1 6 (by decide))
      (by linarith only [h0004, h0005, h0249, h0007, h0024, h0254, h0255, h0268])
      (by linarith only [h0004, h0005, h0249, h0007, h0024, h0254, h0255, h0268])
      (by linarith only [h0004, h0005, h0249, h0007, h0024, h0254, h0255, h0268])
      (by linarith only [h0004, h0005, h0249, h0007, h0024, h0254, h0255, h0268])
    linarith only [step]
  have h0312 : 24044 ≤ 125 * (X 3 - X 2) + 170 * (Y 3 - Y 2) := by
    have step := scaled_secant (a := 41) (b := 84) (c := 70) (d := 100)
      (dp 2 3 (by decide))
      (by linarith only [h0048, h0250, h0010, h0251, h0058, h0252, h0253, h0015])
      (by linarith only [h0048, h0250, h0010, h0251, h0058, h0252, h0253, h0015])
      (by linarith only [h0048, h0250, h0010, h0251, h0058, h0252, h0253, h0015])
      (by linarith only [h0048, h0250, h0010, h0251, h0058, h0252, h0253, h0015])
    linarith only [step]
  have h0321 : 22194 ≤ 125 * (X 4 - X 3) + (-155 : ℝ) * (Y 4 - Y 3) := by
    have step := scaled_secant (a := 34) (b := 91) (c := (-100 : ℝ)) (d := (-55 : ℝ))
      (dp 3 4 (by decide))
      (by linarith only [h0058, h0252, h0253, h0015, h0075, h0017, h0018, h0071])
      (by linarith only [h0058, h0252, h0253, h0015, h0075, h0017, h0018, h0071])
      (by linarith only [h0058, h0252, h0253, h0015, h0075, h0017, h0018, h0071])
      (by linarith only [h0058, h0252, h0253, h0015, h0075, h0017, h0018, h0071])
    linarith only [step]
  have h0323 : 18064 ≤ (-164 : ℝ) * (X 6 - X 3) + 115 * (Y 6 - Y 3) := by
    have step := scaled_secant (a := (-134 : ℝ)) (b := (-30 : ℝ)) (c := 4) (d := 111)
      (dp 3 6 (by decide))
      (by linarith only [h0058, h0252, h0253, h0015, h0024, h0254, h0255, h0268])
      (by linarith only [h0058, h0252, h0253, h0015, h0024, h0254, h0255, h0268])
      (by linarith only [h0058, h0252, h0253, h0015, h0024, h0254, h0255, h0268])
      (by linarith only [h0058, h0252, h0253, h0015, h0024, h0254, h0255, h0268])
    linarith only [step]
  have h0324 : 25346 ≤ 149 * (X 7 - X 3) + 164 * (Y 7 - Y 3) := by
    have step := scaled_secant (a := 58) (b := 91) (c := 66) (d := 98)
      (dp 3 7 (by decide))
      (by linarith only [h0058, h0252, h0253, h0015, h0256, h0029, h0257, h0062])
      (by linarith only [h0058, h0252, h0253, h0015, h0256, h0029, h0257, h0062])
      (by linarith only [h0058, h0252, h0253, h0015, h0256, h0029, h0257, h0062])
      (by linarith only [h0058, h0252, h0253, h0015, h0256, h0029, h0257, h0062])
    linarith only [step]
  have h0345 : 20063 ≤ 128 * (X 10 - X 6) + 167 * (Y 10 - Y 6) := by
    have step := scaled_secant (a := 21) (b := 107) (c := 31) (d := 136)
      (dp 6 10 (by decide))
      (by linarith only [h0024, h0254, h0255, h0268, h0040, h0259, h0280, h0043])
      (by linarith only [h0024, h0254, h0255, h0268, h0040, h0259, h0280, h0043])
      (by linarith only [h0024, h0254, h0255, h0268, h0040, h0259, h0280, h0043])
      (by linarith only [h0024, h0254, h0255, h0268, h0040, h0259, h0280, h0043])
    linarith only [step]
  have h0349 : 25356 ≤ (-185 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7) := by
    have step := scaled_secant (a := (-100 : ℝ)) (b := (-85 : ℝ)) (c := 44) (d := 74)
      (dp 7 10 (by decide))
      (by linarith only [h0256, h0029, h0257, h0062, h0040, h0259, h0280, h0043])
      (by linarith only [h0256, h0029, h0257, h0062, h0040, h0259, h0280, h0043])
      (by linarith only [h0256, h0029, h0257, h0062, h0040, h0259, h0280, h0043])
      (by linarith only [h0256, h0029, h0257, h0062, h0040, h0259, h0280, h0043])
    linarith only [step]
  have h0351 : 15538 ≤ 159 * (X 9 - X 8) + 71 * (Y 9 - Y 8) := by
    have step := scaled_secant (a := 41) (b := 118) (c := (-29 : ℝ)) (d := 100)
      (dp 8 9 (by decide))
      (by linarith only [h0032, h0290, h0034, h0035, h0036, h0288, h0286, h0039])
      (by linarith only [h0032, h0290, h0034, h0035, h0036, h0288, h0286, h0039])
      (by linarith only [h0032, h0290, h0034, h0035, h0036, h0288, h0286, h0039])
      (by linarith only [h0032, h0290, h0034, h0035, h0036, h0288, h0286, h0039])
    linarith only [step]
  have h0354 : 24699 ≤ 189 * (X 10 - X 9) + (-106 : ℝ) * (Y 10 - Y 9) := by
    have step := scaled_secant (a := 82) (b := 107) (c := (-75 : ℝ)) (d := (-31 : ℝ))
      (dp 9 10 (by decide))
      (by linarith only [h0036, h0288, h0286, h0039, h0040, h0259, h0280, h0043])
      (by linarith only [h0036, h0288, h0286, h0039, h0040, h0259, h0280, h0043])
      (by linarith only [h0036, h0288, h0286, h0039, h0040, h0259, h0280, h0043])
      (by linarith only [h0036, h0288, h0286, h0039, h0040, h0259, h0280, h0043])
    linarith only [step]
  have h0356 : 25100 ≤ 182 * (X 11 - X 10) + 119 * (Y 11 - Y 10) := by
    have step := scaled_secant (a := 82) (b := 100) (c := 44) (d := 75)
      (dp 10 11 (by decide))
      (by linarith only [h0040, h0259, h0280, h0043, h0284, h0045, h0282, h0047])
      (by linarith only [h0040, h0259, h0280, h0043, h0284, h0045, h0282, h0047])
      (by linarith only [h0040, h0259, h0280, h0043, h0284, h0045, h0282, h0047])
      (by linarith only [h0040, h0259, h0280, h0043, h0284, h0045, h0282, h0047])
    linarith only [step]
  exact ⟨h0291, h0302, h0306, h0312, h0321, h0323, h0324, h0345, h0349, h0351, h0354, h0356⟩

private theorem cut_213111112r_12 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0002 : 0 ≤ Y 0)
    (h0010 : 0 ≤ Y 2)
    (h0015 : Y 3 ≤ 100)
    (h0017 : X 4 ≤ 300)
    (h0018 : 0 ≤ Y 4)
    (h0021 : X 5 ≤ 100)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0029 : X 7 ≤ 300)
    (h0032 : 0 ≤ X 8)
    (h0034 : 200 ≤ Y 8)
    (h0035 : Y 8 ≤ 300)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0045 : X 11 ≤ 300)
    (h0047 : Y 11 ≤ 300)
    (h0048 : 150 ≤ X 2)
    (h0058 : 209 ≤ X 3)
    (h0062 : Y 7 ≤ 181)
    (h0268 : Y 6 ≤ 194)
    (h0270 : 124 ≤ Y 5)
    (h0291 : 18100 ≤ 120 * (X 1 - X 0) + 125 * (Y 1 - Y 0))
    (h0302 : 24200 ≤ 158 * (X 2 - X 1) + (-152 : ℝ) * (Y 2 - Y 1))
    (h0306 : 14116 ≤ 119 * (X 6 - X 1) + 133 * (Y 6 - Y 1))
    (h0312 : 24044 ≤ 125 * (X 3 - X 2) + 170 * (Y 3 - Y 2))
    (h0321 : 22194 ≤ 125 * (X 4 - X 3) + (-155 : ℝ) * (Y 4 - Y 3))
    (h0323 : 18064 ≤ (-164 : ℝ) * (X 6 - X 3) + 115 * (Y 6 - Y 3))
    (h0324 : 25346 ≤ 149 * (X 7 - X 3) + 164 * (Y 7 - Y 3))
    (h0345 : 20063 ≤ 128 * (X 10 - X 6) + 167 * (Y 10 - Y 6))
    (h0349 : 25356 ≤ (-185 : ℝ) * (X 10 - X 7) + 118 * (Y 10 - Y 7))
    (h0351 : 15538 ≤ 159 * (X 9 - X 8) + 71 * (Y 9 - Y 8))
    (h0354 : 24699 ≤ 189 * (X 10 - X 9) + (-106 : ℝ) * (Y 10 - Y 9))
    (h0356 : 25100 ≤ 182 * (X 11 - X 10) + 119 * (Y 11 - Y 10))
    : 70 ≤ Y 1 ∧ X 2 ≤ 163 ∧ Y 2 ≤ 10 ∧ X 6 ≤ 164 ∧ 118 ≤ Y 6 ∧ X 8 ≤ 58 ∧ X 9 ≤ 111 ∧ 281 ≤ Y 9 ∧ X 10 ≤ 205 ∧ 228 ≤ Y 10 ∧ Y 8 ≤ 265 ∧ 82 < (X 6 - X 5) := by
  have h0357 : 70 ≤ Y 1 := by
    linarith only [h0000, h0002, h0010, h0015, h0029, h0062, h0291, h0302, h0312, h0324]
  have h0358 : X 2 ≤ 163 := by
    linarith only [h0010, h0015, h0029, h0062, h0312, h0324]
  have h0359 : Y 2 ≤ 10 := by
    linarith only [h0048, h0015, h0029, h0062, h0312, h0324]
  have h0362 : X 6 ≤ 164 := by
    linarith only [h0017, h0018, h0029, h0043, h0045, h0047, h0321, h0323, h0324, h0345, h0349, h0356]
  have h0363 : 118 ≤ Y 6 := by
    linarith only [h0000, h0002, h0010, h0017, h0018, h0029, h0062, h0291, h0302, h0306, h0312, h0321, h0323, h0324]
  have h0366 : X 8 ≤ 58 := by
    linarith only [h0048, h0010, h0058, h0029, h0034, h0039, h0045, h0047, h0312, h0324, h0349, h0351, h0354, h0356]
  have h0367 : X 9 ≤ 111 := by
    linarith only [h0048, h0010, h0058, h0029, h0039, h0045, h0047, h0312, h0324, h0349, h0354, h0356]
  have h0368 : 281 ≤ Y 9 := by
    linarith only [h0048, h0010, h0058, h0029, h0036, h0045, h0047, h0312, h0324, h0349, h0354, h0356]
  have h0369 : X 10 ≤ 205 := by
    linarith only [h0048, h0010, h0058, h0029, h0045, h0047, h0312, h0324, h0349, h0356]
  have h0370 : 228 ≤ Y 10 := by
    linarith only [h0048, h0010, h0058, h0029, h0040, h0312, h0324, h0349]
  have h0373 : 35 < (Y 9 - Y 8) := by
    apply directed_gap (s := 20) (v := (X 9 - X 8)) (b := 111) (by simpa only [add_comm] using dp 8 9 (by decide : (8 : Fin 12) ≠ 9))
    · linarith only [h0035, h0368]
    · linarith only [h0032, h0366, h0036, h0367]
    · linarith only [h0032, h0366, h0036, h0367]
    · norm_num
  have h0374 : Y 8 ≤ 265 := by
    linarith only [h0373, h0039]
  have h0375 : 82 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 82) (dp 5 6 (by decide))
    · linarith only [h0021, h0024]
    · linarith only [h0270, h0023, h0363, h0268]
    · linarith only [h0270, h0023, h0363, h0268]
    · norm_num
  exact ⟨h0357, h0358, h0359, h0362, h0363, h0366, h0367, h0368, h0369, h0370, h0374, h0375⟩

private theorem cut_213111112r_13 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0023 : Y 5 ≤ 200)
    (h0024 : 100 ≤ X 6)
    (h0032 : 0 ≤ X 8)
    (h0034 : 200 ≤ Y 8)
    (h0036 : 100 ≤ X 9)
    (h0039 : Y 9 ≤ 300)
    (h0268 : Y 6 ≤ 194)
    (h0270 : 124 ≤ Y 5)
    (h0357 : 70 ≤ Y 1)
    (h0362 : X 6 ≤ 164)
    (h0363 : 118 ≤ Y 6)
    (h0366 : X 8 ≤ 58)
    (h0367 : X 9 ≤ 111)
    (h0368 : 281 ≤ Y 9)
    (h0374 : Y 8 ≤ 265)
    (h0375 : 82 < (X 6 - X 5))
    : X 8 ≤ 42 ∧ Y 5 ≤ 173 ∧ 216 ≤ Y 8 ∧ X 5 ≤ 46 := by
  have h0376 : X 5 ≤ 82 := by
    linarith only [h0375, h0362]
  have h0377 : 82 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 82) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0023, h0034]
    · linarith only [h0020, h0376, h0032, h0366]
    · linarith only [h0020, h0376, h0032, h0366]
    · norm_num
  have h0378 : Y 5 ≤ 183 := by
    linarith only [h0377, h0374]
  have h0379 : 206 ≤ Y 8 := by
    linarith only [h0377, h0270]
  have h0380 : 69 < (X 9 - X 8) := by
    apply directed_gap (s := 20) (v := (Y 9 - Y 8)) (b := 94) (dp 8 9 (by decide))
    · linarith only [h0366, h0036]
    · linarith only [h0379, h0374, h0368, h0039]
    · linarith only [h0379, h0374, h0368, h0039]
    · norm_num
  have h0381 : X 8 ≤ 42 := by
    linarith only [h0380, h0367]
  have h0382 : 93 < (X 6 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 5)) (b := 70) (dp 5 6 (by decide))
    · linarith only [h0376, h0024]
    · linarith only [h0270, h0378, h0363, h0268]
    · linarith only [h0270, h0378, h0363, h0268]
    · norm_num
  have h0383 : X 5 ≤ 71 := by
    linarith only [h0382, h0362]
  have h0384 : 92 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 71) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0378, h0379]
    · linarith only [h0020, h0383, h0032, h0381]
    · linarith only [h0020, h0383, h0032, h0381]
    · norm_num
  have h0385 : Y 5 ≤ 173 := by
    linarith only [h0384, h0374]
  have h0386 : 216 ≤ Y 8 := by
    linarith only [h0384, h0270]
  have h0387 : 54 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 103) (dp 5 1 (by decide))
    · linarith only [h0383, h0004]
    · linarith only [h0270, h0385, h0357, h0007]
    · linarith only [h0270, h0385, h0357, h0007]
    · norm_num
  have h0388 : X 5 ≤ 46 := by
    linarith only [h0387, h0005]
  exact ⟨h0381, h0385, h0386, h0388⟩

private theorem cut_213111112r_14 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0004 : 60 ≤ X 1)
    (h0005 : X 1 ≤ 100)
    (h0007 : Y 1 ≤ 100)
    (h0020 : 0 ≤ X 5)
    (h0024 : 100 ≤ X 6)
    (h0032 : 0 ≤ X 8)
    (h0040 : 200 ≤ X 10)
    (h0043 : Y 10 ≤ 240)
    (h0268 : Y 6 ≤ 194)
    (h0270 : 124 ≤ Y 5)
    (h0357 : 70 ≤ Y 1)
    (h0362 : X 6 ≤ 164)
    (h0363 : 118 ≤ Y 6)
    (h0369 : X 10 ≤ 205)
    (h0370 : 228 ≤ Y 10)
    (h0374 : Y 8 ≤ 265)
    (h0381 : X 8 ≤ 42)
    (h0385 : Y 5 ≤ 173)
    (h0386 : 216 ≤ Y 8)
    (h0388 : X 5 ≤ 46)
    : Y 5 ≤ 158 ∧ X 5 ≤ 24 ∧ 76 ≤ X 1 ∧ Y 1 ≤ 95 ∧ 169 ≤ Y 6 ∧ 92 < (X 10 - X 6) := by
  have h0389 : 107 < (Y 8 - Y 5) := by
    apply directed_gap (s := 20) (v := (X 8 - X 5)) (b := 46) (by simpa only [add_comm] using dp 5 8 (by decide : (5 : Fin 12) ≠ 8))
    · linarith only [h0385, h0386]
    · linarith only [h0020, h0388, h0032, h0381]
    · linarith only [h0020, h0388, h0032, h0381]
    · norm_num
  have h0390 : Y 5 ≤ 158 := by
    linarith only [h0389, h0374]
  have h0392 : 76 < (X 1 - X 5) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 5)) (b := 88) (dp 5 1 (by decide))
    · linarith only [h0388, h0004]
    · linarith only [h0270, h0390, h0357, h0007]
    · linarith only [h0270, h0390, h0357, h0007]
    · norm_num
  have h0393 : X 5 ≤ 24 := by
    linarith only [h0392, h0005]
  have h0394 : 76 ≤ X 1 := by
    linarith only [h0392, h0020]
  have h0395 : 76 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 88) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0363]
    · linarith only [h0394, h0005, h0024, h0362]
    · linarith only [h0394, h0005, h0024, h0362]
    · norm_num
  have h0396 : 146 ≤ Y 6 := by
    linarith only [h0395, h0357]
  have h0397 : 69 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 94) (dp 6 10 (by decide))
    · linarith only [h0362, h0040]
    · linarith only [h0396, h0268, h0370, h0043]
    · linarith only [h0396, h0268, h0370, h0043]
    · norm_num
  have h0398 : X 6 ≤ 136 := by
    linarith only [h0397, h0369]
  have h0399 : 99 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 60) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0007, h0396]
    · linarith only [h0394, h0005, h0024, h0398]
    · linarith only [h0394, h0005, h0024, h0398]
    · norm_num
  have h0400 : Y 1 ≤ 95 := by
    linarith only [h0399, h0268]
  have h0401 : 169 ≤ Y 6 := by
    linarith only [h0399, h0357]
  have h0404 : 92 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 71) (dp 6 10 (by decide))
    · linarith only [h0398, h0040]
    · linarith only [h0401, h0268, h0370, h0043]
    · linarith only [h0401, h0268, h0370, h0043]
    · norm_num
  exact ⟨h0390, h0393, h0394, h0400, h0401, h0404⟩

private theorem cut_213111112r_15 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0000 : 0 ≤ X 0)
    (h0001 : X 0 ≤ 40)
    (h0002 : 0 ≤ Y 0)
    (h0003 : Y 0 ≤ 40)
    (h0005 : X 1 ≤ 100)
    (h0010 : 0 ≤ Y 2)
    (h0020 : 0 ≤ X 5)
    (h0024 : 100 ≤ X 6)
    (h0048 : 150 ≤ X 2)
    (h0268 : Y 6 ≤ 194)
    (h0270 : 124 ≤ Y 5)
    (h0357 : 70 ≤ Y 1)
    (h0358 : X 2 ≤ 163)
    (h0359 : Y 2 ≤ 10)
    (h0369 : X 10 ≤ 205)
    (h0390 : Y 5 ≤ 158)
    (h0393 : X 5 ≤ 24)
    (h0394 : 76 ≤ X 1)
    (h0400 : Y 1 ≤ 95)
    (h0401 : 169 ≤ Y 6)
    (h0404 : 92 < (X 10 - X 6))
    : False := by
  have h0405 : X 6 ≤ 113 := by
    linarith only [h0404, h0369]
  have h0406 : 110 < (Y 6 - Y 1) := by
    apply directed_gap (s := 20) (v := (X 6 - X 1)) (b := 37) (by simpa only [add_comm] using dp 1 6 (by decide : (1 : Fin 12) ≠ 6))
    · linarith only [h0400, h0401]
    · linarith only [h0394, h0005, h0024, h0405]
    · linarith only [h0394, h0005, h0024, h0405]
    · norm_num
  have h0407 : Y 1 ≤ 84 := by
    linarith only [h0406, h0268]
  have h0409 : 80 < (X 1 - X 0) := by
    apply directed_gap (s := 20) (v := (Y 1 - Y 0)) (b := 84) (dp 0 1 (by decide))
    · linarith only [h0001, h0394]
    · linarith only [h0002, h0003, h0357, h0407]
    · linarith only [h0002, h0003, h0357, h0407]
    · norm_num
  have h0410 : X 0 ≤ 20 := by
    linarith only [h0409, h0005]
  have h0411 : 80 ≤ X 1 := by
    linarith only [h0409, h0000]
  have h0412 : 80 < (X 2 - X 1) := by
    apply directed_gap (s := 20) (v := (Y 2 - Y 1)) (b := 84) (dp 1 2 (by decide))
    · linarith only [h0005, h0048]
    · linarith only [h0357, h0407, h0010, h0359]
    · linarith only [h0357, h0407, h0010, h0359]
    · norm_num
  have h0413 : X 1 ≤ 83 := by
    linarith only [h0412, h0358]
  have h0415 : 81 < (Y 1 - Y 0) := by
    apply directed_gap (s := 20) (v := (X 1 - X 0)) (b := 83) (by simpa only [add_comm] using dp 0 1 (by decide : (0 : Fin 12) ≠ 1))
    · linarith only [h0003, h0357]
    · linarith only [h0000, h0410, h0411, h0413]
    · linarith only [h0000, h0410, h0411, h0413]
    · norm_num
  have h0417 : 81 ≤ Y 1 := by
    linarith only [h0415, h0002]
  have h0418 : False := by
    apply box_conflict (a := 83) (b := 77) (dp 1 5 (by decide))
    · linarith only [h0411, h0413, h0417, h0407, h0020, h0393, h0270, h0390]
    · linarith only [h0411, h0413, h0417, h0407, h0020, h0393, h0270, h0390]
    · linarith only [h0411, h0413, h0417, h0407, h0020, h0393, h0270, h0390]
    · linarith only [h0411, h0413, h0417, h0407, h0020, h0393, h0270, h0390]
    · norm_num
  exact h0418

private theorem case_213111112r (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_213111112r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0028 h0029 h0030 h0031 h0037
      h0038 h0039 h0040 h0041 h0042 h0043 h0048
  obtain ⟨h0062, h0064, h0066, h0068, h0069, h0071, h0073, h0074⟩ :=
    cut_213111112r_02 X Y dp
      h0004 h0005 h0006 h0007 h0013 h0015 h0016 h0017 h0018 h0019 h0020 h0021
      h0022 h0029 h0038 h0039 h0040 h0041 h0042 h0043 h0051 h0053 h0055 h0058
      h0060 h0061
  obtain ⟨h0075, h0077, h0079, h0081, h0083, h0105, h0114, h0116, h0117⟩ :=
    cut_213111112r_03 X Y dp
      h0010 h0013 h0015 h0017 h0018 h0024 h0025 h0026 h0027 h0029 h0038 h0039
      h0040 h0042 h0043 h0044 h0045 h0046 h0047 h0048 h0050 h0051 h0057 h0058
      h0062 h0066 h0068 h0069 h0071 h0073 h0074
  obtain ⟨h0142, h0143, h0149, h0150, h0151, h0152, h0153, h0154, h0155, h0156, h0157⟩ :=
    cut_213111112r_04 X Y dp
      h0010 h0017 h0018 h0024 h0025 h0026 h0027 h0029 h0036 h0038 h0039 h0040
      h0043 h0045 h0047 h0048 h0062 h0066 h0068 h0069 h0077 h0079 h0081 h0083
      h0105 h0114 h0116 h0117
  obtain ⟨h0162, h0164, h0166, h0168, h0169, h0170⟩ :=
    cut_213111112r_05 X Y dp
      h0010 h0017 h0018 h0029 h0033 h0034 h0035 h0036 h0038 h0039 h0040 h0043
      h0045 h0047 h0048 h0062 h0081 h0105 h0114 h0117 h0142 h0143 h0149 h0155
      h0156 h0157
  obtain ⟨h0171, h0177, h0178, h0180, h0182, h0183⟩ :=
    cut_213111112r_06 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0006 h0007 h0029 h0034 h0035 h0036
      h0038 h0039 h0040 h0043 h0062 h0155 h0156 h0162 h0164 h0166 h0168 h0170
  obtain ⟨h0194, h0198, h0204, h0213, h0215, h0216, h0237, h0241, h0242, h0246, h0248, h0249, h0250⟩ :=
    cut_213111112r_07 X Y dp
      h0000 h0002 h0004 h0005 h0006 h0007 h0010 h0015 h0017 h0018 h0024 h0026
      h0027 h0029 h0036 h0038 h0039 h0040 h0043 h0045 h0047 h0048 h0058 h0062
      h0071 h0075 h0150 h0151 h0152 h0153 h0154 h0156 h0166 h0169 h0171 h0177
      h0178 h0180 h0183
  obtain ⟨h0251, h0252, h0253, h0254, h0255, h0256, h0257, h0258, h0259, h0260, h0261, h0262, h0263⟩ :=
    cut_213111112r_08 X Y dp
      h0000 h0002 h0010 h0015 h0017 h0018 h0029 h0036 h0038 h0039 h0040 h0043
      h0045 h0047 h0048 h0058 h0062 h0183 h0194 h0198 h0204 h0213 h0215 h0216
      h0237 h0241 h0242 h0246 h0248
  obtain ⟨h0264, h0266, h0268, h0270, h0272, h0274, h0276⟩ :=
    cut_213111112r_09 X Y dp
      h0004 h0005 h0007 h0020 h0021 h0024 h0027 h0034 h0035 h0036 h0039 h0040
      h0043 h0045 h0047 h0064 h0182 h0249 h0254 h0258 h0259 h0260 h0261 h0262
      h0263
  obtain ⟨h0280, h0282, h0284, h0286, h0288, h0289⟩ :=
    cut_213111112r_10 X Y dp
      h0029 h0034 h0035 h0036 h0039 h0040 h0043 h0045 h0047 h0062 h0256 h0257
      h0259 h0260 h0264 h0266 h0272 h0274 h0276
  obtain ⟨h0291, h0302, h0306, h0312, h0321, h0323, h0324, h0345, h0349, h0351, h0354, h0356⟩ :=
    cut_213111112r_11 X Y dp
      h0000 h0001 h0002 h0003 h0004 h0005 h0007 h0010 h0015 h0017 h0018 h0024
      h0029 h0032 h0034 h0035 h0036 h0039 h0040 h0043 h0045 h0047 h0048 h0058
      h0062 h0071 h0075 h0249 h0250 h0251 h0252 h0253 h0254 h0255 h0256 h0257
      h0259 h0268 h0280 h0282 h0284 h0286 h0288 h0289
  obtain ⟨h0357, h0358, h0359, h0362, h0363, h0366, h0367, h0368, h0369, h0370, h0374, h0375⟩ :=
    cut_213111112r_12 X Y dp
      h0000 h0002 h0010 h0015 h0017 h0018 h0021 h0023 h0024 h0029 h0032 h0034
      h0035 h0036 h0039 h0040 h0043 h0045 h0047 h0048 h0058 h0062 h0268 h0270
      h0291 h0302 h0306 h0312 h0321 h0323 h0324 h0345 h0349 h0351 h0354 h0356
  obtain ⟨h0381, h0385, h0386, h0388⟩ :=
    cut_213111112r_13 X Y dp
      h0004 h0005 h0007 h0020 h0023 h0024 h0032 h0034 h0036 h0039 h0268 h0270
      h0357 h0362 h0363 h0366 h0367 h0368 h0374 h0375
  obtain ⟨h0390, h0393, h0394, h0400, h0401, h0404⟩ :=
    cut_213111112r_14 X Y dp
      h0004 h0005 h0007 h0020 h0024 h0032 h0040 h0043 h0268 h0270 h0357 h0362
      h0363 h0369 h0370 h0374 h0381 h0385 h0386 h0388
  have h0418 :=
    cut_213111112r_15 X Y dp
      h0000 h0001 h0002 h0003 h0005 h0010 h0020 h0024 h0048 h0268 h0270 h0357
      h0358 h0359 h0369 h0390 h0393 h0394 h0400 h0401 h0404
  exact h0418

/-- Closed corner boxes for `213 / 111 / 112` force a six-point strip. -/
theorem grid_pattern_213111112 (x y : Fin 12 → ℝ)
    (fit : Fits ![2, 1, 3, 1, 1, 1, 1, 1, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · rcases le_total (x 6) (((15 : ℝ) / 2) : ℝ) with h1 | h1
    · exact (case_213111112ll x y fit sep h0 h1).elim
    · exact (case_213111112lr x y fit sep h1).elim
  · exact (case_213111112r x y fit sep h0).elim

private theorem cut_312111302l_01 (X Y : Fin 12 → ℝ)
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
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : X 2 ≤ 150)
    : 157 ≤ Y 6 ∧ 141 ≤ X 6 ∧ 81 < (X 10 - X 6) ∧ X 6 ≤ 159 := by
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
  have h0059 : 81 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 83) (dp 9 6 (by decide))
    · linarith only [h0037, h0024]
    · linarith only [h0038, h0039, h0058, h0027]
    · linarith only [h0038, h0039, h0058, h0027]
    · norm_num
  have h0060 : 141 ≤ X 6 := by
    linarith only [h0059, h0036]
  have h0061 : 81 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 83) (dp 6 10 (by decide))
    · linarith only [h0025, h0040]
    · linarith only [h0058, h0027, h0042, h0043]
    · linarith only [h0058, h0027, h0042, h0043]
    · norm_num
  have h0062 : X 6 ≤ 159 := by
    linarith only [h0061, h0041]
  exact ⟨h0058, h0060, h0061, h0062⟩

private theorem cut_312111302l_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0027 : Y 6 ≤ 200)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 260 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0058 : 157 ≤ Y 6)
    (h0060 : 141 ≤ X 6)
    (h0061 : 81 < (X 10 - X 6))
    (h0062 : X 6 ≤ 159)
    : False := by
  have h0063 : 222 ≤ X 10 := by
    linarith only [h0061, h0060]
  have h0064 : 86 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 78) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0046]
    · linarith only [h0063, h0041, h0044, h0045]
    · linarith only [h0063, h0041, h0044, h0045]
    · norm_num
  have h0065 : Y 10 ≤ 214 := by
    linarith only [h0064, h0047]
  have h0067 : False := by
    apply box_conflict (a := 99) (b := 57) (dp 6 10 (by decide))
    · linarith only [h0060, h0062, h0058, h0027, h0063, h0041, h0042, h0065]
    · linarith only [h0060, h0062, h0058, h0027, h0063, h0041, h0042, h0065]
    · linarith only [h0060, h0062, h0058, h0027, h0063, h0041, h0042, h0065]
    · linarith only [h0060, h0062, h0058, h0027, h0063, h0041, h0042, h0065]
    · norm_num
  exact h0067

private theorem case_312111302l (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_312111302l_01 X Y dp
      h0004 h0005 h0006 h0007 h0008 h0010 h0011 h0024 h0025 h0026 h0027 h0036
      h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0048
  have h0067 :=
    cut_312111302l_02 X Y dp
      h0027 h0041 h0042 h0043 h0044 h0045 h0046 h0047 h0058 h0060 h0061 h0062
  exact h0067

private theorem cut_312111302r_01 (X Y : Fin 12 → ℝ)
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
    (h0027 : Y 6 ≤ 200)
    (h0036 : 60 ≤ X 9)
    (h0037 : X 9 ≤ 100)
    (h0038 : 200 ≤ Y 9)
    (h0039 : Y 9 ≤ 240)
    (h0040 : 200 ≤ X 10)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0048 : 150 ≤ X 2)
    : 157 ≤ Y 6 ∧ 141 ≤ X 6 ∧ 81 < (X 10 - X 6) ∧ X 6 ≤ 159 := by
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
  have h0059 : 81 < (X 6 - X 9) := by
    apply directed_gap (s := 20) (v := (Y 6 - Y 9)) (b := 83) (dp 9 6 (by decide))
    · linarith only [h0037, h0024]
    · linarith only [h0038, h0039, h0058, h0027]
    · linarith only [h0038, h0039, h0058, h0027]
    · norm_num
  have h0060 : 141 ≤ X 6 := by
    linarith only [h0059, h0036]
  have h0061 : 81 < (X 10 - X 6) := by
    apply directed_gap (s := 20) (v := (Y 10 - Y 6)) (b := 83) (dp 6 10 (by decide))
    · linarith only [h0025, h0040]
    · linarith only [h0058, h0027, h0042, h0043]
    · linarith only [h0058, h0027, h0042, h0043]
    · norm_num
  have h0062 : X 6 ≤ 159 := by
    linarith only [h0061, h0041]
  exact ⟨h0058, h0060, h0061, h0062⟩

private theorem cut_312111302r_02 (X Y : Fin 12 → ℝ)
    (dp : SeparatedAt 20 X Y)
    (h0027 : Y 6 ≤ 200)
    (h0041 : X 10 ≤ 240)
    (h0042 : 200 ≤ Y 10)
    (h0043 : Y 10 ≤ 240)
    (h0044 : 260 ≤ X 11)
    (h0045 : X 11 ≤ 300)
    (h0046 : 260 ≤ Y 11)
    (h0047 : Y 11 ≤ 300)
    (h0058 : 157 ≤ Y 6)
    (h0060 : 141 ≤ X 6)
    (h0061 : 81 < (X 10 - X 6))
    (h0062 : X 6 ≤ 159)
    : False := by
  have h0063 : 222 ≤ X 10 := by
    linarith only [h0061, h0060]
  have h0064 : 86 < (Y 11 - Y 10) := by
    apply directed_gap (s := 20) (v := (X 11 - X 10)) (b := 78) (by simpa only [add_comm] using dp 10 11 (by decide : (10 : Fin 12) ≠ 11))
    · linarith only [h0043, h0046]
    · linarith only [h0063, h0041, h0044, h0045]
    · linarith only [h0063, h0041, h0044, h0045]
    · norm_num
  have h0065 : Y 10 ≤ 214 := by
    linarith only [h0064, h0047]
  have h0067 : False := by
    apply box_conflict (a := 99) (b := 57) (dp 6 10 (by decide))
    · linarith only [h0060, h0062, h0058, h0027, h0063, h0041, h0042, h0065]
    · linarith only [h0060, h0062, h0058, h0027, h0063, h0041, h0042, h0065]
    · linarith only [h0060, h0062, h0058, h0027, h0063, h0041, h0042, h0065]
    · linarith only [h0060, h0062, h0058, h0027, h0063, h0041, h0042, h0065]
    · norm_num
  exact h0067

private theorem case_312111302r (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y)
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
    cut_312111302r_01 X Y dp
      h0009 h0010 h0011 h0012 h0013 h0014 h0015 h0024 h0025 h0026 h0027 h0036
      h0037 h0038 h0039 h0040 h0041 h0042 h0043 h0048
  have h0067 :=
    cut_312111302r_02 X Y dp
      h0027 h0041 h0042 h0043 h0044 h0045 h0046 h0047 h0058 h0060 h0061 h0062
  exact h0067

/-- Closed corner boxes for `312 / 111 / 302` force a six-point strip. -/
theorem grid_pattern_312111302 (x y : Fin 12 → ℝ)
    (fit : Fits ![3, 1, 2, 1, 1, 1, 3, 0, 2] x y) (sep : SeparatedAt 1 x y) : HasSixInStrip x ∨ HasSixInStrip y := by
  rcases le_total (x 2) (((15 : ℝ) / 2) : ℝ) with h0 | h0
  · exact (case_312111302l x y fit sep h0).elim
  · exact (case_312111302r x y fit sep h0).elim

def gridPatterns01 : List Pattern := [
  ![1, 2, 2, 1, 0, 1, 3, 3, 1],
  ![1, 2, 2, 1, 1, 1, 2, 0, 2],
  ![1, 2, 2, 2, 0, 0, 2, 1, 3],
  ![1, 2, 2, 2, 1, 0, 1, 1, 2],
  ![1, 2, 2, 3, 1, 0, 3, 0, 3],
  ![1, 3, 3, 2, 0, 0, 2, 1, 2],
  ![1, 3, 3, 2, 0, 1, 2, 1, 1],
  ![2, 1, 2, 1, 0, 1, 1, 2, 2],
  ![2, 1, 2, 1, 0, 1, 2, 1, 3],
  ![2, 1, 2, 1, 0, 1, 2, 2, 1],
  ![2, 1, 2, 1, 0, 1, 3, 1, 2],
  ![2, 1, 3, 0, 1, 3, 3, 1, 1],
  ![2, 1, 3, 1, 0, 3, 2, 1, 1],
  ![2, 1, 3, 1, 1, 1, 1, 1, 2],
  ![3, 1, 2, 1, 1, 1, 3, 0, 2]
]

theorem gridPatterns01_forces_strip {p : Pattern} (hp : p ∈ gridPatterns01)
    (x y : Fin 12 → ℝ) (fit : Fits p x y) (sep : SeparatedAt 1 x y) :
    HasSixInStrip x ∨ HasSixInStrip y := by
  simp only [gridPatterns01, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid_pattern_122101331 x y fit sep
  · exact grid_pattern_122111202 x y fit sep
  · exact grid_pattern_122200213 x y fit sep
  · exact grid_pattern_122210112 x y fit sep
  · exact grid_pattern_122310303 x y fit sep
  · exact grid_pattern_133200212 x y fit sep
  · exact grid_pattern_133201211 x y fit sep
  · exact grid_pattern_212101122 x y fit sep
  · exact grid_pattern_212101213 x y fit sep
  · exact grid_pattern_212101221 x y fit sep
  · exact grid_pattern_212101312 x y fit sep
  · exact grid_pattern_213013311 x y fit sep
  · exact grid_pattern_213103211 x y fit sep
  · exact grid_pattern_213111112 x y fit sep
  · exact grid_pattern_312111302 x y fit sep

end PackingResearch.Twelve.BottomGrid

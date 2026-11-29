import PackingResearch.TwelveFiveHandBottomGeometry

namespace PackingResearch.Twelve.BottomGrid

def sevenB2 : Pattern := ![1, 1, 2, 3, 1, 1, 1, 3, 1]
def sevenB3 : Pattern := ![1, 1, 3, 2, 1, 1, 1, 3, 1]

-- Reduce only the discrete box calculation, before doing real arithmetic.
private theorem in_box {p : Pattern} {x y : Fin 12 → ℝ} (fit : Fits p x y)
    (i : Fin 12) (a b c d : ℕ) (h : pointBox p i = ⟨a,b,c,d⟩) :
    (a : ℝ) ≤ x i ∧ x i ≤ b ∧ (c : ℝ) ≤ y i ∧ y i ≤ d := by
  have hi := fit i
  rwa [h] at hi

local macro "box_at" fit:ident i:num a:num b:num c:num d:num : tactic => `(tactic|
  (have hb := in_box $fit $i $a $b $c $d (by decide)
   norm_num at hb
   obtain ⟨_, _, _, _⟩ := hb))

-- Recover a directed gap. The alternative sign test also handles pairs
-- for which the boxes overlap in the axis under consideration.
private theorem gap {u v a b : ℝ} (distance : 34 ≤ u^2 + v^2)
    (rev : 0 ≤ u ∨ -u < a) (lo : -b ≤ v) (hi : v ≤ b)
    (radius : a^2 + b^2 ≤ 34) : a ≤ u := by
  have hs : a^2 ≤ u^2 := by linarith only [distance, sq_of_bounds lo hi, radius]
  rcases le_total 0 u with hu | hu
  · exact (le_abs_self a).trans (by rw [← abs_of_nonneg hu]; exact (sq_le_sq.mp hs))
  · rw [sq_le_sq, abs_of_nonpos hu] at hs
    rcases rev with h | h
    · linarith [le_abs_self a]
    · linarith [le_abs_self a]

local macro "pair_bound" sep:ident i:num j:num v:term:arg b:term:arg "with" radius:term : tactic => `(tactic|
  (apply gap (v := $v) (b := $b)
   · nlinarith only [$sep $i $j (by decide)]
   · first | left; linarith | right; linarith
   · linarith
   · linarith
   · exact $radius))

local macro "point_gap" sep:ident i:num j:num v:term:arg b:term:arg : tactic => `(tactic|
  pair_bound $sep $i $j $v $b with (by norm_num))

-- In either chart the double points are (a,b),(c,d); the flanking
-- single points are (e,k),(m,n). Only the small coordinates enter H(t).
private theorem b2_chart {a b c d e k m n t f h g : ℝ}
    (ab : 0 ≤ a ∧ a ≤ 2 ∧ 3 ≤ b ∧ b ≤ 5)
    (cd : 3 ≤ c ∧ c ≤ 5 ∧ 0 ≤ d ∧ d ≤ 2)
    (ek : 0 ≤ e ∧ 6 ≤ k ∧ k ≤ 10) (mn : 6 ≤ m ∧ m ≤ 10 ∧ 0 ≤ n)
    (dab : 34 ≤ (c-a)^2 + (b-d)^2) (dek : 34 ≤ (k-b)^2 + (e-a)^2)
    (dmn : 34 ≤ (m-c)^2 + (n-d)^2)
    (small : a ≤ t ∧ d ≤ t ∧ e ≤ t ∧ n ≤ t)
    (hf : f^2+t^2 ≤ 34) (hh : 5 ≤ h ∨ 10-f ≤ h) (hg : g^2+h^2 ≤ 34)
    :
    a ≤ 10-f-g ∧ d ≤ 10-f-g ∧ 10-k ≤ 10-f-g ∧ 10-m ≤ 10-f-g := by
  obtain ⟨_, _, _, _⟩ := ab
  obtain ⟨_, _, _, _⟩ := cd
  obtain ⟨_, _, _⟩ := ek
  obtain ⟨_, _, _⟩ := mn
  obtain ⟨_, _, _, _⟩ := small
  have kf := gap dek (Or.inl (by linarith)) (by linarith : -t ≤ e-a) (by linarith) hf
  have mf := gap dmn (Or.inl (by linarith)) (by linarith : -t ≤ n-d) (by linarith) hf
  have bh : b ≤ h := by rcases hh with h | h <;> linarith
  have ch : c ≤ h := by rcases hh with h | h <;> linarith
  have cg := gap dab (Or.inl (by linarith)) (by linarith : -h ≤ b-d) (by linarith) hg
  rw [add_comm] at dab
  have bg := gap dab (Or.inl (by linarith)) (by linarith : -h ≤ c-a) (by linarith) hg
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

local macro "box_arith" : tactic => `(tactic| ((repeat' apply And.intro) <;> linarith))

theorem sevenB2_impossible (x y : Fin 12 → ℝ) (fit : Fits sevenB2 x y)
    (sep : SeparatedAt 1 x y) : False := by
  box_at fit 2 10 12 0 2
  box_at fit 4 0 2 8 10
  box_at fit 5 3 5 5 7
  box_at fit 6 5 10 5 10
  box_at fit 8 0 5 10 15
  box_at fit 9 5 7 13 15
  box_at fit 10 8 10 10 12
  have x56 : 3 ≤ x 6-x 5 := by point_gap sep 5 6 (y 6-y 5) 5
  have x89 : 3 ≤ x 9-x 8 := by point_gap sep 8 9 (y 9-y 8) 5
  have y48 : 3 ≤ y 8-y 4 := by point_gap sep 4 8 (x 8-x 4) 5
  have y610 : 3 ≤ y 10-y 6 := by point_gap sep 6 10 (x 10-x 6) 5
  let H := fun t : ℝ => x 4 ≤ t ∧ y 5-5 ≤ t ∧ x 8 ≤ t ∧ y 6-5 ≤ t ∧
    15-y 9 ≤ t ∧ 10-x 10 ≤ t ∧ 15-y 8 ≤ t ∧ 10-x 6 ≤ t
  have init : H 4 := by dsimp [H]; box_arith
  have step (t f h g : ℝ) (ht : H t) (hf : f^2+t^2 ≤ 34)
      (hh : 5 ≤ h ∨ 10-f ≤ h) (hg : g^2+h^2 ≤ 34) : H (10-f-g) := by
    obtain ⟨_, _, _, _, _, _, _, _⟩ := ht
    have orig := b2_chart (a := x 4) (b := y 4-5) (c := x 5) (d := y 5-5)
      (e := x 8) (k := y 8-5) (m := x 6) (n := y 6-5)
      (by box_arith) (by box_arith) (by box_arith) (by box_arith)
      (by nlinarith only [sep 4 5 (by decide)]) (by nlinarith only [sep 4 8 (by decide)])
      (by nlinarith only [sep 5 6 (by decide)]) (by box_arith) hf hh hg
    have refl := b2_chart (a := 15-y 9) (b := 10-x 9) (c := 15-y 10) (d := 10-x 10)
      (e := 15-y 8) (k := 10-x 8) (m := 15-y 6) (n := 10-x 6)
      (by box_arith) (by box_arith) (by box_arith) (by box_arith)
      (by nlinarith only [sep 9 10 (by decide)]) (by nlinarith only [sep 9 8 (by decide)])
      (by nlinarith only [sep 10 6 (by decide)]) (by box_arith) hf hh hg
    obtain ⟨_, _, _, _⟩ := orig
    obtain ⟨_, _, _, _⟩ := refl
    dsimp [H]; box_arith
  have h1 := step 4 4.2 5 3 init (by norm_num) (Or.inl le_rfl) (by norm_num)
  have h2 := step _ 5.1 4.9 3.1 h1 (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  have h3 := step _ 5.5 4.5 3.7 h2 (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  have h4 := step _ 5.75 4.25 3.95 h3 (by norm_num) (Or.inr (by norm_num)) (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h4
  apply box_conflict (sep 2 6 (by decide)) (a := 2.3) (b := 5.3) <;> linarith

-- A chord with slope -1 in the b variable: the disk is convex, so the
-- endpoint checks at b=0,2 suffice. The missing term is 2*b*(2-b).
private theorem chord_disk {b k c : ℝ} (blo : 0 ≤ b) (bhi : b ≤ 2)
    (left : c^2+k^2 ≤ 34) (right : (c-2)^2+(k+2)^2 ≤ 34) :
    (c-b)^2+(k+b)^2 ≤ 34 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr bhi) (sub_nonneg.mpr left),
    mul_nonneg blo (sub_nonneg.mpr right), mul_nonneg blo (sub_nonneg.mpr bhi)]

private theorem inward_disk {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 2) :
    (3+z)^2+(5-z)^2 ≤ 34 := by nlinarith only [mul_nonneg lo (sub_nonneg.mpr hi)]

private theorem outward_disk {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 0.4) :
    (3-2*z)^2+(5+z)^2 ≤ 34 := by nlinarith only [mul_nonneg lo (sub_nonneg.mpr hi)]

-- A polynomial minorant on both sides of the (3,5) point. Adding the
-- estimates at z and -z cancels the linear terms exactly.
private theorem tangent_disk {z : ℝ} (lo : -0.12 ≤ z) (hi : z ≤ 0.12) :
    (3-5/3*z-z^2)^2+(5+z)^2 ≤ 34 := by
  have h := sq_of_bounds (a := 5/3+z) (b := 2) (by linarith) (by linarith)
  nlinarith only [mul_nonneg (sq_nonneg z) (show 0 ≤ 5-(5/3+z)^2 by linarith)]

private theorem b3_center (x y : Fin 12 → ℝ) (fit : Fits sevenB3 x y)
    (sep : SeparatedAt 1 x y) : y 6-5 < 0.12 ∧ x 6 ≤ 6.2 := by
  box_at fit 2 10 12 3 5
  box_at fit 3 13 15 0 2
  box_at fit 5 3 5 8 10
  box_at fit 6 5 10 5 10
  box_at fit 10 8 10 10 12
  set u := y 6-5 with hu
  set b := 5-y 2 with hb
  have h56 : 3 ≤ x 6-x 5 := by point_gap sep 5 6 (y 6-y 5) 5
  have h610 : 4.2 ≤ y 10-y 6 := by point_gap sep 6 10 (x 10-x 6) 4
  have h23 : 3+b ≤ x 3-x 2 := by
    pair_bound sep 2 3 (y 3-y 2) (5-b) with inward_disk (by linarith) (by linarith)
  have tail (k c : ℝ) (hk : u ≤ k) (h0 : c^2+k^2 ≤ 34)
      (h2 : (c-2)^2+(k+2)^2 ≤ 34) : x 6 ≤ 12-c := by
    have h62 : c-b ≤ x 2-x 6 := by
      pair_bound sep 6 2 (y 6-y 2) (k+b) with chord_disk (by linarith) (by linarith) h0 h2
    linarith
  have head (l a : ℝ) (hl : l ≤ u) (hd : a^2+(5-l)^2 ≤ 34) : 3+a ≤ x 6 := by
    have h : a ≤ x 6-x 5 := by pair_bound sep 5 6 (y 5-y 6) (5-l) with hd
    linarith
  have small : u < 0.12 := by
    by_contra! hl
    rcases le_total u 0.3 with h | h
    · linarith only [head 0.12 3.19 hl (by norm_num), tail 0.3 5.82 h (by norm_num) (by norm_num)]
    rcases le_total u 1 with h' | h'
    · linarith only [head 0.3 3.45 h (by norm_num), tail 1 5.7 h' (by norm_num) (by norm_num)]
    · linarith only [head 1 4.2 h' (by norm_num), tail 2.8 5.1 (by linarith) (by norm_num) (by norm_num)]
  exact ⟨small, by linarith only [tail 0.12 5.8 small.le (by norm_num) (by norm_num)]⟩

private theorem b3_left (x y : Fin 12 → ℝ) (fit : Fits sevenB3 x y)
    (sep : SeparatedAt 1 x y) (centerY : y 6-5 < 0.12) (centerX : x 6 ≤ 6.2) :
    0 ≤ 9-x 1 ∧ 9-x 1+(10-y 5) ≤ 2*(y 6-5)^2 ∧ 6-2*(10-y 5)^2 ≤ x 9 := by
  box_at fit 1 5 10 0 5
  box_at fit 2 10 12 3 5
  box_at fit 4 0 2 5 7
  box_at fit 5 3 5 8 10
  box_at fit 6 5 10 5 10
  box_at fit 9 5 7 13 15
  set u := y 6-5 with hu
  set s := 10-y 5 with hs
  set t := 9-x 1 with ht
  have u0 : 0 ≤ u := by linarith
  have uSq := sq_of_bounds (by linarith : -0.12 ≤ u) centerY.le
  have x12 : 3 ≤ x 2-x 1 := by point_gap sep 1 2 (y 2-y 1) 5
  have t0 : 0 ≤ t := by linarith
  have s0 : 0 ≤ s := by linarith
  have x45 : 3+s ≤ x 5-x 4 := by
    pair_bound sep 4 5 (y 5-y 4) (5-s) with inward_disk s0 (by linarith)
  have x56 : 3+5/3*u-u^2 ≤ x 6-x 5 := by
    pair_bound sep 5 6 (y 5-y 6) (5-u) with
      (by nlinarith only [tangent_disk (z := -u) (by linarith) (by linarith)])
  have x61 : 3-5/3*u-u^2 ≤ x 1-x 6 := by
    pair_bound sep 1 6 (y 6-y 1) (5+u) with tangent_disk (by linarith) centerY.le
  have slack : t+s ≤ 2*u^2 := by linarith
  have sSmall : s ≤ 0.03 := by linarith
  have x45' : 3+5/3*s-s^2 ≤ x 5-x 4 := by
    pair_bound sep 4 5 (y 5-y 4) (5-s) with
      (by nlinarith only [tangent_disk (z := -s) (by linarith) (by linarith)])
  have x59 : 3-5/3*s-s^2 ≤ x 9-x 5 := by
    pair_bound sep 5 9 (y 9-y 5) (5+s) with tangent_disk (by linarith) (by linarith)
  exact ⟨t0, slack, by linarith⟩

-- Propagate the right-hand endpoint through 1,2,7,11.
private theorem b3_right (x y : Fin 12 → ℝ) (fit : Fits sevenB3 x y)
    (sep : SeparatedAt 1 x y) (t0 : 0 ≤ 9-x 1) (small : 9-x 1 ≤ 0.03) :
    10-2*(9-x 1) ≤ y 7 ∧ x 11 ≤ 12+4*(9-x 1) := by
  box_at fit 1 5 10 0 5
  box_at fit 2 10 12 3 5
  box_at fit 7 10 15 5 10
  box_at fit 11 10 15 10 15
  set t := 9-x 1 with ht
  have x12 : 3 ≤ x 2-x 1 := by point_gap sep 1 2 (y 2-y 1) 5
  have diskT : (5-t)^2+(3+t)^2 ≤ 34 := by
    rw [add_comm]; exact inward_disk t0 (by linarith)
  have y12 : 5-t ≤ y 2-y 1 := by pair_bound sep 1 2 (x 2-x 1) (3+t) with diskT
  have y27 : 5-t ≤ y 7-y 2 := by pair_bound sep 2 7 (x 7-x 2) (3+t) with diskT
  have x27 : 3-2*t ≤ x 7-x 2 := by
    pair_bound sep 2 7 (y 7-y 2) (5+t) with outward_disk t0 (by linarith)
  have x117 : 3-4*t ≤ x 7-x 11 := by
    pair_bound sep 7 11 (y 11-y 7) (5+2*t) with
      (by nlinarith only [outward_disk (z := 2*t) (by linarith) (by linarith)])
  exact ⟨by linarith, by linarith⟩

theorem sevenB3_band (x y : Fin 12 → ℝ) (fit : Fits sevenB3 x y)
    (sep : SeparatedAt 1 x y) :
    ∀ i ∈ ({5,7,8,9,10,11} : Finset (Fin 12)), 10 ≤ y i ∧ y i ≤ 15 := by
  obtain ⟨centerY, centerX⟩ := b3_center x y fit sep
  obtain ⟨t0, slack, leftEnd⟩ := b3_left x y fit sep centerY centerX
  box_at fit 5 3 5 8 10
  box_at fit 6 5 10 5 10
  box_at fit 7 10 15 5 10
  box_at fit 8 0 5 10 15
  box_at fit 9 5 7 13 15
  box_at fit 10 8 10 10 12
  box_at fit 11 10 15 10 15
  set u := y 6-5 with hu
  set s := 10-y 5 with hs
  set t := 9-x 1 with ht
  set w := y 10-10 with hw
  have u0 : 0 ≤ u := by linarith
  have s0 : 0 ≤ s := by linarith
  have uSq := sq_of_bounds (by linarith : -0.12 ≤ u) centerY.le
  have sSmall : s ≤ 0.03 := by linarith
  obtain ⟨y7, rightEnd⟩ := b3_right x y fit sep t0 (by linarith)
  change 10-2*t ≤ y 7 at y7
  change x 11 ≤ 12+4*t at rightEnd
  have diskW := inward_disk (show 0 ≤ w by linarith) (by linarith)
  have x910 : 3+w ≤ x 10-x 9 := by pair_bound sep 9 10 (y 9-y 10) (5-w) with diskW
  have x1011 : 3+w ≤ x 11-x 10 := by pair_bound sep 10 11 (y 11-y 10) (5-w) with diskW
  have squeeze : u ≤ 8*u^2 := by
    rcases le_total u w with h | h
    · have ss : s^2 ≤ s := by nlinarith only [mul_nonneg s0 (show 0 ≤ 1-s by linarith)]
      linarith only [h, ss, x910, x1011, rightEnd, leftEnd, slack, s0, sq_nonneg u]
    · have x610 : 3 ≤ x 10-x 6 := by point_gap sep 6 10 (y 10-y 6) 5
      have xu : 3+u ≤ x 6-x 5 := by
        pair_bound sep 5 6 (y 5-y 6) (5-u) with inward_disk u0 (by linarith)
      linarith
  have hu0 : u = 0 := by
    by_contra hn
    have pos := lt_of_le_of_ne u0 (Ne.symm hn)
    nlinarith only [squeeze, mul_pos pos (show 0 < 1-8*u by linarith)]
  rw [hu0] at slack
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith

theorem sevenB3_strip (x y : Fin 12 → ℝ) (fit : Fits sevenB3 x y)
    (sep : SeparatedAt 1 x y) : HasSixInStrip y := by
  refine ⟨{5,7,8,9,10,11}, 10, by decide, ?_⟩
  intro i hi
  obtain ⟨lo,hi'⟩ := sevenB3_band x y fit sep i hi
  exact ⟨lo, by linarith only [hi']⟩

end PackingResearch.Twelve.BottomGrid

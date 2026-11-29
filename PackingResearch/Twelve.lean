import PackingResearch.Model

namespace PackingResearch.Twelve

/-- One lattice unit in the integer-coordinate drawing, after adding the disk margins. -/
noncomputable def unit : ℝ := 1 / (15 + Real.sqrt 34)
noncomputable def radius : ℝ := Real.sqrt 34 * unit / 2

private theorem scale_pos : 0 < unit := by unfold unit; positivity
private theorem scale_spec : 15 * unit + 2 * radius = 1 := by
  unfold radius unit
  field_simp

def node (i : Fin 12) : ℤ × ℤ :=
  let k : ℤ := i.val
  (5 * (2 * (k % 2) + (k / 2) % 2), 3 * (k / 2))

private theorem node_walls (i : Fin 12) : 0 ≤ (node i).1 ∧ (node i).1 ≤ 15 ∧
    0 ≤ (node i).2 ∧ (node i).2 ≤ 15 := by
  have hi := i.isLt
  dsimp [node]
  omega

-- Split by the row difference. Equal rows have horizontal gap at least 10;
-- consecutive rows have an odd horizontal step; all other rows differ by at least 6.
private theorem node_sep (i j : Fin 12) (hij : i ≠ j) :
    34 ≤ ((node i).1 - (node j).1)^2 + ((node i).2 - (node j).2)^2 := by
  let dx := (node i).1 - (node j).1
  let dy := (node i).2 - (node j).2
  change 34 ≤ dx^2 + dy^2
  have distinct : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have square {a k : ℤ} (hk : 0 ≤ k) (h : k ≤ |a|) : k^2 ≤ a^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ hk (abs_nonneg a)).2 h
  by_cases same : dy = 0
  · have gap : 10 ≤ |dx| := by
      dsimp [dx,dy,node] at *
      rw [le_abs']
      omega
    nlinarith only [square (by decide) gap, sq_nonneg dy]
  by_cases near : |dy| < 6
  · have small : 3 ≤ |dy| := by
      dsimp [dy,node] at *
      rw [le_abs']
      omega
    have step : 5 ≤ |dx| := by
      dsimp [dx,dy,node] at *
      rw [abs_lt] at near
      rw [le_abs']
      omega
    nlinarith only [square (by decide) small, square (by decide) step]
  · have gap : 6 ≤ |dy| := le_of_not_gt near
    nlinarith only [square (by decide) gap, sq_nonneg dx]

theorem feasible : Feasible 12 radius := by
  let p (i : Fin 12) : ℝ × ℝ :=
    (radius + (node i).1 * unit, radius + (node i).2 * unit)
  refine ⟨p, by exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) scale_pos.le) (by norm_num), ?_, ?_⟩
  · intro i
    obtain ⟨a,b,c,d⟩ := node_walls i
    have A : (0:ℝ) ≤ (node i).1 := by exact_mod_cast a
    have B : ((node i).1:ℝ) ≤ 15 := by exact_mod_cast b
    have C : (0:ℝ) ≤ (node i).2 := by exact_mod_cast c
    have D : ((node i).2:ℝ) ≤ 15 := by exact_mod_cast d
    dsimp [p]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [scale_spec, mul_nonneg A scale_pos.le, mul_nonneg C scale_pos.le,
        mul_le_mul_of_nonneg_right B scale_pos.le, mul_le_mul_of_nonneg_right D scale_pos.le]
  · intro i j hij
    have H : (34:ℝ) ≤ (((node i).1:ℝ) - (node j).1)^2 +
        (((node i).2:ℝ) - (node j).2)^2 := by exact_mod_cast node_sep i j hij
    dsimp [p]
    unfold radius
    nlinarith only [mul_le_mul_of_nonneg_right H (sq_nonneg unit),
      congrArg (fun z : ℝ => z * unit^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 34))]

-- Closed subintervals include both endpoints and cover the entire interval.
theorem cover {s x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n)
    (ht : x ≤ n * s) : ∃ k : Fin n, (k.val:ℝ)*s ≤ x ∧ x ≤ (k.val+1:ℝ)*s := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : (n:ℝ)*s ≤ x
    · exact ⟨⟨n, by omega⟩, h, by simpa using ht⟩
    · have hn' : 0 < n := by
        by_contra! hn'
        have hz : n = 0 := by omega
        subst n
        simp_all
      obtain ⟨k,hl,hu⟩ := ih hn' (le_of_lt (lt_of_not_ge h))
      exact ⟨k.castSucc, hl, hu⟩

theorem sq_span {a b lo w : ℝ} (ha : lo ≤ a ∧ a ≤ lo+w)
    (hb : lo ≤ b ∧ b ≤ lo+w) : (a-b)^2 ≤ w^2 := by
  nlinarith only [mul_nonneg (show 0 ≤ w-(a-b) by linarith) (show 0 ≤ w+(a-b) by linarith)]

-- Subdivide one strip into n rectangles and each remaining strip into m.
private theorem three_strip_cover {x y : Fin 12 → ℝ} {a b c w v h g D : ℝ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (count : n+(m+m) < 12)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ n*h ∧ y i ≤ m*g)
    (hx : ∀ i, (a ≤ x i ∧ x i ≤ a+w) ∨ (b ≤ x i ∧ x i ≤ b+v) ∨
      (c ≤ x i ∧ x i ≤ c+v))
    (diam : w^2+h^2 ≤ D ∧ v^2+g^2 ≤ D) :
    ∃ i j, i ≠ j ∧ (x i-x j)^2 + (y i-y j)^2 ≤ D := by
  classical
  let Cell := Fin n ⊕ (Fin m ⊕ Fin m)
  let box (t : Cell) : ℝ × ℝ × ℝ × ℝ :=
    match t with
    | .inl k => (a, w, k.val*h, h)
    | .inr (.inl k) => (b, v, k.val*g, g)
    | .inr (.inr k) => (c, v, k.val*g, g)
  let inside (i : Fin 12) (t : Cell) :=
    let (l,w,h,s) := box t
    (l ≤ x i ∧ x i ≤ l+w) ∧ (h ≤ y i ∧ y i ≤ h+s)
  have hit (i : Fin 12) : ∃ t, inside i t := by
    obtain ⟨j,jl,ju⟩ := cover (hy i).1 n hn (hy i).2.1
    obtain ⟨k,kl,ku⟩ := cover (hy i).1 m hm (hy i).2.2
    rcases hx i with h | h | h
    · exact ⟨.inl j, h, jl, by linarith only [ju]⟩
    · exact ⟨.inr (.inl k), h, kl, by linarith only [ku]⟩
    · exact ⟨.inr (.inr k), h, kl, by linarith only [ku]⟩
  choose label hlabel using hit
  obtain ⟨i,j,hij,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by simpa [Cell] using count)
  have hi := hlabel i
  rw [heq] at hi
  have hj := hlabel j
  refine ⟨i,j,hij,?_⟩
  generalize label j = t at hi hj
  rcases t with k | (k | k) <;> dsimp [inside,box] at hi hj <;>
    nlinarith only [sq_span hi.1 hj.1, sq_span hi.2 hj.2, diam.1, diam.2]

/-- Twelve points covered by three strips of widths 5u, 3u, 3u within height 15u. -/
theorem strip_pair {x y : Fin 12 → ℝ} {u a b c : ℝ} (_hu : 0 ≤ u)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 15*u)
    (hx : ∀ i, (a ≤ x i ∧ x i ≤ a+5*u) ∨ (b ≤ x i ∧ x i ≤ b+3*u) ∨
      (c ≤ x i ∧ x i ≤ c+3*u)) :
    ∃ i j, i ≠ j ∧ (x i-x j)^2 + (y i-y j)^2 ≤ 34*u^2 := by
  apply three_strip_cover (n := 5) (m := 3) (h := 3*u) (g := 5*u)
      (by decide) (by decide) (by decide) _ hx
  · constructor <;> nlinarith
  · intro i
    obtain ⟨hl,hr⟩ := hy i
    exact ⟨hl, by push_cast; linarith, by push_cast; linarith⟩

/-- A hand-checkable unconditional bound, with the entire center square covered. -/
theorem square_pair {x y : Fin 12 → ℝ} {u : ℝ} (_hu : 0 ≤ u)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 15*u) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 15*u) :
    ∃ i j, i ≠ j ∧ (x i-x j)^2 + (y i-y j)^2 ≤ (17289/400)*u^2 := by
  apply three_strip_cover (n := 3) (m := 4) (a := 0) (b := 21*u/5) (c := 48*u/5)
      (w := 21*u/5) (v := 27*u/5) (h := 5*u) (g := 15*u/4)
      (by decide) (by decide) (by decide)
  · intro i
    obtain ⟨hl,hr⟩ := hy i
    exact ⟨hl, by push_cast; linarith, by push_cast; linarith⟩
  · intro i
    obtain ⟨hl,hr⟩ := hx i
    by_cases h : x i ≤ 21*u/5
    · exact Or.inl ⟨hl, by linarith⟩
    by_cases k : x i ≤ 48*u/5
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · constructor <;> nlinarith [sq_nonneg u]

private theorem to_radius_bound {r u t : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (scale : 15*u = 1-2*r) (bound : (2*r)^2 ≤ (t*u)^2) :
    r ≤ t / (2*(15+t)) := by
  have sep := (sq_le_sq₀ (by linarith : 0 ≤ 2*r) (mul_nonneg ht hu)).mp bound
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [sep, congrArg (fun z : ℝ => t*z) scale]

/-- Unrestricted disk radius bound obtained from the eleven-rectangle square cover. -/
theorem global_upper : GlobalUpperBound 12
    (Real.sqrt (17289/400) / (2*(15+Real.sqrt (17289/400)))) := by
  rintro r ⟨p,hr,walls,pairs⟩
  let u := (1-2*r)/15
  have size : 15*u = 1-2*r := by dsimp [u]; ring
  have hw := walls 0
  have hu : 0 ≤ u := by linarith [hw.1, hw.2.1]
  have hx (i) : 0 ≤ (p i).1-r ∧ (p i).1-r ≤ 15*u := by
    constructor <;> linarith [(walls i).1, (walls i).2.1]
  have hy (i) : 0 ≤ (p i).2-r ∧ (p i).2-r ≤ 15*u := by
    constructor <;> linarith [(walls i).2.2.1, (walls i).2.2.2]
  obtain ⟨i,j,hij,H⟩ := square_pair hu hx hy
  apply to_radius_bound hr hu (Real.sqrt_nonneg _) size
  rw [mul_pow (Real.sqrt (17289/400)), Real.sq_sqrt (by norm_num)]
  nlinarith only [H, pairs i j hij]

/-- Ordered column positions may coincide. No assumption on the number of disks per column. -/
theorem four_columns_upper {r : ℝ} {p : Fin 12 → ℝ × ℝ} (hp : ValidPacking r p)
    {a b c d : ℝ} (ha : r ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hd : d ≤ 1-r) (hc : ∀ i, (p i).1 = a ∨ (p i).1 = b ∨ (p i).1 = c ∨ (p i).1 = d) :
    r ≤ radius := by
  let u := (1-2*r)/15
  have size : 15*u = 1-2*r := by dsimp [u]; ring
  have hu : 0 ≤ u := by linarith
  obtain ⟨hr,walls,pairs⟩ := hp
  have hy (i) : 0 ≤ (p i).2-r ∧ (p i).2-r ≤ 15*u := by
    obtain ⟨_,_,h,h'⟩ := walls i
    constructor <;> linarith
  have block : ∃ l m n : ℝ, ∀ i, (l ≤ (p i).1 ∧ (p i).1 ≤ l+5*u) ∨
      (m ≤ (p i).1 ∧ (p i).1 ≤ m+3*u) ∨ (n ≤ (p i).1 ∧ (p i).1 ≤ n+3*u) := by
    have gaps : b-a ≤ 5*u ∨ c-b ≤ 5*u ∨ d-c ≤ 5*u := by
      by_contra! h
      linarith
    rcases gaps with g | g | g
    · refine ⟨a,c,d, fun i => ?_⟩
      rcases hc i with h | h | h | h <;> rw [h] <;>
        first | left; constructor <;> linarith
              | right; left; constructor <;> linarith
              | right; right; constructor <;> linarith
    · refine ⟨b,a,d, fun i => ?_⟩
      rcases hc i with h | h | h | h <;> rw [h] <;>
        first | left; constructor <;> linarith
              | right; left; constructor <;> linarith
              | right; right; constructor <;> linarith
    · refine ⟨c,a,b, fun i => ?_⟩
      rcases hc i with h | h | h | h <;> rw [h] <;>
        first | left; constructor <;> linarith
              | right; left; constructor <;> linarith
              | right; right; constructor <;> linarith
  obtain ⟨l,m,n,h⟩ := block
  obtain ⟨i,j,hij,H⟩ := strip_pair hu hy h
  have sep := pairs i j hij
  have bound : (2*r)^2 ≤ 34*u^2 := by nlinarith only [H,sep]
  have upper := to_radius_bound hr hu (Real.sqrt_nonneg 34) size
  rw [mul_pow (Real.sqrt 34), Real.sq_sqrt (by norm_num)] at upper
  have same : radius = Real.sqrt 34 / (2*(15+Real.sqrt 34)) := by
    unfold radius unit
    rw [mul_comm 2, ← div_div]
    simp [div_eq_mul_inv]
  rw [same]
  exact upper bound

/-- Integer coordinates at four times the drawing scale. Take twelve of the
thirteen even-parity nodes of the 5 by 5 grid (omit the last corner). -/
private def checker (i : Fin 12) : ℤ × ℤ :=
  let k : ℤ := 2*i.val
  (15*(k%5), 15*(k/5))

/-- Axis-aligned 5 by 3 and 3 by 5 rectangles can all miss a close pair.
All coordinates and side lengths in this statement are multiplied by four. -/
theorem rectangle_counterexample :
    ∃ q : Fin 12 → ℤ × ℤ,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 60 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 60) ∧
      (∀ i j, i ≠ j →
        (20 < |(q i).1-(q j).1| ∨ 12 < |(q i).2-(q j).2|) ∧
        (12 < |(q i).1-(q j).1| ∨ 20 < |(q i).2-(q j).2|)) ∧
      (∃ i j, i ≠ j ∧ ((q i).1-(q j).1)^2 + ((q i).2-(q j).2)^2 < 16*34) := by
  exact ⟨checker, by decide, by decide, 0, 3, by decide, by decide⟩

/-- A wall-compatible displacement field whose contact projections each drop
by at most ε has both coordinates bounded by 5ε at every vertex. -/
theorem projection_bound (vx vy : Fin 12 → ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (left : ∀ i, (node i).1 = 0 → 0 ≤ vx i)
    (right : ∀ i, (node i).1 = 15 → vx i ≤ 0)
    (bottom : ∀ i, (node i).2 = 0 → 0 ≤ vy i)
    (top : ∀ i, (node i).2 = 15 → vy i ≤ 0)
    (contact : ∀ i j, ((node j).1-(node i).1)^2 + ((node j).2-(node i).2)^2 = 34 →
      -ε ≤ (((node j).1-(node i).1 : ℤ):ℝ)*(vx j-vx i) +
          (((node j).2-(node i).2 : ℤ):ℝ)*(vy j-vy i)) :
    ∀ i, |vx i| ≤ 5*ε ∧ |vy i| ≤ 5*ε := by
  -- Visit the contacts in the order of the reflected path.
  have edge1 := contact 0 2 (by decide)
  have edge2 := contact 2 5 (by decide)
  have edge3 := contact 5 7 (by decide)
  have edge4 := contact 7 9 (by decide)
  have edge5 := contact 9 10 (by decide)
  have edge6 := contact 10 8 (by decide)
  have edge7 := contact 8 6 (by decide)
  have edge8 := contact 6 5 (by decide)
  have edge9 := contact 5 3 (by decide)
  have edge10 := contact 3 1 (by decide)
  have edge11 := contact 1 2 (by decide)
  have edge12 := contact 2 4 (by decide)
  have edge13 := contact 4 6 (by decide)
  have edge14 := contact 6 9 (by decide)
  have edge15 := contact 9 11 (by decide)
  have left0 := left 0 (by decide)
  have bottom0 := bottom 0 (by decide)
  have bottom1 := bottom 1 (by decide)
  have right3 := right 3 (by decide)
  have left4 := left 4 (by decide)
  have right7 := right 7 (by decide)
  have left8 := left 8 (by decide)
  have top10 := top 10 (by decide)
  have right11 := right 11 (by decide)
  have top11 := top 11 (by decide)
  norm_num [node, Fin.isValue] at edge1 edge2 edge3 edge4 edge5 edge6 edge7 edge8 edge9 edge10 edge11 edge12 edge13 edge14 edge15
  intro i
  fin_cases i <;> simp only [abs_le] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith!

/-- Local uniqueness at the critical separation, with an explicit open
coordinate neighbourhood. Coordinates are in the center square [0,15]². -/
theorem local_unique (x y : Fin 12 → ℝ)
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j-x i)^2 + (y j-y i)^2)
    (near : ∀ i, |x i-(node i).1| < 1/20 ∧ |y i-(node i).2| < 1/20) :
    ∀ i, x i = (node i).1 ∧ y i = (node i).2 := by
  classical
  let vx (i : Fin 12) := x i - ((node i).1:ℝ)
  let vy (i : Fin 12) := y i - ((node i).2:ℝ)
  let disp (i : Fin 12) := max |vx i| |vy i|
  obtain ⟨k,_,largest⟩ := Finset.exists_max_image Finset.univ disp Finset.univ_nonempty
  let M := disp k
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left ..)
  have small : M < 1/20 := max_lt (near k).1 (near k).2
  have coord (i) : |vx i| ≤ M ∧ |vy i| ≤ M :=
    ⟨(le_max_left ..).trans (largest i (Finset.mem_univ _)),
     (le_max_right ..).trans (largest i (Finset.mem_univ _))⟩
  have gap {a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : (a-b)^2 ≤ (2*M)^2 := by
    have A := abs_le.mp ha
    have B := abs_le.mp hb
    apply sq_span (lo := -M) <;> constructor <;> linarith
  have bound := projection_bound vx vy (4*M^2) (by positivity)
  have control : ∀ i, |vx i| ≤ 5*(4*M^2) ∧ |vy i| ≤ 5*(4*M^2) := by
    apply bound
    · intro i h; simp [vx,h,(walls i).1]
    · intro i h; simp [vx,h,(walls i).2.1]
    · intro i h; simp [vy,h,(walls i).2.2.1]
    · intro i h; simp [vy,h,(walls i).2.2.2]
    · intro i j h
      have hij : i ≠ j := by rintro rfl; norm_num at h
      have edge : (((node j).1:ℝ)-(node i).1)^2 + (((node j).2:ℝ)-(node i).2)^2 = 34 := by
        exact_mod_cast h
      have gx := gap (coord j).1 (coord i).1
      have gy := gap (coord j).2 (coord i).2
      dsimp [vx,vy] at gx gy ⊢
      push_cast
      nlinarith only [gx,gy,edge,pairs i j hij]
  have contraction : M ≤ 20*M^2 := by
    change max _ _ ≤ _
    apply max_le <;> linarith only [(control k).1, (control k).2]
  have zero : M = 0 := by
    by_contra h
    nlinarith only [mul_pos (lt_of_le_of_ne hM (Ne.symm h)) (show 0 < 1-20*M by linarith), contraction]
  intro i
  obtain ⟨hx,hy⟩ := coord i
  rw [zero, abs_le] at hx hy
  dsimp [vx,vy] at hx hy
  constructor <;> linarith

end PackingResearch.Twelve

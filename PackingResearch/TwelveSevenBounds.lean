import PackingResearch.TwelveFiveHandBottomGeometry

/-! Soundness of integer secant and interval calculations for the seven patterns.
Coordinates are real even after scaling. Integers describe only bounds and multipliers. -/
namespace PackingResearch.Twelve.BottomGrid.SevenBounds

abbrev I := Fin 24
abbrev Point := Fin 12
abbrev Span := Int × Int
abbrev Box := List Span
def atCoord (b : Box) (k : I) : Span := b.getD k.val (0, 0)
def xi (i : Point) : I := ⟨2*i.val, by omega⟩
def yi (i : Point) : I := ⟨2*i.val+1, by omega⟩
def encl (b : Box) (z : I → ℝ) : Prop := ∀ k, ((atCoord b k).1 : ℝ) ≤ z k ∧ z k ≤ ((atCoord b k).2 : ℝ)
def apart (z : I → ℝ) : Prop := ∀ i j : Point, i ≠ j →
  (489600000000 : ℝ) ≤ (z (xi j) - z (xi i))^2 + (z (yi j) - z (yi i))^2
def difference (b : Box) (i j : I) : Span :=
  ((atCoord b j).1 - (atCoord b i).2, (atCoord b j).2 - (atCoord b i).1)
def inside (s : Span) (u : ℝ) : Prop := (s.1 : ℝ) ≤ u ∧ u ≤ (s.2 : ℝ)

private theorem diff_inside {b z} (hb : encl b z) (i j : I) : inside (difference b i j) (z j-z i) := by
  obtain ⟨il,ih⟩ := hb i
  obtain ⟨jl,jh⟩ := hb j
  simp only [inside, difference, Int.cast_sub]
  exact ⟨sub_le_sub jl ih, sub_le_sub jh il⟩

def magnitude (o : Span) : Int := max (-o.1) o.2
def narrow (s o : Span) (g : Int) : Span :=
  if 0 < g ∧ -g < s.1 ∧ g*g + magnitude o * magnitude o ≤ 489600000000 then (max s.1 g,s.2)
  else if g < 0 ∧ s.2 < -g ∧ g*g + magnitude o * magnitude o ≤ 489600000000 then (s.1,min s.2 g)
  else s

private theorem narrow_inside {s o : Span} {u v : ℝ} (g : Int) (hu : inside s u) (hv : inside o v)
    (hd : 489600000000 ≤ u^2 + v^2) : inside (narrow s o g) u := by
  have lo : -(magnitude o : ℝ) ≤ v := by
    have h : ((-o.1 : Int) : ℝ) ≤ (magnitude o : ℝ) := by exact_mod_cast le_max_left (-o.1) o.2
    push_cast at h; linarith only [h,hv.1]
  have hi : v ≤ (magnitude o : ℝ) := hv.2.trans (by exact_mod_cast le_max_right (-o.1) o.2)
  have vv := sq_of_bounds lo hi
  unfold narrow
  split
  · rename_i h
    obtain ⟨_,hl,hs⟩ := h
    have hl' : -(g : ℝ) < u := lt_of_lt_of_le (by exact_mod_cast hl) hu.1
    have hs' : (g : ℝ)*g + (magnitude o : ℝ)*magnitude o ≤ 489600000000 := by exact_mod_cast hs
    have hg : (g : ℝ) ≤ u := by
      by_contra! h
      nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < u + (g : ℝ) by linarith only [hl']), hd, vv, hs']
    exact ⟨by simpa only [Int.cast_max] using max_le hu.1 hg, hu.2⟩
  · split
    · rename_i h
      obtain ⟨_,hh,hs⟩ := h
      have hh' : u < -(g : ℝ) := lt_of_le_of_lt hu.2 (by exact_mod_cast hh)
      have hs' : (g : ℝ)*g + (magnitude o : ℝ)*magnitude o ≤ 489600000000 := by exact_mod_cast hs
      have hg : u ≤ (g : ℝ) := by
        by_contra! h
        nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < -u - (g : ℝ) by linarith only [hh']), hd, vv, hs']
      exact ⟨hu.1, by simpa only [Int.cast_min] using le_min hu.2 hg⟩
    · exact hu

structure Rule where
  i : Point
  j : Point
  a : Int
  b : Int
  rhs : Int
  deriving DecidableEq, Inhabited

def valid (r : Rule) (z : I → ℝ) : Prop :=
  (r.rhs : ℝ) ≤ r.a*(z (xi r.j)-z (xi r.i)) + r.b*(z (yi r.j)-z (yi r.i))

/-- Signed gap candidates, followed by the requested side or the secant. -/
structure Cut where
  gx : Int
  gy : Int
  kind : Nat -- 0 secant; 1,2 x lower/upper; 3,4 y lower/upper

def cutRow (box : Box) (i j : Point) (c : Cut) : Rule :=
  let x := difference box (xi i) (xi j)
  let y := difference box (yi i) (yi j)
  let sx := narrow x y c.gx
  let sy := narrow y sx c.gy
  match c.kind with
  | 1 => ⟨i,j,1,0,sx.1⟩
  | 2 => ⟨i,j,-1,0,-sx.2⟩
  | 3 => ⟨i,j,0,1,sy.1⟩
  | 4 => ⟨i,j,0,-1,-sy.2⟩
  | _ => ⟨i,j,sx.1+sx.2,sy.1+sy.2,489600000000+sx.1*sx.2+sy.1*sy.2⟩

theorem cut_valid {box z} (hb : encl box z) (hs : apart z) (i j : Point) (hne : i ≠ j) (c : Cut) :
    valid (cutRow box i j c) z := by
  let X := difference box (xi i) (xi j); let Y := difference box (yi i) (yi j)
  let sx := narrow X Y c.gx; let sy := narrow Y sx c.gy
  have hd := hs i j hne
  have hx : inside sx _ := narrow_inside c.gx (diff_inside hb (xi i) (xi j)) (diff_inside hb (yi i) (yi j)) hd
  have hy : inside sy _ := narrow_inside c.gy (diff_inside hb (yi i) (yi j)) hx (by rwa [add_comm])
  unfold cutRow; dsimp only; split
  all_goals simp only [valid,Int.cast_one,Int.cast_zero,Int.cast_neg,one_mul,zero_mul,add_zero,zero_add,neg_mul] 
  · exact hx.1
  · linarith only [hx.2]
  · exact hy.1
  · linarith only [hy.2]
  · change (((489600000000 : Int)+sx.1*sx.2+sy.1*sy.2 : Int) : ℝ) ≤ _
    push_cast
    nlinarith only [hd, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hy.2)]

def coeff (r : Rule) (k : I) : Int :=
  ((if xi r.j = k then r.a else 0) - (if xi r.i = k then r.a else 0)) +
  ((if yi r.j = k then r.b else 0) - (if yi r.i = k then r.b else 0))

def form (c : I → Int) (z : I → ℝ) : ℝ := ∑ k, (c k : ℝ)*z k

private theorem single_form (j : I) (a : Int) (z : I → ℝ) :
    (∑ k : I, (((if j=k then a else 0 : Int) : ℝ))*z k) = (a : ℝ)*z j := by
  simp [apply_ite, ite_mul]

private theorem rule_form (r : Rule) (z : I → ℝ) : form (coeff r) z =
    r.a*(z (xi r.j)-z (xi r.i)) + r.b*(z (yi r.j)-z (yi r.i)) := by
  simp only [form,coeff,Int.cast_add,Int.cast_sub,add_mul,sub_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,single_form,mul_sub]

abbrev Weights := List (Nat × Nat) -- row number, nonnegative numerator
def ruleAt (rs : List Rule) (i : Nat) : Rule := rs.getD i ⟨0,0,0,0,0⟩
def totalCoeff (rs : List Rule) (ms : Weights) (k : I) : Int :=
  (ms.map fun (i,n) => (n : Int)*coeff (ruleAt rs i) k).sum
def totalRhs (rs : List Rule) (ms : Weights) : Int :=
  (ms.map fun (i,n) => (n : Int)*(ruleAt rs i).rhs).sum

private theorem weighted_bound {rs z} (hrs : ∀ i, valid (ruleAt rs i) z) (ms : Weights) :
    ((totalRhs rs ms : Int) : ℝ) ≤ form (totalCoeff rs ms) z := by
  induction ms with
  | nil => simp [form,totalCoeff,totalRhs]
  | cons m ms ih =>
    obtain ⟨i,n⟩ := m
    have h := hrs i
    rw [valid, ← rule_form] at h
    have hn := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    unfold form at *
    simp only [totalRhs,totalCoeff,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum] at ih ⊢
    linarith only [ih,hn]

def unitCoeff (k : I) (c : Int) (i : I) : Int := if k=i then c else 0
def lowTerm (b : Box) (k : I) (c : Int) : Int :=
  c * (if 0 ≤ c then (atCoord b k).1 else (atCoord b k).2)

private theorem low_valid {b z} (hb : encl b z) (k : I) (c : Int) :
    (lowTerm b k c : ℝ) ≤ (c : ℝ)*z k := by
  unfold lowTerm
  split <;> push_cast
  · exact mul_le_mul_of_nonneg_left (hb k).1 (by exact_mod_cast ‹0 ≤ c›)
  · exact mul_le_mul_of_nonpos_left (hb k).2 (by exact_mod_cast le_of_not_ge ‹¬0 ≤ c›)

def den : Int := 10000000000000
def residual (rs : List Rule) (ms : Weights) (k : I) (s : Int) (i : I) : Int :=
  unitCoeff k (s*den) i - totalCoeff rs ms i
def testBound (b : Box) (rs : List Rule) (ms : Weights) (k : I) (s val : Int) : Bool :=
  decide (den*val ≤ totalRhs rs ms + ∑ i : I, lowTerm b i (residual rs ms k s i))

theorem bound_valid {b z rs} (hb : encl b z) (hrs : ∀ i, valid (ruleAt rs i) z)
    (ms : Weights) (k : I) (s val : Int) (ok : testBound b rs ms k s val = true) :
    (val : ℝ) ≤ (s : ℝ)*z k := by
  have chk := of_decide_eq_true ok
  have hr : (den : ℝ)*val ≤ (totalRhs rs ms : ℝ) + ∑ i : I, (lowTerm b i (residual rs ms k s i) : ℝ) := by
    exact_mod_cast chk
  have h := weighted_bound hrs ms
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => low_valid hb i (residual rs ms k s i))
  have he : form (totalCoeff rs ms) z + (∑ i : I, (residual rs ms k s i : ℝ)*z i) = (s : ℝ)*den*z k := by
    simp only [form,residual,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,unitCoeff,single_form,Int.cast_mul]
    ring
  norm_num [den] at hr he
  linarith only [hr,h,hs,he]

theorem valid_rules {b z} (hb : encl b z) (hs : apart z) (rs : List Rule) (cs : List Cut)
    (ok : (rs.zip cs).all (fun (r,c) => decide (r.i ≠ r.j ∧ cutRow b r.i r.j c = r)) = true)
    (len : rs.length = cs.length) : ∀ i, valid (ruleAt rs i) z := by
  intro i
  by_cases hi : i < rs.length
  · have hi' : i < (rs.zip cs).length := by simp [len] at *; omega
    have eq := (List.all_eq_true.mp ok _ (List.getElem_mem hi'))
    simp only [List.get_eq_getElem,List.getElem_zip,decide_eq_true_eq] at eq
    obtain ⟨hne,he⟩ := eq
    have hv := cut_valid hb hs _ _ hne cs[i]
    rw [he] at hv
    simpa [ruleAt,List.getD,hi] using hv
  · simp [ruleAt,List.getD,hi,valid]

abbrev Witnesses := List (Weights × Weights)
def testAt (b next : Box) (rs : List Rule) (ws : Witnesses) (k : I) : Bool :=
  let old := atCoord b k
  let new := atCoord next k
  let w := ws.getD k.val ([],[])
  (decide (new.1 ≤ old.1) || testBound b rs w.1 k 1 new.1) &&
    (decide (old.2 ≤ new.2) || testBound b rs w.2 k (-1) (-new.2))

theorem step_valid {b z} (next : Box) (rs : List Rule) (cs : List Cut) (ws : Witnesses)
    (hb : encl b z) (hs : apart z)
    (rules : (rs.zip cs).all (fun (r,c) => decide (r.i ≠ r.j ∧ cutRow b r.i r.j c = r)) = true)
    (len : rs.length = cs.length) (checks : ∀ k, testAt b next rs ws k = true) : encl next z := by
  have hrs := valid_rules hb hs rs cs rules len
  intro k
  obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp (checks k)
  constructor
  · rcases Bool.or_eq_true_iff.mp hl with h|h
    · exact le_trans (by exact_mod_cast of_decide_eq_true h) (hb k).1
    · simpa using bound_valid hb hrs _ _ _ _ h
  · rcases Bool.or_eq_true_iff.mp hh with h|h
    · exact le_trans (hb k).2 (by exact_mod_cast of_decide_eq_true h)
    · have h' := bound_valid hb hrs _ _ _ _ h
      simpa using h'

end PackingResearch.Twelve.BottomGrid.SevenBounds

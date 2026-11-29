import PackingResearch.Twelve

namespace PackingResearch.Twelve

/-- Localize six arbitrary points in a strip, allowing an excess width η.
The permutation orders them from bottom to top; l and r give the two
alternating column positions of the reference ladder. -/
theorem six_strip_localization (x y : Fin 6 → ℝ) {a η : ℝ}
    (slack : 0 ≤ η ∧ η ≤ 1/100)
    (walls : ∀ i, a ≤ x i ∧ x i ≤ a+5+η ∧ 0 ≤ y i ∧ y i ≤ 15)
    (sep : ∀ i j, i ≠ j → 34 ≤ (x j-x i)^2 + (y j-y i)^2) :
    ∃ (s : Equiv.Perm (Fin 6)) (l r : ℝ),
      ((l = a ∧ r = a+5) ∨ (l = a+5 ∧ r = a)) ∧
      ∀ k, |y (s k)-3*(k.val:ℝ)| ≤ 10*η ∧
        |x (s k)-(if k.val % 2 = 0 then l else r)| ≤ 7*η := by
  classical
  let s := Tuple.sort y
  let X (i : Fin 6) := x (s i)
  let Y (i : Fin 6) := y (s i)
  have hη := slack.1
  have hη' := slack.2
  have horizontal (i) : a ≤ X i ∧ X i ≤ a+5+η :=
    ⟨(walls (s i)).1,(walls (s i)).2.1⟩
  have step (k : Fin 5) : 3-2*η ≤ Y k.succ-Y k.castSucc := by
    have order : Y k.castSucc ≤ Y k.succ := Tuple.monotone_sort y (by
      change k.val ≤ k.val+1
      omega)
    have h := sep (s k.castSucc) (s k.succ) (s.injective.ne (by intro e; have := congrArg Fin.val e; simp at this))
    change 34 ≤ (X k.succ-X k.castSucc)^2 + (Y k.succ-Y k.castSucc)^2 at h
    have hx : |X k.succ-X k.castSucc| ≤ 5+η := by
      rw [abs_le]; constructor <;> linarith [(horizontal k.succ).1,(horizontal k.succ).2,
        (horizontal k.castSucc).1,(horizontal k.castSucc).2]
    have xx := (sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ 5+η)).2 hx
    rw [sq_abs] at xx
    by_contra! bad
    have yy := (sq_lt_sq₀ (sub_nonneg.mpr order) (by linarith : 0 ≤ 3-2*η)).2 bad
    nlinarith only [h,xx,yy,mul_nonneg hη (show 0 ≤ 2-5*η by linarith)]
  have s0 := step 0
  have s1 := step 1
  have s2 := step 2
  have s3 := step 3
  have s4 := step 4
  have bot : 0 ≤ Y 0 := (walls _).2.2.1
  have top : Y 5 ≤ 15 := (walls _).2.2.2
  have height (i : Fin 6) : |Y i-3*(i.val:ℝ)| ≤ 10*η := by
    fin_cases i <;> norm_num [abs_le] <;> constructor <;> linarith!
  have wide (k : Fin 5) : 5-6*η ≤ |X k.succ-X k.castSucc| := by
    have upper : Y k.succ-Y k.castSucc ≤ 3+8*η := by fin_cases k <;> linarith!
    have lower := step k
    have yy := (sq_le_sq₀ (show 0 ≤ Y k.succ-Y k.castSucc by linarith)
      (show 0 ≤ 3+8*η by linarith)).2 upper
    have h := sep (s k.castSucc) (s k.succ) (s.injective.ne (by intro e; have := congrArg Fin.val e; simp at this))
    change 34 ≤ (X k.succ-X k.castSucc)^2 + (Y k.succ-Y k.castSucc)^2 at h
    by_contra! bad
    have xx := (sq_lt_sq₀ (abs_nonneg _) (show 0 ≤ 5-6*η by linarith)).2 bad
    rw [sq_abs] at xx
    nlinarith only [h,xx,yy,mul_nonneg hη (show 0 ≤ 12-100*η by linarith)]
  let L (i : Fin 6) := |X i-a| ≤ 7*η
  let R (i : Fin 6) := |X i-(a+5)| ≤ 7*η
  have alternating (k : Fin 5) : (L k.castSucc ∧ R k.succ) ∨ (R k.castSucc ∧ L k.succ) := by
    have h := wide k
    rw [le_abs'] at h
    obtain ⟨bl,bu⟩ := horizontal k.castSucc
    obtain ⟨al,au⟩ := horizontal k.succ
    rcases h with h | h
    · right; dsimp [L,R]; rw [abs_le,abs_le]; exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · left; dsimp [L,R]; rw [abs_le,abs_le]; exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have exclusive (i) (hl : L i) (hr : R i) : False := by
    change |X i-a| ≤ _ at hl
    change |X i-(a+5)| ≤ _ at hr
    rw [abs_le] at hl hr
    linarith
  have fromL (k : Fin 5) (hl : L k.castSucc) : R k.succ :=
    (alternating k).elim And.right (fun h => (exclusive _ hl h.1).elim)
  have fromR (k : Fin 5) (hr : R k.castSucc) : L k.succ :=
    (alternating k).elim (fun h => (exclusive _ h.1 hr).elim) And.right
  rcases alternating 0 with h | h
  · have c2 := fromR 1 h.2
    have c3 := fromL 2 c2
    have c4 := fromR 3 c3
    have c5 := fromL 4 c4
    refine ⟨s,a,a+5,Or.inl ⟨rfl,rfl⟩,fun k => ⟨height k,?_⟩⟩
    fin_cases k <;> first | exact h.1 | exact h.2 | exact c2 | exact c3 | exact c4 | exact c5
  · have c2 := fromL 1 h.2
    have c3 := fromR 2 c2
    have c4 := fromL 3 c3
    have c5 := fromR 4 c4
    refine ⟨s,a+5,a,Or.inr ⟨rfl,rfl⟩,fun k => ⟨height k,?_⟩⟩
    fin_cases k <;> first | exact h.1 | exact h.2 | exact c2 | exact c3 | exact c4 | exact c5



private def slots (i : Fin 12) : Bool × Fin 6 :=
  (decide (i.val % 2 = 1), ⟨i.val / 2, by have := i.isLt; omega⟩)

/-- A horizontal reflection and a relabelling recover the standard node coordinates. -/
def IsDiamond (x y : Fin 12 → ℝ) : Prop :=
  ∃ (e : Equiv.Perm (Fin 12)) (flip : Bool), ∀ i,
    (if flip then 15 - x (e i) else x (e i)) = (node i).1 ∧ y (e i) = (node i).2

private def nearLadder (x y : Fin 6 → ℝ) (l r : ℝ) : Prop :=
  ∀ k, |y k-3*(k.val:ℝ)| ≤ 1/25 ∧
    |x k-(if k.val % 2 = 0 then l else r)| ≤ 7/250

set_option maxHeartbeats 1000000 in
private theorem canonical (x y : Fin 12 → ℝ) (g : Bool × Fin 6 ≃ Fin 12)
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j-x i)^2+(y j-y i)^2)
    (hl : nearLadder (fun k => x (g (false,k))) (fun k => y (g (false,k))) 0 5)
    (hr : nearLadder (fun k => 15-x (g (true,k))) (fun k => y (g (true,k))) 5 0) :
    ∃ e : Equiv.Perm (Fin 12), ∀ i, x (e i) = (node i).1 ∧ y (e i) = (node i).2 := by
  let e := (Equiv.ofBijective slots (by decide)).trans g
  refine ⟨e, local_unique (x ∘ e) (y ∘ e) (fun i => walls _) (fun i j h => pairs _ _ (e.injective.ne h)) ?_⟩
  intro i
  have left := hl (slots i).2
  have right := hr (slots i).2
  change |x (g (slots i))-((node i).1:ℝ)| < _ ∧ |y (g (slots i))-((node i).2:ℝ)| < _
  fin_cases i <;> norm_num [slots,node, abs_le, abs_lt] at left right ⊢ <;>
    exact ⟨⟨by linarith!, by linarith!⟩, ⟨by linarith!, by linarith!⟩⟩

/-- No assumptions on labelling or occupancy. Each of the twelve coarse cells
has diameter strictly smaller than the critical distance. -/
private theorem split_outer (x y : Fin 12 → ℝ)
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j-x i)^2+(y j-y i)^2)
    (outer : ∀ i, x i ≤ 5+1/250 ∨ 10-1/250 ≤ x i) :
    ∃ g : Bool × Fin 6 ≃ Fin 12, ∀ k,
      x (g (false,k)) ≤ 5+1/250 ∧ 15-x (g (true,k)) ≤ 5+1/250 := by
  classical
  have hit (i) := cover (s := (5:ℝ)/2) (walls i).2.2.1 6 (by decide)
      (show y i ≤ 6*(5/2:ℝ) by linarith [(walls i).2.2.2])
  choose level hlevel using hit
  let side (i : Fin 12) := decide (5+1/250 < x i)
  let label (i : Fin 12) := (side i, level i)
  have xb (i) : (if side i then 10-1/250 else 0) ≤ x i ∧
      x i ≤ (if side i then 10-1/250 else 0) + (5+1/250) := by
    by_cases h : 5+1/250 < x i
    · have hs : side i = true := decide_eq_true h
      rw [hs]; simp only [↓reduceIte]; exact ⟨(outer i).resolve_left (not_le.mpr h),by linarith [(walls i).2.1]⟩
    · have hs : side i = false := decide_eq_false h
      rw [hs]; simpa only [Bool.false_eq_true, ↓reduceIte,zero_add] using And.intro (walls i).1 (le_of_not_gt h)
  have inj : Function.Injective label := by
    intro i j eq
    have hs : side i = side j := congrArg Prod.fst eq
    have hk : level i = level j := congrArg Prod.snd eq
    have bx := xb i
    rw [hs] at bx
    have xx := sq_span (xb j) bx
    have by' (k) : (level k).val*(5/2:ℝ) ≤ y k ∧ y k ≤ (level k).val*(5/2:ℝ)+(5/2) := by
      obtain ⟨l,r⟩ := hlevel k
      exact ⟨l,by linarith⟩
    have bi := by' i
    rw [hk] at bi
    have yy := sq_span (by' j) bi
    by_contra hij
    linarith only [xx,yy,pairs i j hij]
  let g := (Equiv.ofBijective label ((Fintype.bijective_iff_injective_and_card label).2
    ⟨inj,by decide⟩)).symm
  refine ⟨g,fun k => ?_⟩
  have h (b : Bool) : side (g (b,k)) = b := congrArg Prod.fst (g.symm_apply_apply (b,k))
  have bl := xb (g (false,k))
  have br := xb (g (true,k))
  simp only [h, Bool.false_eq_true, ↓reduceIte] at bl br
  constructor <;> linarith



private theorem sorted_ladder (x y : Fin 6 → ℝ)
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 5+1/250 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j-x i)^2+(y j-y i)^2) :
    ∃ s : Equiv.Perm (Fin 6), nearLadder (x ∘ s) (y ∘ s) 0 5 ∨
      nearLadder (x ∘ s) (y ∘ s) 5 0 := by
  obtain ⟨s,l,r,orientation,err⟩ := six_strip_localization x y
    (a := 0) (η := 1/250) (by norm_num) (by simpa using walls) pairs
  refine ⟨s,?_⟩
  rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left; intro k; convert err k using 1 <;> norm_num [Function.comp_def]
  · right; intro k; convert err k using 1 <;> norm_num [Function.comp_def]

/-- A single empty central interval in the x projection suffices to recover
the exact packing, with no information about any y coordinate. -/
theorem central_gap_unique (x y : Fin 12 → ℝ)
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j-x i)^2+(y j-y i)^2)
    (outer : ∀ i, x i ≤ 5+1/250 ∨ 10-1/250 ≤ x i) : IsDiamond x y := by
  obtain ⟨base,split⟩ := split_outer x y walls pairs outer
  let X (b : Bool) (k : Fin 6) := if b then 15-x (base (b,k)) else x (base (b,k))
  let Y (b : Bool) (k : Fin 6) := y (base (b,k))
  have bounds (b k) : 0 ≤ X b k ∧ X b k ≤ 5+1/250 ∧ 0 ≤ Y b k ∧ Y b k ≤ 15 := by
    cases b
    · exact ⟨(walls _).1,(split k).1,(walls _).2.2⟩
    · exact ⟨sub_nonneg.mpr (walls _).2.1,(split k).2,(walls _).2.2⟩
  have sep (b i j) (h : i ≠ j) : 34 ≤ (X b j-X b i)^2+(Y b j-Y b i)^2 := by
    have hn : base (b,i) ≠ base (b,j) := base.injective.ne (by simp [h])
    cases b <;> dsimp [X,Y] <;> nlinarith only [pairs _ _ hn]
  choose s hs using fun b => sorted_ladder (X b) (Y b) (bounds b) (sep b)
  let g := (Equiv.prodCongrRight s).trans base
  have clash (k : Fin 6) (hL : |x (g (false,k))-5| ≤ 7/250)
      (hR : |15-x (g (true,k))-5| ≤ 7/250)
      (vL : |y (g (false,k))-3*(k.val:ℝ)| ≤ 1/25)
      (vR : |y (g (true,k))-3*(k.val:ℝ)| ≤ 1/25) : False := by
    rw [abs_le] at hL hR vL vR
    have xx := sq_span (a := x (g (true,k))) (b := x (g (false,k))) (lo := 49/10) (w := 52/10)
      (by constructor <;> linarith) (by constructor <;> linarith)
    have yy := sq_span (a := y (g (true,k))) (b := y (g (false,k))) (lo := 3*(k.val:ℝ)-1/25) (w := 2/25)
      (by constructor <;> linarith) (by constructor <;> linarith)
    linarith only [xx,yy,pairs _ _ (g.injective.ne (show (false,k) ≠ (true,k) by simp))]
  rcases hs false with hL | hL <;> rcases hs true with hR | hR
  · exact (clash 1 (hL 1).2 (hR 1).2 (hL 1).1 (hR 1).1).elim
  · obtain ⟨e,he⟩ := canonical x y g walls pairs hL hR
    exact ⟨e,false,he⟩
  · let swap := (Equiv.prodCongr (Equiv.swap false true) (Equiv.refl (Fin 6))).trans g
    have wb (i) : 0 ≤ 15-x i ∧ 15-x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15 :=
      ⟨by linarith [(walls i).2.1], by linarith [(walls i).1],(walls i).2.2⟩
    have sb (i j) (h : i ≠ j) : 34 ≤ (15-x j-(15-x i))^2+(y j-y i)^2 := by nlinarith only [pairs i j h]
    have left : nearLadder (fun k => 15-x (swap (false,k))) (fun k => y (swap (false,k))) 0 5 := hR
    have right : nearLadder (fun k => 15-(15-x (swap (true,k)))) (fun k => y (swap (true,k))) 5 0 := by
      intro k
      change |y (g (false,k)) - _| ≤ _ ∧ |15-(15-x (g (false,k))) - _| ≤ _
      rw [sub_sub_cancel]
      exact hL k
    obtain ⟨e,he⟩ := canonical _ y swap wb sb left right
    exact ⟨e,true,he⟩
  · exact (clash 0 (hL 0).2 (hR 0).2 (hL 0).1 (hR 0).1).elim



-- Every height lies within three units of each alternating triple of levels.
private theorem near_level {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 15) (even : Bool) :
    ∃ k : Fin 6, decide (k.val % 2 = 0) = even ∧ |z-3*(k.val:ℝ)| ≤ 3 := by
  cases even
  · by_cases h : z ≤ 6
    · exact ⟨1,by decide,by norm_num [abs_le]; constructor <;> linarith⟩
    by_cases t : z ≤ 12
    · exact ⟨3,by decide,by norm_num [abs_le]; constructor <;> linarith⟩
    exact ⟨5,by decide,by norm_num [abs_le]; constructor <;> linarith⟩
  · by_cases h : z ≤ 3
    · exact ⟨0,by decide,by norm_num [abs_le]; constructor <;> linarith⟩
    by_cases t : z ≤ 9
    · exact ⟨2,by decide,by norm_num [abs_le]; constructor <;> linarith⟩
    exact ⟨4,by decide,by norm_num [abs_le]; constructor <;> linarith⟩

-- Six separated points at heights in [0,15] need horizontal span at least 5.
private theorem six_width (x y : Fin 6 → ℝ) {a b : ℝ}
    (w : ∀ i, a ≤ x i ∧ x i ≤ b ∧ 0 ≤ y i ∧ y i ≤ 15)
    (sep : ∀ i j, i ≠ j → 34 ≤ (x j-x i)^2+(y j-y i)^2) : 5 ≤ b-a := by
  have hit (i) := cover (s := (3:ℝ)) (w i).2.2.1 5 (by decide)
      (show y i ≤ 5*3 by linarith [(w i).2.2.2])
  choose label bounds using hit
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by decide)
  have yb (k) : (label k).val*(3:ℝ) ≤ y k ∧ y k ≤ (label k).val*(3:ℝ)+3 := by
    obtain ⟨l,r⟩ := bounds k
    exact ⟨l,by linarith⟩
  have yi := yb i
  rw [eq] at yi
  have yy := sq_span (yb j) yi
  have xb (k) : a ≤ x k ∧ x k ≤ a+(b-a) := ⟨(w k).1, by linarith [(w k).2.1]⟩
  have xx := sq_span (xb j) (xb i)
  have hab : 0 ≤ b-a := by linarith [(w i).1,(w i).2.1]
  exact (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 5) hab).mp (by linarith only [xx,yy,sep i j hij])

/-- A condition on the x projection of just six unlabelled points suffices.
The remaining six points and all twelve heights are unrestricted. -/
theorem one_strip_unique (x y : Fin 12 → ℝ)
    (walls : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (pairs : ∀ i j, i ≠ j → 34 ≤ (x j-x i)^2+(y j-y i)^2)
    (S : Finset (Fin 12)) (card : S.card = 6) {a : ℝ}
    (inside : ∀ i ∈ S, a ≤ x i ∧ x i ≤ a+5+1/6000) : IsDiamond x y := by
  classical
  let f := (S.equivFinOfCardEq card).symm
  let T := Sᶜ
  have cardT : T.card = 6 := by simp [T,Finset.card_compl,card]
  let t := (T.equivFinOfCardEq cardT).symm
  let u (i : Fin 6) : Fin 12 := f i
  let v (i : Fin 6) : Fin 12 := t i
  have inS (i) : u i ∈ S := (f i).property
  have outS (i) : v i ∉ S := Finset.mem_compl.mp (t i).property
  have injU : Function.Injective u := Subtype.val_injective.comp f.injective
  have injV : Function.Injective v := Subtype.val_injective.comp t.injective
  have strip (i) : a ≤ x (u i) ∧ x (u i) ≤ a+5+1/6000 ∧
      0 ≤ y (u i) ∧ y (u i) ≤ 15 :=
    ⟨(inside _ (inS i)).1,(inside _ (inS i)).2,(walls _).2.2⟩
  obtain ⟨s,l,r,orient,err⟩ := six_strip_localization (x ∘ u) (y ∘ u)
      (a := a) (η := 1/6000) (by norm_num) strip (fun i j h => pairs _ _ (injU.ne h))
  have col (i) (hi : i ∉ S) (b : Bool) : 5-14/6000 ≤
      |x i-(if b then l else r)| := by
    obtain ⟨k,hk,hh⟩ := near_level (walls i).2.2 b
    have h := err k
    change |y (u (s k))-3*(k.val:ℝ)| ≤ _ ∧ |x (u (s k)) - _| ≤ _ at h
    have hcol : (if k.val % 2 = 0 then l else r) = (if b then l else r) := by
      rw [← hk]; split <;> simp_all
    rw [hcol] at h
    have hn : u (s k) ≠ i := fun eq => hi (eq ▸ inS (s k))
    obtain ⟨hy,hx⟩ := h
    rw [abs_le] at hy hx hh
    by_contra! bad
    rw [abs_lt] at bad
    have xx : |x i-x (u (s k))| < 5-7/6000 := by rw [abs_lt]; constructor <;> linarith
    have yy : |y i-y (u (s k))| ≤ 3+10/6000 := by rw [abs_le]; constructor <;> linarith
    have X := (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5-7/6000)).2 xx
    have Y := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3+10/6000)).2 yy
    rw [sq_abs] at X Y
    linarith only [X,Y,pairs _ _ hn]
  have outside (i) (hi : i ∉ S) : x i ≤ a-5+14/6000 ∨ a+10-14/6000 ≤ x i := by
    have hl := col i hi true
    have hr := col i hi false
    simp only [Bool.false_eq_true, ↓reduceIte] at hl hr
    rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rw [le_abs'] at hl hr <;> rcases hl with hl | hl <;> rcases hr with hr | hr <;>
      first | left; linarith | right; linarith
  have selected (i) (hi : i ∈ S) : |x i-a| ≤ 7/6000 ∨ |x i-(a+5)| ≤ 7/6000 := by
    obtain ⟨k,hk⟩ := (s.trans f).surjective ⟨i,hi⟩
    have eq : u (s k) = i := congrArg Subtype.val hk
    have h := (err k).2
    change |x (u (s k))-(if _ then l else r)| ≤ _ at h
    rw [eq] at h
    rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> split at h <;>
      first | left; linarith only [h] | right; linarith only [h]
  have width (lo hi : ℝ) (h : ∀ k, lo ≤ x (v k) ∧ x (v k) ≤ hi) : 5 ≤ hi-lo :=
    six_width (x ∘ v) (y ∘ v) (fun k => ⟨(h k).1,(h k).2,(walls _).2.2⟩)
      (fun i j n => pairs _ _ (injV.ne n))
  -- Either the complementary six lie on one side, or both side corridors meet the square.
  have placement : a ≤ 14/6000 ∨ 10-14/6000 ≤ a ∨
      (5-14/6000 ≤ a ∧ a ≤ 5+14/6000) := by
    by_cases lft : ∃ i, i ∉ S ∧ x i ≤ a-5+14/6000
    · obtain ⟨i,_,hi⟩ := lft
      by_cases rgt : ∃ j, j ∉ S ∧ a+10-14/6000 ≤ x j
      · obtain ⟨j,_,hj⟩ := rgt
        exact Or.inr (Or.inr ⟨by linarith [(walls i).1],by linarith [(walls j).2.1]⟩)
      · have w := width 0 (a-5+14/6000) (fun k => ⟨(walls _).1,
          (outside _ (outS k)).resolve_right (fun h => rgt ⟨_,outS k,h⟩)⟩)
        right; left; linarith
    · have w := width (a+10-14/6000) 15 (fun k => ⟨(outside _ (outS k)).resolve_left
          (fun h => lft ⟨_,outS k,h⟩),(walls _).2.1⟩)
      left; linarith
  have aw : -1/6000 ≤ a ∧ a ≤ 10 := by
    have lo := six_width (x ∘ u) (y ∘ u) (a := 0) (b := a+5+1/6000)
      (fun k => ⟨(walls _).1,(strip k).2⟩) (fun i j h => pairs _ _ (injU.ne h))
    have hi := six_width (x ∘ u) (y ∘ u) (a := a) (b := 15)
      (fun k => ⟨(strip k).1,(walls _).2.1,(walls _).2.2⟩) (fun i j h => pairs _ _ (injU.ne h))
    constructor <;> linarith
  apply central_gap_unique x y walls pairs
  intro i
  by_cases hi : i ∈ S
  · rcases selected i hi with h | h <;> rw [abs_le] at h <;>
      rcases placement with p | p | p <;> first | left; linarith | right; linarith
  · rcases outside i hi with h | h <;> rcases placement with p | p | p <;>
      first | left; linarith | right; linarith



def HasSixInStrip (z : Fin 12 → ℝ) : Prop :=
  ∃ (S : Finset (Fin 12)) (a : ℝ), S.card = 6 ∧ ∀ i ∈ S, a ≤ z i ∧ z i ≤ a+5+1/6000

/-- The strip test consists of just seven consecutive spans in sorted order. -/
theorem strip_iff_sorted_span (z : Fin 12 → ℝ) :
    HasSixInStrip z ↔ ∃ k : Fin 7,
      z (Tuple.sort z ⟨k.val+5,by have := k.isLt; omega⟩) -
      z (Tuple.sort z ⟨k.val,by have := k.isLt; omega⟩) ≤ 5+1/6000 := by
  classical
  let s := Tuple.sort z
  have order {i j : Fin 12} (h : i ≤ j) : z (s i) ≤ z (s j) := Tuple.monotone_sort z h
  constructor
  · rintro ⟨S,a,card,hS⟩
    let ranks := S.map s.symm.toEmbedding
    let f := ranks.orderIsoOfFin (show ranks.card = 6 by simp [ranks,card])
    let rank (i : Fin 6) : Fin 12 := (f i).val
    have strict : StrictMono rank := fun i j h => f.strictMono h
    have first_last : (rank 0).val+5 ≤ (rank 5).val := by
      have go (i : Fin 5) : (rank i.castSucc).val < (rank i.succ).val :=
        strict (by change i.val < i.val+1; omega)
      have h0 := go 0
      have h1 := go 1
      have h2 := go 2
      have h3 := go 3
      have h4 := go 4
      change (rank 0).val < (rank 1).val at h0
      change (rank 1).val < (rank 2).val at h1
      change (rank 2).val < (rank 3).val at h2
      change (rank 3).val < (rank 4).val at h3
      change (rank 4).val < (rank 5).val at h4
      omega
    have inside (i) : s (rank i) ∈ S := by
      obtain ⟨j,mem,eq⟩ := Finset.mem_map.mp (f i).property
      change s.symm j = rank i at eq
      simpa [← eq] using mem
    have last := (rank 5).isLt
    refine ⟨⟨(rank 0).val,by omega⟩,?_⟩
    have upper := order (i := ⟨(rank 0).val+5,by omega⟩) (j := rank 5) first_last
    change z (s _) - z (s (rank 0)) ≤ _
    linarith [(hS _ (inside 0)).1,(hS _ (inside 5)).2]
  · rintro ⟨k,h⟩
    let pos (i : Fin 6) : Fin 12 := ⟨k.val+i.val,by have := k.isLt; have := i.isLt; omega⟩
    have inj : Function.Injective pos := by
      intro i j eq
      have he := congrArg Fin.val eq
      apply Fin.ext
      simpa [pos] using he
    let f : Fin 6 ↪ Fin 12 := ⟨s ∘ pos,s.injective.comp inj⟩
    refine ⟨Finset.univ.map f,z (s (pos 0)),by simp,?_⟩
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    have hl := order (i := pos 0) (j := pos i) (by change k.val+0 ≤ k.val+i.val; omega)
    have hr := order (i := pos i) (j := pos 5) (by change k.val+i.val ≤ k.val+5; have := i.isLt; omega)
    change z (s (pos 5)) - z (s (pos 0)) ≤ _ at h
    exact ⟨hl,by change z (s (pos i)) ≤ _; linarith⟩

/-- The only unproved input here is the one-dimensional strip alternative.
This implication transports it to the original unit-square disk model. -/
theorem optimal_of_strip_alternative
    (locate : ∀ x y : Fin 12 → ℝ,
      (∀ i, 0 < x i ∧ x i < 15 ∧ 0 < y i ∧ y i < 15) →
      (∀ i j, i ≠ j → 34 < (x j-x i)^2+(y j-y i)^2) →
      HasSixInStrip x ∨ HasSixInStrip y) : IsOptimal 12 radius := by
  refine ⟨feasible, ?_⟩
  rintro r ⟨p,hr,walls,pairs⟩
  by_contra! better
  have hu : 0 < unit := by unfold unit; positivity
  have scale : 15*unit+2*radius = 1 := by unfold radius unit; field_simp
  let x (i : Fin 12) := ((p i).1-radius)/unit
  let y (i : Fin 12) := ((p i).2-radius)/unit
  have w (i) : 0 < x i ∧ x i < 15 ∧ 0 < y i ∧ y i < 15 := by
    obtain ⟨a,b,c,d⟩ := walls i
    dsimp [x,y]
    exact ⟨div_pos (by linarith) hu,(div_lt_iff₀ hu).2 (by linarith),
      div_pos (by linarith) hu,(div_lt_iff₀ hu).2 (by linarith)⟩
  have d (i j) (hn : i ≠ j) : 34 < (x j-x i)^2+(y j-y i)^2 := by
    have rr : (2*radius)^2 = 34*unit^2 := by
      unfold radius
      ring_nf
      nlinarith only [congrArg (fun z : ℝ => unit^2*z) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 34))]
    have hpos : 0 ≤ radius := by unfold radius; positivity
    have larger := (sq_lt_sq₀ hpos hr).2 better
    dsimp [x,y]
    rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div, lt_div_iff₀ (sq_pos_of_pos hu)]
    nlinarith only [pairs j i hn.symm,rr,larger]
  have contradiction (X Y : Fin 12 → ℝ)
      (hw : ∀ i, 0 < X i ∧ X i < 15 ∧ 0 < Y i ∧ Y i < 15)
      (hd : ∀ i j, i ≠ j → 34 < (X j-X i)^2+(Y j-Y i)^2)
      (strip : HasSixInStrip X) : False := by
    obtain ⟨S,a,card,inside⟩ := strip
    obtain ⟨e,b,eq⟩ := one_strip_unique X Y
      (fun i => ⟨(hw i).1.le,(hw i).2.1.le,(hw i).2.2.1.le,(hw i).2.2.2.le⟩)
      (fun i j h => (hd i j h).le) S card inside
    have h := (eq 0).2
    norm_num [node] at h
    linarith [(hw (e 0)).2.2.1]
  rcases locate x y w d with h | h
  · exact contradiction x y w d h
  · exact contradiction y x (fun i => ⟨(w i).2.2.1,(w i).2.2.2,(w i).1,(w i).2.1⟩)
      (fun i j h => by simpa only [add_comm] using d i j h) h

/-- In a 5 by 5 cell, both coordinate differences of a separated pair are at least 3. -/
theorem double_cell {dx dy : ℝ} (hx : |dx| ≤ 5) (hy : |dy| ≤ 5)
    (sep : 34 ≤ dx^2+dy^2) : 3 ≤ |dx| ∧ 3 ≤ |dy| := by
  have xx := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5)).2 hx
  have yy := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5)).2 hy
  constructor <;> apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp <;>
    simp only [sq_abs] at * <;> linarith

/-- Two points assigned to the same grid vertex by opposite-corner constraints
cannot both occur, even if they belong to different coarse cells. -/
theorem corner_conflict {x y X Y a b : ℝ} (hx : |x-a| ≤ 2) (hy : |y-b| ≤ 2)
    (hX : |X-a| ≤ 2) (hY : |Y-b| ≤ 2) : (x-X)^2+(y-Y)^2 < 34 := by
  rw [abs_le] at hx hy hX hY
  have xx := sq_span (a := x) (b := X) (lo := a-2) (w := 4)
    (by constructor <;> linarith) (by constructor <;> linarith)
  have yy := sq_span (a := y) (b := Y) (lo := b-2) (w := 4)
    (by constructor <;> linarith) (by constructor <;> linarith)
  linarith

end PackingResearch.Twelve

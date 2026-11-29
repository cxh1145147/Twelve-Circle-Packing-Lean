import PackingResearch.TwelveLocalization

namespace PackingResearch.Twelve

def Q : Nat := 2000
def T : Nat := 34 * Q * Q

inductive Idx : Type
  | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8 | i9 | i10 | i11
  deriving DecidableEq, Repr

def Idx.toFin : Idx → Fin 12
  | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3
  | .i4 => 4 | .i5 => 5 | .i6 => 6 | .i7 => 7
  | .i8 => 8 | .i9 => 9 | .i10 => 10 | .i11 => 11

def Idx.ofFin (k : Fin 12) : Idx :=
  match k.val with
  | 0 => .i0 | 1 => .i1 | 2 => .i2 | 3 => .i3
  | 4 => .i4 | 5 => .i5 | 6 => .i6 | 7 => .i7
  | 8 => .i8 | 9 => .i9 | 10 => .i10 | _ => .i11

theorem Idx.toFin_ofFin (k : Fin 12) : (Idx.ofFin k).toFin = k := by
  fin_cases k <;> rfl

theorem Idx.ofFin_toFin (i : Idx) : Idx.ofFin i.toFin = i := by
  cases i <;> rfl

theorem Idx.toFin_injective : Function.Injective Idx.toFin := by
  intro a b h
  have := congrArg Idx.ofFin h
  simpa [Idx.ofFin_toFin] using this

def allIdx : List Idx :=
  [.i0, .i1, .i2, .i3, .i4, .i5, .i6, .i7, .i8, .i9, .i10, .i11]

theorem mem_allIdx (i : Idx) : i ∈ allIdx := by
  cases i <;> simp [allIdx]

inductive Side : Type
  | xlo | xhi | ylo | yhi
  deriving DecidableEq, Repr

structure Box where
  xlo : Nat
  xhi : Nat
  ylo : Nat
  yhi : Nat
  deriving DecidableEq, Repr

structure Boxes where
  b0 : Box
  b1 : Box
  b2 : Box
  b3 : Box
  b4 : Box
  b5 : Box
  b6 : Box
  b7 : Box
  b8 : Box
  b9 : Box
  b10 : Box
  b11 : Box
  deriving DecidableEq, Repr

def Boxes.get (bs : Boxes) : Idx → Box
  | .i0 => bs.b0 | .i1 => bs.b1 | .i2 => bs.b2 | .i3 => bs.b3
  | .i4 => bs.b4 | .i5 => bs.b5 | .i6 => bs.b6 | .i7 => bs.b7
  | .i8 => bs.b8 | .i9 => bs.b9 | .i10 => bs.b10 | .i11 => bs.b11

def Boxes.set (bs : Boxes) (i : Idx) (b : Box) : Boxes :=
  match bs with
  | ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ =>
    match i with
    | .i0 => ⟨b, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
    | .i1 => ⟨b0, b, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
    | .i2 => ⟨b0, b1, b, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
    | .i3 => ⟨b0, b1, b2, b, b4, b5, b6, b7, b8, b9, b10, b11⟩
    | .i4 => ⟨b0, b1, b2, b3, b, b5, b6, b7, b8, b9, b10, b11⟩
    | .i5 => ⟨b0, b1, b2, b3, b4, b, b6, b7, b8, b9, b10, b11⟩
    | .i6 => ⟨b0, b1, b2, b3, b4, b5, b, b7, b8, b9, b10, b11⟩
    | .i7 => ⟨b0, b1, b2, b3, b4, b5, b6, b, b8, b9, b10, b11⟩
    | .i8 => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b, b9, b10, b11⟩
    | .i9 => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b, b10, b11⟩
    | .i10 => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b, b11⟩
    | .i11 => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b⟩

theorem Boxes.get_set_same (bs : Boxes) (i : Idx) (b : Box) :
    (bs.set i b).get i = b := by
  cases bs; cases i <;> rfl

theorem Boxes.get_set_ne (bs : Boxes) {i j : Idx} (h : i ≠ j) (b : Box) :
    (bs.set i b).get j = bs.get j := by
  cases bs; cases i <;> cases j <;> first | exact (h rfl).elim | rfl

structure Op where
  i : Idx
  j : Idx
  s : Side
  v : Nat
  deriving DecidableEq, Repr

structure Perm12 where
  p0 : Idx
  p1 : Idx
  p2 : Idx
  p3 : Idx
  p4 : Idx
  p5 : Idx
  p6 : Idx
  p7 : Idx
  p8 : Idx
  p9 : Idx
  p10 : Idx
  p11 : Idx
  deriving DecidableEq, Repr

def Perm12.get (pm : Perm12) : Idx → Idx
  | .i0 => pm.p0 | .i1 => pm.p1 | .i2 => pm.p2 | .i3 => pm.p3
  | .i4 => pm.p4 | .i5 => pm.p5 | .i6 => pm.p6 | .i7 => pm.p7
  | .i8 => pm.p8 | .i9 => pm.p9 | .i10 => pm.p10 | .i11 => pm.p11

def Perm12.isInj (pm : Perm12) : Bool :=
  allIdx.all fun i => allIdx.all fun j => (i == j) || (pm.get i != pm.get j)

noncomputable def Perm12.toEquiv (pm : Perm12) (h : pm.isInj = true) : Equiv.Perm (Fin 12) :=
  let f : Fin 12 → Fin 12 := fun k => (pm.get (Idx.ofFin k)).toFin
  have hinj : Function.Injective f := by
    intro a b hab
    have hidx : pm.get (Idx.ofFin a) = pm.get (Idx.ofFin b) := Idx.toFin_injective hab
    have hall : ∀ i j : Idx, i = j ∨ pm.get i ≠ pm.get j := by
      intro i j
      have hi := List.all_eq_true.mp h i (mem_allIdx i)
      have hj := List.all_eq_true.mp hi j (mem_allIdx j)
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hj
      exact hj
    rcases hall (Idx.ofFin a) (Idx.ofFin b) with heq | hne
    · have := congrArg Idx.toFin heq
      simpa [Idx.toFin_ofFin] using this
    · exact (hne hidx).elim
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, rfl⟩)

def inBox (b : Box) (x y : ℝ) : Prop :=
  (b.xlo : ℝ) ≤ (Q : ℝ) * x ∧ (Q : ℝ) * x ≤ (b.xhi : ℝ) ∧
  (b.ylo : ℝ) ≤ (Q : ℝ) * y ∧ (Q : ℝ) * y ≤ (b.yhi : ℝ)

def inBoxes (bs : Boxes) (x y : Fin 12 → ℝ) : Prop :=
  ∀ i : Idx, inBox (bs.get i) (x i.toFin) (y i.toFin)

def pairTooClose (a b : Box) : Bool :=
  let d1 := Nat.sub a.xhi b.xlo
  let d2 := Nat.sub b.xhi a.xlo
  let dx := if Nat.ble d2 d1 then d1 else d2
  let e1 := Nat.sub a.yhi b.ylo
  let e2 := Nat.sub b.yhi a.ylo
  let dy := if Nat.ble e2 e1 then e1 else e2
  Nat.blt (Nat.add (Nat.mul dx dx) (Nat.mul dy dy)) 136000000

private theorem sq_diff_le_max_sub {a1 b1 a2 b2 : Nat} {u v : ℝ}
    (hu : (a1 : ℝ) ≤ u ∧ u ≤ (b1 : ℝ)) (hv : (a2 : ℝ) ≤ v ∧ v ≤ (b2 : ℝ)) :
    (u - v) ^ 2 ≤ ((if Nat.ble (b2 - a1) (b1 - a2) then b1 - a2 else b2 - a1 : Nat) : ℝ) ^ 2 := by
  have h1 : u - v ≤ ((b1 - a2 : Nat) : ℝ) := by
    by_cases h : a2 ≤ b1
    · rw [Nat.cast_sub h]; linarith
    · have : b1 - a2 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      rw [this]; push_cast
      have : (b1 : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast (le_of_not_ge h)
      linarith
  have h2 : v - u ≤ ((b2 - a1 : Nat) : ℝ) := by
    by_cases h : a1 ≤ b2
    · rw [Nat.cast_sub h]; linarith
    · have : b2 - a1 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      rw [this]; push_cast
      have : (b2 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast (le_of_not_ge h)
      linarith
  split_ifs with hble
  · have hle : b2 - a1 ≤ b1 - a2 := Nat.ble_eq.mp hble
    have hleR : ((b2 - a1 : Nat) : ℝ) ≤ ((b1 - a2 : Nat) : ℝ) := by exact_mod_cast hle
    have hp1 : 0 ≤ ((b1 - a2 : Nat) : ℝ) - (u - v) := by linarith
    have hp2 : 0 ≤ ((b1 - a2 : Nat) : ℝ) + (u - v) := by linarith
    nlinarith only [mul_nonneg hp1 hp2]
  · have hlt : b1 - a2 < b2 - a1 := Nat.lt_of_not_ge (fun h => hble (Nat.ble_eq.mpr h))
    have hleR : ((b1 - a2 : Nat) : ℝ) ≤ ((b2 - a1 : Nat) : ℝ) := by exact_mod_cast hlt.le
    have hp1 : 0 ≤ ((b2 - a1 : Nat) : ℝ) - (u - v) := by linarith
    have hp2 : 0 ≤ ((b2 - a1 : Nat) : ℝ) + (u - v) := by linarith
    nlinarith only [mul_nonneg hp1 hp2]

theorem pairTooClose_sound {a b : Box} {x1 y1 x2 y2 : ℝ}
    (hc : pairTooClose a b = true) (ha : inBox a x1 y1) (hb : inBox b x2 y2) :
    (x1 - x2) ^ 2 + (y1 - y2) ^ 2 < 34 := by
  dsimp [pairTooClose] at hc
  change Nat.blt _ 136000000 = true at hc
  have hltN : (if Nat.ble (b.xhi - a.xlo) (a.xhi - b.xlo) then a.xhi - b.xlo else b.xhi - a.xlo) *
      (if Nat.ble (b.xhi - a.xlo) (a.xhi - b.xlo) then a.xhi - b.xlo else b.xhi - a.xlo) +
      (if Nat.ble (b.yhi - a.ylo) (a.yhi - b.ylo) then a.yhi - b.ylo else b.yhi - a.ylo) *
      (if Nat.ble (b.yhi - a.ylo) (a.yhi - b.ylo) then a.yhi - b.ylo else b.yhi - a.ylo) < 136000000 :=
    Nat.blt_eq.mp hc
  have hltR :
      ((if Nat.ble (b.xhi - a.xlo) (a.xhi - b.xlo) then a.xhi - b.xlo else b.xhi - a.xlo : Nat) : ℝ) ^ 2 +
      ((if Nat.ble (b.yhi - a.ylo) (a.yhi - b.ylo) then a.yhi - b.ylo else b.yhi - a.ylo : Nat) : ℝ) ^ 2 <
      34 * (Q : ℝ) ^ 2 := by
    have h136 : (136000000 : ℝ) = 34 * (Q : ℝ) ^ 2 := by norm_num [Q]
    rw [← h136, sq, sq]
    exact_mod_cast hltN
  have hx := sq_diff_le_max_sub ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩
  have hy := sq_diff_le_max_sub ⟨ha.2.2.1, ha.2.2.2⟩ ⟨hb.2.2.1, hb.2.2.2⟩
  have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := by norm_num [Q]
  have hscale : ((Q : ℝ) * x1 - (Q : ℝ) * x2) ^ 2 + ((Q : ℝ) * y1 - (Q : ℝ) * y2) ^ 2 =
      (Q : ℝ) ^ 2 * ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by ring
  nlinarith only [hx, hy, hltR, hQ2, hscale]

def discardBox (b : Box) (s : Side) (v : Nat) : Box :=
  match s with
  | .xlo => ⟨b.xlo, v, b.ylo, b.yhi⟩
  | .xhi => ⟨v, b.xhi, b.ylo, b.yhi⟩
  | .ylo => ⟨b.xlo, b.xhi, b.ylo, v⟩
  | .yhi => ⟨b.xlo, b.xhi, v, b.yhi⟩

def keepBox (b : Box) (s : Side) (v : Nat) : Box :=
  match s with
  | .xlo => ⟨v, b.xhi, b.ylo, b.yhi⟩
  | .xhi => ⟨b.xlo, v, b.ylo, b.yhi⟩
  | .ylo => ⟨b.xlo, b.xhi, v, b.yhi⟩
  | .yhi => ⟨b.xlo, b.xhi, b.ylo, v⟩

private theorem tighten_sound {bs : Boxes} {x y : Fin 12 → ℝ} (o : Op)
    (hne : o.i ≠ o.j)
    (hkill : pairTooClose (discardBox (bs.get o.i) o.s o.v) (bs.get o.j) = true)
    (hbox : inBoxes bs x y)
    (hpairs : ∀ i j : Fin 12, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    inBox (keepBox (bs.get o.i) o.s o.v) (x o.i.toFin) (y o.i.toFin) := by
  have hi := hbox o.i
  have hj := hbox o.j
  have hsep : 34 ≤ (x o.i.toFin - x o.j.toFin) ^ 2 + (y o.i.toFin - y o.j.toFin) ^ 2 :=
    hpairs o.j.toFin o.i.toFin (fun e => hne (Idx.toFin_injective e.symm))
  rcases o with ⟨i, j, s, v⟩
  dsimp at hi hj hsep hkill ⊢
  cases s
  · rcases le_or_gt (v : ℝ) ((Q : ℝ) * x i.toFin) with hok | hbad
    · exact ⟨hok, hi.2.1, hi.2.2⟩
    · exfalso
      have hdisc : inBox (discardBox (bs.get i) .xlo v) (x i.toFin) (y i.toFin) :=
        ⟨hi.1, hbad.le, hi.2.2⟩
      linarith [pairTooClose_sound hkill hdisc hj, hsep]
  · rcases le_or_gt ((Q : ℝ) * x i.toFin) (v : ℝ) with hok | hbad
    · exact ⟨hi.1, hok, hi.2.2⟩
    · exfalso
      have hdisc : inBox (discardBox (bs.get i) .xhi v) (x i.toFin) (y i.toFin) :=
        ⟨hbad.le, hi.2.1, hi.2.2⟩
      linarith [pairTooClose_sound hkill hdisc hj, hsep]
  · rcases le_or_gt (v : ℝ) ((Q : ℝ) * y i.toFin) with hok | hbad
    · exact ⟨hi.1, hi.2.1, hok, hi.2.2.2⟩
    · exfalso
      have hdisc : inBox (discardBox (bs.get i) .ylo v) (x i.toFin) (y i.toFin) :=
        ⟨hi.1, hi.2.1, hi.2.2.1, hbad.le⟩
      linarith [pairTooClose_sound hkill hdisc hj, hsep]
  · rcases le_or_gt ((Q : ℝ) * y i.toFin) (v : ℝ) with hok | hbad
    · exact ⟨hi.1, hi.2.1, hi.2.2.1, hok⟩
    · exfalso
      have hdisc : inBox (discardBox (bs.get i) .yhi v) (x i.toFin) (y i.toFin) :=
        ⟨hi.1, hi.2.1, hbad.le, hi.2.2.2⟩
      linarith [pairTooClose_sound hkill hdisc hj, hsep]

def applyOps : List Op → Boxes → Option Boxes
  | [], bs => some bs
  | o :: os, bs =>
    if (o.i != o.j) && pairTooClose (discardBox (bs.get o.i) o.s o.v) (bs.get o.j) then
      applyOps os (bs.set o.i (keepBox (bs.get o.i) o.s o.v))
    else
      none

theorem applyOps_sound {ops : List Op} {bs bs' : Boxes} {x y : Fin 12 → ℝ}
    (h : applyOps ops bs = some bs') (hbox : inBoxes bs x y)
    (hpairs : ∀ i j : Fin 12, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    inBoxes bs' x y := by
  induction ops generalizing bs with
  | nil =>
    simp only [applyOps, Option.some.injEq] at h
    simpa [← h] using hbox
  | cons o os ih =>
    dsimp [applyOps] at h
    split_ifs at h with hcond
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    refine ih h ?_
    intro k
    by_cases hk : o.i = k
    · subst hk
      rw [Boxes.get_set_same]
      exact tighten_sound o hcond.1 hcond.2 hbox hpairs
    · rw [Boxes.get_set_ne _ hk]
      exact hbox k

def nodeScaled : Idx → Nat × Nat
  | .i0 => (0, 0)
  | .i1 => (20000, 0)
  | .i2 => (10000, 6000)
  | .i3 => (30000, 6000)
  | .i4 => (0, 12000)
  | .i5 => (20000, 12000)
  | .i6 => (10000, 18000)
  | .i7 => (30000, 18000)
  | .i8 => (0, 24000)
  | .i9 => (20000, 24000)
  | .i10 => (10000, 30000)
  | .i11 => (30000, 30000)

theorem nodeScaled_eq (i : Idx) :
    ((nodeScaled i).1 : ℝ) = (Q : ℝ) * ((node i.toFin).1 : ℝ) ∧
    ((nodeScaled i).2 : ℝ) = (Q : ℝ) * ((node i.toFin).2 : ℝ) := by
  cases i <;> norm_num [nodeScaled, Idx.toFin, node, Q]

def boxNearNode (flip swap : Bool) (b : Box) (nx ny : Nat) : Bool :=
  Nat.ble b.xhi 30000 && Nat.ble b.yhi 30000 &&
  let xlo0 := if swap then b.ylo else b.xlo
  let xhi0 := if swap then b.yhi else b.xhi
  let ylo0 := if swap then b.xlo else b.ylo
  let yhi0 := if swap then b.xhi else b.yhi
  let xlo1 := if flip then Nat.sub 30000 xhi0 else xlo0
  let xhi1 := if flip then Nat.sub 30000 xlo0 else xhi0
  Nat.blt nx (Nat.add xlo1 100) && Nat.blt xhi1 (Nat.add nx 100) &&
  Nat.blt ny (Nat.add ylo0 100) && Nat.blt yhi0 (Nat.add ny 100)

def basinCheck (flip swap : Bool) (pm : Perm12) (bs : Boxes) : Bool :=
  pm.isInj && allIdx.all fun i =>
    let p := nodeScaled i
    boxNearNode flip swap (bs.get (pm.get i)) p.1 p.2

private theorem boxNearNode_sound {flip swap : Bool} {b : Box} {nx ny : Nat} {x y nxR nyR : ℝ}
    (hc : boxNearNode flip swap b nx ny = true)
    (hb : inBox b x y)
    (hnx : (nx : ℝ) = (Q : ℝ) * nxR) (hny : (ny : ℝ) = (Q : ℝ) * nyR) :
    |(if flip then 15 - (if swap then y else x) else (if swap then y else x)) - nxR| < 1 / 20 ∧
    |(if swap then x else y) - nyR| < 1 / 20 := by
  dsimp [boxNearNode] at hc
  simp only [Bool.and_eq_true] at hc
  have bx30 : b.xhi ≤ 30000 := Nat.ble_eq.mp hc.1.1
  have by30 : b.yhi ≤ 30000 := Nat.ble_eq.mp hc.1.2
  have h1' : nx < (if flip then 30000 - (if swap then b.yhi else b.xhi) else (if swap then b.ylo else b.xlo)) + 100 :=
    Nat.blt_eq.mp hc.2.1.1.1
  have h2' : (if flip then 30000 - (if swap then b.ylo else b.xlo) else (if swap then b.yhi else b.xhi)) < nx + 100 :=
    Nat.blt_eq.mp hc.2.1.1.2
  have h3' : ny < (if swap then b.xlo else b.ylo) + 100 := Nat.blt_eq.mp hc.2.1.2
  have h4' : (if swap then b.xhi else b.yhi) < ny + 100 := Nat.blt_eq.mp hc.2.2
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi⟩
  have hbx : (b.xhi : ℝ) ≤ 30000 := by exact_mod_cast bx30
  have hby : (b.yhi : ℝ) ≤ 30000 := by exact_mod_cast by30
  have hQ : (0 : ℝ) < (Q : ℝ) := by norm_num [Q]
  have boundX :
      (Q : ℝ) * (if flip then 15 - (if swap then y else x) else (if swap then y else x)) < (nx : ℝ) + 100 ∧
      (nx : ℝ) - 100 < (Q : ℝ) * (if flip then 15 - (if swap then y else x) else (if swap then y else x)) := by
    cases swap <;> cases flip <;> dsimp at h1' h2' ⊢
    · have a1 : (nx : ℝ) < (b.xlo : ℝ) + 100 := by exact_mod_cast h1'
      have a2 : (b.xhi : ℝ) < (nx : ℝ) + 100 := by exact_mod_cast h2'
      constructor <;> linarith [show (Q : ℝ) = 2000 by norm_num [Q]]
    · have hxlo30 : b.xlo ≤ 30000 := le_trans (by exact_mod_cast (show (b.xlo : ℝ) ≤ (b.xhi : ℝ) by linarith)) bx30
      have a1 : (nx : ℝ) < (30000 - (b.xhi : ℝ)) + 100 := by
        have : nx < 30000 - b.xhi + 100 := h1'
        have := (Nat.cast_lt (α := ℝ)).mpr this
        rwa [Nat.cast_add, Nat.cast_sub bx30] at this
      have a2 : (30000 - (b.xlo : ℝ)) < (nx : ℝ) + 100 := by
        have : 30000 - b.xlo < nx + 100 := h2'
        have := (Nat.cast_lt (α := ℝ)).mpr this
        rwa [Nat.cast_add, Nat.cast_sub hxlo30] at this
      constructor <;> linarith [show (Q : ℝ) = 2000 by norm_num [Q]]
    · have a1 : (nx : ℝ) < (b.ylo : ℝ) + 100 := by exact_mod_cast h1'
      have a2 : (b.yhi : ℝ) < (nx : ℝ) + 100 := by exact_mod_cast h2'
      constructor <;> linarith [show (Q : ℝ) = 2000 by norm_num [Q]]
    · have hylo30 : b.ylo ≤ 30000 := le_trans (by exact_mod_cast (show (b.ylo : ℝ) ≤ (b.yhi : ℝ) by linarith)) by30
      have a1 : (nx : ℝ) < (30000 - (b.yhi : ℝ)) + 100 := by
        have : nx < 30000 - b.yhi + 100 := h1'
        have := (Nat.cast_lt (α := ℝ)).mpr this
        rwa [Nat.cast_add, Nat.cast_sub by30] at this
      have a2 : (30000 - (b.ylo : ℝ)) < (nx : ℝ) + 100 := by
        have : 30000 - b.ylo < nx + 100 := h2'
        have := (Nat.cast_lt (α := ℝ)).mpr this
        rwa [Nat.cast_add, Nat.cast_sub hylo30] at this
      constructor <;> linarith [show (Q : ℝ) = 2000 by norm_num [Q]]
  have boundY :
      (Q : ℝ) * (if swap then x else y) < (ny : ℝ) + 100 ∧
      (ny : ℝ) - 100 < (Q : ℝ) * (if swap then x else y) := by
    cases swap <;> dsimp at h3' h4' ⊢
    · have a3 : (ny : ℝ) < (b.ylo : ℝ) + 100 := by exact_mod_cast h3'
      have a4 : (b.yhi : ℝ) < (ny : ℝ) + 100 := by exact_mod_cast h4'
      constructor <;> linarith [show (Q : ℝ) = 2000 by norm_num [Q]]
    · have a3 : (ny : ℝ) < (b.xlo : ℝ) + 100 := by exact_mod_cast h3'
      have a4 : (b.xhi : ℝ) < (ny : ℝ) + 100 := by exact_mod_cast h4'
      constructor <;> linarith [show (Q : ℝ) = 2000 by norm_num [Q]]
  have hQeq : (Q : ℝ) = 2000 := by norm_num [Q]
  rw [hQeq] at boundX boundY hnx hny
  rw [abs_lt, abs_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [boundX.1, boundX.2, boundY.1, boundY.2, hnx, hny]

theorem basinCheck_sound {flip swap : Bool} {pm : Perm12} {bs : Boxes} {x y : Fin 12 → ℝ}
    (hc : basinCheck flip swap pm bs = true)
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (hbox : inBoxes bs x y) :
    IsDiamond x y ∨ IsDiamond y x := by
  dsimp [basinCheck] at hc
  simp only [Bool.and_eq_true] at hc
  let e := pm.toEquiv hc.1
  have hall : ∀ i : Idx,
      boxNearNode flip swap (bs.get (pm.get i)) (nodeScaled i).1 (nodeScaled i).2 = true :=
    fun i => List.all_eq_true.mp hc.2 i (mem_allIdx i)
  let X (k : Fin 12) : ℝ :=
    if flip then 15 - (if swap then y (e k) else x (e k)) else (if swap then y (e k) else x (e k))
  let Y (k : Fin 12) : ℝ :=
    if swap then x (e k) else y (e k)
  have hW : ∀ k, 0 ≤ X k ∧ X k ≤ 15 ∧ 0 ≤ Y k ∧ Y k ≤ 15 := by
    intro k
    obtain ⟨a, b, c, d⟩ := hw (e k)
    cases swap <;> cases flip <;> dsimp [X, Y] <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hP : ∀ i j, i ≠ j → 34 ≤ (X j - X i) ^ 2 + (Y j - Y i) ^ 2 := by
    intro i j hij
    have hne : e i ≠ e j := e.injective.ne hij
    have sep := hp (e i) (e j) hne
    cases swap <;> cases flip <;> dsimp [X, Y] <;> nlinarith only [sep]
  have hN : ∀ k, |X k - (node k).1| < 1 / 20 ∧ |Y k - (node k).2| < 1 / 20 := by
    intro k
    let i := Idx.ofFin k
    have hi : i.toFin = k := Idx.toFin_ofFin k
    have hbox_i := hbox (pm.get i)
    have he_eq : e k = (pm.get i).toFin := rfl
    have hns := nodeScaled_eq i
    rw [hi] at hns
    have hnear := boxNearNode_sound (hall i) hbox_i hns.1 hns.2
    simpa only [X, Y, he_eq] using hnear
  have hloc := local_unique X Y hW hP hN
  cases swap
  · left
    refine ⟨e, flip, fun k => ?_⟩
    simpa [X, Y] using hloc k
  · right
    refine ⟨e, flip, fun k => ?_⟩
    simpa [X, Y] using hloc k

inductive Cert : Type
  | kill (i j : Idx)
  | basin (flip swap : Bool) (pm : Perm12)
  | step (ops : List Op) (next : Cert)
  | split (i : Idx) (isY : Bool) (v : Nat) (loCert hiCert : Cert)
  deriving DecidableEq, Repr

def Cert.check : Cert → Boxes → Bool
  | .kill i j, bs => (i != j) && pairTooClose (bs.get i) (bs.get j)
  | .basin flip swap pm, bs => basinCheck flip swap pm bs
  | .step ops next, bs =>
    match applyOps ops bs with
    | some bs' => next.check bs'
    | none => false
  | .split i isY v loCert hiCert, bs =>
    let bi := bs.get i
    let bLo := if isY then ⟨bi.xlo, bi.xhi, bi.ylo, v⟩ else ⟨bi.xlo, v, bi.ylo, bi.yhi⟩
    let bHi := if isY then ⟨bi.xlo, bi.xhi, v, bi.yhi⟩ else ⟨v, bi.xhi, bi.ylo, bi.yhi⟩
    loCert.check (bs.set i bLo) && hiCert.check (bs.set i bHi)

theorem Cert.sound (c : Cert) {bs : Boxes} {x y : Fin 12 → ℝ}
    (hc : c.check bs = true)
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (hbox : inBoxes bs x y) :
    IsDiamond x y ∨ IsDiamond y x := by
  induction c generalizing bs with
  | kill i j =>
    dsimp [Cert.check] at hc
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    have hclose := pairTooClose_sound hc.2 (hbox i) (hbox j)
    have hsep := hp j.toFin i.toFin (fun e => hc.1 (Idx.toFin_injective e.symm))
    exfalso
    linarith
  | basin flip swap pm =>
    dsimp [Cert.check] at hc
    exact basinCheck_sound hc hw hp hbox
  | step ops next ih =>
    dsimp [Cert.check] at hc
    cases h : applyOps ops bs with
    | none => simp [h] at hc
    | some bs' =>
      simp only [h] at hc
      exact ih hc (applyOps_sound h hbox hp)
  | split i isY v loCert hiCert ihLo ihHi =>
    dsimp [Cert.check] at hc
    simp only [Bool.and_eq_true] at hc
    have hi := hbox i
    cases isY <;> dsimp at hc
    · rcases le_total ((Q : ℝ) * x i.toFin) (v : ℝ) with hle | hge
      · refine ihLo hc.1 ?_
        intro k
        by_cases hk : i = k
        · subst hk; rw [Boxes.get_set_same]; exact ⟨hi.1, hle, hi.2.2⟩
        · rw [Boxes.get_set_ne _ hk]; exact hbox k
      · refine ihHi hc.2 ?_
        intro k
        by_cases hk : i = k
        · subst hk; rw [Boxes.get_set_same]; exact ⟨hge, hi.2.1, hi.2.2⟩
        · rw [Boxes.get_set_ne _ hk]; exact hbox k
    · rcases le_total ((Q : ℝ) * y i.toFin) (v : ℝ) with hle | hge
      · refine ihLo hc.1 ?_
        intro k
        by_cases hk : i = k
        · subst hk; rw [Boxes.get_set_same]; exact ⟨hi.1, hi.2.1, hi.2.2.1, hle⟩
        · rw [Boxes.get_set_ne _ hk]; exact hbox k
      · refine ihHi hc.2 ?_
        intro k
        by_cases hk : i = k
        · subst hk; rw [Boxes.get_set_same]; exact ⟨hi.1, hi.2.1, hge, hi.2.2.2⟩
        · rw [Boxes.get_set_ne _ hk]; exact hbox k

/-! ## 3x3 Coarse Grid, D4 Symmetries, Base-4 Keys, and Exhaustive Coverage -/

structure Grid where
  c00 : Nat
  c10 : Nat
  c20 : Nat
  c01 : Nat
  c11 : Nat
  c21 : Nat
  c02 : Nat
  c12 : Nat
  c22 : Nat
  deriving DecidableEq, Repr

def Grid.inRange (g : Grid) : Prop :=
  g.c00 < 4 ∧ g.c10 < 4 ∧ g.c20 < 4 ∧
  g.c01 < 4 ∧ g.c11 < 4 ∧ g.c21 < 4 ∧
  g.c02 < 4 ∧ g.c12 < 4 ∧ g.c22 < 4

def Grid.key (g : Grid) : Nat :=
  g.c00 + 4 * (g.c10 + 4 * (g.c20 + 4 * (g.c01 + 4 * (g.c11 + 4 * (g.c21 + 4 * (g.c02 + 4 * (g.c12 + 4 * g.c22)))))))

def decodeKey (k : Nat) : Grid :=
  let c00 := k % 4; let k := k / 4
  let c10 := k % 4; let k := k / 4
  let c20 := k % 4; let k := k / 4
  let c01 := k % 4; let k := k / 4
  let c11 := k % 4; let k := k / 4
  let c21 := k % 4; let k := k / 4
  let c02 := k % 4; let k := k / 4
  let c12 := k % 4; let k := k / 4
  let c22 := k % 4
  ⟨c00, c10, c20, c01, c11, c21, c02, c12, c22⟩

theorem decodeKey_key (g : Grid) (h : g.inRange) : decodeKey g.key = g := by
  cases g
  dsimp [Grid.inRange] at h
  dsimp [decodeKey, Grid.key]
  simp only [Grid.mk.injEq]
  omega

def cellCnt (s : Nat) : Nat :=
  match s with
  | 0 => 0
  | 1 => 1
  | _ => 2

def flipD (s : Nat) : Nat :=
  match s with
  | 2 => 3
  | 3 => 2
  | x => x

theorem flipD_lt4 {s : Nat} (h : s < 4) : flipD s < 4 := by
  interval_cases s <;> decide

def Grid.flipX (g : Grid) : Grid :=
  ⟨flipD g.c20, flipD g.c10, flipD g.c00,
   flipD g.c21, flipD g.c11, flipD g.c01,
   flipD g.c22, flipD g.c12, flipD g.c02⟩

def Grid.flipY (g : Grid) : Grid :=
  ⟨flipD g.c02, flipD g.c12, flipD g.c22,
   flipD g.c01, flipD g.c11, flipD g.c21,
   flipD g.c00, flipD g.c10, flipD g.c20⟩

def Grid.swapXY (g : Grid) : Grid :=
  ⟨g.c00, g.c01, g.c02,
   g.c10, g.c11, g.c12,
   g.c20, g.c21, g.c22⟩

def Grid.sym (g : Grid) (s : Fin 8) : Grid :=
  match s.val with
  | 0 => g
  | 1 => g.flipX
  | 2 => g.flipY
  | 3 => g.flipX.flipY
  | 4 => g.swapXY
  | 5 => g.swapXY.flipX
  | 6 => g.swapXY.flipY
  | _ => g.swapXY.flipX.flipY

theorem Grid.flipX_inRange {g : Grid} (h : g.inRange) : g.flipX.inRange := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨flipD_lt4 h2, flipD_lt4 h1, flipD_lt4 h0,
         flipD_lt4 h5, flipD_lt4 h4, flipD_lt4 h3,
         flipD_lt4 h8, flipD_lt4 h7, flipD_lt4 h6⟩

theorem Grid.flipY_inRange {g : Grid} (h : g.inRange) : g.flipY.inRange := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨flipD_lt4 h6, flipD_lt4 h7, flipD_lt4 h8,
         flipD_lt4 h3, flipD_lt4 h4, flipD_lt4 h5,
         flipD_lt4 h0, flipD_lt4 h1, flipD_lt4 h2⟩

theorem Grid.swapXY_inRange {g : Grid} (h : g.inRange) : g.swapXY.inRange := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h0, h3, h6, h1, h4, h7, h2, h5, h8⟩

theorem Grid.sym_inRange {g : Grid} (h : g.inRange) (s : Fin 8) : (g.sym s).inRange := by
  fin_cases s <;> dsimp [Grid.sym]
  · exact h
  · exact Grid.flipX_inRange h
  · exact Grid.flipY_inRange h
  · exact Grid.flipY_inRange (Grid.flipX_inRange h)
  · exact Grid.swapXY_inRange h
  · exact Grid.flipX_inRange (Grid.swapXY_inRange h)
  · exact Grid.flipY_inRange (Grid.swapXY_inRange h)
  · exact Grid.flipY_inRange (Grid.flipX_inRange (Grid.swapXY_inRange h))

def Grid.canonSym (g : Grid) : Fin 8 :=
  let syms : List (Fin 8) := [1, 2, 3, 4, 5, 6, 7]
  syms.foldl (fun best s => if (g.sym s).key < (g.sym best).key then s else best) 0

def Grid.canon (g : Grid) : Grid := g.sym g.canonSym
def Grid.canonKey (g : Grid) : Nat := g.canon.key

theorem Grid.canon_inRange {g : Grid} (h : g.inRange) : g.canon.inRange :=
  Grid.sym_inRange h g.canonSym

theorem decodeKey_canonKey {g : Grid} (h : g.inRange) : decodeKey g.canonKey = g.canon :=
  decodeKey_key g.canon (Grid.canon_inRange h)

def cellBoxes (c r s : Nat) : List Box :=
  let x0 := 5 * c * Q
  let y0 := 5 * r * Q
  match s with
  | 1 => [⟨x0, x0 + 5 * Q, y0, y0 + 5 * Q⟩]
  | 2 => [⟨x0, x0 + 2 * Q, y0, y0 + 2 * Q⟩, ⟨x0 + 3 * Q, x0 + 5 * Q, y0 + 3 * Q, y0 + 5 * Q⟩]
  | 3 => [⟨x0, x0 + 2 * Q, y0 + 3 * Q, y0 + 5 * Q⟩, ⟨x0 + 3 * Q, x0 + 5 * Q, y0, y0 + 2 * Q⟩]
  | _ => []

def initBoxesList (g : Grid) : List Box :=
  cellBoxes 0 0 g.c00 ++ cellBoxes 1 0 g.c10 ++ cellBoxes 2 0 g.c20 ++
  cellBoxes 0 1 g.c01 ++ cellBoxes 1 1 g.c11 ++ cellBoxes 2 1 g.c21 ++
  cellBoxes 0 2 g.c02 ++ cellBoxes 1 2 g.c12 ++ cellBoxes 2 2 g.c22

def boxesOfList : List Box → Boxes
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] =>
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  | _ =>
    let z : Box := ⟨0, 0, 0, 0⟩
    ⟨z, z, z, z, z, z, z, z, z, z, z, z⟩

def initBoxes (g : Grid) : Boxes := boxesOfList (initBoxesList g)

def validRow (a b c : Nat) : Bool :=
  Nat.ble (cellCnt a + cellCnt b + cellCnt c) 5 &&
  !((a == 2 && b == 3) || (a == 3 && b == 2) ||
    (b == 2 && c == 3) || (b == 3 && c == 2))

def compatRows (r0 r1 : Nat × Nat × Nat) : Bool :=
  let (a0, b0, c0) := r0
  let (a1, b1, c1) := r1
  !((a0 == 2 && a1 == 3) || (a0 == 3 && a1 == 2) ||
    (b0 == 2 && b1 == 3) || (b0 == 3 && b1 == 2) ||
    (c0 == 2 && c1 == 3) || (c0 == 3 && c1 == 2) ||
    (a0 == 2 && b1 == 2) || (b0 == 2 && c1 == 2) ||
    (b0 == 3 && a1 == 3) || (c0 == 3 && b1 == 3)) &&
  let d (x : Nat) : Nat := if Nat.ble 2 x then 1 else 0
  Nat.ble (d a0 + d b0 + d a1 + d b1) 2 &&
  Nat.ble (d b0 + d c0 + d b1 + d c1) 2

def validGrid (g : Grid) : Bool :=
  Nat.blt g.c00 4 && Nat.blt g.c10 4 && Nat.blt g.c20 4 &&
  Nat.blt g.c01 4 && Nat.blt g.c11 4 && Nat.blt g.c21 4 &&
  Nat.blt g.c02 4 && Nat.blt g.c12 4 && Nat.blt g.c22 4 &&
  validRow g.c00 g.c10 g.c20 &&
  validRow g.c01 g.c11 g.c21 &&
  validRow g.c02 g.c12 g.c22 &&
  compatRows (g.c00, g.c10, g.c20) (g.c01, g.c11, g.c21) &&
  compatRows (g.c01, g.c11, g.c21) (g.c02, g.c12, g.c22) &&
  (cellCnt g.c00 + cellCnt g.c10 + cellCnt g.c20 +
   cellCnt g.c01 + cellCnt g.c11 + cellCnt g.c21 +
   cellCnt g.c02 + cellCnt g.c12 + cellCnt g.c22 == 12) &&
  Nat.ble (cellCnt g.c00 + cellCnt g.c01 + cellCnt g.c02) 5 &&
  Nat.ble (cellCnt g.c10 + cellCnt g.c11 + cellCnt g.c12) 5 &&
  Nat.ble (cellCnt g.c20 + cellCnt g.c21 + cellCnt g.c22) 5

def rowSum (r : Nat × Nat × Nat) : Nat :=
  cellCnt r.1 + cellCnt r.2.1 + cellCnt r.2.2

def validRows : List (Nat × Nat × Nat) :=
  let ds := [0, 1, 2, 3]
  ds.flatMap fun a =>
    ds.flatMap fun b =>
      ds.filterMap fun c =>
        if validRow a b c then some (a, b, c) else none

def rowsOfSum (k : Nat) : List (Nat × Nat × Nat) :=
  validRows.filter fun r => rowSum r == k

def checkAllGrids (memKey : Nat → Bool) : Bool :=
  validRows.all fun r0 =>
    let s0 := rowSum r0
    validRows.all fun r1 =>
      let s1 := rowSum r1
      if Nat.ble 7 (s0 + s1) && Nat.ble (s0 + s1) 12 && compatRows r0 r1 then
        (rowsOfSum (12 - s0 - s1)).all fun r2 =>
          if Nat.ble (cellCnt r0.1 + cellCnt r1.1 + cellCnt r2.1) 5 &&
             Nat.ble (cellCnt r0.2.1 + cellCnt r1.2.1 + cellCnt r2.2.1) 5 &&
             Nat.ble (cellCnt r0.2.2 + cellCnt r1.2.2 + cellCnt r2.2.2) 5 &&
             compatRows r1 r2 then
            memKey (Grid.canonKey ⟨r0.1, r0.2.1, r0.2.2, r1.1, r1.2.1, r1.2.2, r2.1, r2.2.1, r2.2.2⟩)
          else true
      else true

private theorem mem_validRows {a b c : Nat} (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (hv : validRow a b c = true) : (a, b, c) ∈ validRows := by
  have hall : ∀ x ∈ [0, 1, 2, 3], ∀ y ∈ [0, 1, 2, 3], ∀ z ∈ [0, 1, 2, 3],
      validRow x y z = true → (x, y, z) ∈ validRows := by decide
  have ha' : a ∈ [0, 1, 2, 3] := by interval_cases a <;> decide
  have hb' : b ∈ [0, 1, 2, 3] := by interval_cases b <;> decide
  have hc' : c ∈ [0, 1, 2, 3] := by interval_cases c <;> decide
  exact hall a ha' b hb' c hc' hv

theorem validGrid_mem_of_checkAllGrids (memKey : Nat → Bool)
    (h : checkAllGrids memKey = true) (g : Grid) (hg : validGrid g = true) :
    memKey g.canonKey = true := by
  cases g with
  | mk c00 c10 c20 c01 c11 c21 c02 c12 c22 =>
    dsimp [validGrid] at hg
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at hg
    rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩,
      hr0⟩, hr1⟩, hr2⟩, hc01⟩, hc12⟩, htot⟩, hcol0⟩, hcol1⟩, hcol2⟩
    have mr0 : (c00, c10, c20) ∈ validRows := mem_validRows h0 h1 h2 hr0
    have mr1 : (c01, c11, c21) ∈ validRows := mem_validRows h3 h4 h5 hr1
    have mr2 : (c02, c12, c22) ∈ validRows := mem_validRows h6 h7 h8 hr2
    have hsum2 : rowSum (c02, c12, c22) ≤ 5 := by
      have := hr2
      simp only [validRow, Bool.and_eq_true, Nat.ble_eq] at this
      exact this.1
    have hsum01_lo : 7 ≤ rowSum (c00, c10, c20) + rowSum (c01, c11, c21) := by
      dsimp [rowSum] at hsum2 ⊢; omega
    have hsum01_hi : rowSum (c00, c10, c20) + rowSum (c01, c11, c21) ≤ 12 := by
      dsimp [rowSum]; omega
    have hmr2 : (c02, c12, c22) ∈ rowsOfSum (12 - rowSum (c00, c10, c20) - rowSum (c01, c11, c21)) := by
      rw [rowsOfSum, List.mem_filter]
      refine ⟨mr2, ?_⟩
      simp only [beq_iff_eq]
      dsimp [rowSum] at htot ⊢
      omega
    have h_r0 := List.all_eq_true.mp h (c00, c10, c20) mr0
    have h_r1 := List.all_eq_true.mp h_r0 (c01, c11, c21) mr1
    have hcond1 : (Nat.ble 7 (rowSum (c00, c10, c20) + rowSum (c01, c11, c21)) &&
        Nat.ble (rowSum (c00, c10, c20) + rowSum (c01, c11, c21)) 12 &&
        compatRows (c00, c10, c20) (c01, c11, c21)) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]
      exact ⟨⟨hsum01_lo, hsum01_hi⟩, hc01⟩
    dsimp only at h_r1
    rw [if_pos hcond1] at h_r1
    have h_r2 := List.all_eq_true.mp h_r1 (c02, c12, c22) hmr2
    have hcond2 : (Nat.ble (cellCnt c00 + cellCnt c01 + cellCnt c02) 5 &&
        Nat.ble (cellCnt c10 + cellCnt c11 + cellCnt c12) 5 &&
        Nat.ble (cellCnt c20 + cellCnt c21 + cellCnt c22) 5 &&
        compatRows (c01, c11, c21) (c02, c12, c22)) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]
      exact ⟨⟨⟨hcol0, hcol1⟩, hcol2⟩, hc12⟩
    dsimp only at h_r2
    rw [if_pos hcond2] at h_r2
    exact h_r2

inductive KeyTree : Type
  | leaf
  | node (k : Nat) (l r : KeyTree)
  deriving DecidableEq, Repr

def KeyTree.mem (x : Nat) : KeyTree → Bool
  | .leaf => false
  | .node k l r =>
    if x == k then true
    else if x < k then l.mem x
    else r.mem x

def KeyTree.toList : KeyTree → List Nat
  | .leaf => []
  | .node k l r => l.toList ++ [k] ++ r.toList

theorem KeyTree.mem_implies_mem_toList (t : KeyTree) (x : Nat) (h : t.mem x = true) :
    x ∈ t.toList := by
  induction t with
  | leaf => simp [KeyTree.mem] at h
  | node k l r ihl ihr =>
    dsimp [KeyTree.mem, KeyTree.toList] at h ⊢
    split_ifs at h with heq hlt
    · simp [beq_iff_eq.mp heq]
    · exact List.mem_append_left _ (List.mem_append_left _ (ihl h))
    · exact List.mem_append_right _ (ihr h)

def checkEntry (e : Nat × Cert) : Bool :=
  e.2.check (initBoxes (decodeKey e.1))

end PackingResearch.Twelve

import Q5Bounds.Q5.Lower.Frontend.ForcingBearingStart
import Q5Bounds.Q5.Lower.Frontend.CodeComposeCut

/-! # One pin step by three cuts, a commuting square and a trigger bound -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (cutF dep_cut)
open Force (Pf K get ap pad carry)
open Order.Compose (Hit Goal done)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {A B C D S W e c q p t y : Fin n}

open Order.Compose (renCut)
variable {l h : Fin n}

/-- Budget for the individual ground order calculations. -/
abbrev P := 2^220

/-- The two cuts of an earlier source and its image commute with the
common graph. A condition below the source is below its restriction. -/
structure Square (Γ : List (HF.Formula n)) (A B C S e l h : Fin n) : Prop where
  source {p a} : Pf Γ (.mem p B) 0 → Pf Γ (cutF p l a) 0 → Pf Γ (.mem a A) P
  weaker {p a r} : Pf Γ (.mem p B) 0 → Pf Γ (cutF p l a) 0 →
    Pf Γ (.mem r C) P → Pf Γ (entry S r p) P → Pf Γ (entry S r a) (P+32)
  commute {p a y b} : Pf Γ (.mem p B) 0 → Pf Γ (entry e p y) 0 →
    Pf Γ (cutF p l a) 0 → Pf Γ (cutF y h b) 0 → Pf Γ (entry e a b) P

/-- The target projection and its interaction with the two inclusions. -/
structure Projection (Γ : List (HF.Formula n)) (B C D S W e h : Fin n) : Prop where
  valid {t r} : Pf Γ (.mem t D) 0 → Pf Γ (cutF t h r) 0 → Pf Γ (.mem r C) P
  mono {t r q c} : Pf Γ (.mem t D) 0 → Pf Γ (.mem q D) P →
    Pf Γ (entry W t q) 0 → Pf Γ (cutF t h r) 0 →
    Pf Γ (cutF q h c) P → Pf Γ (entry S r c) (P+32)
  down {t r p} : Pf Γ (.mem t D) 0 → Pf Γ (.mem p B) 0 →
    Pf Γ (entry W t p) 0 → Pf Γ (cutF t h r) 0 → Pf Γ (entry S r p) P
  up {t r p y b} : Pf Γ (.mem t D) 0 → Pf Γ (.mem p B) 0 →
    Pf Γ (entry e p y) 0 → Pf Γ (cutF t h r) 0 → Pf Γ (cutF y h b) 0 →
    Pf Γ ((entry S r b).imp (entry W t b)) P

/-- Specialize the projection law before the last two proofs arrive.
Both may already use the whole ground budget. The two applications
fit the allowance used by `sees` for the old pin. -/
theorem applyMono {r : Fin n}
    (law : Pf Γ ((HF.Formula.mem q D).imp ((cutF q h c).imp (entry S r c))) P)
    (v : Pf Γ (.mem q D) P) (u : Pf Γ (cutF q h c) P) :
    Pf Γ (entry S r c) (P+32) :=
  pad (ap (ap law v) u) (by decide)

/-- The conditional bound of the mixed condition, with its additional
head hypothesis still required. -/
def Trigger (Γ : List (HF.Formula n)) (B D W e q h : Fin n) :=
  ∀ {p t y b}, Pf Γ (.mem p B) 0 → Pf Γ (.mem t D) 0 →
    Pf Γ (entry W t q) 0 → Pf Γ (entry W t p) 0 → Pf Γ (entry e p y) 0 →
    Pf Γ (cutF y h b) 0 → Pf Γ ((entry W t b).imp (entry W t y)) P

/-- The old pin sees the head of each shifted condition. This part is
independent of the existence or validity of the mixed condition. -/
theorem sees {r a b : Fin n} (old : Pf Γ (test A C S e c) d)
    (sq : Square Γ A B C S e l h)
    (vp : Pf Γ (.mem p B) 0) (ep : Pf Γ (entry e p y) 0)
    (pa : Pf Γ (cutF p l a) 0) (yb : Pf Γ (cutF y h b) 0)
    (vr : Pf Γ (.mem r C) P) (rc : Pf Γ (entry S r c) (P+32))
    (rp : Pf Γ (entry S r p) P) : Pf Γ (entry S r b) (max d P+43) := by
  have more {u : HF.Formula n} (x : Pf Γ u P) := pad x (Nat.le_add_right P 32)
  exact pad (applyAt old (more (sq.source vp pa)) (more vr) rc
    (sq.weaker vp pa vr rp) (more (sq.commute vp ep pa yb))) (by omega)

theorem bound {a r b : Fin n} (old : Pf Γ (test A C S e c) d)
    (sq : Square Γ A B C S e l h) (π : Projection Γ B C D S W e h)
    (mix : Trigger Γ B D W e q h) (vq : Pf Γ (.mem q D) P)
    (qc : Pf Γ (cutF q h c) P) (vp : Pf Γ (.mem p B) 0)
    (vt : Pf Γ (.mem t D) 0) (tq : Pf Γ (entry W t q) 0)
    (tp : Pf Γ (entry W t p) 0) (ep : Pf Γ (entry e p y) 0)
    (pa : Pf Γ (cutF p l a) 0) (tr : Pf Γ (cutF t h r) 0)
    (yb : Pf Γ (cutF y h b) 0) : Pf Γ (entry W t y) (max d P+45) := by
  have x := sees old sq vp ep pa yb (π.valid vt tr) (π.mono vt vq tq tr qc) (π.down vt vp tp tr)
  exact pad (ap (mix vp vt tq tp ep yb) (ap (π.up vt vp ep tr yb) x)) (by omega)

/-- The same cuts are needed after introducing arbitrary conditions. -/
def Cuts (Γ : List (HF.Formula n)) (l : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x : Fin m, Pf Δ (ex (cutF x.succ (f l).succ 0)) P

def Rules (Γ : List (HF.Formula n)) (A B C D S W e q l h : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Square Δ (f A) (f B) (f C) (f S) (f e) (f l) (f h) ∧
    Projection Δ (f B) (f C) (f D) (f S) (f W) (f e) (f h) ∧
    Trigger Δ (f B) (f D) (f W) (f e) (f q) (f h)

private def add (Γ : List (HF.Formula n)) (x l : Fin n) :=
  cutF x.succ l.succ 0 :: Γ.map (rename Fin.succ)

private theorem added (Γ : List (HF.Formula n)) (x l : Fin n) :
    Force.extend Fin.succ Γ (add Γ x l) :=
  fun _ i => .tail _ (List.mem_map_of_mem i)

private theorem takeCut (x l : Fin n) :
    Pf (add Γ x l) (cutF x.succ l.succ 0) 0 := get List.mem_cons_self

private theorem shiftCut {x a : Fin n} (i : Force.extend f Γ Δ) (u : Pf Γ (cutF x l a) d) :
    Pf Δ (cutF (f x) (f l) (f a)) d := by
  have j := carry i u
  rw [renCut] at j
  exact j

private theorem closeCut {x : Fin n} (v : Pf Γ (ex (cutF x.succ l.succ 0)) P)
    (k : Pf (add Γ x l) (entry W.succ t.succ y.succ) d) :
    Pf Γ (entry W t y) (max P d+48) := by
  have a : depth (ex (cutF x.succ l.succ 0)) ≤ 430 := by
    have l' := dep_cut x.succ l.succ 0
    rw [depth_ex]
    omega
  exact v.exE k (SetProof.Order.room a) (SetProof.Order.room
    (show depth (entry W t y) ≤ 430 from of_decide_eq_true rfl))

private theorem shiftEntry {u v w : Fin n} (i : Force.extend f Γ Δ)
    (a : entry u v w ∈ Γ) : Pf Δ (entry (f u) (f v) (f w)) 0 :=
  get (i _ a)

private theorem shiftMem {u v : Fin n} (i : Force.extend f Γ Δ)
    (a : HF.Formula.mem u v ∈ Γ) : Pf Δ (.mem (f u) (f v)) 0 :=
  get (i _ a)

private theorem closeCosts (d : Nat) :
    max P (max P (max P (max d P+45)+48)+48)+48 ≤ max d P+189 := by omega

/-- The three cut witnesses are entirely local to the five assumptions
of the pointwise pin proof. -/
theorem step (old : Pf Γ (test A C S e c) d)
    (ord : Rules Γ A B C D S W e q l h)
    (lo : Cuts Γ l) (hi : Cuts Γ h)
    (vq : Pf Γ (.mem q D) P) (qc : Pf Γ (cutF q h c) P) :
    Pf Γ (test B D W e q) (max d P+211) := by
  apply close (d := max d P+189)
  intro m Δ f i p t y vp vt tq tp py
  have a := added Δ p (f l)
  have r := added (add Δ p (f l)) t.succ (f h).succ
  have b := added (add (add Δ p (f l)) t.succ (f h).succ) y.succ.succ (f h).succ.succ
  have j := Force.comp r b
  have k := Force.comp a j
  have u := Force.comp i k
  obtain ⟨sq,π,trig⟩ := ord u
  have vp' := shiftMem k vp
  have vt' := shiftMem k vt
  have tq' := shiftEntry k tq
  have tp' := shiftEntry k tp
  have py' := shiftEntry k py
  have pa := shiftCut j (takeCut (Γ:=Δ) p (f l))
  have tr := shiftCut b (takeCut (Γ:=add Δ p (f l)) t.succ (f h).succ)
  have yb := takeCut (Γ:=add (add Δ p (f l)) t.succ (f h).succ) y.succ.succ (f h).succ.succ
  have w := bound (move old u) sq π trig (carry u vq) (shiftCut u qc)
    vp' vt' tq' tp' py' pa tr yb
  have x := closeCut (W:=(f W).succ.succ) (t:=t.succ.succ) (y:=y.succ.succ)
    (hi (Force.comp i (Force.comp a r)) y.succ.succ) w
  have v := closeCut (W:=(f W).succ) (t:=t.succ) (y:=y.succ)
    (hi (Force.comp i a) t.succ) x
  exact pad (closeCut (W:=f W) (t:=t) (y:=y) (lo i p) v) (closeCosts d)

open Q5Bounds.Frontend.SetProof.Order.Compose
open GraphKit.Orders (regularF inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
variable {s u x b : Fin n}

/-- The regular stage need not be a coordinate. The level law follows
from ordinality alone, so intersection gives the same cut. -/
private theorem fromMeet (k : Ground Γ) (a : Pf Γ (ordinalFormula t) 1024)
    (v : Pf Γ (level t u) 24) (m : Hit Γ (meet y u b) 0) :
    Pf Γ (cutF y t b) (2^100+200) := by
  have h := m.fresh.left.start
  have j := m.fresh.right
  let p := HF.Formula.mem 0 b.succ
  let q := SetProof.Order.Compose.belongs 0 y.succ t.succ
  have u := Force.carry (SetProof.Order.added p Γ) v
  rw [renLevel] at u
  have i := inOfMem u h.right.pf
  have l := (k.uniformAt a).push q
  rw [renUniform] at l
  have z : Hit (q :: Γ.map (rename Fin.succ)) q 0 := by
    have r := dep_in 0 t.succ
    exact ⟨get List.mem_cons_self,by simp only [q,SetProof.Order.Compose.belongs,depth_and,depth]; omega⟩
  have w := Force.carry (SetProof.Order.added q Γ) v
  rw [renLevel] at w
  have t₀ := memOfIn l w z.right.pf
  have e := ap (SetProof.Order.extra q j.pf)
    (((done z.left.pf).leftRight (done t₀)) j.assume.size)
  have f := (((done h.left.pf).leftRight (done i)).imp.leftRight (done e).imp).all
  exact pad (f (SetProof.Order.Compose.small (dep_cut y t b))) (by decide)

private theorem fromLevel (k : Ground Γ) (a : Pf Γ (ordinalFormula t) 1024)
    (v : Pf Γ (level t u) 24) (y : Fin n) :
    Goal Γ (ex (cutF y.succ t.succ 0)) (2^100+260) := by
  have i := k.intersect y u
  let Q := meet y.succ u.succ 0
  have l := Force.carry (SetProof.Order.added Q Γ) v
  have r := Force.carry (SetProof.Order.added Q Γ) a
  rw [renLevel] at l
  rw [renOrd] at r
  have c := fromMeet (k.next Q) r l i.opened
  refine i.elim (e:=2^100+212) ?_
  rw [Line.rename_ex,renCut]
  apply Goal.witness (P:=cutF y.succ.succ t.succ.succ 0) 0
  rw [renCut]
  exact done c

private theorem fromRegular {v : HF.Formula (n+1)} {d : Nat}
    (k : Ground Γ) (a : Pf Γ (ordinalFormula t) 1024)
    (j : Hit Γ (ex (andF (level t.succ 0) v)) d) (y : Fin n) :
    Pf Γ (ex (cutF y.succ t.succ 0)) (max d (2^100+260)+48) := by
  let Q := andF (level t.succ 0) v
  have r := Force.carry (SetProof.Order.added Q Γ) a
  rw [renOrd] at r
  have d : depth (ex (cutF y.succ t.succ 0)) ≤ 430 := by
    have b := dep_cut y.succ t.succ 0
    rw [depth_ex]
    omega
  refine j.elim (e:=2^100+260) ?_ d
  rw [Line.rename_ex,renCut]
  exact fromLevel (k.next Q) r j.opened.left.pf y.succ

private theorem existsAt (k : Ground Γ) (r : Pf Γ (regularF t) 512)
    (sreg : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 512) (y : Fin n) :
    Pf Γ (ex (cutF y.succ t.succ 0)) P := by
  have a := Hit.mk r (SetProof.Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at a
  have ord : Pf Γ (ordinalFormula t) 1024 := pad a.left.pf (by decide)
  have b := Hit.mk sreg (SetProof.Order.Compose.small (regDepth ..))
  simp only [regularF,GraphKit.Orders.regular,Line.rename_and] at b
  have u := b.right.right.right
  rw [rename] at u
  have c := u.atSlot t
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at c
  exact pad (fromRegular k ord (c.ap lt) y) (by decide)

theorem ofRegular (k : Ground Γ) (r : Pf Γ (regularF t) 512)
    (sreg : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 512) : Cuts Γ t := by
  intro m Δ f i y
  have a := carry i r
  have b := carry i sreg
  rw [renReg] at a b
  exact existsAt (k.map i) a b (carry i lt) y

section Pair

open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Frontend.SetProof.Order.Compose (Ground)
open Q5Bounds.Q5.Lower.GraphKit
open GraphKit.Orders (regularF)
open private Given Given.mk Given.pf Given.left Given.right Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing

variable {a : Fin 8 → Fin n}

private theorem reg {x : Fin 8} (h : Given Γ (rename a (Premise.atIndex GraphKit.Orders.both x)) d)
    (le : d + 48 ≤ 512) : Pf Γ (regularF (a x)) 512 := by
  rw [Premise.atIndex,Line.rename_comp] at h
  exact pad (Given.pf (Given.left (Given.split (Given.right (Given.split h))))) le

/-- All four cut existence facts use the immediately following
height of the original graph as an upper bound. -/
theorem four (k : Ground Γ) (h : Pf Γ (rename a anchor) 0) :
    Cuts Γ (a 1) ∧ Cuts Γ (a 2) ∧ Cuts Γ (a 3) ∧ Cuts Γ (a 5) := by
  have i := Given.mk h ((depth_rename a anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have k₁ := Given.left (Given.split u)
  have k₂ := Given.right (Given.split k₁)
  have k₃ := Given.right (Given.split k₂)
  have k₄ := Given.right (Given.split k₃)
  have k₅ := Given.right (Given.split k₄)
  have r₁ := reg (Given.left (Given.split k₁)) (by decide)
  have r₂ := reg (Given.left (Given.split k₂)) (by decide)
  have r₃ := reg (Given.left (Given.split k₃)) (by decide)
  have r₄ := reg (Given.left (Given.split k₄)) (by decide)
  have r₅ := reg (Given.left (Given.split k₅)) (by decide)
  have r₆ := reg (Given.right (Given.split k₅)) (by decide)
  have c₁ := Given.left (Given.split (Given.right (Given.split u)))
  have c₂ := Given.right (Given.split c₁)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  exact ⟨ofRegular k r₁ r₂ (pad (Given.pf (Given.left (Given.split c₁))) (by decide)),
    ofRegular k r₂ r₃ (pad (Given.pf (Given.left (Given.split c₂))) (by decide)),
    ofRegular k r₃ r₄ (pad (Given.pf (Given.left (Given.split c₃))) (by decide)),
    ofRegular k r₅ r₆ (pad (Given.pf (Given.right (Given.split c₄))) (by decide))⟩

variable {g : Fin 19 → Fin n}

def graphFields (g : Fin 19 → Fin n) := (g ∘ shiftSlots 14 5) ∘ firstEight

/-- The two exact heads at the common named conditions. Fields in
the assignment g follow the order of the matrix of the pin block. -/
structure Steps (Γ : List (HF.Formula n)) (g : Fin 19 → Fin n) (C S c : Fin n) : Prop where
  ground : Ground Γ
  graph : Pf Γ (rename (graphFields g) anchor) 0
  middle : Rules Γ (g 12) (g 0) C (g 1) S (g 2) (g 5) (g 4) (g 6) (g 8)
  last : Rules Γ (g 0) (g 3) (g 1) (g 14) (g 2) (g 15) (g 5) (g 13) (g 7) (g 10)
  vd : Pf Γ (.mem (g 4) (g 1)) P
  dc : Pf Γ (cutF (g 4) (g 8) c) P
  vq : Pf Γ (.mem (g 13) (g 14)) P
  qd : Pf Γ (cutF (g 13) (g 10) (g 4)) P

/-- Two universal pins from the fixed level, the square laws, and
the conditional trigger bounds for the two mixed conditions. -/
theorem pair (z : Steps Γ g C S c) :
    Pf Γ (test (g 0) (g 1) (g 2) (g 5) (g 4)) (P+211) ∧
    Pf Γ (test (g 3) (g 14) (g 15) (g 5) (g 13)) (P+422) := by
  obtain ⟨lo,mid,hi,top⟩ := four z.ground z.graph
  have x : Pf Γ (test (g 12) C S (g 5) c) 556 := start z.ground.equality z.graph C S c
  have d := step x z.middle lo hi z.vd z.dc
  exact ⟨d,step d z.last mid top z.vq z.qd⟩

open private Part both one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
private theorem join {u v : HF.Formula n} {a b : Nat}
    (x : Part Γ u d a) (y : Part Γ v d b) :
    Part Γ (andF u v) d (max a b+24) := both x y

open GraphKit.Orders (setF carrierF edgeF)

def carrier (x t : Fin n) := rename (two x t) (setF carrierF)
def relation (x t : Fin n) := rename (two x t) (setF edgeF)

structure Tables (Γ : List (HF.Formula n)) (g : Fin 19 → Fin n) : Prop where
  sourceB : Pf Γ (carrier (g 0) (g 7)) P
  targetD : Pf Γ (carrier (g 1) (g 10)) P
  orderD : Pf Γ (relation (g 2) (g 10)) P
  sourceE : Pf Γ (carrier (g 3) (g 9)) P

private theorem cap {m : Nat} {u : HF.Formula m} (f : Fin m → Fin n) (h : depth u ≤ 740) :
    price (rename f u) ≤ K := by
  rw [price,depth_rename]
  unfold K
  omega

theorem pinRows (z : Steps Γ g C S c) (u : Tables Γ g) :
    Pf Γ (rename g pins) (P+566) := by
  obtain ⟨x,y⟩ := pair z
  have more {w : HF.Formula n} (a : Pf Γ w P) := one (pad a (Nat.le_add_right P 422))
  have l : Part Γ (rename g pins) (P+422) 144 := by
    simp only [pins,Line.rename_and,Line.rename_comp,SetArithmetic.two_map,Atomic.mapFive,
      Compose.renCut]
    exact join (more u.sourceB) (join (more u.targetD)
      (join (more u.orderD) (join (more u.sourceE)
      (join (more z.qd) (join (one (pad x (by decide))) (one y))))))
  exact l (cap g (pinsDepth.trans (by decide)))

end Pair

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
end

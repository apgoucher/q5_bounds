import Q5Bounds.Q5.Lower.Frontend.ForcingBearingStart
import Q5Bounds.Q5.Lower.Frontend.CodeComposeCut

/-! # Cut existence and assembly of the two supplied pins -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (cutF dep_cut)
open Force (Pf K get ap pad carry)
open Order.Compose (Hit Goal done)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n d : Nat} {Γ : List (HF.Formula n)} {t y : Fin n}

open Order.Compose (renCut)

/-- Budget for the individual ground order calculations. -/
abbrev P := 2^220

/-- The same cuts are needed after introducing arbitrary conditions. -/
def Cuts (Γ : List (HF.Formula n)) (l : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x : Fin m, Pf Δ (ex (cutF x.succ (f l).succ 0)) P

open Q5Bounds.Frontend.SetProof.Order.Compose
open GraphKit.Orders (regularF dep_in)
open Q5Bounds.Theory (ordinalFormula)
variable {s u b : Fin n}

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
structure Steps (Γ : List (HF.Formula n)) (g : Fin 19 → Fin n) : Prop where
  ground : Ground Γ
  graph : Pf Γ (rename (graphFields g) anchor) 0
  middle : Pf Γ (test (g 0) (g 1) (g 2) (g 5) (g 4)) P
  last : Pf Γ (test (g 3) (g 14) (g 15) (g 5) (g 13)) P
  vq : Pf Γ (.mem (g 13) (g 14)) P
  qd : Pf Γ (cutF (g 13) (g 10) (g 4)) P

open private Prepared.Part Prepared.both Prepared.one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
private theorem join {u v : HF.Formula n} {a b : Nat}
    (x : Prepared.Part Γ u d a) (y : Prepared.Part Γ v d b) :
    Prepared.Part Γ (andF u v) d (max a b+24) := Prepared.both x y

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

theorem pinRows (z : Steps Γ g) (u : Tables Γ g) :
    Pf Γ (rename g pins) (P+566) := by
  have more {w : HF.Formula n} (a : Pf Γ w P) := Prepared.one (pad a (Nat.le_add_right P 422))
  have l : Prepared.Part Γ (rename g pins) (P+422) 144 := by
    simp only [pins,Line.rename_and,Line.rename_comp,SetArithmetic.two_map,Atomic.mapFive,
      Compose.renCut]
    exact join (more u.sourceB) (join (more u.targetD)
      (join (more u.orderD) (join (more u.sourceE)
      (join (more z.qd) (join (more z.middle) (more z.last))))))
  exact l (cap g (pinsDepth.trans (by decide)))

end Pair

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
end

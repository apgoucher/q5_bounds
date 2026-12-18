import Q5Bounds.Q5.Lower.Frontend.CodeSearchJoint
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyClean

/-! # Two hereditary clauses for every row of a name

Open a certificate of x at the given height b, then its clean family.
Apply the family law to the given entry of x. The carrier in that proof
and the site carrier are both described by carrierF at b, so a singleton
label lies in the latter as well. NameChild.ofEntry separately gives
liveness of the child using the same certificate and the level bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open private NameChild.clean NameChild.family NameChild.carrier NameChild.certified
    NameChild.renCarrier NameChild.atName
  from Q5Bounds.Q5.Lower.Frontend.CodeNameChild
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead

def label (C c : Fin n) : HF.Formula n :=
  .all (.imp (doubleton 0 0 c.succ) (.mem 0 C.succ))

private theorem fromFamily (h : Hit Γ (NameChild.family x C) 24) (j : Pf Γ (entry x y c) 0) :
    Pf Γ (label C c) 104 := by
  let P := andF (.mem x.succ 0) (NameChild.clean C.succ 0)
  have l := (h.opened.right.atSlot x.succ).ap h.opened.left.pf
  have r := (l.atSlot y.succ).atSlot c.succ
  have u : Pf (P :: Γ.map (rename Fin.succ)) (entry x.succ y.succ c.succ) 0 :=
    carry (Order.added P Γ) j
  exact h.elim (e:=56) (done (r.ap u).right.pf) (of_decide_eq_true rfl)

private theorem sameLabels (h : Pf Γ (label u c) 104)
    (a : Pf Γ (Order.describes carrierF u b) 24)
    (k : Pf Γ (Order.describes carrierF C b) 0) : Pf Γ (label C c) 162 := by
  let D := doubleton 0 0 c.succ
  have i := Order.added D Γ
  have l : Pf (D :: Γ.map (rename Fin.succ)) (.mem 0 u.succ) 107 :=
    ap (Order.extra D (h.fresh.enlarge (of_decide_eq_true rfl) le_rfl))
      (get (d:=0) List.mem_cons_self)
  have r : depth carrierF ≤ 420 := (GraphKit.Orders.dep_relation 1 0 0).trans (by decide)
  have a' := carry i a
  have k' := carry i k
  rw [← show NameChild.carrier u b = Order.describes carrierF u b from rfl,NameChild.renCarrier] at a'
  rw [← show NameChild.carrier C b = Order.describes carrierF C b from rfl,NameChild.renCarrier] at k'
  have left := (Order.spec (C:=u.succ) (s:=b.succ) (pad a' (by decide)) 0 r).1
  have right := (Order.spec (C:=C.succ) (s:=b.succ) (pad k' (by decide)) 0 r).2
  exact (ap right (ap left l)).impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem oldRow (a : FamilySite.Data Γ w W κ L b M)
    (m : Pf Γ (named w x) 512) (j : Pf Γ (entry x y c) 0) :
    Pf Γ (Family.entryClauses w.carrier w.names y c) (2^100+4124) := by
  have known := NameChild.ofEntry a.high.ground (Order.Compose.ordOfReg a.high.reg)
    a.names m (pad j (by decide))
  have h := ((NameChild.atName a.names x).left.ap m).right
  let P := andF (NameChild.carrier 0 b.succ) (NameChild.family x.succ 0)
  have i := Order.added P Γ
  have l := fromFamily (y:=y.succ) (c:=c.succ) h.opened.right (carry i j)
  have t := sameLabels (b:=b.succ) l h.opened.left.pf (a.map i).carrier
  have v : Pf Γ (label w.carrier c) 585 :=
    h.elim (e:=162) (done t) (of_decide_eq_true rfl)
  exact known.andI v (of_decide_eq_true rfl)

/-- The two conditions needed for a new set A. The old name domain
itself need not belong to the final level. -/
def Rows (Γ : List (HF.Formula n)) (w : Site n) (A : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ y c, Pf Δ (entry (f A) y c) 0 →
      Pf Δ (Family.entryClauses (f w.carrier) (f w.names) y c) (2^140)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end

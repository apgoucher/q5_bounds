import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterAccept

/-! # Ranks needed for projecting an active child

Suppose L is the level at c and A is in L. An entry ⟨t,z⟩ ∈ A
immediately bounds t by the first coordinate lemma. For the tag,
use the two right membership proofs z ∈ {t,z} ∈ ⟨t,z⟩. Thus z
belongs to L as well. Every s with z = {s} then lies in L. In
particular, to retain activity along q ↦ r it will suffice to
compare q and r against conditions s in L. There is no need to
assume that q or the entire carrier belongs to L.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Activity
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {A j q r z t c L s : Fin n}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

theorem second (a : CheckRank.Frame Γ c L)
    (u : Pf Γ (.mem j L) (2^101)) (v : Pf Γ (VonNeumannArithmetic.ordered t z j) 24) :
    Pf Γ (.mem z L) (2^102) := by
  let P := andF (doubleton t.succ.succ t.succ.succ 1)
    (andF (doubleton t.succ.succ z.succ.succ 0) (doubleton 1 0 j.succ.succ))
  have hit : Hit Γ (ex (ex P)) 24 := ⟨v,of_decide_eq_true rfl⟩
  have i := comp (Order.added (ex P) Γ) (Order.added P _)
  have F := a.map i
  have E := F.ground.equality
  have o := ordOfReg F.reg
  have parts := hit.opened.opened
  have outer := E.rightMem parts.right.right.pf
  have inner := E.rightMem parts.right.left.pf
  have first := NameChild.down F.ground o (inOfMem F.lev (carry i u)) outer
  have h := NameChild.down F.ground o first inner
  have r := memOfIn (F.ground.uniformAt o) F.lev h
  refine pad (hit.elim (p:=.mem z L) (e:=2^101+3000) ?_ (of_decide_eq_true rfl)) (by decide)
  exact (hit.opened.elim (p:=.mem z.succ L.succ) (done r)).raise (by decide)

theorem label (a : CheckRank.Frame Γ c L)
    (u : Pf Γ (.mem A L) 512) (e : Pf Γ (entry A t z) 24) :
    Pf Γ (.mem z L) (2^103) := by
  let P := andF (VonNeumannArithmetic.ordered t.succ z.succ 0) (.mem 0 A.succ)
  have i := Order.added P Γ
  have hit : Hit Γ (ex P) 24 := ⟨e,of_decide_eq_true rfl⟩
  have F := a.map i
  have o := ordOfReg F.reg
  have p := NameChild.down F.ground o (inOfMem F.lev (carry i u)) hit.opened.right.pf
  have b := memOfIn (F.ground.uniformAt o) F.lev p
  have l := second F (pad b (by decide)) hit.opened.left.pf
  exact pad (hit.elim (p:=.mem z L) (done l) (of_decide_eq_true rfl)) (by decide)

theorem labelMember (a : CheckRank.Frame Γ c L)
    (u : Pf Γ (.mem z L) (2^103)) (v : Pf Γ (doubleton s s z) 24) :
    Pf Γ (.mem s L) (2^104) := by
  have o := ordOfReg a.reg
  have j := a.ground.equality.leftMem (pad v (by decide))
  have l := NameChild.down a.ground o (inOfMem a.lev u) j
  exact pad (memOfIn (a.ground.uniformAt o) a.lev l) (by decide)

theorem child (a : CheckRank.Frame Γ c L) (u : Pf Γ (.mem A L) 512)
    (v : Pf Γ (Atoms.EqLogic.active w q t A) 512) :
    Pf Γ (.mem t L) (2^102) := by
  let P := andF (entry A.succ t.succ 0) (Filter.mark (w.map Fin.succ) q.succ 0)
  have i := Order.added P Γ
  unfold Atoms.EqLogic.active at v
  have hit : Hit Γ (ex P) 512 := ⟨v,of_decide_eq_true rfl⟩
  have F := a.map i
  have o := ordOfReg F.reg
  have p := NameChild.entryRank F.ground o (inOfMem F.lev (carry i u)) hit.opened.left.pf
  have h := memOfIn (F.ground.uniformAt o) F.lev p
  exact pad (hit.elim (p:=.mem t L) (done h) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Activity
end

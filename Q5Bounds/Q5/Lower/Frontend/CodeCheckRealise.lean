import Q5Bounds.Q5.Lower.Frontend.CodeCheckRealiseTag
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAgreeRows
import Q5Bounds.Q5.Lower.Frontend.CodeCheckUniqueBase
import Q5Bounds.Q5.Lower.Frontend.CodeComposeLevel

/-! # Ground members give active children in every check name

Use the second row of the parent's check graph at the prescribed
member. Its child need not be the supplied check syntactically.
Uniqueness identifies the two checks before introducing an empty tag.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Force
open Order.Compose (Hit)
open private CodeInduction.Line.rename_comp CodeInduction.Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {w : Site n} {p g b u y a z : Fin n}

namespace Graph

/-- The height 2^244 left by uniqueness covers arbitrary ground checks.
No liveness or validity hypothesis is needed to activate this row. -/
private theorem activate (w : Site n) (p : Fin n)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512)
    (same : Pf Γ (.eq y u) (2^244)) (c : Pf Γ (contributes u z) 512) :
    Pf Γ (child w p y z) (2^244+1193) := by
  apply pad (fromTags (d:=2^244+1025) w p y z pair zero ?_) (by decide)
  intro m Δ f i t h
  have s : Pf Δ (.eq (f y) (f u)) (2^244) := carry i same
  have r := carry i c
  rw [contributesMap] at r
  exact actTag r (moveTag (E.map i) s h)

/-- Open the parent's graph and the contribution for the specified member.
The two witnesses disappear when the continuation is discharged. -/
theorem withContribution {q : HF.Formula n} (parent : Pf Γ (checkAt z a) 512)
    (m : Pf Γ (.mem b a) 512) (room : price q + 64 ≤ K)
    (body : ∀ {l} {Δ : List (HF.Formula l)} {f : Fin n → Fin l}, Force.extend f Γ Δ →
      ∀ u, Pf Δ (checkAt u (f b)) 512 → Pf Δ (contributes u (f z)) 512 →
        Pf Δ (rename f q) d) : Pf Γ q (max 550 d + 96) := by
  let s := andF (good 0) (entry 0 a.succ z.succ)
  let D := s :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=s)
  have cap := checkDepth z a
  rw [checkEq] at parent cap
  have k := (Hit.mk parent cap).opened
  have h : Pf D (good 0) 24 := k.left.pf
  have r : Pf D (entry 0 a.succ z.succ) 24 := k.right.pf
  have mb : Pf D (.mem b.succ a.succ) 512 := carry i m
  have v := supplies (pad h (by decide)) (pad r (by decide)) mb
  let l := andF (entry 1 b.succ.succ 0) (contributes 0 z.succ.succ)
  have j := Atoms.Mem.bind (Γ:=D) (a:=l)
  have cost : depth (ex l) ≤ 430 := by
    have e := entDepth 1 b.succ.succ 0
    have t := contributesDepth 0 z.succ.succ
    unfold l
    rw [depth_ex,depth_and]
    omega
  have row := (Hit.mk v cost).opened
  have ht := carry j h
  rw [goodMap] at ht
  have u := childCheck ht row.left.pf
  have q' : price (rename Fin.succ q) + 64 ≤ K := by
    rw [price,GraphKit.depth_rename]
    exact room
  apply pad (parent.exE (q:=q) (e:=max 550 d+48) ?_ (Order.room cap) room) (by omega)
  refine v.exE (q:=rename Fin.succ q) (e:=d) ?_ (Order.room cost) q'
  rw [CodeInduction.Line.rename_comp]
  exact body (comp i j) 0 u (pad row.right.pf (by decide))

theorem realiseAt (w : Site n) (p : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uq : CheckUnique.Small Γ) (parent : Pf Γ (checkAt z a) 512)
    (m : Pf Γ (.mem b a) 512) (ck : Pf Γ (checkAt y b) 512) :
    Pf Γ (child w p y z) (2^244+1289) := by
  refine withContribution (d:=2^244+1193) parent m
    (Order.room ((Atoms.EqLogic.activeDepth ..).trans (by decide))) ?_
  intro l Δ f i u childCheck c
  have e : Pf Δ (ex (empty 0)) 512 := carry i zero
  have same := uq i (f b) (f y) u (carryCheck i ck) childCheck
  exact activate (w.map f) (f p) (E.map i) (carryPair i pair) e same c

end Graph

/-- A check graph for a set already contains a check for each member. -/
theorem familyChild (h : Pf Γ (checkAt z a) 512) (m : Pf Γ (.mem b a) 512) :
    Pf Γ (ex (checkAt 0 b.succ)) (2^200) := by
  have cost : price (ex (checkAt 0 b.succ)) + 64 ≤ K := by
    have t := checkDepth 0 b.succ
    rw [price,depth_ex]
    unfold K
    omega
  apply pad (Graph.withContribution (d:=524) h m cost ?_) (by decide)
  intro l Δ f i u c _
  have small : price (rename f (ex (checkAt 0 b.succ))) ≤ K := by
    rw [price,GraphKit.depth_rename]
    exact (Nat.le_add_right _ 64).trans cost
  rw [CodeInduction.Line.rename_ex] at small ⊢
  refine Deriv.exI (d:=512) u ?_ small
  rw [renCheck,renCheck]
  exact c

theorem realise (w : Site n) (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (uq : CheckUnique.Small Γ) : Realise Γ w := by
  intro m Δ f i p z a b y _ h mem ck
  have e : Pf Δ (ex (empty 0)) 512 := carry i zero
  exact pad (Graph.realiseAt (w.map f) p (E.map i) (Graph.carryPair i pair)
    e (uq.map i) h mem ck) (by decide)

end Q5Bounds.Frontend.SetProof.Decide
end

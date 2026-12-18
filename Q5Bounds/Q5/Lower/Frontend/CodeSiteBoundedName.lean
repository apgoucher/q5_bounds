import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterWrite
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionEligible

/-! # Building a low forcing name by filtering a bounded set

Slot zero is the candidate row. The other slots of the filter are
parameters that stay fixed while the candidate varies. The application
supplies the row test and a proof that accepted pairs are legal entries.
The frontend handles substitution, Separation, the stage bound and
reopening the table in later contexts. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)

namespace BoundedName
open Order.Compose (sub iffF)
variable {k e : Nat} {J : Fin n} {σ : Fin k → Fin n}

structure Test (k : Nat) where
  code : HF.Formula (k+1)
  slots : k ≤ 9
  size : depth code ≤ 419

variable {P : Test k}

def Test.rule (P : Test k) :=
  GroundRules.Rule.separate P.code P.slots (P.size.trans (by decide))

def Test.atRow (P : Test k) (σ : Fin k → Fin n) (r : Fin n) :=
  rename (Fin.cases r σ) P.code

theorem rowMap (f : Fin n → Fin m) :
    rename f (P.atRow σ r) = P.atRow (f ∘ σ) (f r) := by
  rw [Test.atRow,Test.atRow,Line.rename_comp]
  exact congrArg (fun g => rename g P.code) (funext (Fin.cases rfl (fun _ => rfl)))

def describe (P : Test k) (σ : Fin k → Fin n) (J z : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 z.succ) (andF (.mem 0 J.succ) (P.atRow (Fin.succ ∘ σ) 0)))

theorem descMap (f : Fin n → Fin m) :
    rename f (describe P σ J z) = describe P (f ∘ σ) (f J) (f z) := by
  simp only [describe,iffF,rename,Line.rename_and,rowMap]
  rfl

theorem formula (P : Test k) (σ : Fin k → Fin n) (J : Fin n) :
    rename (Fin.cases J σ) (PathSeparate.schema P.code) =
      ex (describe P (Fin.succ ∘ σ) J.succ 0) := by
  have eq : (fun i => Fin.cases (0 : Fin (n+2)) (Fin.succ ∘
      fun i => Fin.cases (0 : Fin (n+1)) (Fin.succ ∘ Fin.cases J σ) i) i) ∘
        PathSeparate.indices k = Fin.cases 0 (Fin.succ ∘ Fin.succ ∘ σ) :=
    funext (Fin.cases rfl (fun _ => rfl))
  simp only [PathSeparate.schema,Line.rename_ex,rename,Line.rename_and,Line.rename_comp,eq]
  rfl

theorem cost (P : Test k) (σ : Fin k → Fin n) (J z : Fin n) :
    depth (describe P σ J z) ≤ 427 := by
  have := P.size
  simp only [describe,iffF,Test.atRow,depth,depth_and,depth_rename]
  omega

structure Table (Γ : List (HF.Formula n)) (P : Test k) (σ : Fin k → Fin n) (J z : Fin n) : Prop where
  law : Pf Γ (describe P σ J z) 0

theorem Table.map (h : Table Γ P σ J z) (i : Force.extend f Γ Δ) :
    Table Δ P (f ∘ σ) (f J) (f z) :=
  ⟨by rw [←descMap]; exact carry i h.law⟩

theorem Table.atRow (h : Table Γ P σ J z) (r : Fin n) :
    Hit Γ (iffF (.mem r z) (andF (.mem r J) (P.atRow σ r))) 2 := by
  have a := Hit.mk h.law ((cost ..).trans (by decide))
  unfold describe at a
  have g := a.atSlot r
  simp only [iffF,Line.rename_and,rename,rowMap] at g
  exact g

theorem Table.subset (h : Table Γ P σ J z) : Pf Γ (sub z J) 512 := by
  have i := Order.added (.mem 0 z.succ) Γ
  have t := (((h.map i).atRow 0).left.ap (get (d:=0) List.mem_cons_self)).left
  exact pad ((done t.pf).imp.all (of_decide_eq_true rfl)) (by decide)

theorem Table.selected (h : Table Γ P σ J z) (m : Pf Γ (.mem r z) 24) :
    Hit Γ (P.atRow σ r) 51 := ((h.atRow r).left.ap m).right

theorem Table.put (h : Table Γ P σ J z) (m : Pf Γ (.mem r J) d)
    (ok : Pf Γ (P.atRow σ r) e) : Pf Γ (.mem r z) (max d e+27) := by
  have step := (h.atRow r).right
  exact pad (ap step.pf (((done m).leftRight (done ok)) step.assume.size)) (by omega)

theorem withTable {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : P.rule ∈ rules) (σ : Fin k → Fin n) (J : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Table Δ P (f ∘ σ) (f J) z → Pf Δ .bot d) :
    Pf Γ .bot (d+96) := by
  have h := ready.separate paid J σ
  rw [formula] at h
  let V := describe P (Fin.succ ∘ σ) J.succ 0
  have sz : depth (ex V) ≤ 430 := by
    have l : depth V ≤ 427 := cost ..
    rw [depth_ex]; omega
  have bad := body (Order.added V Γ) 0 ⟨get List.mem_cons_self⟩
  have := P.slots
  exact pad (h.exE (q:=.bot) bad (Order.room sz) (of_decide_eq_true rfl)) (by omega)

end BoundedName
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end

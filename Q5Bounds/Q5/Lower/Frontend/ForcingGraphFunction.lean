import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunctionEntry

/-! # Functionality of the common set graph

The guarded pure formula is derived in GraphCollect.opened before the
height arguments. Its single free set slot is the collected graph E. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

open VonNeumannArithmetic (functional)
open private grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

theorem readEntry (σ : Fin n → Idx F) (i j k : Fin n) :
    ambient (entry i j k) (nm ∘ σ) = J (σ i) (σ j) (σ k) := by
  have q : entry i j k = SetArithmetic.rename (three i j k) (entry 0 1 2) :=
    (Order.renameEntry (three i j k) 0 1 2).symm
  rw [q,Local.ambientRename]
  exact congrArg (ambient (entry 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun l => l.elim0))))

private def guardedForall (P : Form (.raw :: F)) : Form F :=
  ((guard top).imp P).forallFreeTop Kind.raw

private def fresh (σ : Fin n → Idx F) : Fin (n+1) → Idx (.raw :: F) :=
  Fin.cases .here (up ∘ σ)

private theorem readAll (P : HF.Formula (n+1)) (σ : Fin n → Idx F) :
    ambient (.all P) (nm ∘ σ) = guardedForall (ambient P (nm ∘ fresh σ)) := by
  have k : (Fin.cases top (fun i => (nm (σ i)).weakenFree Kind.raw) : Fin (n+1) → Raw (.raw :: F))
      = nm ∘ fresh σ := funext (Fin.cases rfl fun _ => rfl)
  exact congrArg guardedForall (congrArg (ambient P) k)

private theorem readImp (P Q : HF.Formula n) (σ : Fin n → Idx F) :
    ambient (.imp P Q) (nm ∘ σ) = (ambient P (nm ∘ σ)).imp (ambient Q (nm ∘ σ)) := rfl

private theorem readEqual (i j : Fin n) (σ : Fin n → Idx F) :
    ambient (.eq i j) (nm ∘ σ) = ep (σ i) (σ j) := Quot.Move.eqAt _ _

def allUnique (b : Idx F) : Form F :=
  guardedForall (guardedForall (guardedForall
    (uniqueAt (twice (up b)) (twice (.here : Idx (.raw :: F))) (xSlot (.raw :: F)) .here)))

theorem readFunctional (b : Idx F) :
    ambient (functional (0 : Fin 1)) (fun _ => nm b) = allUnique b := by
  rw [show (fun _ : Fin 1 => nm b) = nm ∘ (fun _ : Fin 1 => b) from rfl]
  rw [functional,readAll,readAll,readAll,readImp,readImp,readEntry,readEntry,readEqual]
  rfl

theorem functionalOf (h : Moves Γ g a 0) (c : D Γ (law g a b) 50010) :
    D Γ (ambient (functional (0 : Fin 1)) (fun _ => nm b)) 50124 := by
  rw [readFunctional]
  have k := ((h.lift.weaken (guard top)).lift.weaken (guard top)).lift.weaken (guard top)
  have m := (liftLaw ((liftLaw ((liftLaw c).weaken (guard top))).weaken (guard top))).weaken
    (guard top)
  let x := twice (.here : Idx (.raw :: F))
  let y := xSlot (.raw :: F)
  have u := uniqueEntries (b:=twice (up b)) (x:=x) (y:=y) (z:=.here) k (by decide) (grow m)
    ((Deduction.hyp (.there (.there .here))).enlarge (by decide) le_rfl)
    ((Deduction.hyp (.there .here)).enlarge (by decide) le_rfl)
    ((Deduction.hyp .here).enlarge (by decide) le_rfl)
  apply u.intro.allI.intro.allI.intro.allI.enlarge _ le_rfl
  have w := uniqueRank (twice (up b)) x y .here
  simp only [formulaRank,formulaRank_all,guardRank,K]; omega

theorem quotientFunctional :
    D opened (ambient (functional (0 : Fin 1)) (fun _ => nm .here)) 50124 :=
  functionalOf movesOpened entryLaw

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end

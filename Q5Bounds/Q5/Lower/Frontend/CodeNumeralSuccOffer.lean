import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetBase
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNatural

/-! # Supplying a guarded successor to the closure formula -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open RawEventualStage (numeralLaw)
open SetArithmetic (two)
open Proof
variable {F G : Ctx} {Γ : Assumptions F}

open ForcedFinish.Link.Accept
open Line (read)
open VonNeumannArithmetic (ex andF)
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Line.read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def successorWitnessF : HF.Formula 2 :=
  ex (andF (VonNeumannArithmetic.successor 1 0) (.mem 0 2))

def successorWitness (x w : Raw F) := read successorWitnessF (two x w)

theorem successorWitnessRank (x w : Raw F) : formulaRank (successorWitness x w) ≤ 1024 :=
  (Line.read_rank successorWitnessF _).trans (by decide +kernel)

theorem shiftWitness (x w : Variable F Kind.raw) :
    (successorWitness (.fvar x) (.fvar w)).weakenFree Kind.num =
      successorWitness (.fvar (.there x)) (.fvar (.there w)) := by
  rw [successorWitness,successorWitness,Line.read_ambient,Line.read_ambient,Natural.shift]
  exact congrArg (GraphKit.ambient successorWitnessF) (funext <| Fin.cases rfl
    (Fin.cases rfl (fun i => i.elim0)))

theorem provide {x w y : Raw F}
    (g : Deduction Γ (guard y) 512 512)
    (s : Deduction Γ (read (VonNeumannArithmetic.successor 0 1) (two x y)) (2^220) (2^220))
    (m : Deduction Γ (quotientMember y w) 16000 16020) :
    Deduction Γ (successorWitness x w) (2^221) (2^221) := by
  let ρ : Fin 3 → Raw F := Fin.cases y (two x w)
  have a : Deduction Γ (read (VonNeumannArithmetic.successor 1 0) ρ) (2^220) (2^220) := by
    rw [show VonNeumannArithmetic.successor (1 : Fin 3) 0 =
      SetArithmetic.rename (two 1 0) (VonNeumannArithmetic.successor 0 1) from rfl,
      Line.read_rename,SetArithmetic.two_map]
    exact s
  have b : Deduction Γ (read (.mem 0 2) ρ) (2^220) (2^220) := by
    rw [Line.read_ambient]
    exact m.enlarge (by decide) (by decide)
  have r := Line.CheckChild.pairI (by decide +kernel) a b
  have t := Line.CheckChild.exI (ρ:=two x w) (x:=y)
    (p:=andF (VonNeumannArithmetic.successor 1 0) (.mem 0 2)) (by decide +kernel)
    (g.enlarge (show 512 ≤ 2^220 by decide) le_rfl) r
  exact t.enlarge (by decide) (by decide)

def premise (Γ : Assumptions F) (w : Raw F) :=
  quotientMember top (old w) :: guard top :: liftHyps .raw Γ

theorem finish (w : Raw F)
    (h : Deduction (premise Γ w) (successorWitness top (old w)) (2^240) (2^240)) :
    Deduction Γ (Natural.closed w) (2^250) (2^250) := by
  have form : Natural.closed w =
      (((guard top).imp ((quotientMember top (old w)).imp
        (successorWitness top (old w)))).forallFreeTop Kind.raw) := by
    rw [Natural.closed,← Line.read_ambient,Natural.closedF,Line.Ground.readAll,Line.read_imp]
    apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
    apply congrArg (Formula.imp (guard top))
    refine congrArg₂ Formula.imp ?_ ?_
    · rw [Line.read_ambient]
      rfl
    · exact congrArg (read successorWitnessF) (funext <| Fin.cases rfl
        (Fin.cases rfl (fun i => i.elim0)))
  rw [form]
  unfold premise at h
  apply h.intro.intro.allI.enlarge
  · have a := Rep.qrank top (old w)
    have b := successorWitnessRank top (old w)
    simp only [formulaRank,rank_guard]
    omega
  · decide

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end

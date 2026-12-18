import Q5Bounds.Q5.Lower.Frontend.CodeSetTheoryMember
import Q5Bounds.Q5.Lower.Frontend.CodeSetPacket

/-! # Closed set axioms in the verifier background

Pairing uses the first essential test of the graph. Empty Set uses the
empty class and the outer declaration. Both sentences are available
in the input context before any of the forcing fields are opened. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.ForcedFinish
open RawAccessibleNames (guard)
open Proof

namespace Pairing
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Rep (qrank erank)
variable {F : Ctx} {Γ : Assumptions F}

private theorem descRank (x y z : Id F) : formulaRank (description x y z) ≤ 100 := by
  have a : formulaRank (belongsTo .here (up z)) ≤ 18 := qrank _ _
  have b : formulaRank (same .here (up x)) ≤ 18 := erank _ _
  have c : formulaRank (same .here (up y)) ≤ 18 := erank _ _
  have g : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
  simp only [description,formulaRank_all,both,formulaRank,g]; omega

/-- A raw existential with a guarded witness proves the corresponding
existential in the membership language. -/
private theorem witness {D P : Form (.raw :: F)}
    (kd : formulaRank D ≤ 100) (kp : formulaRank P ≤ 100)
    (d : Deduction Γ (D.existsFreeTop Kind.raw) 5961 114)
    (a : Deduction (D :: liftHyps .raw Γ) (guard top) 100 33)
    (p : Deduction (D :: liftHyps .raw Γ) P 256 562) :
    Deduction Γ (quantified P) 5961 580 := by
  let test := (guard (top : Raw (.raw :: F))).imp (P.imp .falsum)
  let against := Formula.weakenFree (σ:=language) Kind.raw (test.forallFreeTop Kind.raw)
  let Δ := D :: liftHyps .raw Γ
  have g : formulaRank (guard (F:=.raw::F) top) = 11 := rfl
  have h : Deduction (against :: Δ) test 256 1 := by
    let r : Proof (against :: Δ) against := .hyp .here
    refine ⟨Proof.allEHere (p:=test) r,?_,?_⟩
    · have z : r.rank = 0 := rfl
      rw [rank_allEHere,z]
      simp only [test,formulaRank,g]; omega
    · rw [height_allEHere]; exact le_rfl
  have b : Deduction Δ ((quantified P).weakenFree Kind.raw) 5961 570 := by
    apply ((h.mp (a.weaken _)).mp (p.weaken _)).intro.enlarge
    · simp only [against,test,formulaRank,formulaRank_weaken,formulaRank_all,g]; omega
    · decide
  apply (d.exE (q:=quantified P) b).enlarge
  · simp only [quantified,formulaRank,formulaRank_all,g]; omega
  · decide

abbrev add (Γ : Assumptions F) := guard top :: liftHyps .raw Γ

private theorem rawPairs :
    Deduction context (RawRelationCodes.unorderedIn Uniform.inputScope) 5961 108 :=
  Source.Forcing.Realize.Critical.test (t:=.pairs) (List.mem_append_left _ (.head _))

private theorem proveIn (h : Deduction Γ (RawRelationCodes.unorderedIn F) 5961 108) :
    Deduction Γ (GraphKit.ambient (PureZFCore.sentence .pairing) Fin.elim0) 5961 584 := by
  let G := Kind.raw :: Kind.raw :: F
  let x : Id G := .there .here
  let y : Id G := .here
  let Δ := add (add Γ)
  have k : Deduction Δ (RawRelationCodes.unorderedIn G) 5961 112 :=
    (((h.lift .raw).weaken _).lift .raw).weaken _
  have d := choose x y k
  have a : Deduction (fresh x y :: liftHyps .raw Δ) (guard top) 100 33 :=
    pairLive x y (.there .here) .here
  let P := description (up x) (up y) .here
  have p : Deduction (fresh x y :: liftHyps .raw Δ) P 256 562 := describe .here
  have price : formulaRank P ≤ 100 := descRank _ _ _
  have hit := witness (by exact of_decide_eq_true rfl) price d a p
  apply hit.intro.allI.intro.allI.enlarge _ le_rfl
  have g (B : Ctx) : formulaRank (guard (F:=.raw::B) top) = 11 := rfl
  simp only [quantified,formulaRank,formulaRank_all,g]; omega

theorem ground :
    Deduction context (GraphKit.ambient (PureZFCore.sentence .pairing) Fin.elim0) 5961 584 :=
  proveIn rawPairs

end Pairing

theorem pairingAtSetup :
    Deduction start (Line.read (PureZFCore.sentence .pairing) Fin.elim0) 5961 594 :=
  Local.Vacant.closedAtSetup Pairing.ground

def closedAtInput (p : HF.Formula 0) : HF.Formula 1 := SetArithmetic.rename Fin.elim0 p

/-- Add any closed deduction at its original price to the common background. -/
theorem Background.consClosed {Ω : List (HF.Formula 1)} (b : Background Ω)
    {p : HF.Formula 0} {k d : Nat}
    (h : Deduction start (Line.read p Fin.elim0) k d)
    (rank : k ≤ 2^256) (height : d ≤ 2^254) :
    Background (closedAtInput p :: Ω) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · rw [closedAtInput,Line.read_rename]
    have e : Link.input ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 :=
      funext fun i => i.elim0
    rw [e]
    exact h.enlarge rank height
  · exact b _ hq

def pairTheory := [closedAtInput (PureZFCore.sentence .pairing), closedAtInput Local.Vacant.emptySet]

theorem pairBackground : Background pairTheory := by
  have b : Background [] := fun _ h => by cases h
  have a := b.consClosed Local.Vacant.emptyAtSetup (by decide) (by decide)
  exact a.consClosed pairingAtSetup (by decide) (by decide)

end Q5Bounds.Frontend.SetProof
end

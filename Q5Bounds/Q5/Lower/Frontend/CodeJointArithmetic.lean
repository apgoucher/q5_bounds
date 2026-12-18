import Q5Bounds.Q5.Lower.Frontend.CodeJointExtra
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagBound

/-! # Twenty closed inputs for the proof row

The two extra inductions let the eight-slot report use positive
differences, commute products and bound quotients. The required
filter formulas have ground proofs at the same fixed costs. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {b M L U W κ q t r c : Fin n} {f : Fin n → Fin m}
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 5}

open DecoderArithmetic

abbrev diff := Filter.lift (Difference.point 1 0)
abbrev commute := Filter.lift (Commutative.point 1 0)

def augment (Ω : List (HF.Formula 1)) :=
  closedAtInput (Filter.law commute) :: closedAtInput (Filter.law diff) :: Ω

theorem background (a : Background Ω) : Background (augment Ω) :=
  (a.consClosed (Filter.atSetup (Difference.small.trans (by decide))) (by decide) (by decide)).consClosed
    (Filter.atSetup (Commutative.small.trans (by decide))) (by decide) (by decide)

abbrev theoryAt (Ω : List (HF.Formula 1)) := Operation.theory (full (augment Ω))

theorem input (a : Background Ω) : Background (base (full (augment Ω))) :=
  inputBackground (NoCycle.insert (Filter.background (LowTag.insert (background a))))

theorem assembleRow (i : Nonempty (SitePlan (theoryAt Ω)))
    (o : Orders (augment Ω)) (r : Row.Input.Remaining (Commutative.rowTheory 5)) :
    SetupProofs (withCollection (base (full (augment Ω)))) (Commutative.rowTheory 5) := by
  have s : Filter.Ready (above (augment Ω)) := Filter.Bounded.ready (Orders.bounded o)
  have k := s.fixed
  have a := Orders.extra o Difference.small (.tail _ List.mem_cons_self)
  have b := Orders.extra o Commutative.small List.mem_cons_self
  exact ⟨i,Commutative.fromRow (fun _ e => e) r,Commutative.rowDepth 5,
    Commutative.forcedRow k s.separated a b, equationsAt k⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end

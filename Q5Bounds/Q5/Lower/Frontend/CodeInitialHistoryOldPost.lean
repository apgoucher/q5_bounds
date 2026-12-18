import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOldInsert

/-! # A later answer from an old choice

Inclusion of an early condition in the later carrier and the lifted
edge may have long proofs. Discharge those two hypotheses by cuts
before passing from an actual active tag to forced membership. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Decide.Graph (carryPair)
open Atoms.EqLogic (carryActive)
open Atoms.Equation (join joinIntro Unions openOne)
open GroundRules (Ready Rule)
open Hierarchy.FirstHead (pow powerLaw)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w v : Site n} {f : Fin n → Fin m} {x E Y H P R S p r z c a b u t : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

theorem Name.post (s : Name Γ w x E Y) (C : Short.Rules Γ v)
    (vr : Pf Γ (Force.valid v r) 512) (vp : Pf Γ (Force.valid v p) (2^246))
    (rp : Pf Γ (edge v r p) (2^245)) (early : Pf Γ (Force.valid w p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p a x) (2^246))
    (ab : Pf Γ (entry E a b) (2^246)) :
    Pf Γ (Atoms.EqLogic.memAt v r b Y) (2^247+64) := by
  let P := Force.valid v p
  let Q := edge v r p
  have i : Force.extend id Γ (Q::P::Γ) := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have tag : Pf (Q::P::Γ) (Atoms.EqLogic.active v r b Y) (2^247) :=
    (s.map i).insert (C.map i) (carryValid i vr) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self) (carryValid i early) (carryActive i act) (carry i ab)
  have out : Pf Γ (Atoms.EqLogic.active v r b Y) (2^247+12) := by
    apply (vp.cut ((Order.extra P rp).cut tag)).enlarge _ (by decide)
    have h := Atoms.EqLogic.activeDepth v r b Y
    have small : depth (edge v r p) ≤ 64 := of_decide_eq_true rfl
    simp only [Force.valid,price,depth,K]
    omega
  exact pad (Decide.childMember C.A vr out) (by unfold Force.T; decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Old
end

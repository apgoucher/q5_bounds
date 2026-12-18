import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionName

/-! # Choosing a single set of all legal path rows

The two supports are the literal children of the checked length and
of the value name Y. Bounding the children of Y directly avoids a
separate ground construction with the graph's double union.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open Force (Site Pf pad ap get carry comp checkAt)
open HeadForcing.Dependent.Transition (Ground withGround)
open Atoms.Equation (Unions bounded allBounded domainDepth boundsDepth openOne)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (withTable)
open Hierarchy.FirstHead (powerLaw)
open DecoderArithmetic.Values (closedMap)
open Decide.Graph (carryPair)

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {t p q i a b η Y B F S H T : Fin n}

structure Allocated (Γ : List (HF.Formula n)) (w : Site n) (t η q Y B F S T : Fin n) : Prop where
  witnesses : ∃ I H, Pf Γ (Atoms.Equation.bounded w I t) 24 ∧ HeadForcing.Dependent.Transition.Ground Γ w I Y H ∧ Name Γ w η q Y B F S H T

theorem Allocated.map {f : Fin n → Fin m} (h : Allocated Γ w t η q Y B F S T)
    (j : Force.extend f Γ Δ) :
    Allocated Δ (w.map f) (f t) (f η) (f q) (f Y) (f B) (f F) (f S) (f T) := by
  obtain ⟨I,H,s,g,r⟩ := h.witnesses
  exact ⟨f I,f H,carry j s,g.map j,carryName r j⟩

theorem allocate {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : test.rule ∈ rules) (w : Site n) (t η q Y B F S : Fin n)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ T, Allocated Δ (w.map f) (f t) (f η) (f q) (f Y) (f B) (f F) (f S) T →
      Pf Δ .bot d) : Pf Γ .bot (max 626 d+1200) := by
  refine pad (openOne (q:=.bot) (e:=max 626 d+1056) (allBounded E pair un w t t)
    ((domainDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ j both
  have bound := both.left (Atoms.Mem.cap (boundsDepth ..) (by decide))
  have z : Pf Θ (ex (empty 0)) 512 := carry j zero
  refine pad (HeadForcing.Dependent.Transition.withGround (d:=d+96) (w.map Fin.succ) 0 Y.succ (E.map j)
    (carryPair j pair) (un.map j) (DecoderArithmetic.Values.closedMap j pwr) z ?_) (by omega)
  intro m Δ f k H g
  have c := comp j k
  let σ := f ∘ Fin.succ
  refine Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName.withTable (P:=test) (ready.map c) paid
    (params (w.map σ) (σ η) (σ q) (σ Y) (σ B) (σ F) (σ S)) H ?_
  intro l Ξ u r T tab
  rw [paramsMap] at tab
  exact body (comp c r) T ⟨u (f 0),u H,carry (comp k r) bound,g.map r,tab⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

import Q5Bounds.Q5.Lower.Frontend.CodeJointReady
import Q5Bounds.Q5.Lower.Frontend.CodeJointSite
import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterOffers

/-! # Bounding the tags suffices for every separation used in the row

The five parameters may be chosen in any extension of the site.
Only then is the underlying order opened. Its high level M is
the one in which the filter must find a bounding set of tags. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 5}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open Order.Compose (Ground source levelsOf)

/-- The tag construction can use the whole context of the actual row,
including all the input laws and any extra ground deductions in Ω. -/
def Bounded (Ω : List (HF.Formula 1)) : Prop :=
  ∀ P ∈ tests, ∀ {m} {Δ : List (HF.Formula m)} {f : Fin 12 → Fin m},
    Force.extend f (site (context Ω)) Δ →
    ∀ W κ L b M, FamilySite.Data Δ (progressSite.map f) W κ L b M →
      Order.Frame Δ b (f progressSite.carrier) (f progressSite.order) →
      Pf Δ (rename (fun _ => b) Source.Forcing.Realize.cofinalHeads) 48 →
      Targets Δ (progressSite.map f) M P

theorem Bounded.ready (r : Bounded Ω) : Ready Ω := by
  intro P h n Γ f i τ live next
  let U := withCollection (base (context Ω))
  have o := orderInputs U
  have k : Ground (Order.base 11 (setupTheory U)) :=
    ⟨o.equality.atBase 11,source o.meet,levelsOf (source o.levels)⟩
  have s : Pf (site (context Ω)) (Prepared.siteAt progressSite) 0 := get List.mem_cons_self
  have u := carry i s
  rw [Prepared.siteAt,Line.rename_comp,SetArithmetic.three_map] at u
  apply pad (FamilySite.withFrame (q:=.bot) (w:=progressSite.map f) (d:=54*T)
    ((k.push Prepare.site).map i) u (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g j W κ L b M a frame co
  have e := comp i j
  have c := (setupLaws U).map e
  have o' := (setupSite (collectionInputs (base (context Ω)))).order.map e
  have laws : Force.Laws Δ (progressSite.map (g ∘ f)) := Force.Laws.map (checks (context Ω)).data.order e
  have back := DecoderArithmetic.Values.closedMap e (available Ω h)
  have tar : Targets Δ (progressSite.map (g ∘ f)) M P := r P h e W κ L b M a frame co
  apply offersAt a c.pair c.unions o' laws (bounds h) back tar (sameContext Δ)
    (g ∘ τ) (fun t => carry j (live t))
  intro l Θ b' z h' live' ok
  exact next (comp j z) h' live' ok

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end

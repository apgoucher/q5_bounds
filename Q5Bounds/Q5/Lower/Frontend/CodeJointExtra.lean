import Q5Bounds.Q5.Lower.Frontend.CodeJointRegular

/-! # Additional forced Separation instances

The order and rank arguments are uniform in the tested formula.
The initial context supplies its specific ground filter law. Then
the only syntactic side condition is the depth bound for that test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth)
open SetArithmetic (rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open Order.Compose (Ground source levelsOf)
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 12 → Fin n}
    {W κ U b M : Fin n} {Ω : List (HF.Formula 1)} {P : HF.Formula 5}

private theorem extraTargets (r : Orders Ω) (s : depth P ≤ 9000)
    (i : Force.extend f (site (full Ω)) Γ)
    (a : FamilySite.Data Γ (progressSite.map f) W κ U b M)
    (o : Order.Frame Γ b (f progressSite.carrier) (f progressSite.order))
    (co : Pf Γ (Head.cofinal b) 48) : Filter.Targets Γ (progressSite.map f) M P := by
  have d : Homogeneous Γ (progressSite.map f) b M := r i W κ U b M a o co
  have l := (setupLaws (withCollection (base (full Ω)))).map i
  apply Head.targets a l co
  intro m Δ g j c L τ lev live low
  have t := l.map j
  have k := (setupNumbers (checks (full Ω))).map (comp i j)
  have law := DecoderArithmetic.Values.closedMap (comp i j) (levelLaw Ω)
  have u : Filter.Projected Δ (progressSite.map (g ∘ f)) L (τ 0) (Select.tail τ) P :=
    Homogeneous.project (Homogeneous.map d j) (a.map j).high (o.map j)
      t.pair k.data.order k.closed law s τ lev live (fun v => pad (low v) (by decide))
  intro l Θ φ j'
  exact Filter.Projected.ofZero u lev.frame t.pair (NumberCases.obtainZero t.nums.seed)
    (pad (low 0) (by decide)) j'

theorem Orders.extraOffers (r : Orders Ω) (s : depth P ≤ 9000)
    (h : closedAtInput (Filter.law P) ∈ Ω) :
    Select.Offers (site (full Ω)) progressSite P := by
  have hx : Order.closed 12 (Filter.law P) ∈ site (full Ω) :=
    Filter.retain (Ω:=Filter.augment (above Ω)) (P:=P)
      (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  intro n Γ f i τ live next
  let U := withCollection (base (full Ω))
  have o := orderInputs U
  have k : Ground (Order.base 11 (setupTheory U)) :=
    ⟨o.equality.atBase 11,source o.meet,levelsOf (source o.levels)⟩
  have sit : Pf (site (full Ω)) (Prepared.siteAt progressSite) 0 := get List.mem_cons_self
  have u := carry i sit
  rw [Prepared.siteAt,Line.rename_comp,SetArithmetic.three_map] at u
  apply pad (FamilySite.withFrame (q:=.bot) (w:=progressSite.map f) (d:=54*T)
    ((k.push Prepare.site).map i) u (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g j W κ L b M a frame co
  have e := comp i j
  have c := (setupLaws U).map e
  have o' := (setupSite (collectionInputs (base (full Ω)))).order.map e
  have laws : Force.Laws Δ (progressSite.map (g ∘ f)) := Force.Laws.map (checks (full Ω)).data.order e
  have back := DecoderArithmetic.Values.closedMap e hx
  have tar : Filter.Targets Δ (progressSite.map (g ∘ f)) M P := extraTargets r s e a frame co
  apply Filter.offersAt a c.pair c.unions o' laws s back tar (sameContext Δ)
    (g ∘ τ) (fun t => carry j (live t))
  intro l Θ b' z h' live' ok
  exact next (comp j z) h' live' ok

/-- Any further five-slot predicate can be used after adding its ground
filter instance to the original hypotheses, with no change to Filter.tests. -/
theorem Orders.extra (r : Orders Ω) (s : depth P ≤ 210)
    (h : closedAtInput (Filter.law P) ∈ Ω) :
    Pf (Row.Input.contextAt (full Ω))
      (tr progressSite 0 Fin.elim0 (RawSeparate.sepF P)) (2^253) := by
  let Δ := Prepare.site :: Row.Input.contextAt (full Ω)
  have i : Force.extend id (site (full Ω)) Δ := by
    apply Atoms.EqLogic.keep
    intro u hu
    rcases List.mem_cons.mp hu with rfl | b
    · exact List.mem_cons_self
    · exact .tail _ (List.mem_append_right _ b)
  obtain ⟨a,v,_⟩ := progressData (Operation.theory (full Ω))
  have v' : Pf Δ (Force.valid progressSite 0) T := Order.extra _ v
  have t : AtEach (site (full Ω)) progressSite (RawSeparate.sepF P) (60*T) :=
    Select.Offers.separate (Orders.extraOffers r (s.trans (by decide)) h)
      (checks (full Ω)).data (setupNumbers (checks (full Ω))).closed (s.trans (by decide))
  have z : Pf Δ (tr progressSite 0 Fin.elim0 (RawSeparate.sepF P)) (60*T) := t i v'
  exact pad (z.inlineProof a) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end

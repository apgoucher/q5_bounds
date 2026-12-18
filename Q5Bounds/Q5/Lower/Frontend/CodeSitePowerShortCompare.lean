import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortReading

/-! Comparison after reading any two registered values at a common head. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

open HeadForcing.Dependent.Transition (refineHistory)
open HeadForcing.Dependent.Transition.Short (Rules)
open Greatest.Permutation (cite)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (ordinalDown)
open private MixedHistory.Projected.shiftCheck from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortReading
attribute [local irreducible] checkAt Q5Bounds.Choice.SetForcing.Atomic.translate

namespace MixedHistory.Projected
variable {G E L K₀ F k J I Z V b' q' x' : Fin n}
variable {A : QuotientRows.Args n}

private theorem casesAt (env : Order.Compose.Joint.Ordinals.Inputs Γ)
    (ord : Pf Γ (ordinalFormula i) 140)
    (ji : Pf Γ (.mem j i) 96) (ki : Pf Γ (.mem k i) 96)
    (less : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (.mem j k) 0 → Pf Δ .bot d)
    (more : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (.mem k j) 0 → Pf Δ .bot d)
    (eq : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (.eq j k) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^110)+100) := by
  let P := HF.Formula.mem j k
  let Q := HF.Formula.mem k j
  let E := HF.Formula.eq j k
  have a : Pf Γ (P.imp .bot) (d+3) :=
    (less (Force.addContext Γ P) (get List.mem_cons_self)).impI.enlarge
      (of_decide_eq_true rfl) (by omega)
  have b : Pf Γ (Q.imp .bot) (d+3) :=
    (more (Force.addContext Γ Q) (get List.mem_cons_self)).impI.enlarge
      (of_decide_eq_true rfl) (by omega)
  have gap := env.compare (pad (ordinalDown ord ji) (by decide))
    (pad (ordinalDown ord ki) (by decide))
  have u := eq (Force.addContext Γ E) (get List.mem_cons_self)
  exact pad (cite (ap (ap gap a) b) (of_decide_eq_true rfl) (of_decide_eq_true rfl) u) (by omega)

private theorem starting (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,α 16⟩ i v s r j J x Y)
    (c : Pf Γ (checkAt D x') 512)
    (go : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' d) :
    Pf Γ .bot (max d limit+30000) := by
  have rules' := rules h.query.paid h.query.order h.query.data
  have same := equality (Ω:=Ω) (C:=C) (R:=R) h.query.scope rules'
  have law := l.stepAt rules' h.live vr h.checked h.good
  exact pad (Reach.start go rules' h.names same vr (pad l.value (by decide))
    (pad c (by decide)) law) (by unfold limit; omega)

private theorem earlier (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,α 16⟩ i v s r j J x Y)
    (r' : Reading Γ ⟨C,R,α 16⟩ i v s r k I x' Z)
    (jk : Pf Γ (.mem j k) 0)
    (go : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x' x d) :
    Pf Γ .bot (max d limit+31000) := by
  have rules' := rules h.query.paid h.query.order h.query.data
  have same := equality (Ω:=Ω) (C:=C) (R:=R) h.query.scope rules'
  have law := r'.stepAt rules' h.live vr h.checked h.good
  have act := Decide.Graph.realiseAt (⟨C,R,α 16⟩ : Site n) r rules'.E rules'.pair
    rules'.zero rules'.uniq r'.index (pad jk (by decide)) l.index
  have m := childMember rules'.A vr act
  exact pad (Reach.before go rules' h.names same vr (pad r'.value (by decide))
    (pad l.value (by decide)) (pad m (by decide)) (pad l.link (by decide)) law)
    (by unfold limit; omega)

private theorem duplicate (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,α 16⟩ i v s r j J x Y)
    (r' : Reading Γ ⟨C,R,α 16⟩ i v s r k I x' Z)
    (eq : Pf Γ (.eq j k) 0)
    (go : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' d) :
    Pf Γ .bot (max d limit+31000) := by
  let P := checkAt J k
  have i' := Force.addContext Γ P
  have hj := h.map i'
  have rules' := rules hj.query.paid hj.query.order hj.query.data
  have same := equality (Ω:=Ω) (C:=C) (R:=R) hj.query.scope rules'
  have law := refineHistory rules'.O hj.live (Order.extra P vr)
    (pad (Order.extra P l.below) (by decide)) hj.history
  have a := Records.agree (j:=k) (J:=J) rules' same (Order.extra P vr)
    (pad law (by decide)) (get List.mem_cons_self) (Order.extra P r'.index)
    (Order.extra P l.value) (Order.extra P r'.value)
    (Order.extra P l.link) (Order.extra P r'.link)
  have ck := MixedHistory.Projected.shiftCheck h.query.zone.env.ground.equality eq l.index
  have b := a.inlineProof ck
  exact pad (Reach.identical go (rules h.query.paid h.query.order h.query.data)
    vr b) (by unfold limit; omega)

private theorem atTwo (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,α 16⟩ i v s r j J x Y)
    (r' : Reading Γ ⟨C,R,α 16⟩ i v s r k I x' Z)
    (lr : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' d)
    (rl : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x' x d) :
    Pf Γ .bot (max d limit+32000) := by
  have ord : Pf Γ (ordinalFormula i) 140 := by
    rcases h.length with lt | eq
    · exact pad (ordinalDown h.query.ordinal lt) (by decide)
    · rw [eq]; exact pad h.query.ordinal (by decide)
  refine pad (casesAt (d:=max d limit+31000) h.query.zone.env ord l.member r'.member
    ?_ ?_ ?_) (by unfold limit; omega)
  · intro Δ b a'
    exact earlier (h.map b) (carry b vr) (l.map b) (r'.map b) a' (rl.map b)
  · intro Δ b a'
    exact earlier (h.map b) (carry b vr) (r'.map b) (l.map b) a' (lr.map b)
  · intro Δ b a'
    exact duplicate (h.map b) (carry b vr) (l.map b) (r'.map b) a' (lr.map b)

private theorem withBase (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512) (rq : Pf Γ (entry R r q) 512)
    (hit : Pf Γ (entry E q x) e) (tx : Pf Γ (.eq t x') 0) (ck : Pf Γ (checkAt D x') 512)
    (go : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' d) :
    Pf Γ .bot (max e (max d limit)+100000) := by
  refine pad (h.readAt (d:=max d limit+30000) vr rq hit ?_ ?_) (by unfold limit; omega)
  · intro m Δ f j eq _
    have a := (h.map j).query
    have E := a.zone.env.ground.equality
    have eq' := E.trans (E.symm eq) (carry j tx)
    exact pad (Reach.identical (go.map j) (rules a.paid a.order a.data)
      (carry j vr) eq') (by unfold limit; omega)
  intro m Δ f j b J Y l
  exact starting (h.map j) (carry j vr) l (carryCheck j ck) (go.map j)

private theorem withOrdinary (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512) (rq : Pf Γ (entry R r q) 512)
    (hit : Pf Γ (entry E q x) e)
    (row : Reading Γ ⟨C,R,α 16⟩ i v s r k I x' Z)
    (lr : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' d)
    (rl : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x' x d) :
    Pf Γ .bot (max e (max d limit)+100000) := by
  refine pad (h.readAt (d:=max d limit+32000) vr rq hit ?_ ?_) (by unfold limit; omega)
  · intro m Δ f j _ ck
    exact pad (starting (h.map j) (carry j vr) (row.map j) ck (rl.map j)) (by omega)
  intro m Δ f j b J Y l
  exact atTwo (h.map j) (carry j vr) l (row.map j) (lr.map j) (rl.map j)

/-- Two selectors active below a common head always admit a comparison
tag in one direction at a refinement of that head. -/
theorem State.compare (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (rq : Pf Γ (entry R r q) 512) (rq' : Pf Γ (entry R r q') 512)
    (first : Pf Γ (entry E q x) e) (second : Pf Γ (entry E q' x') e)
    (lr : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' d)
    (rl : Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x' x d) :
    Pf Γ .bot (max e (max d limit)+170000) := by
  refine pad (h.readAt (d:=max e (max d limit)+100000) vr rq' second ?_ ?_)
    (by unfold limit; omega)
  · intro m Δ f j tx ck
    exact withBase (h.map j) (carry j vr) (carry j rq) (carry j first) tx ck (lr.map j)
  intro m Δ f j b J Y row
  exact withOrdinary (h.map j) (carry j vr) (carry j rq) (carry j first) row
    (lr.map j) (rl.map j)

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

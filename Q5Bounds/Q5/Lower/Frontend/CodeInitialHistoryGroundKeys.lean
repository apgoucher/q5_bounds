import Q5Bounds.Q5.Lower.Frontend.CodeSetFacts
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundState
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortKeys

/-! # Bounded keys at the head stage

Both components of an old key are already below θ. The first belongs
to an actual earlier index, the second to the carrier at θ. This allows
the mixing lemmas for ordinary support to run in the upper order. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Order.Compose (Hit inOfMem memOfIn ordOfReg level)
open Force (Pf Site get pad carry comp)
open GraphKit.Orders (carrierF regularF inLevelF)
open Prepared.Bearing.HeadSite.PinBuild (rawOfMember)
open GroundRules (Ready)
open MixedHistory
open MixedHistory.Projected (supportRules)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {M x p j q a H s t r v θ : Fin n}
  {z i C R X D B T Y δ₀ F₀ G E L K₀ F k J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace GeneralMix

open private Prepared.Bearing.HeadSite.Five.inRank
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private MixedHistory.Records.smallPair
  from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortFunctional
open Prepared.Bearing.HeadSite.Five.Mixing (Keyed commonOfKeys SupportData mixedRawAt mixedRank)

private theorem State.keyRank (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (f : Hit Γ (Records.fields ⟨C,R,θ,w,θ,θ,θ⟩ i v s r j q k x J Y) 0) :
    Pf Γ (inLevelF k θ) (2^140) := by
  unfold Records.fields at f
  have atI : Pf Γ (.mem j i) 72 := f.right.right.left.pf
  have lo := h.query.zone.lo
  have jθ := Order.Compose.trans (ordOfReg lo.reg) h.length atI
  have mj := memOfIn lo.layer.unif lo.lev (lo.layer.contains jθ)
  let P := HF.Formula.mem q C
  have hq : Pf Γ P 96 := f.right.right.right.left.pf
  have rank := Prepared.Bearing.HeadSite.Five.inRank (D:=C) (s:=θ) (y:=q)
    (pad (Order.extra P h.query.base.carrier) (by decide)) (get List.mem_cons_self)
  have mq := memOfIn lo.layer.unif lo.lev (rank.inlineProof hq)
  have pair : Pf Γ (op j q k) 24 := f.left.pf
  have mk : Pf Γ (.mem k H) (2^125+48) := by
    refine Atoms.Equation.openOne (q:=.mem k H) (e:=2^125) h.query.rules.zero
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
    intro Δ l e
    have po : Pf Δ (op j.succ q.succ k.succ) 24 := carry l pair
    exact MixedHistory.Records.smallPair (lo.map l) (Decide.Graph.carryPair l h.query.zone.pair) e
      (pad (carry l mj) (by decide)) (pad (carry l mq) (by decide)) (pad po (by decide))
  exact pad (inOfMem lo.lev mk) (by decide)

theorem State.keyed (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z) :
    Keyed Γ θ G E t := by
  intro m Δ f j q x tag d first past
  have eq := h.query.zone.env.ground.equality.map j
  refine pad ((h.image.map j).split (d:=d+17000) eq tag ?_ ?_) (by omega)
  · intro l Ξ g a _ same
    exact pad (first a same) (by omega)
  intro l Ξ g a n' k _ row
  have e := comp j a
  refine pad ((h.table.map e).entryAt (e:=d) (eq.map a)
    (k:=k) (x:=g x) (pad row (by decide)) ?_) (by omega)
  intro o Λ b r y' z' q' w' h' law
  have c := comp e r
  have rank := (h.map c).keyRank law
  have val : Pf Λ (entry (b (g (f G))) (b k) (b (g x))) 0 := carry r row
  exact past (comp a r) (b k) (pad rank (by decide)) (pad val (by decide))

theorem State.rawAt (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (paid : Ready Γ supportRules) :
    Pf Γ (Order.Compose.raw z) (2^247+2^245) := by
  have fn := h.table.functional h.query.rules h.query.same h.live h.history
  have keys : Keyed Γ θ G E t := h.keyed
  exact pad (with_facts e keep [upper := h.query.zone.upper.carrier, live := h.query.live,
      member := h.live, func := fn] =>
    let u := h.map e
    let k : SupportData _ C w.carrier θ θ δ₀ :=
      ⟨u.query.zone.env,pad u.query.base.carrier (by decide),get upper,.inr rfl⟩
    let c : Prepared.Bearing.HeadSite.Five.Mixing.Common _ C w.carrier θ E :=
      commonOfKeys (G:=G) (t:=t) (paid.map e) k u.query.zone.pair
        (get func) (get live) (Keyed.map keys e)
    let old := rawOfMember (p:=v) k.source (get member)
    with_facts j put [prior := old.pf] =>
      let k' := k.map j
      mixedRawAt k'.laws k'.source k'.target (put (keep h.spec))
        ⟨get prior,old.size⟩ (c.map j))
    (by decide)

theorem State.rankAt (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (old : Pf Γ (Order.Compose.raw z) 0) : Pf Γ (inLevelF z δ₀) (2^110) := by
  exact pad (with_facts i keep [reg := h.query.zone.hi.reg, lev := h.query.zone.hi.lev] =>
    mixedRank (δ:=δ₀) (V:=M) (h.query.zone.env.ground.map i)
      (get reg) (get lev) (keep h.spec) (keep old)) (by decide)

end GeneralMix

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end


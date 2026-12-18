import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortState
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixSupport
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixCollect
/-! Support for the mixed set using the complete indexed graph. -/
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

open Order.Compose (raw depthRaw level)
open Q5Bounds.Frontend.SetProof.Order (extra)
open GroundRules (Ready Rule)
open Prepared.Bearing.HeadSite.Five.Mixing (Keyed commonOfKeys SupportData mixedRawAt mixedRank spec)
open GraphKit.Orders (inLevelF regularF)
open HeadForcing.Dependent.Transition (carryHistory carryPrefix)
namespace MixedHistory.Projected
variable {G E L K₀ F k J : Fin n}

theorem Image.keyed (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (hi : Pf Γ (.mem i σ) 24 ∨ i = σ)
    (tab : Records.Table Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ i v s K₀ L G)
    (img : Image Γ (targetSite α) C G v t F E) :
    Keyed Γ θ G E t := by
  intro m Δ f j q x tag d first past
  have eq := h.zone.env.ground.equality.map j
  refine pad ((img.map j).split (d:=d+17000) eq tag ?_ ?_) (by omega)
  · intro l Ξ g a _ same
    exact pad (first a same) (by omega)
  intro l Ξ g a n' k _ row
  have e := comp j a
  refine pad ((tab.map e).entryAt (e:=d) (eq.map a)
    (k:=k) (x:=g x) (pad row (by decide)) ?_) (by omega)
  intro o Λ b r y' z' q' w' h' law
  have c := comp e r
  have hi' : Pf Λ (.mem (b (g (f i))) (b (g (f σ)))) 24 ∨ b (g (f i)) = b (g (f σ)) := by
    rcases hi with lt | eq
    · have lt' := carry c lt
      exact .inl lt'
    · exact .inr (congrArg (b ∘ (g ∘ f)) eq)
  have rank := Records.keyRank (h.map c) hi' law
  have val : Pf Λ (entry (b (g (f G))) (b k) (b (g x))) 0 := carry r row
  exact past (comp a r) (b k) (pad rank (by decide)) (pad val (by decide))

def supportRules := Prepared.Bearing.HeadSite.Five.Mixing.Collect.rules

theorem Image.rawAt (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (paid : Ready Γ supportRules)
    (hi : Pf Γ (.mem i σ) 24 ∨ i = σ)
    (vv : Pf Γ (.mem v C) 512)
    (hist : Pf Γ (History ⟨C,R,α 16⟩ v a X s) (2^247))
    (tab : Records.Table Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ i v s K₀ L G)
    (img : Image Γ (targetSite α) C G v t F E)
    (desc : Pf Γ (spec z M v C (α 14) θ E) 0) :
    Pf Γ (Order.Compose.raw z) (2^247+2^245) := by
  have r := rules h.paid h.order h.data
  have same := equality (Ω:=Ω) (C:=C) (R:=R) h.scope r
  have fn := tab.functional r same vv hist
  have keys : Keyed Γ θ G E t := img.keyed h hi tab
  let A := Order.describes carrierF (α 14) (α 11)
  let B := HF.Formula.mem t (α 14)
  let C' := HF.Formula.mem v C
  let D' := VonNeumannArithmetic.functional G
  let Δ := D' :: C' :: B :: A :: Γ
  have e : Force.extend id Γ Δ := comp (Force.addContext Γ A)
    (comp (Force.addContext _ B) (comp (Force.addContext _ C') (Force.addContext _ D')))
  have u := h.map e
  have k : SupportData Δ C (α 14) θ θ (α 11) :=
    ⟨u.zone.env,pad u.slice.choice.carrier (by decide),
      get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),.inr rfl⟩
  have c : Prepared.Bearing.HeadSite.Five.Mixing.Common Δ C (α 14) θ E :=
    commonOfKeys (G:=G) (t:=t) (paid.map e) k u.zone.pair (get List.mem_cons_self)
    (get (.tail _ (.tail _ List.mem_cons_self))) (Keyed.map keys e)
  have old := rawOfMember (p:=v) k.source (get (.tail _ List.mem_cons_self))
  let P := Order.Compose.raw v
  have j := Force.addContext Δ P
  have k' := k.map j
  have c' : Prepared.Bearing.HeadSite.Five.Mixing.Common (P :: Δ) C (α 14) θ E := c.map j
  have out := (mixedRawAt k'.laws k'.source k'.target
    (Order.extra P (Order.extra D' (Order.extra C' (Order.extra B (Order.extra A desc)))))
    ⟨get List.mem_cons_self,old.size⟩ c').inlineProof old.pf
  have one := out.inlineProof (Order.extra C' (Order.extra B (Order.extra A fn)))
  have two := one.inlineProof (Order.extra B (Order.extra A vv))
  exact pad ((two.inlineProof (Order.extra A h.live)).inlineProof h.zone.table.carrier) (by decide)

theorem rankAt (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (desc : Pf Γ (spec z M v C (α 14) θ E) 0)
    (old : Pf Γ (Order.Compose.raw z) 0) : Pf Γ (inLevelF z (α 11)) (2^110) := by
  let P := regularF (α 11)
  let Q := level (α 11) M
  have i := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have out := mixedRank (δ:=α 11) (V:=M) (h.zone.env.ground.map i)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (Order.extra Q (Order.extra P desc)) (Order.extra Q (Order.extra P old))
  exact pad ((out.inlineProof (Order.extra P h.zone.hi.lev)).inlineProof h.zone.hi.reg) (by decide)

theorem sound (paid : ∀ r ∈ supportRules, closedAtInput r.sentence ∈ Ω)
    (valid : Consistent Ω) (sec : CoversAll Ω) : Safe Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T K₀ L G F E z
    h names i a s v hi chk vv vp hist ok tab img desc cut
  have state : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z :=
    ⟨h,names,hi,chk,vv,vp,hist,ok,tab,img,desc,cut⟩
  refine ⟨?_,fun j => sec (state.map j)⟩
  have q : Ready Γ supportRules := fun r hr => BoundedName.receipt h.scope (paid r hr) _ List.mem_cons_self
  have r := img.rawAt h q hi vv hist tab desc
  let P := Order.Compose.raw z
  let Q := inLevelF z (α 11)
  have j := Force.addContext Γ P
  have k := Force.addContext (P :: Γ) Q
  have l := state.map j
  have rank := rankAt l.query l.spec (get List.mem_cons_self)
  have out := valid (l.map k) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have m := Greatest.Permutation.cite (Q:=Force.valid (targetSite α) z) rank
    ((GraphKit.Orders.dep_in ..).trans (by decide)) (of_decide_eq_true rfl) out
  exact pad (Greatest.Permutation.cite r ((depthRaw z).trans (by decide))
    (of_decide_eq_true rfl) m) (by decide)

def allFees : List Rule := Records.rule :: (fees ++ supportRules)

theorem history (paid : ∀ r ∈ allFees, closedAtInput r.sentence ∈ Ω)
    (valid : Consistent Ω) (sec : CoversAll Ω) : HistoryClosure Ω := by
  have h : Safe Ω := sound (fun r hr => paid r (.tail _ (List.mem_append_right _ hr))) valid sec
  have fee : ∀ r ∈ Records.rule :: fees, closedAtInput r.sentence ∈ Ω := by
    intro r hr
    rcases List.mem_cons.mp hr with eq | hr
    · subst r; exact paid _ List.mem_cons_self
    · exact paid r (.tail _ (List.mem_append_left _ hr))
  intro n Γ α θ H u β M t y σ C R κ p X D U B T q names
  exact Safe.history fee h q names

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

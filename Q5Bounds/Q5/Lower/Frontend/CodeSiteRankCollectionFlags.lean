import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevelsBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairName
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedTags
import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowBound

/-! The two truth markers are the empty set and its ordered self-pair.
Both lie below the critical rank, so the graph fixes each marker. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (Hit renLevel renReg)
open Force (Pf T get ap pad carry comp)
open Decide
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Atoms.Equation (openOne)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Prepared.Bearing.HeadSite.Five.Arrows Prepared.Bearing.HeadSite.Five.arrows
    Prepared.Bearing.HeadSite.Five.fixes Prepared.Bearing.HeadSite.Five.Arrows.fixed
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private Hierarchy.FirstHead.CheckLow.Build.emptySub
  from Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowBound
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x z t : Fin n}

private theorem fixedAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Pf Γ (.mem x (α 12)) (2^122)) : Pf Γ (entry (α 5) x x) (8*T) := by
  have k := carry e (Prepared.Bearing.HeadSite.full _)
  rw [Line.rename_comp] at k
  let P := rename (α ∘ graphSlots) Prepared.Bearing.matrix
  have a := Prepared.Bearing.HeadSite.Five.arrows (j:=α ∘ graphSlots)
    (get (Γ:=P :: Γ) List.mem_cons_self)
  have r : Pf Γ (Prepared.Bearing.HeadSite.Five.fixes (α 5) (α 12)) (24+512) :=
    (Prepared.Bearing.HeadSite.Five.Arrows.fixed a).inlineProof k
  have g := Hit.mk r (show depth (Prepared.Bearing.HeadSite.Five.fixes (α 5) (α 12)) ≤ 430
    from of_decide_eq_true rfl)
  exact pad ((g.atSlot x).ap h).pf (by decide)

private theorem fixedBits (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (h : Pf Γ (empty z) 0) (p : Pf Γ (VonNeumannArithmetic.ordered z z t) 0) :
    Pf Γ (entry (α 5) z z) (8*T) ∧ Pf Γ (entry (α 5) t t) (8*T) := by
  have r := carry e (bounds _).lower
  have l := carry e (bounds _).levelAt
  rw [renReg] at r
  rw [renLevel] at l
  have k := a.data.low.ground
  have base := CheckRank.emptyIn k r l (pad h (by decide))
  have tag := CheckRank.tagIn (d:=2^121) k (pad r (by decide)) (pad l (by decide))
    (pad base (by decide)) (pad (Graph.tagIntro h p) (by decide))
  exact ⟨fixedAt e (pad base (by decide)),fixedAt e (pad tag (by decide))⟩

private theorem pairFlag (A : Order.EqEnv Γ) (p : Pf Γ (VonNeumannArithmetic.ordered z z t) 0) :
    Pf Γ (Signed.flag t true) (8*T) := by
  refine pad (Greatest.Permutation.byParts (Q:=Signed.flag t true) (e:=120) p
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i r s v
  have h := (A.map i).rightMem v.outer
  let P := empty (f t)
  have base : Pf (P :: Δ) P 0 := get List.mem_cons_self
  have u := Hit.mk base
    (show depth P ≤ 430 from of_decide_eq_true rfl)
  exact pad ((u.atSlot s).ap (Order.extra P h)).pf.impI (by decide)

theorem withTags (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (b : Levels Γ (α 5) L H U V)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Signed.Tags Δ (f (α 5)) (f H) (8*T) → Pf Δ .bot d) :
    Pf Γ .bot (d+2000) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (openOne (q:=.bot) (e:=d+800) (NumberCases.obtainZero k.nums.seed)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ i z
  refine pad (openOne (q:=.bot) (e:=d) (Order.makePairs (k.map i).pair 0 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ψ j t
  have r := comp i j
  have l := comp e r
  have u : Pf Ψ (empty 1) 0 := carry j z
  have p : Pf Ψ (VonNeumannArithmetic.ordered 1 1 0) 0 := t
  obtain ⟨y,hy⟩ := b.witness
  have down : Pf Ψ (Measure.Pinned.downward (α 5).succ.succ) 192 :=
    carry l (Measure.Pinned.downwardAt _)
  have box := b.box.map r
  refine go r ⟨(Measure.Pinned.registryAt _).map l,box.grow (by decide),by decide,
    (k.map r).pair,⟨y.succ.succ,pad (carry r hy) (by decide)⟩,pad down (by decide),?_⟩
  have zero := b.subs r 1 (pad (Hierarchy.FirstHead.CheckLow.Build.emptySub
    (pad u (by decide)) U.succ.succ) (by decide))
  have one := box.pair zero zero (pad p (by decide))
  obtain ⟨g,h⟩ := fixedBits l (a.map r) u p
  intro bit
  cases bit with
  | false => exact ⟨1,1,pad zero (by decide),g,pad u (by decide),pad u (by decide)⟩
  | true =>
    have v := pairFlag box.eqs p
    exact ⟨0,0,pad one (by decide),h,v,v⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end

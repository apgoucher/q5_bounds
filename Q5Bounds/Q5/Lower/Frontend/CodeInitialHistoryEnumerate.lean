import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistorySource
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphSingle

/-! # Using the ordinal listing after passing to the image

Choose the coordinate only after the image of the range has been
supplied. The selected coordinate bounds all original children, so the
graph can cover their images without bounding any image ranks. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {E x v κ W R L l M C C' B' r T : Fin n}

open GraphKit.Orders (coordinateF inLevelF dep_in)
open Force (get carryEdge)
open Order.Compose (renCoord renOrd)
open private Enumeration.moveFn from Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphSingle
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common (Agreement)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- This is the sole use of the origin of the active children. -/
def IndexLaw : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {w : Site n} {S σ Y E F l M x v : Fin n},
    Table Γ w S σ Y E F → Short.Rules Γ w → Coverage.Region Γ w l M →
    Pf Γ (coordinateF σ) 0 → Pf Γ (.mem σ l) 0 → Pf Γ (checkAt S σ) 512 →
    Pf Γ (Force.valid w v) 512 → Pf Γ (ordinalFormula σ) 512 →
    Pf Γ (inLevelF x σ) (2^200) → Certifies Γ w Y E x → Coverage.Indexed Γ w v Y F σ

theorem listAt (law : IndexLaw) (C : Short.Rules Γ w)
    (h : Ready Γ PathName.rules) (one : Ready Γ [sameRule]) (paid : Ready Γ [test.rule])
    (Z : Coverage.Region Γ w l M)
    (co : Pf Γ (coordinateF σ) 0) (lt : Pf Γ (.mem σ l) 0)
    (ix : Pf Γ (inLevelF x σ) (2^200)) (ord : Pf Γ (ordinalFormula σ) 512)
    (fn : Pf Γ (functional E) 0)
    (vv : Pf Γ (Force.valid w v) 512) (vq : Pf Γ (edge w v q) (2^249))
    (sub : Pf Γ (contains w v Y X) (2^247))
    (ans : Coverage.Answers Γ w v η Y B) (src : Certifies Γ w Y E x)
    (go : Coverage.Accept Γ w q η B X) : Pf Γ .bot (2^250+3000) := by
  refine pad (reserve (d:=2^250+1404) C h paid σ Y E ?_) (by decide)
  intro m Δ f j S F ck tab
  have co' := carry j co
  have ord' := carry j ord
  rw [renCoord] at co'
  rw [renOrd] at ord'
  have A : Agreement Γ w σ := Z.agreement Z.change lt co
  have len := pad ck (show 0 ≤ 512 by decide)
  have valid := carryValid j vv
  have one' := tab.single (C.map j) (h.map j) (one.map j) (A.map j) (Enumeration.moveFn j fn) valid
  have idx : Coverage.Indexed Δ (w.map f) (f v) (f Y) F (f σ) :=
    law tab (C.map j) (Z.map j) co' (carry j lt) len valid ord'
      (Order.Compose.Rank.carryIn j ix) (src.map j)
  have a : Coverage.Answers Δ (w.map f) (f v) (f η) (f Y) (f B) := fun k => ans (comp j k)
  have b : Coverage.Accept Δ (w.map f) (f q) (f η) (f B) (f X) := fun k => go (comp j k)
  exact receiveAt b valid (carryEdge j vq) len ord' one' (carries j sub) a idx

theorem receiveImage (law : IndexLaw) (c : Initial.Context Γ E W R L Y κ l)
    (z : LocalFailure Γ W κ p t η r x C B T)
    (high : SiteAt Γ C' B' l) (h : Ready Γ PathName.rules)
    (aux : Ready Γ Coverage.auxiliary) (bound : Ready Γ Coverage.regionRules)
    (one : Ready Γ [sameRule]) (paid : Ready Γ [test.rule])
    (H : Short.Rules Γ ⟨C',B',q⟩) {r' x' : Fin n}
    (go : Coverage.Accept Γ ⟨C',B',q⟩ q η r' x') :
    Receive Γ ⟨C',B',q⟩ q η r' x' E x := by
  intro m Δ f j v U vv vq sub ans src
  refine pad (Coverage.withRegion (d:=2^250+3000) (c.map j) (z.map j)
    (high.map j) (f q) (h.map j) (aux.map j) (bound.map j) ?_) (by decide)
  intro k Ξ g i M σ Z co lt ix ord
  have all := comp j i
  have a : Coverage.Answers Ξ ((⟨C',B',q⟩ : Site n).map (g ∘ f)) (g v) (g (f η)) (g U)
      (g (f r')) := fun b => ans (comp i b)
  have b : Coverage.Accept Ξ ((⟨C',B',q⟩ : Site n).map (g ∘ f)) (g (f q)) (g (f η))
      (g (f r')) (g (f x')) := fun b => go (comp all b)
  have valid := carryValid i vv
  have e := carryEdge i vq
  have range := carries i sub
  exact listAt (v:=g v) (Y:=g U) law (H.map all) (h.map all) (one.map all) (paid.map all)
    Z co lt ix ord (c.map all).fn valid e range a (src.map i) b

theorem enumerateImage (law : IndexLaw) (a : Image Φ) :
    Coverage.Enumeration (provision sameRule Φ) := by
  intro n Γ f i h aux c ord p t η R x C B T C' B' R' x' q z im low high v qp parts A H valid go
  obtain ⟨k,bound,paid,one⟩ := supplies i
  exact a k h aux c ord p t η R x C B T C' B' R' x' q z im low high v qp parts A H valid
    (receiveImage law c z high h aux bound one paid H go)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end

import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeSubset
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairName
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFinish

/-! # Pair and union at the upper listing -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

namespace High
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private PairRows.withTags PairRows.below from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairName
open private Upper.stages from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpperStages
open Upper (index move head)
variable {U : Fin n} {ps : List (HF.Formula 5)}

/-- Form the pair at the upper listing using its rank estimate and the
unchanged ground pairing axioms. -/
private theorem withPairAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Universe Γ (index α L) U W M)
    (l : Inside Γ (targetSite α) L x (57+2^120))
    (r : Inside Γ (targetSite α) L y (57+2^120))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, PairRows Δ (f x) (f y) z → Inside Δ (targetSite (f ∘ α)) (f L) z (2^225) →
      Pf Δ .bot d) : Pf Γ .bot (d+1200) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (PairRows.withTags (d:=d+96) k x y ?_) (by omega)
  intro m Δ f i c u v t h g j o
  refine Greatest.Permutation.byParts (Q:=.bot) (e:=d) o (of_decide_eq_true rfl) ?_
  intro s Θ w r₀ b z p
  have e₀ := comp i r₀
  have L := l.map e₀
  have R := r.map e₀
  have F := (move a e₀).data
  have P : PairRows Θ (w (f x)) (w (f y)) z :=
    ⟨w c,w u,w v,carry r₀ h,carry r₀ g,carry r₀ j,p.both⟩
  have bound := PairRows.below (c:=w c) F.low (k.map e₀) (carry r₀ h)
    L.low R.low (carry r₀ g) (carry r₀ j) (carry r₀ o) p
  exact body e₀ z P (P.eligible (k.map e₀) F L.live R.live bound)

/-- Union only needs the forward row inclusion for the common bound. -/
private theorem withUnionAt (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ (index α L) U W M)
    (run : Upper.AtHead (Funded.inputs ps))
    (low : Inside Γ (targetSite α) L u (2^225))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f L) z (2^243) →
      Union.Compress Δ (targetSite (f ∘ α)) (f u) z → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^243)+2^121) := by
  refine pad (Union.withOrder (d:=max d (2^243)+2^120+2048) e un.data.low.ground.equality ?_)
    (by omega)
  intro Δ i _ O
  let P := HF.Formula.mem u L
  let Q := named (targetSite α) u
  let R := Head.cofinal (α 9)
  let S := Head.limitAt (α 9)
  let Ξ := S :: R :: Q :: P :: Δ
  have j : Force.extend id Δ Ξ :=
    Atoms.EqLogic.keep fun _ g => .tail _ (.tail _ (.tail _ (.tail _ g)))
  have ij : Force.extend id Γ Ξ := comp i j
  have lim : Pf Ξ S 0 := get List.mem_cons_self
  have co : Pf Ξ R 48 := get (.tail _ List.mem_cons_self)
  have m : Pf Ξ P 24 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have l : Pf Ξ Q 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have e' := comp e ij
  have un' := move un ij
  have b := Upper.stages (α:=α) (u:=u) (d:=d+160) e' un' (O.map j) lim co m l run Funded.recodePaid
    (by
      intro k Λ f h γ J st _
      have r := comp ij h
      have a := Union.readyAt Funded.unionPaid (comp e r)
      refine Union.withRows (Q:=.bot) (d:=d) a (targetSite (f ∘ α)) (f u) J
        (of_decide_eq_true rfl) ?_
      intro p Υ g g' z rows
      have b := comp r g'
      have u' := move un b
      have F := Upper.stageMap st g'
      have t := Upper.eligible (comp e b) u' F (rows.live u'.data.low.ground.equality) rows.sub
      have s : Inside Ξ (targetSite α) L u (57+2^120) :=
        ⟨pad m (by decide),pad l (by decide)⟩
      exact go b z t (Union.Rows.compress rows F u' (s.map (comp h g'))))
  have atHead := head (comp e i)
  have lim' : Pf Δ S 256 := atHead.1
  have co' : Pf Δ R 256 := atHead.2
  have a := (b.inlineProof (Order.extra R (Order.extra Q (Order.extra P lim')))).inlineProof
    (Order.extra Q (Order.extra P co'))
  have live : Pf Δ Q (2^243) := pad (carry i low.live) (by decide)
  have mem : Pf Δ P (2^243) := pad (carry i low.low) (by decide)
  apply (mem.cut ((Order.extra P live).cut a)).enlarge
  · simp only [Q,P,Force.named,price,depth,Force.K]
    omega
  omega

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end

import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionGuard
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRows

/-! # Regression from two local image rows

Only the values of the set and its regressive graph must be chosen at
a refinement. The seed, trace and original parameters stay fixed. The
transfer assumption concerns just the regressive formula on that pair.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (subset mapOn notF)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle pad carry comp named)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
attribute [local irreducible] Force.tr

variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q J s a g a' g' : Fin n} {ρ : Fin 7 → Fin n} {f : Fin n → Fin m}

open Measure.Pinned (targetSite)
open Force (carryValid carryEdge carryTr)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro

variable {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {W M L H j : Fin n} {t : Fin 6 → Fin n}

/-- A transfer on the linked names A and g. No property of the seed is
required to obtain either image or the regressive law on that pair. -/
structure RegressionImages (Γ : List (HF.Formula n)) (w : Site n)
    (p J a g a' g' : Fin n) : Prop where
  liveA : Pf Γ (named w a') T
  liveG : Pf Γ (named w g') T
  left : Pf Γ (tr w p (three J a a') (entry 0 1 2)) (320*T)
  right : Pf Γ (tr w p (three J g g') (entry 0 1 2)) (320*T)
  law : Pf Γ (tr w p (two a' g') (regressiveAt 0 1)) (320*T)

def DenseRegression (Γ : List (HF.Formula n)) (w : Site n)
    (p : Fin n) (ρ : Fin 7 → Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q a g, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (Force.edge (w.map f) q (f p)) 512 →
    Pf Δ (named (w.map f) a) 512 → Pf Δ (named (w.map f) g) 512 →
    Pf Δ (tr (w.map f) q (two a (f (ρ 4))) (subset 0 1)) (3*T) →
    Pf Δ (tr (w.map f) q (three g a (f (ρ 2))) (mapOn 0 1 2)) (3*T) →
    Pf Δ (tr (w.map f) q (two a g) (regressiveAt 0 1)) (3*T) →
    (∀ {l} {Ξ : List (HF.Formula l)} {k : Fin m → Fin l}, Force.extend k Δ Ξ →
      ∀ r a' g', Pf Ξ (Force.valid ((w.map f).map k) r) T →
      Pf Ξ (Force.edge ((w.map f).map k) r (k q)) T →
      RegressionImages Ξ ((w.map f).map k) r (k (f (ρ 5))) (k a) (k g) a' g' →
      Pf Ξ .bot (320*T+5000)) →
    Pf Δ .bot (320*T+7800)

theorem DenseRegression.map (r : DenseRegression Γ w p ρ) (i : Force.extend f Γ Δ) :
    DenseRegression Δ (w.map f) (f p) (f ∘ ρ) :=
  fun j => r (comp i j)

namespace Regression

private theorem below (c : Frame ps Γ α W M L H t ρ j)
    (fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 5) (functional (0 : Fin 1))) (320*T))
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (Force.edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512) (ng : Pf Γ (named (targetSite α) g) 512)
    (yes : Pf Γ (tr (targetSite α) q (three (ρ 5) (ρ 6) a) (hit 0 1 2)) (3*T))
    (no : Pf Γ (tr (targetSite α) q (three (ρ 5) (ρ 6) g) (notF (seedValue 0 1 2))) (3*T))
    {r : Fin n} (vr : Pf Γ (Force.valid (targetSite α) r) T)
    (rq : Pf Γ (Force.edge (targetSite α) r q) T)
    (images : RegressionImages Γ (targetSite α) r (ρ 5) a g a' g') :
    Pf Γ .bot (320*T+5000) := by
  have A := Listing.basis c.head.origin
  have v := pad vq (show 512 ≤ T by decide)
  have rp := Force.join A.order c.ready.live v vr rq (pad qp (by decide))
  have f := Force.down A.order (by decide +kernel) c.ready.live vr rp fn
  have y := Force.down A.order (by decide +kernel) v vr (pad rq (by decide)) yes
  have eq := ForcedUnique.equalities (h:=320*T+1000) A c.head.un.closure vr (by decide)
  have value := atImages (s:=ρ 6) (J:=ρ 5) (a:=a) (g:=g) A.order eq vr (by decide)
    (c.ready.names 5) (c.ready.names 6) (pad na (by decide)) (pad ng (by decide))
    images.liveA images.liveG (pad f (by decide +kernel)) (pad images.left (by decide))
    (pad images.right (by decide)) (pad images.law (by decide)) (pad y (by decide +kernel))
  have fail := Force.mp (a:=seedValue 0 1 2) (b:=.bot) (e:=320*T+1000+2880)
    (by decide +kernel) no (pad vr (by decide)) (pad rq (by decide)) value
  rw [Union.botAt] at fail
  exact pad fail (by decide)

private theorem atPair (c : Frame ps Γ α W M L H t ρ j)
    (fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 5) (functional (0 : Fin 1))) (320*T))
    (images : DenseRegression Γ (targetSite α) (α 13) ρ)
    (na : Pf Γ (named (targetSite α) a) 512) (ng : Pf Γ (named (targetSite α) g) 512) :
    Pf Γ (tr (targetSite α) (α 13) (Fin.cases g (Fin.cases a ρ)) claim) (320*T+11000) := by
  let σ : Fin 9 → Fin n := Fin.cases g (Fin.cases a ρ)
  have live : ∀ i, Pf Γ (named (targetSite α) (σ i)) T :=
    Fin.cases (pad ng (by decide)) (Fin.cases (pad na (by decide)) c.ready.names)
  have laws : Force.Laws Γ (targetSite α) := (Listing.basis c.head.origin).order
  refine pad (fromDenialAt (h:=320*T+8000) laws c.ready.live live ?_ (by decide)) (by decide)
  refine pad (Decide.belowI (a:=bad) (b:=.bot) (d:=320*T+7800) (by decide +kernel) ?_) (by decide)
  intro m Δ f i q vq qp badAt
  rw [Union.botAt]
  have names : ∀ b, Pf Δ (named ((targetSite α).map f) ((f ∘ σ) b)) T :=
    fun b => carry i (live b)
  obtain ⟨ad,gm,rg,yes,no⟩ := parts (laws.map i) (pad vq (by decide)) names badAt
  refine images i q (f a) (f g) vq qp (carry i na) (carry i ng) ad gm rg ?_
  intro l Ξ k e r a' g' vr rq rows
  let j := comp i e
  have y := carryTr e yes
  have z := carryTr e no
  rw [SetArithmetic.three_map] at y z
  exact below (a:=k (f a)) (g:=k (f g)) (c.map j) (carryTr j fn)
    (carryValid e vq) (carryEdge e qp) (carry j na) (carry j ng) y z vr rq rows

end Regression

theorem Frame.regressionAt (c : Frame ps Γ α W M L H t ρ j)
    (fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 5) (functional (0 : Fin 1))) (320*T))
    (images : DenseRegression Γ (targetSite α) (α 13) ρ) :
    Pf Γ (tr (targetSite α) (α 13) ρ (transferRegression 4 5 6 2)) (320*T+11360) := by
  change Pf Γ (tr _ _ ρ (.all (.all Regression.claim))) _
  refine pad (Decide.forallI (d:=320*T+11006) (by decide +kernel) ?_) (by decide)
  intro m Δ f i a na
  refine Decide.forallI (d:=320*T+11000) (by decide +kernel) ?_
  intro l Ξ k e g ng
  let j := comp i e
  rw [show k ∘ Fin.cases a (f ∘ ρ) = Fin.cases (k a) (k ∘ f ∘ ρ) from
    funext (fun v => Fin.cases rfl (fun _ => rfl) v)]
  exact Regression.atPair (a:=k a) (g:=g) (c.map j) (carryTr j fn)
    (images.map j) (carry e na) ng

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end

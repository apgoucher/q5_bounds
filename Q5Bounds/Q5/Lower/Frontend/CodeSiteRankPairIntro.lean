import Q5Bounds.Q5.Lower.Frontend.CodeSitePureLogic
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCommon

/-! # Quantifiers in the pairing axiom of the listed universe

Introduce names x and y successively. The guard for y may be supplied
at a stronger condition than the guard for x. Lower the latter to that
condition before asking for the pair. To contradict a denial at p, use
a concrete name z obtained at any q below p. Specialize the denial to z
at p, feed membership at q, then feed the pair law at q itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt)
open Force (carryValid carryEdge tr)
open Foundation (carryMem)
open Prepared.Tag (closedAt)
variable {α : Fin 19 → Fin n} {s r t z : Fin n}

open private atomicAt targetMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private lower basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

def PairClaim : HF.Formula 4 :=
  .all (.imp (.mem 0 4) (Order.Compose.iffF (.mem 0 1) (orF (.eq 0 3) (.eq 0 2))))

def PairExists (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M →
    ∀ p x y, Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (memAt (targetSite α) p x U) (2^245) →
    Pf Γ (memAt (targetSite α) p y U) (2^245) →
    Pf Γ (tr (targetSite α) p (Fin.cases y (two x U)) (Core.inside 2 PairClaim)) (2^249)

private theorem botAt {l : Nat} (w : Site n) (p : Fin n) (σ : Fin l → Fin n) :
    tr w p σ .bot = .bot := rfl

attribute [local irreducible] tr memAt

theorem usePair {e j : Nat} {q : Fin n}
    (A : Foundation.Data Γ w)
    (no : Pf Γ (tr w p (Fin.cases y (two x U)) (.all (.imp (.mem 0 3) (.imp PairClaim .bot)))) 512)
    (v : Pf Γ (Force.valid w q) 512) (link : Pf Γ (Force.edge w q p) h)
    (name : Pf Γ (named w z) d) (mem : Pf Γ (memAt w q z U) e)
    (law : Pf Γ (tr w q (Fin.cases z (Fin.cases y (two x U))) PairClaim) j) :
    Pf Γ .bot (max (max d e) (max (max h j) T) + 16) := by
  let r := max (max d e) (max (max h j) T)
  have lo : 512 ≤ r := by unfold r T; omega
  have all := Force.allE (of_decide_eq_true rfl) no name
  have m : Pf Γ (tr w q (Fin.cases z (Fin.cases y (two x U))) (.mem 0 3)) r := by
    rw [atomicAt]
    exact pad mem (by unfold r; omega)
  have test := Force.mp (of_decide_eq_true rfl) all (pad v lo)
    (pad link (by unfold r; omega)) m
  have self := Force.self A.order (pad v (by decide))
  have done := Force.mp (of_decide_eq_true rfl) test
    (pad v (by omega : 512 ≤ r + 1)) (pad self (by unfold r; omega))
    (pad law (by unfold r; omega))
  rw [botAt] at done
  exact pad done (by unfold r; omega)

private theorem assignment {a b : Nat} (U : Fin 1 → Fin n) (x : Fin n) (y : Fin a)
    (f : Fin n → Fin m) (g : Fin m → Fin a) (k : Fin a → Fin b) :
    k ∘ Fin.cases y (g ∘ (f ∘ Fin.cases x U)) =
      Fin.cases (k y) (two (k (g (f x))) (k (g (f (U 0))))) := by
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))

theorem pairingOf (h : PairExists Ω) : Short Ω (closedAt (PureZFCore.sentence .pairing)) := by
  intro n Γ α e U W M u
  rw [←Common.pairAt]
  change Pf Γ (tr (targetSite α) (α 13) (fun _ => U)
    (.all (.imp (.mem 0 1) (.all (.imp (.mem 0 2) (Core.inside 2 PairClaim)))))) (2^250)
  refine pad (Decide.forallI (d:=2^249+26) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i x _
  refine Decide.belowI (d:=2^249+16) (of_decide_eq_true rfl) ?_
  intro l Λ g j p vp _ hx
  rw [atomicAt,targetMap,targetMap] at hx
  rw [targetMap,targetMap] at vp ⊢
  refine Decide.forallI (d:=2^249+10) (of_decide_eq_true rfl) ?_
  intro b Θ v a y _
  refine Decide.belowI (d:=2^249) (of_decide_eq_true rfl) ?_
  intro c Ξ k t q vq qp hy
  rw [atomicAt,targetMap,targetMap] at hy
  rw [targetMap,targetMap] at vq qp ⊢
  have step := comp a t
  have ext := comp (comp (comp (comp e i) j) a) t
  have z := (((u.map i).map j).map a).map t
  have old := lower (basis ext) (carryValid step vp) vq qp (carryMem step hx)
  rw [assignment]
  exact h ext z q _ _ vq (pad old (by decide)) (pad hy (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end

import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionSpec

/-! # Union at the listed universe

Under the hypothesis x ∈ U at p, suppose t ≤ p forces a denial of
every proposed union. Open that membership at t. This provides a
single q ≤ t and a low name a equal to x at q. Construct the union
name Z for a, retaining the equation with x. The denial is still
universal in Z, so it applies to the new name and yields a contradiction
at q, with both the guard and the defining law established there.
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
open Atoms.EqLogic (memAt eqAt)
open Force (carryValid carryEdge tr)
open Foundation (carryMem)
open Prepared.Tag (closedAt)
variable {α : Fin 19 → Fin n} {s r t z : Fin n}

open private atomicAt targetMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

namespace Union

private theorem botAt {l : Nat} (w : Site n) (p : Fin n) (σ : Fin l → Fin n) :
    tr w p σ .bot = .bot := rfl

attribute [local irreducible] tr memAt eqAt

private theorem useUnion {e j : Nat} {q : Fin n}
    (A : Foundation.Data Γ w)
    (no : Pf Γ (tr w p (two x U) (.all (.imp (.mem 0 2) (.imp claim .bot)))) 512)
    (v : Pf Γ (Force.valid w q) 512) (link : Pf Γ (Force.edge w q p) h)
    (name : Pf Γ (named w z) d) (mem : Pf Γ (memAt w q z U) e)
    (law : Pf Γ (tr w q (Fin.cases z (two x U)) claim) j) :
    Pf Γ .bot (max (max d e) (max (max h j) T) + 16) := by
  let r := max (max d e) (max (max h j) T)
  have lo : 512 ≤ r := by unfold r T; omega
  have all := Force.allE (of_decide_eq_true rfl) no name
  have m : Pf Γ (tr w q (Fin.cases z (two x U)) (.mem 0 2)) r := by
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

private theorem unionBody (req : Produce Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (hx : Pf Γ (memAt (targetSite α) p x U) 512) :
    Pf Γ (tr (targetSite α) p (two x U) (Core.inside 1 claim))
      (2^249+2^248+200) := by
  unfold Core.inside
  refine pad (Decide.belowI (d:=2^249+2^248+160) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i t vt tp no
  rw [botAt]
  rw [targetMap,SetArithmetic.two_map] at no
  refine pad (Foundation.witness (k:=2^249+2^248) (carryMem i hx) vt tp ?_) (by decide)
  intro l Λ g j q a vq qt active eq
  rw [targetMap,targetMap] at vq qt active eq
  have e' := comp (comp e i) j
  have u' := (u.map i).map j
  refine req e' u' q (g (f x)) a vq eq (u'.read active) ?_
  intro b Θ h k z low law
  have D := basis (comp e' k)
  have r := Force.carryTr (comp j k) no
  rw [targetMap,SetArithmetic.two_map] at r
  have v := carryValid k vq
  have w := carryEdge k qt
  rw [targetMap] at v w
  have mem := (u'.map k).force (comp e' k) low v
  exact pad (useUnion D r v w low.live mem law) (by decide)

private theorem unionAssignment (U : Fin 1 → Fin n) (x : Fin n) (g : Fin n → Fin m) :
    g ∘ Fin.cases x U = two (g x) (g (U 0)) :=
  funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))

theorem unionOf (req : Produce Ω) : Short Ω (closedAt (PureZFCore.sentence .union)) := by
  intro n Γ α e U W M u
  rw [←Common.unionAt]
  change Pf Γ (tr (targetSite α) (α 13) (fun _ => U)
    (.all (.imp (.mem 0 1) (Core.inside 1 claim)))) (2^250)
  refine pad (Decide.forallI (d:=2^249+2^248+210) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i x _
  refine Decide.belowI (d:=2^249+2^248+200) (of_decide_eq_true rfl) ?_
  intro l Λ g j p _ _ hx
  rw [atomicAt,targetMap,targetMap] at hx
  rw [targetMap,targetMap,unionAssignment]
  exact unionBody (x:=g x) req (comp (comp e i) j) ((u.map i).map j) hx

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end

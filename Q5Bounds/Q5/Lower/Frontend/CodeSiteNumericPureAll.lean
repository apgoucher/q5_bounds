import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPurePush
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureCases
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagQuant

/-! # A universal formula changes both the assignment and the open index expressions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z : Fin n}

open MatrixEval (E)
open Index.Emit (Value)
open Q5Bounds.Choice.Relativize (rel)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.shift
  from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {ρ : Fin k → E} {μ : Fin k → Fin n}
  {α β : E} {e : Nat}

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem pureAll (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0)
    (q : HF.Formula (k+1)) (ρ : Fin k → E) (μ : Fin k → Fin n)
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x σ, Pf Δ (.mem x (f (s 2))) 0 → Pf Δ (ordered x (f τ) σ) 0 →
        Pf Δ (.mem σ (f (s 2))) 0 →
        Meaning Δ (f (s 2)) (f (s 3)) σ (f ∘ η)
          (MatrixEval.RejectRoot.Numeric.Emit.pure (MatrixEval.RejectRoot.Numeric.Emit.shift ρ) q)
          (rel q (f (s 2)) (Fin.cases x (f ∘ μ))) d) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.pure ρ (.all q))
      (rel (.all q) (s 2) μ) (max (2^233) d+11000) := by
  constructor
  intro m Δ f e b v size
  rw [rel,depth,depth] at size
  let P := rel q (s 2).succ (Fin.cases 0 (Fin.succ ∘ μ))
  have sz : depth P ≤ 1000 := by unfold P;omega
  have sq : depth (rel (.all q) (s 2) μ) ≤ 1000 := by rw [rel,depth,depth];exact size
  refine recoverMeaning (d:=max (2^233) d+10100)
    (by rw [satDepth];decide) (by rw [depth_rename];exact sq) ?_
  intro Θ a r
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 9)
    (β:=MatrixEval.RejectRoot.Numeric.Emit.pure (MatrixEval.RejectRoot.Numeric.Emit.shift ρ) q)
    (d:=max (2^233) d+10125) (v.map a) ?_) (by omega)
  intro l Ξ g j t z tag tail pr
  let h := Force.comp e (Force.comp a j)
  apply r j
  rw [satMap,Tag.renameRel,Tag.renameRel,rel]
  let u : Fin (k+1) → Fin (l+1) := Fin.cases 0 (Fin.succ ∘ (g ∘ f) ∘ μ)
  have su : depth (rel q (g (f (s 2))).succ u) ≤ 1000 := by
    rw [Tag.depthRel q _ _ (s 2).succ (Fin.cases 0 (Fin.succ ∘ μ))]
    exact sz
  have prf := Tag.atAll (d:=d) (t:=t) (a:=g b) (x:=z)
    (p:=rel q (g (f (s 2))).succ u) (B.map h) (carry h live)
    ((v.map (Force.comp a j)).num.enlarge (by decide) le_rfl)
    (tag.num.enlarge (by decide) le_rfl) (tail.num.enlarge (by decide) le_rfl)
    tag.val pr (su.trans (by decide))
  refine (prf ?_).pad (by omega)
  intro Ω i arg ord live'
  let w := Force.comp h i
  have y := child w 1 0 arg ord live'
  have ss : depth (rel q (g (f (s 2))).succ.succ
      (Fin.cases 1 ((Fin.succ ∘ Fin.succ ∘ g ∘ f) ∘ μ))) ≤ 1000 := by
    rw [Tag.depthRel q _ _ (s 2).succ (Fin.cases 0 (Fin.succ ∘ μ))]
    exact sz
  have got := y.read (Force.sameContext Ω) (tail.map i) ss
  rw [renameId] at got
  rw [Tag.renameRel]
  have eq : Fin.succ ∘ u = Fin.cases 1 ((Fin.succ ∘ Fin.succ ∘ g ∘ f) ∘ μ) := by
    funext a
    exact Fin.cases rfl (fun _ => rfl) a
  rw [eq]
  exact got

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

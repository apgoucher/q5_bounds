import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureAtom
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagCode

/-! # Meaning of a computed equality and membership test -/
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

open Row.Rejection.Probe.Logic.Special.Alignment (Atomic)

private theorem membership (a : Aligned Γ (s 2) (s 4) τ η ρ μ d)
    (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0) (i j : Fin k)
    (np : Pf Γ (number p) 0) (t2 : Pf Γ (numeralF t 2) 0)
    (pr : Pf Γ (pairF t u p) 0) (inner : Pf Γ (pairF x y u) 0)
    (l : Value Γ (s 2) η (MatrixEval.bvar (ρ i)) x)
    (r : Value Γ (s 2) η (.bin .pair (MatrixEval.bvar (ρ j)) (.lit 0)) y) :
    Bi Γ (sat (s 2) (s 3) p τ) (.mem (μ i) (μ j)) K (max (2^235) d+1100900) := by
  refine recoverMeaning (d:=max (2^235) d+1100000)
    (by rw [satDepth];decide) (of_decide_eq_true rfl) ?_
  intro Θ e k
  refine pad ((r.map e).openBinary (d:=max (2^235) d+1100025) ?_) (by omega)
  intro m Δ g f w z right nil last
  let h := Force.comp e f
  have atom : Atomic Δ 2 (g p) (g x) w := ⟨pad (Row.MP.numMap h np) (by decide),
    (l.map h).num.enlarge (by decide) (by decide),right.num.enlarge (by decide) (by decide),
    g t,g u,g y,mapLit h t2,mapPair h pr,mapPair h inner,⟨z,nil.val,last⟩⟩
  apply k f
  rw [satMap,rename]
  exact Aligned.atom (a.map h) (B.map h) (carry h live) i j (.inl rfl) atom (l.map h) right

theorem Aligned.eq (a : Aligned Γ (s 2) (s 4) τ η ρ μ d)
    (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0) (i j : Fin k) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.pure ρ (.eq i j))
      (rel (.eq i j) (s 2) μ) (max (2^235) d+1100900) := by
  constructor
  intro m Δ f e b v _
  rw [rel,rename]
  refine recoverMeaning (d:=max (2^235) d+1100000)
    (by rw [satDepth];decide) (of_decide_eq_true rfl) ?_
  intro Θ h k
  let l := Force.comp e h
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 3) (β:=.bin .pair (MatrixEval.bvar (ρ i))
    (MatrixEval.bvar (ρ j))) (d:=max (2^235) d+1100421) (v.map h) ?_) (by omega)
  intro o Ω g r t u lab sub outer
  refine sub.openBinary (d:=max (2^235) d+1100025) ?_
  intro o' Ξ g' r' x y left right inner
  let h' := Force.comp r r'
  let v' := Force.comp l h'
  apply k h'
  rw [satMap,rename]
  have atom : Atomic Ξ 3 (g' (g b)) x y :=
    ⟨(v.map (Force.comp h h')).num.enlarge (by decide) (by decide),
      left.num.enlarge (by decide) (by decide),right.num.enlarge (by decide) (by decide),
      g' t,g' u,y,(lab.map r').val,mapPair r' outer,inner,rfl⟩
  exact Aligned.atom (a.map v') (B.map v') (carry v' live) i j (.inr rfl) atom left right

theorem Aligned.mem (a : Aligned Γ (s 2) (s 4) τ η ρ μ d)
    (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0) (i j : Fin k) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.pure ρ (.mem i j))
      (rel (.mem i j) (s 2) μ) (max (2^235) d+1101800) := by
  constructor
  intro m Δ f e b v _
  rw [rel,rename]
  refine recoverMeaning (d:=max (2^235) d+1100900)
    (by rw [satDepth];decide) (of_decide_eq_true rfl) ?_
  intro Θ h k
  let l := Force.comp e h
  refine pad (Value.openBinary (op:=.pair) (α:=.lit 2) (β:=.bin .pair (MatrixEval.bvar (ρ i))
    (.bin .pair (MatrixEval.bvar (ρ j)) (.lit 0))) (d:=max (2^235) d+1101321) (v.map h) ?_) (by omega)
  intro o Ω g r t u lab sub outer
  refine sub.openBinary (d:=max (2^235) d+1100925) ?_
  intro o' Ξ g' r' x y left right inner
  let h' := Force.comp r r'
  let v' := Force.comp l h'
  apply k h'
  rw [satMap,rename]
  exact membership (a.map v') (B.map v') (carry v' live) i j
    ((v.map (Force.comp h h')).num.enlarge (by decide) le_rfl)
    (t:=g' t) (u:=g' u) (lab.map r').val (mapPair r' outer) inner left right

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

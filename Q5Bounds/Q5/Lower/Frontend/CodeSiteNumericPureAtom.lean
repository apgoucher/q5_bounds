import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtom
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateArrow

/-! # The two terms in an emitted atomic formula -/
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

open Row.Rejection.Probe.Logic.Special
open Row.Rejection.Gate (taggedAt)
open Row.Propositional (law)
open Alignment (Atomic)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem Aligned.index (a : Aligned Γ U T τ η ρ μ d) (A : Base Γ) (i : Fin k)
    (v : Value Γ U η (MatrixEval.bvar (ρ i)) x)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ j, Pf Δ (tagged 0 (g x) j) 0 →
        Pf Δ (tripleF (g T) (g x) (g τ) (g (μ i))) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max e d+531000) := by
  refine pad (Value.openBinary (α:=.lit 0) (β:=ρ i) (op:=.pair)
    (d:=max e d+530500) v ?_) (by omega)
  intro m Δ g r t j z p q
  have l := taggedAt (k:=0) (t:=t) (x:=j) (a:=g x) (by decide) z.val q
  let H := tagged 0 (g x) j
  let V := variableValue (g U) (g T) (g τ) j (g (μ i))
  let R := tripleF (g T) (g x) (g τ) (g (μ i))
  let u := Force.comp (Force.addContext Δ H) (Force.addContext (H::Δ) V)
  have s : Pf (V::H::Δ) R 530000 := valueTriple ((A.map r).map u)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have b := go (Force.comp r (Force.comp u (Force.addContext _ R))) j
    (get (.tail _ (.tail _ List.mem_cons_self))) (get List.mem_cons_self)
  have c := b.inlineProof s
  have t := (extra H (a r i j p)).cut c
  have w : Pf (H::Δ) .bot (max (530000+e+2) d+1) :=
    t.enlarge (by simp only [K,price,depth,valueSize];decide) le_rfl
  exact pad (w.inlineProof l) (by omega)

theorem Aligned.atom {op : Nat} (a : Aligned Γ (s 2) (s 4) τ η ρ μ d)
    (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem τ (s 2)) 0) (i j : Fin k)
    (hk : op = 2 ∨ op = 3) (H : Atomic Γ op p x y)
    (l : Value Γ (s 2) η (MatrixEval.bvar (ρ i)) x)
    (r : Value Γ (s 2) η (MatrixEval.bvar (ρ j)) y) :
    Bi Γ (sat (s 2) (s 3) p τ) (Alignment.rel op (μ i) (μ j)) K (max (2^235) d+1100000) := by
  let R := law (sat (s 2) (s 3) p τ) (Alignment.rel op (μ i) (μ j))
  let P := R.imp .bot
  let f := Force.addContext Γ P
  have bad : Pf (P::Γ) .bot (max (2^235) d+1090000) := by
    refine pad (Aligned.index (a.map f) (e:=max (2^235) d+532000) (B.basis.map f) i (l.map f) ?_) (by omega)
    intro m Δ g e b left left'
    let h := Force.comp f e
    refine pad (Aligned.index (a.map h) (e:=2^235+1) (B.basis.map h) j (r.map h) ?_) (by omega)
    intro o Θ u t c right right'
    let v := Force.comp h t
    have q := carry t left'
    rw [tripleMap] at q
    have la := mapTag t left
    have answer := Tag.atom (B.map v) (carry v live) hk (H.map v)
      (pad la (by decide)) (pad right (by decide)) (pad q (by decide))
      (pad right' (by decide))
    have deny := carry (Force.comp e t) (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P R law at deny
    simp only [rename,Line.rename_and,satMap,Alignment.relMap] at deny
    exact ap deny answer
  have sg : depth R ≤ 500 := by
    simp only [R,law,depth_and,depth,satDepth,Alignment.relSize];decide
  have out : Pf Γ R (max (2^235) d+1090100) :=
    bad.impI.classical.enlarge (by simp only [P,K,price,depth];omega) (by omega)
  exact (Tag.toBi out (by rw [satDepth];decide) (by rw [Alignment.relSize];decide)).pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

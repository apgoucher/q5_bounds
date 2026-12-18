import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureBase

/-! # Reading variables in the scope of a fresh quantifier -/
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
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}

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

private theorem pushHead (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem x (s 2)) 0)
    (ord : Pf Γ (ordered x τ σ) 0) (fresh : Pf Γ (.mem σ (s 2)) 0)
    (v : Value Γ (s 2) η (.lit 0) j) :
    Pf Γ (variableValue (s 2) (s 4) σ j x) (2^234+13200) := by
  have nj : Pf Γ (number j) 0 := v.num.enlarge (by decide) le_rfl
  refine Row.Unary.Alignment.withTagZero B.basis (pad nj (by decide)) (by rw [valueSize];decide) ?_
  intro m Δ f e c nc tag
  have o := carry e ord
  rw [Order.renameOrdered] at o
  have t := newestValue (B.map e) add (carry e live) (carry e arg) o
    (carry e fresh) (mapLit e (k:=0) (x:=j) v.val) tag
  rw [valueMap]
  exact valueOfTriple (B.map e) nc tag t

private theorem pushTail (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem x (s 2)) 0)
    (ord : Pf Γ (ordered x τ σ) 0) (fresh : Pf Γ (.mem σ (s 2)) 0)
    (lo : 2^234 ≤ d) (nz : Pf Γ (number z) 0)
    (one : Pf Γ (numeralF b 1) 0) (sum : Pf Γ (plus z b j) 0)
    (nj : Pf Γ (number j) 0) (old : Pf Γ (variableValue (s 2) (s 4) τ z y) d) :
    Pf Γ (variableValue (s 2) (s 4) σ j y) (d+15000) := by
  let P := variableValue (s 2) (s 4) τ z y
  let Q := variableValue (s 2) (s 4) σ j y
  have a : Pf (P::Γ) Q (2^234+13200) := by
    refine Row.Unary.Alignment.withTagZero (B.basis.map (Force.addContext Γ P))
      (pad (extra P nj) (by decide)) (by unfold Q;rw [valueSize];decide) ?_
    intro m Δ f e c nc tag
    let h := Force.comp (Force.addContext Γ P) e
    have o := carry h ord
    have p := carry h sum
    have k := carry e (get (Γ:=P::Γ) (d:=0) List.mem_cons_self)
    rw [Order.renameOrdered] at o
    rw [Line.rename_plus] at p
    unfold P at k
    rw [valueMap] at k
    have t := shiftedValue (B.map h) add (carry h live) (carry h arg) o (carry h fresh)
      (Row.MP.numMap h nz) (mapLit h one) p tag k
    unfold Q
    rw [valueMap]
    exact valueOfTriple (B.map h) nc tag t
  exact (old.cut a).enlarge (by simp only [Q,K,price,depth,valueSize];decide) (by omega)

theorem Aligned.pushAt (h : Aligned Γ (s 2) (s 4) τ η ρ μ d)
    (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem x (s 2)) 0)
    (ord : Pf Γ (ordered x τ σ) 0) (fresh : Pf Γ (.mem σ (s 2)) 0)
    (lo : 2^234 ≤ d) :
    Aligned Γ (s 2) (s 4) σ η (MatrixEval.RejectRoot.Numeric.Emit.shift ρ)
      (Fin.cases x μ) (d+20000) := by
  intro m Δ f e i
  have o := carry e ord
  rw [Order.renameOrdered] at o
  refine Fin.cases ?_ ?_ i
  · intro j v
    exact pad (pushHead (B.map e) add (carry e live) (carry e arg) o (carry e fresh) v)
      (by omega)
  intro a j v
  let Q := variableValue (f (s 2)) (f (s 4)) (f σ) j (f (μ a))
  let N := Q.imp .bot
  let k := Force.addContext Δ N
  have bad : Pf (N::Δ) .bot (d+16000) := by
    refine pad (Value.openBinary (d:=d+15001) (op:=.add) (α:=ρ a) (β:=.lit 1)
      (v.map k) ?_) (by omega)
    intro r Ω g i u b a' b' sum
    let p := Force.comp e (Force.comp k i)
    have t := carry p ord
    rw [Order.renameOrdered] at t
    have old := h p a u a'
    have y := pushTail (B.map p) add (carry p live) (carry p arg) t (carry p fresh)
      lo (a'.num.enlarge (by decide) le_rfl) (b:=b) b'.val sum
      ((v.map (Force.comp k i)).num.enlarge (by decide) le_rfl) old
    have no := carry i (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N Q at no
    rw [rename,valueMap] at no
    exact ap no y
  change Pf Δ Q _
  exact bad.impI.classical.enlarge
    (by simp only [N,Q,K,price,depth,valueSize];decide) (by omega)

theorem Aligned.push (h : Aligned Γ (s 2) (s 4) τ η ρ μ (2^234))
    (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem x (s 2)) 0)
    (ord : Pf Γ (ordered x τ σ) 0) (fresh : Pf Γ (.mem σ (s 2)) 0) :
    Aligned Γ (s 2) (s 4) σ η (MatrixEval.RejectRoot.Numeric.Emit.shift ρ)
      (Fin.cases x μ) (2^234+20000) :=
  h.pushAt B add live arg ord fresh le_rfl

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

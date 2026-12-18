import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateNegSat
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitSelect

/-! # Reading emitted expressions built from implication and falsum -/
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

open Row.Propositional (law)
open GuardRewrite (Bi)
open Source.Forcing.Decoder (four four_map)
variable {c W S A T : Fin n} {R : HF.Formula 5} {e : Nat}

open MatrixEval (E)
open Index.Emit (Value)
open private MatrixEval.RejectRoot.Numeric.Emit.low
  MatrixEval.RejectRoot.Numeric.Emit.arr
  MatrixEval.RejectRoot.Numeric.Emit.neg
  MatrixEval.RejectRoot.Numeric.Emit.conj
  MatrixEval.RejectRoot.Numeric.Emit.bi
  from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {α β : E} {P Q : HF.Formula n} {r : Fin n}

theorem recoverMeaning (sp : depth P ≤ 1000) (sq : depth Q ≤ 1000)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      (∀ {m} {Θ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Δ Θ →
         Bi Θ (rename g P) (rename g Q) K d → Pf Θ .bot (d+25)) →
      Pf Δ .bot (d+825)) :
    Bi Γ P Q K (d+900) := by
  let R := (law P Q).imp .bot
  have sz : price (law P Q) ≤ K := by
    simp only [price,K,law,depth_and,depth];omega
  have fail : Pf (R::Γ) .bot (d+825) := by
    refine go (Force.addContext Γ R) ?_
    intro m Θ g i u
    have v := carry i (get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self)
    change Pf Θ ((law (rename g P) (rename g Q)).imp .bot) 0 at v
    have rk : GuardRewrite.rank K (rename g P) (rename g Q) ≤ K := by
      simp only [GuardRewrite.rank,price,depth,depth_rename,K];omega
    exact pad (ap v (((done (u.forward.enlarge rk le_rfl)).and
      (done (u.backward.enlarge rk le_rfl))) (by
        simp only [depth_and,depth,depth_rename];omega))) (by omega)
  have f : Pf Γ (law P Q) (d+835) := fail.impI.classical.enlarge (by
    simp only [price,K,R,law,depth_and,depth];omega) (by omega)
  exact Bi.ofProofs (pad (f.left sz) (by omega)) (pad (f.right sz) (by omega))

theorem satCong (A : Base Γ) (eq : Pf Γ (.eq b p) (2^229)) :
    Bi Γ (sat U D b σ) (sat U D p σ) K (2^231) := by
  have l (v : Fin n) := pad (Order.AtRank.refl (k:=K) (by decide) A.eq v)
    (show 2 ≤ 2^229+6 by decide)
  have both : Order.AtRank.Agree K Γ (four U D b σ) (four U D p σ) (2^229+6) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨l U,l U⟩
    · exact ⟨l D,l D⟩
    · exact ⟨pad eq (by decide),pad (Order.AtRank.symm (by decide) A.eq eq) (by decide)⟩
    · exact ⟨l σ,l σ⟩
  have back : Order.AtRank.Agree K Γ (four U D p σ) (four U D b σ) (2^229+6) :=
    fun i => ⟨(both i).2,(both i).1⟩
  have f := Order.AtRank.congr A.eq (sat 0 1 2 3)
    (by rw [satDepth];decide) _ _ both (by decide)
  have h := Order.AtRank.congr A.eq (sat 0 1 2 3)
    (by rw [satDepth];decide) _ _ back (by decide)
  rw [satMap,satMap,satDepth] at f h
  exact Bi.ofProofs (pad f (by decide)) (pad h (by decide))

structure Meaning (Γ : List (HF.Formula n)) (U D σ : Fin n) (η : Nat → Fin n)
    (α : E) (P : HF.Formula n) (d : Nat) : Prop where
  read : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ {b}, Value Δ (g U) (g ∘ η) α b → depth P ≤ 1000 →
    Bi Δ (sat (g U) (g D) b (g σ)) (rename g P) K d

theorem Meaning.slot (A : Base Γ) (i : Nat) :
    Meaning Γ U D σ η (.var i) (sat U D (η i) σ) (2^233) := by
  constructor
  intro m Δ g e b v _
  rw [satMap]
  have eq : Pf Δ (.eq (g (η i)) b) 0 := v.val
  exact ((satCong (A.map e) (pad eq (by decide))).symm).pad (by decide)

open private lowStatus from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstantSat

theorem Meaning.bottom (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0) :
    Meaning Γ U D σ η MatrixEval.RejectRoot.Numeric.Emit.low .bot (2^233+900) := by
  constructor
  intro m Δ g e b v _
  refine recoverMeaning (d:=2^233) (by rw [satDepth];decide) (by rw [depth_rename,depth];decide) ?_
  intro Θ j k
  refine pad (Value.openBinary (d:=2^233+25) (op:=.pair) (α:=.lit 0) (β:=.lit 0)
    (v.map j) ?_) (by decide)
  intro l Ξ f w x y tx ty pr
  let z := Force.comp j w
  let a := Force.comp e z
  apply k w
  rw [satMap]
  have ff₀ := lowStatus (D:=f (g D)) (A.map a) (G.map a) (carry a live)
    ((v.map z).num.enlarge (show AddSeed.K ≤ K by decide) le_rfl) tx.val ty.val pr
  let R := sat (f (g U)) (f (g D)) (f b) (f (g σ))
  have ff : Pf ((R.imp .bot)::HF.Formula.bot::Ξ) .bot 0 := get (.tail _ List.mem_cons_self)
  exact Bi.ofProofs ff₀ (ff.impI.classical.impI.enlarge (by
    simp only [R,price,K,depth,satDepth];decide) (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end


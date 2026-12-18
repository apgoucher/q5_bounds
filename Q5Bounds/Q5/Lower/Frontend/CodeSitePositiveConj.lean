import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRecover
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateBinary
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryAll
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderVary
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermZero

/-! # The propositional connectives in the numerical existential

This sentence uses only implication and falsity for both negation and
conjunction. The decoder gates for these two opcodes give the truth
laws at any current stack.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

open Row.Rejection.Probe
open Row.Rejection.Gate (binary constant)
open Row.MP (sat satDepth satMap)
open Row.Propositional (law lawSize)
open MatrixEval.RejectPath (Pattern)
open HistoryAgreement.Graph (Ground)
open Strong (ap)
open GuardRewrite (Bi)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.neg
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.bot
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.conj
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.imp
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.all
  from Q5Bounds.Q5.Lower.RejectRoot
open MatrixEval.RejectRoot (neg bot conj imp all)
variable {σ U D t a y : Fin n} {q v : Pattern}

private theorem arrow (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 0) (tree : Logic.Read Γ b b b b (imp q v) a) (D : Fin n) :
    ∃ x y, Pf Γ (number x) 0 ∧ Pf Γ (number y) 0 ∧ Logic.Read Γ b b b b q x ∧
    Logic.Read Γ b b b b v y ∧
    Bi Γ (sat U D a σ) ((sat U D x σ).imp (sat U D y σ)) Strong.K (2^233+24) := by
  cases tree with
  | pair _ _ root tag body =>
    cases tag with
    | lit t =>
      cases body with
      | @pair x y _ _ _ nx ny data left right =>
        have h := binary (D:=D) 7 (by decide) A G live (pad na (by decide))
          (pad nx (by decide)) (pad ny (by decide)) t root data
        have size : price (law (sat U D a σ) ((sat U D x σ).imp (sat U D y σ))) ≤ Strong.K :=
          by simp only [price,Strong.K,law,depth_and,depth,satDepth]; decide
        exact ⟨x,y,nx,ny,left,right,.ofProofs (h.left size) (h.right size)⟩

private theorem falsum (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 0) (tree : Logic.Read Γ b b b b bot a) (D : Fin n) :
    Bi Γ (sat U D a σ) .bot Strong.K (2^233) := by
  cases tree with
  | pair nt nx root tag body =>
    cases tag with
    | lit t =>
      cases body with
      | lit z =>
        have no := constant (D:=D) false A G live (pad na (by decide)) (pad nt (by decide))
          (pad nx (by decide)) t root z
        let R := (sat U D a σ).imp .bot
        have y : Pf (R :: .bot :: Γ) .bot 0 := get (.tail _ List.mem_cons_self)
        refine .ofProofs no (y.impI.classical.impI.enlarge ?_ (by decide))
        simp only [price,R,Strong.K,depth,satDepth]
        decide

theorem deny (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 0) (tree : Logic.Read Γ b b b b (neg q) a) (D : Fin n) :
    ∃ x, Pf Γ (number x) 0 ∧ Logic.Read Γ b b b b q x ∧
    Bi Γ (sat U D a σ) ((sat U D x σ).imp .bot) Strong.K (2^233+50) := by
  obtain ⟨x,y,nx,ny,l,r,t⟩ := arrow A G live na tree D
  have j := (Bi.refl (sat U D x σ)).imp (falsum A G live ny r D)
  let P := sat U D a σ
  let Q := (sat U D x σ).imp .bot
  have u := (t.push P).use (get (d:=0) List.mem_cons_self)
    (by simp only [price,Strong.K,depth,satDepth];decide)
  have u' := (j.push P).use u (by simp only [price,Strong.K,depth,satDepth];decide)
  have w := (j.symm.push Q).use (get (d:=0) List.mem_cons_self)
    (by simp only [price,Strong.K,depth,satDepth];decide)
  have w' := (t.symm.push Q).use w (by simp only [price,Strong.K,depth,satDepth];decide)
  refine ⟨x,nx,l,.ofProofs (u'.impI.enlarge ?_ (by decide)) (w'.impI.enlarge ?_ (by decide))⟩ <;>
    simp only [price,P,Q,Strong.K,depth,satDepth] <;> decide

theorem conjuncts (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 0) (tree : Logic.Read Γ b b b b (conj q .x) a)
    (accepted : Pf Γ (sat U D a σ) 0) :
    ∃ x, Pf Γ (number x) 0 ∧ Logic.Read Γ b b b b q x ∧
    Pf Γ (sat U D x σ) (2^233+100) ∧ Pf Γ (sat U D b σ) (2^233+100) := by
  obtain ⟨y,ny,rest,t⟩ := deny A G live na tree D
  obtain ⟨x,z,nx,nz,left,right,k⟩ := arrow A G live ny rest D
  obtain ⟨v,_,body,r⟩ := deny A G live nz right D
  cases body
  have w := t.use accepted (by simp only [price,Strong.K,depth,satDepth];decide)
  have w' := k.not.use w (by simp only [price,Strong.K,GuardRewrite.neg,depth,satDepth];decide)
  have w'' := ((Bi.refl (sat U D x σ)).imp r).not.use w'
    (by simp only [price,Strong.K,GuardRewrite.neg,depth,satDepth];decide)
  have pair : Pf Γ (andF (sat U D x σ) (sat U D b σ)) (2^233+64) := pad w'' (by decide)
  have sz : price (andF (sat U D x σ) (sat U D b σ)) ≤ Strong.K :=
    by simp only [price,Strong.K,depth_and,satDepth];decide
  exact ⟨x,nx,left,pad (pair.left sz) (by decide),pad (pair.right sz) (by decide)⟩
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end

import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonSelect

/-! # Recover the one-hole translated header from any root

The original parse retains all four metavariables, including the
translation of each child. The comparison needs just the complete body.
Expose the address at that hole and retain the parse of the outer shell.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectRoot (root)
open Row.Rejection.Probe
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.ex
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.conj
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.domain
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.first
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.neg
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.imp
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.all
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.bot
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.payload
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.translated
  from Q5Bounds.Q5.Lower.RejectRoot
namespace Root
variable {Y W V : Fin n} {u v' : Pattern}

def fixed : Pattern → Bool
  | .node l r => fixed l && fixed r
  | .lit _ => true
  | _ => false

theorem rehole (h : Logic.Read Γ X Y Z W u a) (c : fixed u = true)
    (b : Fin n) : Logic.Read Γ b b b b u a := by
  induction h with
  | x | y | z | w => simp [fixed] at c
  | lit t => exact .lit t
  | pair l r g _ _ ih jh =>
    rw [fixed,Bool.and_eq_true] at c
    exact .pair l r g (ih c.1) (jh c.2)

inductive Layer : (Pattern → Pattern) → Prop where
  | itself : Layer id
  | left {C : Pattern → Pattern} {t : Pattern} :
      Layer C → fixed t = true → Layer (fun p => .node (C p) t)
  | right {C : Pattern → Pattern} {t : Pattern} :
      fixed t = true → Layer C → Layer (fun p => .node t (C p))

theorem Layer.expose {C : Pattern → Pattern} (stack : Layer C)
    (na : Pf Γ (number a) 0) (read : Logic.Read Γ X Y Z W (C u) a) :
    ∃ b, Pf Γ (number b) 0 ∧ Logic.Read Γ X Y Z W u b ∧ Logic.Read Γ b b b b (C .x) a := by
  induction stack generalizing a with
  | itself => exact ⟨a,na,read,.x⟩
  | left _ closed ih =>
    cases read with
    | pair nx ny p l r =>
      obtain ⟨b,nb,r₁,r₂⟩ := ih nx l
      exact ⟨b,nb,r₁,.pair nx ny p r₂ (rehole r closed b)⟩
  | right closed _ ih =>
    cases read with
    | pair nx ny p l r =>
      obtain ⟨b,nb,r₁,r₂⟩ := ih ny r
      exact ⟨b,nb,r₁,.pair nx ny p (rehole l closed b) r₂⟩

open MatrixEval.RejectRoot (domain first conj neg imp bot translated payload)
def guard := domain ArithmeticPath.canonical first
def shell (p : Pattern) := Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.ex (conj guard p)
def code (i : Nat) := root ArithmeticPath.canonical i
def part (i : Nat) := translated ArithmeticPath.canonical i

theorem guardFixed : fixed guard = true := by decide +kernel

private theorem negate {C : Pattern → Pattern} (l : Layer C) :
    Layer (fun p => neg (C p)) :=
  .right (t:=.lit 7) rfl (.left (t:=bot) l rfl)

theorem outer : Layer shell :=
  negate (.right (t:=.lit 9) rfl (negate (negate
    (.right (t:=.lit 7) rfl (.right guardFixed (negate .itself))))))

theorem size : ∀ i : Fin 11, Logic.valid (code i) = true ∧
    Logic.compound (code i) = true ∧ Logic.cost (code i) ≤ 8192 := by
  decide +kernel

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end

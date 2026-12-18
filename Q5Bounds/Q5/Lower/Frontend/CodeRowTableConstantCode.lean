import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBase

/-! # Choosing the label, operand and code of a Boolean constant

Build the complete numerical packet before testing the bound on its
address. In particular the two occurrences of the same constant share
the very same numerical witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open DecoderArithmetic.Values (num carry)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

def label (flag : Bool) : Nat := if flag then 1 else 0

def constantExpr (flag : Bool) := pair (.lit (label flag) : E) (.lit 0)

structure Constant (Γ : List (HF.Formula n)) (flag : Bool) (h i a : Fin n) : Prop where
  head : AddSeed.Pf Γ (number h) 0
  zero : AddSeed.Pf Γ (number i) 0
  result : AddSeed.Pf Γ (number a) 0
  tag : AddSeed.Pf Γ (numeralF h (label flag)) 0
  nil : AddSeed.Pf Γ (numeralF i 0) 0
  build : AddSeed.Pf Γ (pairF h i a) 0

theorem Constant.tree {flag : Bool} (p : Constant Γ flag h i a) :
    Tree Γ t.slots f t.reg (constantExpr flag) a 3 :=
  Tree.node (AddSeed.pad p.result (by decide)) (AddSeed.pad p.build (by decide))
    (.lit (AddSeed.pad p.head (by decide)) (by cases flag <;> decide) (AddSeed.pad p.tag (by decide)))
    (.lit (AddSeed.pad p.zero (by decide)) (by decide) (AddSeed.pad p.nil (by decide)))

theorem atConstant (A : Base Γ) (flag : Bool) (size : depth Q ≤ 2^245)
    (body : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
      Force.extend g Γ Δ → ∀ tag h i a, AddSeed.Pf Δ (number tag) 0 →
      AddSeed.Pf Δ (numeralF tag 1) 0 → Constant Δ flag h i a →
      Pf Δ (rename g Q) d) :
    Pf Γ Q (d+12000) := by
  let neg := Q.imp .bot
  have s := Force.addContext Γ neg
  have no : Pf (neg::Γ) .bot (d+11900) := by
    refine pad (chooseLabel (j:=1) (d:=d+9300) (Q:=.bot) (A.map s) (by decide)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro u Δ g j tag nt one
    let sj := Force.comp s j
    change Pf Δ .bot _
    refine pad (chooseLabel (j:=label flag) (d:=d+6600) (Q:=.bot) (A.map sj)
      (by cases flag <;> decide) (of_decide_eq_true rfl) ?_)
      (by cases flag <;> unfold label <;> simp)
    intro w Θ p e h nh lab
    let se := Force.comp sj e
    change Pf Θ .bot _
    refine pad (chooseLabel (j:=0) (d:=d+5300) (Q:=.bot) (A.map se) (by decide)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro r Ξ k u i ni ze
    let su := Force.comp se u
    change Pf Ξ .bot _
    refine pad (join (d:=d+2) (A.map su) (AddSeed.pad (num u nh) (by decide))
      (AddSeed.pad ni (by decide)) ?_) (by omega)
    intro Λ r₀ na eq
    have last := Force.comp u r₀
    have rest := Force.comp e last
    have all := Force.comp j rest
    have l := carry last lab
    have m := carry rest one
    have w := carry r₀ ze
    rw [Line.rename_num] at l m w
    have c : Constant Λ flag (k h).succ i.succ 0 :=
      ⟨num r₀ (num u nh),num r₀ ni,na,l,w,eq⟩
    have hit := body (Force.comp s all) (k (p tag)).succ _ _ _ (num r₀ (num u (num e nt))) m c
    have n := Strong.carry all (Strong.get (Γ:=neg::Γ) (p:=neg) (d:=0) List.mem_cons_self)
    unfold neg at n
    rw [rename,rename] at n
    exact pad (Strong.ap n hit) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Strong.K,neg,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

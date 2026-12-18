import Q5Bounds.Q5.Lower.Frontend.CodeRowTableRead

/-! # Generating a pair code and its semantic decomposition together -/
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

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

open DecoderArithmetic.Values (num)
open private Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Calc.uniqueReg from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraBound

/-- Keep the pair and literal equations at height zero, even when
a term is generated deep inside another operation. The same objects
then work in the satisfaction laws and the address computation. -/
inductive Exact (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n) :
    E → Fin n → Nat → Prop where
  | reg {x : Fin n} {j k : Nat} (h : Tree Γ t.slots f t.reg (.var j) x k) :
      Exact Γ t f (.var j) x k
  | lit {x : Fin n} {j k : Nat} (nx : AddSeed.Pf Γ (number x) 0) (hj : j ≤ 31)
      (p : AddSeed.Pf Γ (numeralF x j) 0) : Exact Γ t f (.lit j) x k
  | node {x y z : Fin n} {a b : E} {k : Nat} (nz : AddSeed.Pf Γ (number z) 0)
      (eq : AddSeed.Pf Γ (pairF x y z) 0)
      (l : Exact Γ t f a x k) (r : Exact Γ t f b y k) :
      Exact Γ t f (.bin .pair a b) z (k+1)

theorem Exact.tree (p : Exact Γ t f α x k) : Tree Γ t.slots f t.reg α x k := by
  induction p with
  | reg h => exact h
  | lit n j h => exact .lit (AddSeed.pad n (by decide)) j (AddSeed.pad h (by decide))
  | node n h _ _ l r => exact .node (AddSeed.pad n (by decide)) (AddSeed.pad h (by decide)) l r

theorem Exact.regEq (p : Exact Γ t f (.var j) x k) (h : Tree Γ t.slots f t.reg (.var j) y 3) :
    x = y := Calc.uniqueReg (t:=t) p.tree h

theorem Exact.number (p : Exact Γ t f α x k) : Pf Γ (VonNeumannArithmetic.number x) 512 :=
  p.tree.numeric.enlarge (by decide) le_rfl

theorem Exact.map (p : Exact Γ t f α x k) (e : Force.extend g Γ Δ) :
    Exact Δ t (g ∘ f) α (g x) k := by
  induction p with
  | reg h => exact .reg (h.map e)
  | lit n j h =>
    have p := DecoderArithmetic.Values.carry e h
    rw [Line.rename_num] at p
    exact .lit (num e n) j p
  | node n h _ _ l r =>
    have p := DecoderArithmetic.Values.carry e h
    rw [Line.rename_pair] at p
    exact .node (num e n) p l r

/-- A short expression builds a certificate for the particular code
it computes. Height accounting adds the two operand costs. -/
def Generate (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (α : E) (k cost : Nat) : Prop :=
  ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u} {d : Nat},
    Force.extend g Γ Δ → Base Δ →
    (∀ {w : Nat} {Θ : List (HF.Formula w)} {h : Fin u → Fin w},
      Force.extend h Δ Θ → ∀ z, Exact Θ t (h ∘ g ∘ f) α z k →
      Pf Θ .bot d) → Pf Δ .bot (d+cost)

theorem Generate.reg (v : Tree Γ t.slots f t.reg (.var j) x 3) :
    Generate Γ t f (.var j) k 0 := by
  intro u Δ g d i _ body
  have h : Tree Γ t.slots f t.reg (.var j) x k := by
    cases v with | reg r n => exact .reg r n
  exact body (Force.sameContext Δ) (g x) (.reg (h.map i))

theorem Generate.lit (hj : j ≤ 31) : Generate Γ t f (.lit j) k (1500*j+1000) := by
  intro u Δ g d i A body
  refine chooseLabel (Q:=.bot) (d:=d) A hj (of_decide_eq_true rfl) ?_
  intro w Θ h e z nz tag
  exact body e z (.lit nz hj tag)

theorem Generate.node (l : Generate Γ t f α k d) (r : Generate Γ t f β k e) :
    Generate Γ t f (pair α β) (k+1) (3300+e+d) := by
  intro u Δ g s i A body
  rw [← Nat.add_assoc,← Nat.add_assoc]
  apply l i A
  intro w Θ h j x hx
  apply r (Force.comp i j) (A.map j)
  intro v Ξ b r' y hy
  refine join ((A.map j).map r') ((hx.map r').tree.numeric) hy.tree.numeric ?_
  intro Ω a nz eq
  exact body (Force.comp j (Force.comp r' a)) 0
    (.node nz eq ((hx.map r').map a) (hy.map a))

theorem Generate.atValue {Q : HF.Formula n} (v : Generate Γ t f α k e)
    (A : Base Γ) (sq : depth Q ≤ 2^245)
    (run : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ x, Exact Δ t (g ∘ f) α x k → Pf Δ (rename g Q) d) :
    Pf Γ Q (d+e+20) := by
  let N := Q.imp .bot
  let i := Force.addContext Γ N
  have p : Pf (N::Γ) .bot (d+2+e) := by
    refine v i (A.map i) ?_
    intro w Θ j s z hz
    have no := carry s (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at no
    rw [rename,rename] at no
    exact pad (ap no (run (Force.comp i s) _ hz)) (by omega)
  apply p.impI.classical.enlarge _ (by omega)
  simp only [Strong.K,price,N,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

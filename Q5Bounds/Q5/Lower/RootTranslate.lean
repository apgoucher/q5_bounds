import Q5Bounds.Q5.Lower.RejectRoot
import Q5Bounds.Q5.Lower.RootNumeric

/-! # Numerical codes for the pure set-theoretic translation

Fresh variables for graph outputs affect the index of every source
variable. In a binary operation the left and right subterms use
different graph targets but both see two new variables.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open CodePair (join)
open MatrixCode (term form)
open SetArithmetic (Symbols Slots)
open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.top
  LaverWA0.WholenessProof.wk LaverWA0.WholenessProof.mem from Q5Bounds.Theory.WholenessProof
open private LaverWA0.SetArithmetic.noSlots LaverWA0.SetArithmetic.Slots.up
  LaverWA0.SetArithmetic.ex LaverWA0.SetArithmetic.conj LaverWA0.SetArithmetic.neg
  from Q5Bounds.Theory.Arithmetic
open WholenessProof (onTuple wk)
open SetArithmetic (noSlots)

namespace Code
def bot := join 0 0
def arr (p q : Nat) := join 7 (join p q)
def neg (p : Nat) := arr p bot
def conj (p q : Nat) := neg (arr p (neg q))
def all (p : Nat) := join 9 p
def ex (p : Nat) := neg (all (neg p))
def eq (i j : Nat) := join 3 (join (bvar i) (bvar j))
def mem (i j : Nat) := join 2 (join (bvar i) (join (bvar j) 0))

def pure {n} (ρ : Fin n → Nat) : HF.Formula n → Nat
  | .bot => bot
  | .eq i j => eq (ρ i) (ρ j)
  | .mem i j => mem (ρ i) (ρ j)
  | .imp p q => arr (pure ρ p) (pure ρ q)
  | .all p => all (pure (Fin.cases 0 (Nat.succ ∘ ρ)) p)

variable {m n : Nat} {B : SortContext lang}
private theorem rename (ρ : Fin n → Fin m) (f : Fin m → Nat) (φ : HF.Formula n) :
    pure f (SetArithmetic.rename ρ φ) = pure (f ∘ ρ) φ := by
  induction φ generalizing m with
  | bot | eq | mem => rfl
  | imp _ _ ih jh => rw [SetArithmetic.rename,pure,pure,ih,jh]
  | all p ih =>
    rw [SetArithmetic.rename,pure,pure,ih]
    congr 2
    funext j
    exact Fin.cases rfl (fun _ => rfl) j

def read {n} := @pure n (fun i => i.val)

private theorem rn (ρ : Fin n → Fin m) (φ : HF.Formula n) :
    read (SetArithmetic.rename ρ φ) = pure (fun i => (ρ i).val) φ := rename ρ _ φ

private theorem under (p : HF.Formula (n+1)) : read (.all p) = all (read p) := by
  unfold read
  rw [pure]
  congr 2
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

private theorem ex_read (p : HF.Formula (n+1)) :
    read (LaverWA0.SetArithmetic.ex p) = ex (read p) := by
  change neg (read (.all (LaverWA0.SetArithmetic.neg p))) = _
  rw [under]
  rfl

private theorem conj_read (p q : HF.Formula n) :
    read (LaverWA0.SetArithmetic.conj p q) = conj (read p) (read q) := rfl

private theorem line (p : HF.Formula n) (s : Fin n → Term lang B [] ())
    (hs : ∀ i, ∃ v : Variable B (), s i = .bvar v ∧ v.index = i.val) :
    LineCode.formula (onTuple p s) = read p := by
  induction p generalizing B with
  | bot => rfl
  | eq i j | mem i j =>
    obtain ⟨a,ha,ia⟩ := hs i
    obtain ⟨b,hb,ib⟩ := hs j
    simp only [onTuple,LaverWA0.WholenessProof.mem,LineCode.formula,LineCode.args,ha,hb,LineCode.term,ia,ib]
    rfl
  | imp p q ih jh =>
    rw [onTuple,LineCode.formula,ih _ hs,jh _ hs]
    rfl
  | all p ih =>
    rw [under,onTuple,LineCode.formula,ih]
    · rfl
    intro i
    induction i using Fin.cases with
    | zero => exact ⟨.here,rfl,rfl⟩
    | succ k =>
      obtain ⟨v,h,e⟩ := hs k
      exact ⟨.there v,congrArg (LaverWA0.WholenessProof.wk (B := B)) h,congrArg Nat.succ e⟩

theorem sentence (p : HF.Formula 0) :
    LineCode.formula (WholenessProof.pureSentence p) = read p :=
  line p Fin.elim0 (fun i => i.elim0)

end Code

namespace Code

def dom (S : Symbols) := pure (fun _ => 0) S.domain
def base (S : Symbols) (z : Nat) := pure (fun _ => z) S.zero
def next (S : Symbols) (z : Nat) := pure (SetArithmetic.two 0 (z+1)) S.succ
def sum (S : Symbols) (z : Nat) := pure (SetArithmetic.three 1 0 (z+2)) S.add
def prod (S : Symbols) (z : Nat) := pure (SetArithmetic.three 1 0 (z+2)) S.mul

variable {B : SortContext sig} {n d : Nat}

def unary (S : Symbols) (z a : Nat) := ex (conj a (next S z))
def double (a b c : Nat) := ex (ex (conj a (conj b c)))

inductive Graph (S : Symbols) : Nat → Nat → Nat → Nat → Prop
  | var {d z i} : Graph S d z (bvar i) (eq z (i+d))
  | nil {d z} : Graph S d z (zero Nat) (base S z)
  | step {d z x a} (g : Graph S (d+1) 0 x a) : Graph S d z (succ x) (unary S z a)
  | add {d z x y a b} (l : Graph S (d+2) 1 x a) (r : Graph S (d+2) 0 y b) :
      Graph S d z (binary 2 x y) (double a b (sum S z))
  | mul {d z x y a b} (l : Graph S (d+2) 1 x a) (r : Graph S (d+2) 0 y b) :
      Graph S d z (binary 3 x y) (double a b (prod S z))

def bi : Nat → Nat → Nat → Nat
  | 5,a,b => conj a b
  | 6,a,b => arr (neg a) b
  | 7,a,b => arr a b
  | _,a,b => conj (arr a b) (arr b a)

inductive Match (S : Symbols) : Nat → Nat → Prop
  | low : Match S (join 0 0) bot
  | high : Match S (join 1 0) (arr bot bot)
  | eq {x y a b} (l : Graph S 1 0 x a) (r : Graph S 1 0 y b) : Match S (equal x y) (ex (conj a b))
  | neg {x a} (l : Match S x a) : Match S (join 4 x) (Code.neg a)
  | bin {k x y a b} (lo : 5 ≤ k) (hi : k ≤ 8) (l : Match S x a) (r : Match S y b) :
      Match S (op k x y) (bi k a b)
  | all {x a} (l : Match S x a) : Match S (quant 9 x) (Code.all (arr (dom S) a))
  | ex {x a} (l : Match S x a) : Match S (quant 10 x) (Code.ex (conj (dom S) a))

private def Ok (s : Slots B [] n) (d : Nat) :=
  ∀ i, (s.bound i).val = i.index + d

private theorem Ok.raise {s : Slots B [] n} (h : Ok s d) :
    Ok (LaverWA0.SetArithmetic.Slots.up s) (d+1) := fun i => congrArg Nat.succ (h i)

private theorem Ok.bind {s : Slots B [] n} (h : Ok s 0) :
    Ok s.bind 0 := by
  intro i
  cases i with
  | here => rfl
  | there i => exact congrArg Nat.succ (h i)

private theorem two {x y : Fin n} :
    (fun i => (SetArithmetic.two x y i).val) = SetArithmetic.two x.val y.val :=
  SetArithmetic.two_map Fin.val _ _

private theorem three {x y z : Fin n} :
    (fun i => (SetArithmetic.three x y z i).val) = SetArithmetic.three x.val y.val z.val :=
  SetArithmetic.three_map Fin.val _ _ _

set_option maxHeartbeats 550000 in
private theorem graph_read {n d : Nat} (S : Symbols) (s : Slots B [] n) (ok : Ok s d) (z : Fin n) :
    (a : Arg B) → Graph S d z.val (term a) (read (SetArithmetic.graph S s z a))
  | .bvar i => by
    rw [SetArithmetic.graph]
    change Graph S d z.val _ (eq z.val (s.bound i).val)
    rw [ok]; exact .var
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => by
    rw [SetArithmetic.graph,rn]
    exact .nil
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    rw [SetArithmetic.graph,ex_read,conj_read,rn,two]
    exact .step (graph_read S _ ok.raise 0 a)
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    rw [SetArithmetic.graph,ex_read,ex_read,conj_read,conj_read,rn,three]
    exact .add (graph_read S _ ok.raise.raise 1 a) (graph_read S _ ok.raise.raise 0 b)
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    rw [SetArithmetic.graph,ex_read,ex_read,conj_read,conj_read,rn,three]
    exact .mul (graph_read S _ ok.raise.raise 1 a) (graph_read S _ ok.raise.raise 0 b)
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

private theorem arr_read {m} (a b : HF.Formula m) : read (a.imp b) = arr (read a) (read b) := rfl
private theorem neg_read {m} (a : HF.Formula m) : read (LaverWA0.SetArithmetic.neg a) = neg (read a) := rfl

private def wt : {B : SortContext sig} → Formula sig B [] → Nat
  | _, .neg a | _, .forallE _ a | _, .existsE _ a => wt a + 1
  | _, .conj a b | _, .imp a b | _, .disj a b | _, .iff a b => wt a + wt b + 1
  | _, _ => 1

private theorem trans_read {B : SortContext sig} {n : Nat} (S : Symbols) (s : Slots B [] n) (ok : Ok s 0)
    (p : Formula sig B []) (arith : Arithmetic p) :
    Match S (form p) (read (SetArithmetic.formula S s p)) := by
  cases e : p with
  | falsum => exact .low
  | truth => exact .high
  | rel => rw [e] at arith; exact arith.elim
  | @equal _ _ i x y =>
    rw [e] at arith
    change i = N at arith
    subst i
    rw [SetArithmetic.formula,ex_read,conj_read]
    exact .eq (graph_read S _ ok.raise 0 x) (graph_read S _ ok.raise 0 y)
  | neg a =>
    rw [e] at arith
    rw [SetArithmetic.formula,neg_read]
    exact .neg (trans_read S s ok a arith)
  | imp a b | conj a b | disj a b | iff a b =>
    rw [e] at arith
    have l := trans_read S s ok a arith.1
    have r := trans_read S s ok b arith.2
    simp only [SetArithmetic.formula,arr_read,conj_read,neg_read]
    first | exact .bin (k := 5) (by decide) (by decide) l r
          | exact .bin (k := 6) (by decide) (by decide) l r
          | exact .bin (k := 7) (by decide) (by decide) l r
          | exact .bin (k := 8) (by decide) (by decide) l r
  | existsE i a | forallE i a =>
    rw [e] at arith
    obtain ⟨rfl,b⟩ := arith
    have l := trans_read S _ ok.bind a b
    simp only [SetArithmetic.formula,arr_read,conj_read,ex_read,under,rn]
    first | exact .ex l | exact .all l
termination_by wt p
decreasing_by all_goals subst_vars; simp only [wt]; omega

theorem translated (S : Symbols) (p : Matrix) (h : Arithmetic p) :
    Match S (MatrixCode.encode p) (part S p) := by
  unfold part
  rw [line _ _ (fun i => Fin.cases ⟨.here,rfl,rfl⟩ (fun k => k.elim0) i)]
  have ok : Ok noSlots 0 := fun i => nomatch i
  exact trans_read S _ ok.bind p h

end Code

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric

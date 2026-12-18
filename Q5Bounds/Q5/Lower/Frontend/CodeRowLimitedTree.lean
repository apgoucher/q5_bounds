import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCompare
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraphLit

/-! # Replaying a tree of already parsed arithmetic equations

A leaf reads a register or a small literal. A node uses the arithmetic equation on
its two child values. The trace can be shifted under any later
operand binder, since all its register reads are bound variables.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift P Op)
open MatrixEval.Limited (bound wks top prev graph exLt cap)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Search.Reflection (valueAt)
open MP.Witness.Reach (Base)
open Trail (Fits)
open private Search.Reflection.reindex from Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E} {j k : Nat}

/-- The graph of an individual operation or any literal up to 31 has
depth below 600. This leaves room for all 24 layers in the encoded
Collection sentence, including the address and the modulus test. -/
private theorem succTreeBudget : depth ArithmeticPath.canonical.succ ≤ 600 := by decide +kernel
private theorem mulTreeBudget : depth ArithmeticPath.canonical.mul ≤ 600 := by decide +kernel
private theorem addTreeBudget : depth ArithmeticPath.canonical.add ≤ 600 := by decide +kernel

private theorem pairTreeBudget {n} (p q : HF.Formula (n+2)) (u : HF.Formula 3)
    (ρ : Fin 3 → Fin (n+2)) (l : depth p ≤ 600+d) (r : depth q ≤ 600+e)
    (c : depth u ≤ 600) :
    depth (ex (ex (andF p (andF q (SetArithmetic.rename ρ u))))) ≤ 600+(max d e+12) := by
  rw [depth_ex,depth_ex,depth_and,depth_and,depth_rename]
  omega

private def FitsGraph (a : Arg B) (j : Nat) : Prop :=
  ∀ ⦃m : Nat⦄ (s : Slots B [] m) (x : Fin m),
    depth (SetArithmetic.graph ArithmeticPath.canonical s x a) ≤ 600 + j

private theorem FitsGraph.prod {a b : Arg B} (l : FitsGraph a d) (r : FitsGraph b e) :
    FitsGraph (MatrixEval.Limited.times a b) (max d e + 12) := by
  intro m s x
  rw [MatrixEval.Limited.times,SetArithmetic.graph]
  exact pairTreeBudget _ _ _ _ (l s.up.up 1) (r s.up.up 0) mulTreeBudget

private theorem FitsGraph.sum {a b : Arg B} (l : FitsGraph a d) (r : FitsGraph b e) :
    FitsGraph (MatrixEval.Limited.plus a b) (max d e + 12) := by
  intro m s x
  rw [MatrixEval.Limited.plus,SetArithmetic.graph]
  exact pairTreeBudget _ _ _ _ (l s.up.up 1) (r s.up.up 0) addTreeBudget

private theorem FitsGraph.next {a : Arg B} (l : FitsGraph a d) :
    FitsGraph (MatrixEval.Limited.succ a) (d + 12) := by
  intro m s x
  rw [MatrixEval.Limited.succ,SetArithmetic.graph]
  change depth (ex (andF _ _)) ≤ _
  rw [depth_ex,depth_and,depth_rename]
  have a := l s.up 0
  have b : depth ArithmeticPath.canonical.succ ≤ 600 := succTreeBudget
  omega

inductive Tree (Γ : List (HF.Formula n)) (s : Slots B [] m)
    (f : Fin m → Fin n) (ρ : Nat → Arg B) : E → Fin n → Nat → Prop where
  | reg {x : Fin n} {j k : Nat}
      (h : ∃ i, ρ j = .bvar i ∧ f (s.bound i) = x)
      (nx : Pf Γ (number x) 512) : Tree Γ s f ρ (.var j) x k
  | lit {x : Fin n} {j k : Nat}
      (nx : Pf Γ (number x) 512) (hj : j ≤ 31)
      (v : Pf Γ (numeralF x j) 24) : Tree Γ s f ρ (.lit j) x k
  | binary {x y z : Fin n} {a b : E} {k : Nat} {o : Op}
      (nz : Pf Γ (number z) 512) (eq : Pf Γ (equation o x y z) 48)
      (l : Tree Γ s f ρ a x k) (r : Tree Γ s f ρ b y k) :
      Tree Γ s f ρ (.bin o a b) z (k+1)

theorem Tree.node (nz : Pf Γ (number z) 512) (eq : Pf Γ (pairF x y z) 48)
    (l : Tree Γ s f ρ a x k) (r : Tree Γ s f ρ b y k) :
    Tree Γ s f ρ (.bin .pair a b) z (k+1) := .binary nz eq l r

theorem Tree.add (nz : Pf Γ (number z) 512) (eq : Pf Γ (plus x y z) 48)
    (l : Tree Γ s f ρ a x k) (r : Tree Γ s f ρ b y k) :
    Tree Γ s f ρ (.bin .add a b) z (k+1) := .binary nz eq l r

theorem Tree.mul (nz : Pf Γ (number z) 512) (eq : Pf Γ (prodF x y z) 48)
    (l : Tree Γ s f ρ a x k) (r : Tree Γ s f ρ b y k) :
    Tree Γ s f ρ (.bin .mul a b) z (k+1) := .binary nz eq l r

private theorem Tree.small (h : Tree Γ s f ρ a x k) :
    FitsGraph (bound ρ a) (48*k+12) := by
  induction h with
  | reg h _ =>
    obtain ⟨i,e,_⟩ := h
    rw [bound,e]
    intro m s x
    rw [MatrixEval.Limited.succ,SetArithmetic.graph]
    change depth (ex (andF _ _)) ≤ _
    rw [depth_ex,depth_and,depth_rename,SetArithmetic.graph,depth]
    have := succTreeBudget
    omega
  | @lit x j k nx h _ =>
    intro m s x
    rw [bound,← MatrixEval.Limited.numeral.eq_2,numGraph]
    exact (literalSizeAll ..).trans (by omega)
  | binary _ _ _ _ l r =>
    rw [bound]
    have u := ((l.prod l).sum (r.prod r)).sum ((l.prod r).sum (l.sum r))
    intro m s x
    exact (u.next s x).trans (by omega)

private theorem Tree.sizeAt (h : Tree Γ s f ρ a x k) (hk : k ≤ 24) :
    depth (ceiling s f (bound ρ a)) ≤ 1800 :=
  (h.small (Search.Reflection.reindex s f).up 0).trans (by omega)

theorem Tree.push (h : Tree Γ s f ρ a x k) (v : Fin n) :
    Tree Γ s.bind (Fin.cases v f) (wks ρ) a x k := by
  induction h with
  | reg h nx =>
    obtain ⟨i,e,rfl⟩ := h
    exact .reg ⟨.there i,by rw [wks,e];rfl,rfl⟩ nx
  | lit nx hj v => exact .lit nx hj v
  | binary nz eq _ _ l r => exact .binary nz eq l r

theorem Value.padTo (v : Value Γ s f ρ a x d) (h : d ≤ e) : Value Γ s f ρ a x e :=
  ⟨v.num,v.size,pad v.guard h,v.body.pad h⟩

theorem Value.push (v : Value Γ s f ρ a x d) (p : HF.Formula n) :
    Value (p :: Γ) s f ρ a x d :=
  ⟨extra p v.num,v.size,extra p v.guard,fun w => Strong.extra p (v.body w)⟩

theorem Value.cut {p : HF.Formula n} (v : Value (p :: Γ) s f ρ a x d)
    (nx : Pf Γ (number x) 512) (t : Pf Γ p e) : Value Γ s f ρ a x (e+d) :=
  ⟨nx,v.size,v.guard.inlineProof t,
    fun w => (v.body w).inlineProof (t.enlarge (by decide) le_rfl)⟩

def cost (k : Nat) := 2^229 + 160100*k

theorem Tree.valueWide (A : Base Γ) (h : Tree Γ s f ρ a x k) (hk : k ≤ 24) :
    Value Γ s f ρ a x (cost k) := by
  induction k generalizing B m x a with
  | zero =>
    cases h with
    | lit nx hj v => exact (Value.literal A hj nx v).padTo (by unfold cost;omega)
    | reg h nx =>
      obtain ⟨i,e,g⟩ := h
      exact (Value.register A _ i e g nx).padTo (by unfold cost;omega)
  | succ k ih =>
    cases h with
    | lit nx hj v => exact (Value.literal A hj nx v).padTo (by unfold cost;omega)
    | reg h nx =>
      obtain ⟨i,e,g⟩ := h
      exact (Value.register A _ i e g nx).padTo (by unfold cost;omega)
    | @binary y z _ u v _ o nx eq l r =>
      have small := (Tree.binary nx eq l r).sizeAt hk
      have L := l.push x
      have R := (r.push x).push y
      have left := ih L (by omega)
      have right := ih R (by omega)
      let p := equation o y z x
      have r := Value.binary o (A.map (Force.addContext Γ p)) (extra p nx)
        (get List.mem_cons_self) (left.push p) (right.push p) small
      exact (r.cut nx eq).padTo (by unfold cost;omega)

theorem Tree.valueLong (A : Base Γ) (h : Tree Γ s f ρ a x k) (hk : k ≤ 16) :
    Value Γ s f ρ a x (cost k) := h.valueWide A (by omega)

theorem Tree.value (A : Base Γ) (h : Tree Γ s f ρ a x k) (hk : k ≤ 10) :
    Value Γ s f ρ a x (cost k) := h.valueLong A (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end

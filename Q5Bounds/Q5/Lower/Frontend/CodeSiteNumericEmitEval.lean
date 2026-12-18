import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReadWideEntry
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval

/-! # Evaluate the arithmetic expressions of the two scans

The trace exposes the actual arithmetic witnesses independently of the
bounded scanner. Its height gives a scanner tree, while its number of
nodes pays for producing all the witnesses in a common context.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Row.Rejection.Probe.Calc (Tree avoids)
open Trail (Fits Stage Small)
open Row.Rejection.Flag (Register)
open Strong (Pf K pad get ap extra carry)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (plus row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_plus Line.rename_num Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}

open private Probe.Calc.literalChoice from Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval
open Probe.Logic.Special
open Root.ScanSize (height)

def Regs (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n) (η : Nat → Fin n)
    (k : Nat) : Prop :=
  ∀ j, 15 ≤ j → j ≤ k → Register t f j (η j) ∧ AddSeed.Pf Γ (number (η j)) 0

theorem Regs.map (r : Regs Γ t f η k) (e : Force.extend g Γ Δ) :
    Regs Δ t (g ∘ f) (g ∘ η) k :=
  fun j lo hi => ⟨(r j lo hi).1.map g,num e (r j lo hi).2⟩

inductive Eval (Γ : List (HF.Formula n)) (η : Nat → Fin n) : E → Fin n → Prop
  | var (j : Nat) (num : AddSeed.Pf Γ (number (η j)) 0) : Eval Γ η (.var j) (η j)
  | lit {x : Fin n} {j : Nat} (bound : j ≤ 31) (num : AddSeed.Pf Γ (number x) 0)
      (p : AddSeed.Pf Γ (numeralF x j) 0) : Eval Γ η (.lit j) x
  | pair {α β : E} {x y z : Fin n} (l : Eval Γ η α x) (r : Eval Γ η β y)
      (num : AddSeed.Pf Γ (number z) 0) (p : AddSeed.Pf Γ (pairF x y z) 0) :
      Eval Γ η (.bin .pair α β) z
  | add {α β : E} {x y z : Fin n} (l : Eval Γ η α x) (r : Eval Γ η β y)
      (num : AddSeed.Pf Γ (number z) 0) (p : AddSeed.Pf Γ (VonNeumannArithmetic.plus x y z) 0) :
      Eval Γ η (.bin .add α β) z

theorem Eval.numeric (h : Eval Γ η α x) : AddSeed.Pf Γ (number x) 0 := by
  cases h with
  | var _ p | lit _ p _ | pair _ _ p _ | add _ _ p _ => exact p

theorem Eval.map (h : Eval Γ η α x) (e : Force.extend g Γ Δ) : Eval Δ (g ∘ η) α (g x) := by
  induction h with
  | var j h => exact .var j (num e h)
  | lit b h q => exact .lit b (num e h) (liftNum e q)
  | pair _ _ h q l r =>
    have m := DecoderArithmetic.Values.carry e q
    rw [Line.rename_pair] at m
    exact .pair l r (num e h) m
  | add _ _ h q l r =>
    have m := DecoderArithmetic.Values.carry e q
    rw [Line.rename_plus] at m
    exact .add l r (num e h) m

def legal (k : Nat) : E → Bool
  | .var j => decide (15 ≤ j ∧ j ≤ k)
  | .lit j => decide (j ≤ 31)
  | .bin .mul _ _ => false
  | .bin _ a b => legal k a && legal k b

def units : E → Nat
  | .var _ | .lit _ => 1
  | .bin _ a b => units a + units b + 1

def Cheap (k : Nat) (a : E) := legal k a = true ∧ height a ≤ 312 ∧ units a ≤ 2^200

instance (k : Nat) (a : E) : Decidable (Cheap k a) := by unfold Cheap; infer_instance

theorem Cheap.avoids (h : Cheap k α) : avoids 11 α := by
  have s := h.1
  clear h
  induction α with
  | var j => simp [legal] at s; change j ≠ 11; omega
  | lit => trivial
  | bin op a b l r =>
    cases op <;> simp only [legal,Bool.and_eq_true,Bool.false_eq_true] at s
    all_goals first | contradiction | exact ⟨l s.1,r s.2⟩

private theorem actual (A : Base Γ) (r : Regs Γ t f η k) (s : legal k α = true)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ x, Eval Δ (g ∘ η) α x → Pf Δ .bot d) :
    Pf Γ .bot (d+units α*100000) := by
  induction α generalizing n d with
  | var j =>
    simp only [legal,decide_eq_true_eq] at s
    exact pad (go (Force.sameContext Γ) (η j) (.var j (r j s.1 s.2).2)) (by omega)
  | lit j =>
    simp only [legal,decide_eq_true_eq] at s
    refine pad (Probe.Calc.literalChoice (d:=d) A s ?_) (by rw [units];omega)
    intro m Δ f i x nx lit
    exact go i x (.lit s nx lit)
  | bin op a b l z =>
    have h : legal k a = true ∧ legal k b = true := by
      cases op <;> simp only [legal,Bool.and_eq_true,Bool.false_eq_true] at s
      all_goals first | contradiction | exact s
    refine pad (l (d:=d+3300+units b*100000) A r h.1 ?_) (by rw [units];omega)
    intro m Δ f i x lft
    refine z (d:=d+3300) (A.map i) (r.map i) h.2 ?_
    intro m' Θ g e y rgt
    have left := lft.map e
    have j := Force.comp i e
    have nx := AddSeed.pad left.numeric (by decide : 0 ≤ 512)
    have ny := AddSeed.pad rgt.numeric (by decide : 0 ≤ 512)
    cases op with
    | mul => cases s
    | add =>
      refine Counter.add (d:=d) (A.map j) nx ny ?_
      intro Θ' t n p
      exact go (Force.comp j t) 0 (.add (left.map t) (rgt.map t) n p)
    | pair =>
      refine Counter.join (d:=d) (A.map j) nx ny ?_
      intro Θ' t n p
      exact go (Force.comp j t) 0 (.pair (left.map t) (rgt.map t) n p)

private theorem atHeight (h : Eval Γ η α x) (r : Regs Γ t f η k)
    (s : legal k α = true) (ht : height α ≤ j) :
    Tree Γ t.slots f t.reg α x j := by
  induction h generalizing j with
  | var i n =>
    simp only [legal,decide_eq_true_eq] at s
    exact .reg (r i s.1 s.2).1 (AddSeed.pad n (by decide))
  | lit b n h => exact .lit (AddSeed.pad n (by decide)) b (AddSeed.pad h (by decide))
  | pair _ _ n p l r | add _ _ n p l r =>
    simp only [legal,Bool.and_eq_true] at s
    rw [height] at ht
    cases j with
    | zero => omega
    | succ j =>
      exact .binary (AddSeed.pad n (by decide)) (AddSeed.pad p (by decide))
        (l s.1 (by omega)) (r s.2 (by omega))

theorem withValue (A : Base Γ) (r : Regs Γ t f η k) (ok : Cheap k α)
    (go : ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ x, Eval Δ (g ∘ η) α x → Tree Δ t.slots (g ∘ f) t.reg α x 312 →
      Fits Δ (t.view (g ∘ f) q) d) :
    Fits Γ (t.view f q) (d+2^225) := by
  intro sz
  let N := (t.view f q).imp .bot
  have i := Force.addContext Γ N
  have no := actual (d:=d+1) (A.map i) (r.map i) ok.1 (by
    intro m Δ g e x h
    have j := Force.comp i e
    have y := go j x h (atHeight h (r.map j) ok.1 ok.2.1)
    have stop := carry e (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at stop
    rw [rename,Stage.view,Line.rename_comp,rename] at stop
    exact pad (ap stop (y (by rw [Stage.view,depth_rename] at sz ⊢;exact sz))) (by omega))
  apply no.impI.classical.enlarge _ (by have := ok.2.2;omega)
  simp only [N,price,K,depth];omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end

import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTreeCheck

/-! # Register arithmetic under a bounded quotient witness -/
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
open MatrixEval.Limited (bound wks top prev graph exLt cap assign)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open Trail (Fits Stage)
open private Line.rename_pair Line.rename_num Line.rename_plus Line.rename_prod
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E} {j k : Nat} {t : Stage B m}

theorem Tree.map {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r}
    (w : Tree Γ s f ρ a x k) (u : Force.extend g Γ Δ) :
    Tree Δ s (g ∘ f) ρ a (g x) k := by
  induction w with
  | reg h nx =>
    obtain ⟨i,e,rfl⟩ := h
    exact .reg ⟨i,e,rfl⟩ (Values.num u nx)
  | lit nx hj h =>
    have v := Values.carry u h
    rw [Line.rename_num] at v
    exact .lit (Values.num u nx) hj v
  | @binary x y z a b k o nz eq _ _ l r =>
    refine .binary (Values.num u nz) ?_ l r
    have v := Values.carry u eq
    cases o <;> simp only [equation,Line.rename_pair,Line.rename_plus,Line.rename_prod] at v <;> exact v

def avoids (i : Nat) : E → Prop
  | .var j => j ≠ i
  | .lit _ => True
  | .bin _ l r => avoids i l ∧ avoids i r

theorem Tree.install (w : Tree Γ s f ρ a x k) (v : Fin n) (h : avoids j a) :
    Tree Γ s.bind (Fin.cases v f) (assign ρ j) a x k := by
  induction w with
  | reg i nx =>
    obtain ⟨i,e,rfl⟩ := i
    exact .reg ⟨.there i,by rw [assign,if_neg (show _ ≠ j from h),e];rfl,rfl⟩ nx
  | lit nx hj v => exact .lit nx hj v
  | binary nz eq _ _ l r => exact .binary nz eq (l h.1) (r h.2)

theorem Tree.raise (w : Tree Γ s f ρ a x k) (le : k ≤ j) :
    Tree Γ s f ρ a x j := by
  induction w generalizing j with
  | reg i nx => exact .reg i nx
  | lit nx hj v => exact .lit nx hj v
  | binary nz eq _ _ l r =>
    cases j with
    | zero => omega
    | succ j => exact .binary nz eq (l (by omega)) (r (by omega))

theorem Tree.checkVarWide (A : Base Γ)
    (h : ∃ i, t.reg j = .bvar i ∧ f (t.slots.bound i) = x)
    (nx : Pf Γ (number x) 512)
    (r : Tree Γ t.slots f t.reg b x k) (hk : k ≤ 24) :
    Fits Γ (t.view f (.eq (.var j) b)) (2^230) := by
  have l : Tree Γ t.slots f t.reg (.var j) x 0 := .reg h nx
  have c := (l.value A (by decide)).equal ((r.push x).valueWide A hk)
    A.facts.data.basis.env (pad (A.facts.data.basis.env.refl x) (by decide))
  change Fits Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg (.var j) b false)) _
  exact c.pad (by unfold cost;omega)

theorem Tree.checkVarLong (A : Base Γ)
    (h : ∃ i, t.reg j = .bvar i ∧ f (t.slots.bound i) = x)
    (nx : Pf Γ (number x) 512)
    (r : Tree Γ t.slots f t.reg b x k) (hk : k ≤ 16) :
    Fits Γ (t.view f (.eq (.var j) b)) (2^230) :=
  Tree.checkVarWide A h nx r (by omega)

theorem Tree.checkLessWide (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k) (u : Pf Γ (.mem x y) 48)
    (hj : j ≤ 24) (hk : k ≤ 24) :
    Fits Γ (t.view f (.lt a b)) (2^230) := by
  have c := (l.valueWide A hj).less ((r.push x).valueWide A hk) A u
  change Fits Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) _
  exact c.pad (by unfold cost;omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end

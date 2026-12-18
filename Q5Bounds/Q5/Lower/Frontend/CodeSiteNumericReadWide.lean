import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanSize
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard

/-! # Recover both operands at the heights of the numerical scanners

The graph of the right operand is opened with the left operand already
on the stack. In the second extension the two equalities refer to
the same interpretation of the original registers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Strong (Pf get pad ap carry extra)
open MatrixEval (E)
open MatrixEval.Limited (wks)
open GraphKit (depth)
open MP.Witness.Reach (Base)
open Item1SchemaChallenge (sig)
open private Logic.Special.Counter.knownTree Logic.Special.Counter.amount
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard
open private endpoints from Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleCompare
variable {C : SortContext sig} {n m j k : Nat} {Γ : List (HF.Formula n)}
  {t : Trail.Stage C m} {f : Fin m → Fin n} {a b : E} {x y : Fin n}

private def relation (strict : Bool) (x y : Fin n) : HF.Formula n :=
  if strict then .mem x y else .eq x y

private theorem read320 (strict : Bool) (A : Base Γ)
    (l : Tree Γ t.slots f t.reg a x 320) (r : Tree Γ t.slots f t.reg b y 320)
    (u : Pf Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b strict)) 0)
    (sm : depth (test t.slots f (MatrixEval.Limited.compareAt t.reg a b strict)) ≤ 2^245) :
    Pf Γ (relation strict x y) (2^237) := by
  let N := (relation strict x y).imp .bot
  let e := Force.addContext Γ N
  have bad : Pf (N::Γ) .bot (321*2^228+500) := by
    have v := extra N u
    rw [MatrixEval.Limited.compareAt] at v sm
    refine openBound (d:=321*2^228+260) v sm le_rfl ?_
    intro m₁ Δ g j₁ x' _ left tail size small
    refine openBound (d:=321*2^228+20) tail small le_rfl ?_
    intro m₂ Θ k j₂ y' _ right cmp size' _
    let j := Force.comp j₁ j₂
    let w := Force.comp e j
    have A' := A.map w
    have lx := Logic.Special.Counter.knownTree l (Force.comp e j₁)
      (A.map (Force.comp e j₁)) t.slots (g ∘ f) t.reg x'
      (fun p => Unread.Reg.map p g) left size
    have hx : Pf Θ (.eq (k x') (k (g x))) (Logic.Special.Counter.amount 320) := carry j₂ lx
    let F : Fin (m+1) → Fin m₂ := k ∘ Fin.cases x' (g ∘ f)
    have hy := Logic.Special.Counter.knownTree r w A' t.slots.bind F (wks t.reg) y'
      (fun p => Unread.Reg.map (Unread.Reg.push (Unread.Reg.map p g) x') k) right size'
    have no : Pf Θ ((relation strict (k (g x)) (k (g y))).imp .bot) 0 := by
      have neg := carry j (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
      cases strict <;> exact neg
    cases strict
    · rw [if_neg (by decide : ¬false = true)] at cmp
      have xy := endpoints (s:=t.slots) (x:=k x') (z:=y') (f:=k ∘ g ∘ f) A' (by
        rw [show k ∘ Fin.cases x' (g ∘ f) = Fin.cases (k x') (k ∘ g ∘ f) from
          funext (Fin.cases rfl fun _ => rfl)] at cmp
        exact cmp)
      have p := Order.AtRank.trans (by decide) A'.eq (Order.AtRank.symm (by decide) A'.eq hx) xy
      have direct := Order.AtRank.trans (by decide) A'.eq p hy
      exact pad (ap no direct) (by unfold Logic.Special.Counter.amount; decide)
    · rw [test,if_pos rfl,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,
        Probe.ltAtMap] at cmp
      have raw := Probe.ltTo (x:=k x') (y:=y') A'.facts cmp.arithmetic
      have bound : Pf Θ (.mem (k x') y') (2^220) := raw.enlarge (by decide) le_rfl
      have direct := ap (Order.AtRank.mem (by decide) A'.eq hx hy) bound
      exact pad (ap no direct) (by unfold Logic.Special.Counter.amount; decide)
  exact bad.impI.classical.enlarge (by cases strict <;> exact of_decide_eq_true rfl) (by decide)

theorem Tree.readEq320 (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k)
    (u : Pf Γ (t.view f (.eq a b)) 0) (sm : depth (t.view f (.eq a b)) ≤ 2^245)
    (hj : j ≤ 320) (hk : k ≤ 320) : Pf Γ (.eq x y) (2^237) :=
  read320 (t:=t) false A (l.raise hj) (r.raise hk) u sm

theorem Tree.readLt320 (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k)
    (u : Pf Γ (t.view f (.lt a b)) 0) (sm : depth (t.view f (.lt a b)) ≤ 2^245)
    (hj : j ≤ 320) (hk : k ≤ 320) : Pf Γ (.mem x y) (2^237) :=
  read320 (t:=t) true A (l.raise hj) (r.raise hk) u sm

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end

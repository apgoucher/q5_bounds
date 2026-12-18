import Q5Bounds.Q5.Lower.Frontend.CodeRowTableTree
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialQuotient
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagValueTest

/-! # Turning a semantic table address into a compiled arithmetic expression -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

open MatrixEval.Coding (pair)

def addressExpr (j : Nat) (α β γ : E) :=
  pair (.lit j) (pair α (pair β γ))

theorem withAddress {width : Nat} (A : Base Γ) (tag : j ≤ 31)
    (az : Tree Γ t.slots f t.reg α z width)
    (aa : Tree Γ t.slots f t.reg β a width)
    (ab : Tree Γ t.slots f t.reg γ b width)
    (addr : Address Γ j i z a b h r w)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Tree Δ t.slots f t.reg (addressExpr j α β γ) i (width+3) → Strong.Pf Δ Q d) :
    Strong.Pf Γ Q (d+30000) := by
  let X := [numeralF h j,pairF h r i,pairF z w r,pairF a b w]
  let Θ := X ++ Γ
  have e : Force.extend id Γ Θ :=
    fun p u => List.mem_append_right _ (Force.sameContext Γ p u)
  have row (k : Fin 4) {c : Nat} : Pf Θ (X.get k) c :=
    get (List.mem_append_left _ (List.get_mem X k))
  have nh := literalNumber (x:=h) (A.map e).facts tag (row 0)
  have nr := MP.Witness.Reach.Grow.outputGuard (x:=z) (y:=w) (z:=r) (row 2)
  have nw := MP.Witness.Reach.Grow.outputGuard (x:=a) (y:=b) (z:=w) (row 3)
  have ni := MP.Witness.Reach.Grow.outputGuard (x:=h) (y:=r) (z:=i) (row 1)
  let N := [number h,number r,number w,number i]
  have v : Force.extend id Θ (N++Θ) :=
    fun p u => List.mem_append_right _ (Force.sameContext Θ p u)
  have g : Force.extend id Γ (N++Θ) := Force.comp e v
  have num (k : Fin 4) : Pf (N++Θ) (N.get k) 512 :=
    get (List.mem_append_left _ (List.get_mem N k))
  have old (k : Fin 4) {c : Nat} : Pf (N++Θ) (X.get k) c := by
    have t := Values.carry v (row k (c:=c))
    rw [renameId] at t
    exact t
  have w₀ := Tree.node (x:=a) (y:=b) (z:=w) (num 2) (old 3)
    (aa.map g) (ab.map g)
  have r₀ := Tree.node (x:=z) (y:=w) (z:=r) (num 1) (old 2)
    ((az.map g).raise (Nat.le_succ width)) w₀
  have out := body g (.node (x:=h) (y:=r) (num 3) (old 1)
    (.lit (num 0) tag (old 0)) r₀)
  have h₀ : Strong.Pf Θ Q (25000+d) := by
    refine out.supplyAll le_rfl ?_
    simp only [N,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨nh.enlarge (by decide) (by omega),nr.enlarge (by decide) (by decide),
      nw.enlarge (by decide) (by decide),ni.enlarge (by decide) (by decide),
      fun _ hx => Strong.get hx⟩
  refine Strong.pad (h₀.supplyAll (e:=24) le_rfl ?_) (by omega)
  simp only [Θ,X,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨addr.label,addr.outer,addr.middle,addr.inner,fun _ hx => Strong.get hx⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

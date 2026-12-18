import Q5Bounds.Q5.Lower.Frontend.CodeRowTableUnit

/-! # The exact multiplication test at the quotient chosen by division -/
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

open MatrixEval.Table (one times)
open Row.Rejection.Flag (outputGuard rightGuard)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def productTest (α : E) :=
  let modulus := MatrixEval.Table.plus (times (.var 4) (MatrixEval.Table.plus α one)) one
  P.eq (.var 3) (MatrixEval.Table.plus (times (.var 11) modulus) one)

private theorem append {X : HF.Formula n} {Δ : List (HF.Formula n)}
    (p : Force.extend id Γ Δ) (h : Pf Γ X d) : Pf Δ X d := by
  have v := Values.carry p h
  rw [renameId] at v
  exact v

private theorem atProduct (A : Base Γ)
    (rc : Register t f 3 c) (rm : Register t f 4 M) (rq : Register t f 11 q)
    (nc : Pf Γ (number c) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 0)
    (ix : Tree Γ t.slots f t.reg α i 19) (m : Mod Γ M i s u B)
    (prod : Pf Γ (prodF q B v) 0) (steps : Steps Γ o i s u B v c) :
    Fits Γ (t.view f (productTest α)) (2^230+512) := by
  let X := [number s,number u,number B,number v]
  let Δ := X ++ Γ
  have e : Force.extend id Γ Δ :=
    fun p h => List.mem_append_right _ (Force.sameContext Γ p h)
  have num (k : Fin 4) : Pf Δ (X.get k) 512 :=
    get (List.mem_append_left _ (List.get_mem X k))
  have unit {j : Nat} : Tree Δ t.slots f t.reg one o j :=
    .lit (append e steps.num) (by decide) (append e steps.one)
  have z : Tree Δ t.slots f t.reg
      (MatrixEval.Table.plus (times (.var 11) (MatrixEval.Table.plus
        (times (.var 4) (MatrixEval.Table.plus α one)) one)) one) c 24 := by
    exact Tree.add (x:=v) (y:=o) (append e nc) (append e steps.last)
      (Tree.mul (x:=q) (y:=B) (num 3) (pad (append e prod) (by decide))
        (.reg rq (pad (append e nq) (by decide)))
        (Tree.add (x:=u) (y:=o) (num 2) (append e steps.next)
          (Tree.mul (x:=M) (y:=s) (num 1) (pad (append e m.product) (by decide))
            (.reg rm (append e nM))
            (Tree.add (x:=i) (y:=o) (num 0) (append e steps.first) (ix.map e) unit)) unit)) unit
  intro size
  have out := Tree.checkVarWide (t:=t) (A.map e) rc (append e nc) z (by decide) size
  have p := m.product.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have r := prod.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine Strong.pad (out.supplyAll (e:=512) le_rfl ?_) (by decide)
  simp only [Δ,X,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨rightGuard p,outputGuard p,rightGuard r,outputGuard r,fun _ h => Strong.get h⟩

theorem productWide (A : Base Γ)
    (rc : Register t f 3 c) (rm : Register t f 4 M) (rq : Register t f 11 q)
    (nc : Pf Γ (number c) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 0)
    (ix : Tree Γ t.slots f t.reg α i 19) (m : Mod Γ M i s u B)
    (sc : Pf Γ (successor v c) 0) (prod : Pf Γ (prodF q B v) 0) :
    Fits Γ (t.view f (productTest α)) (2^230+10512) := by
  intro sz
  refine withSteps (d:=2^230+512) A m sc prod sz ?_
  intro r Δ g e o steps
  have p := atProduct (A.map e) (rc.map g) (rm.map g) (rq.map g)
    (Values.num e nc) (Values.num e nM) (Values.num e nq)
    (ix.map e) (m.map e) (Unpair.prodMap e prod) steps
  rw [Stage.view,Line.rename_comp]
  exact p (by rw [Stage.view,depth_rename] at sz ⊢; exact sz)

theorem product (A : Base Γ)
    (rc : Register t f 3 c) (rm : Register t f 4 M) (rq : Register t f 11 q)
    (nc : Pf Γ (number c) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 0)
    (ix : Tree Γ t.slots f t.reg α i 6) (m : Mod Γ M i s u B)
    (sc : Pf Γ (successor v c) 0) (prod : Pf Γ (prodF q B v) 0) :
    Fits Γ (t.view f (productTest α)) (2^230+10512) :=
  productWide A rc rm rq nc nM nq (ix.raise (by decide)) m sc prod

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

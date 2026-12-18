import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWideValue
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonAllocate
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableWrite

/-! # Writing an arithmetic table row for the numerical scanner

The three pairings forming the address cost three levels. The modulus,
quotient product and final successor use another five. Thus a height-320
certificate accepts inputs of height 312 even under the new register.
The common unit, quotient witness and table length checks are reused.
-/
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
open private append from Q5Bounds.Q5.Lower.Frontend.CodeRowTableProduct
open private smallQuotient from Q5Bounds.Q5.Lower.Frontend.CodeRowTableWrite

private theorem wideAtProduct (A : Base Γ)
    (rc : Register t f 3 c) (rm : Register t f 4 M) (rq : Register t f 11 q)
    (nc : Pf Γ (number c) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 0)
    (ix : Tree Γ t.slots f t.reg α i 315) (m : Mod Γ M i s u B)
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
        (times (.var 4) (MatrixEval.Table.plus α one)) one)) one) c 320 := by
    exact Tree.add (x:=v) (y:=o) (append e nc) (append e steps.last)
      (Tree.mul (x:=q) (y:=B) (num 3) (pad (append e prod) (by decide))
        (.reg rq (pad (append e nq) (by decide)))
        (Tree.add (x:=u) (y:=o) (num 2) (append e steps.next)
          (Tree.mul (x:=M) (y:=s) (num 1) (pad (append e m.product) (by decide))
            (.reg rm (append e nM))
            (Tree.add (x:=i) (y:=o) (num 0) (append e steps.first) (ix.map e) unit)) unit)) unit
  intro size
  have out := Tree.checkEq320 (t:=t) (j:=0) (A.map e) (.reg rc (append e nc)) z
    (pad ((A.map e).facts.data.basis.env.refl c) (by decide)) (by decide) (by decide) size
  have p := m.product.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have r := prod.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine Strong.pad (out.supplyAll (e:=512) le_rfl ?_) (by decide)
  simp only [Δ,X,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨rightGuard p,outputGuard p,rightGuard r,outputGuard r,fun _ h => Strong.get h⟩

private theorem wideProduct (A : Base Γ)
    (rc : Register t f 3 c) (rm : Register t f 4 M) (rq : Register t f 11 q)
    (nc : Pf Γ (number c) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 0)
    (ix : Tree Γ t.slots f t.reg α i 315) (m : Mod Γ M i s u B)
    (sc : Pf Γ (successor v c) 0) (prod : Pf Γ (prodF q B v) 0) :
    Fits Γ (t.view f (productTest α)) (2^230+10512) := by
  intro sz
  refine withSteps (d:=2^230+512) A m sc prod sz ?_
  intro r Δ g e o steps
  have p := wideAtProduct (A.map e) (rc.map g) (rm.map g) (rq.map g)
    (Values.num e nc) (Values.num e nM) (Values.num e nq)
    (ix.map e) (m.map e) (Unpair.prodMap e prod) steps
  rw [Stage.view,Line.rename_comp]
  exact p (by rw [Stage.view,depth_rename] at sz ⊢; exact sz)

private theorem wideActual (A : Base Γ) (lim : t.Limit f L)
    (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (nl : Pf Γ (number l) 512) (nM : Pf Γ (number M) 512)
    (nc : Pf Γ (number c) 512) (nL : Pf Γ (number L) 512)
    (cl : Pf Γ (.mem c L) 0) (sc : Pf Γ (successor v c) 0)
    (ix : Tree Γ t.slots f t.reg (addressExpr j α β γ) i 315)
    (fresh : avoids 11 (addressExpr j α β γ))
    (m : Mod Γ M i s u B) (il : Pf Γ (.mem i l) 0)
    (nq : Pf Γ (number q) 0) (qc : Pf Γ (.mem q c) 0) (prod : Pf Γ (prodF q B v) 0) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (2^230+11000) := by
  have l := Tree.checkLt320 (t:=t) (k:=0) A ix (.reg rl nl) (pad il (by decide))
    (by decide) (by decide)
  have rq : Register (t.push 11) (Fin.cases q f) 11 q := ⟨.here,rfl,rfl⟩
  have p := wideProduct A (rc.push q (by decide)) (rm.push q (by decide)) rq nc nM nq
    (ix.install q fresh) m sc prod
  have h := Stage.pick (j:=11) (p:=productTest (addressExpr j α β γ)) lim
    (smallQuotient A nq nc nL qc cl) p
  exact (Stage.both l h).pad (by decide)

theorem write320 (A : Base Γ) (lim : t.Limit f L)
    (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (nl : Pf Γ (number l) 512) (nM : Pf Γ (number M) 512)
    (nc : Pf Γ (number c) 512) (nL : Pf Γ (number L) 512)
    (cl : Pf Γ (.mem c L) 0) (sc : Pf Γ (successor v c) 0) (tag : j ≤ 31)
    (az : Tree Γ t.slots f t.reg α z 312) (aa : Tree Γ t.slots f t.reg β a 312)
    (ab : Tree Γ t.slots f t.reg γ b 312)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (addr : Address Γ j i z a b h r w)
    (m : Mod Γ M i s u B) (il : Pf Γ (.mem i l) 0) (div : Strong.Pf Γ (Div B v) d) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (max d (2^230 + 2^226) + 2^224) := by
  intro sz
  refine Strong.pad (Alignment.withQuotient (d:=2^230+41000) A m sc div sz ?_) (by omega)
  intro r Δ g ext q nq qc prod
  rw [Stage.view,Line.rename_comp]
  have small : depth (t.view (g ∘ f) (MatrixEval.Table.row j α β γ)) ≤ 2^245 := by
    rw [Stage.view,depth_rename] at sz ⊢
    exact sz
  have h := A.map ext
  refine withAddress (t:=t) (d:=2^230+11000) h tag
    (az.map ext) (aa.map ext) (ab.map ext) (addr.map ext) ?_
  intro Θ e ix
  have a := Force.comp ext e
  have fresh : avoids 11 (addressExpr j α β γ) := ⟨trivial,fz,fa,fb⟩
  exact wideActual (A.map a) (lim.map g) (rl.map g) (rc.map g) (rm.map g)
    (Values.num a nl) (Values.num a nM) (Values.num a nc) (Values.num a nL)
    (Values.carry a cl) (Values.succMap a sc) ix fresh (m.map a) (Values.carry a il)
    (Values.num e nq) (Values.carry e qc) (Unpair.prodMap e prod) small

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter

namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Item1SchemaChallenge (sig)
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special
open Row.Rejection.Flag (Register)
open Row.Rejection.Trail (Fits Stage)
open Row.MP.Witness.Reach (Base)
open Row.MP.Witness.Reach.Pure (Mod)
open Calc (Tree avoids)
open Alignment (Address)
open MatrixEval (E)
variable {C : SortContext sig} {n m j d : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n} {P : HF.Formula 5} {σ : Fin 4 → Fin n}
  {z a r i h w v M l L c b u s B R : Fin n} {α β γ : E}

theorem Sheet.writeRow320 (sheet : Sheet Γ P σ R l M c v) (A : Base Γ) (lim : t.Limit f L)
    (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (nL : AddSeed.Pf Γ (number L) 512) (cl : AddSeed.Pf Γ (.mem c L) 0)
    (az : Tree Γ t.slots f t.reg α z 312)
    (aa : Tree Γ t.slots f t.reg β a 312) (ab : Tree Γ t.slots f t.reg γ b 312)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ) (tag : j ≤ 31)
    (addr : Address Γ j i z a b h r w) (md : Mod Γ M i s u B)
    (il : AddSeed.Pf Γ (.mem i l) 0) (src : Strong.Pf Γ (Strong.test P σ i) d) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (max d (2^230 + 2^226) + 2^224 + 100) :=
  (Counter.write320 A lim rl rc rm (AddSeed.pad sheet.nl (by decide))
    (AddSeed.pad sheet.nm (by decide)) (AddSeed.pad sheet.nc (by decide)) nL cl sheet.step
    tag az aa ab fz fa fb addr md il (sheet.packed.write md il src)).pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end

import Q5Bounds.Q5.Lower.Frontend.CodeRowTableProduct
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseBind

/-! # Writing the row selected by a compressed comparison table

The quotient witness is obtained from divisibility. The depth and
the operands of the row may be arbitrary expressions in the scanner's
other registers. All three trees survive installation of register 11.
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

private theorem smallQuotient (A : Base Γ)
    (nq : Pf Γ (number q) 0) (nc : Pf Γ (number c) 512) (nL : Pf Γ (number L) 512)
    (qc : Pf Γ (.mem q c) 0) (cl : Pf Γ (.mem c L) 0) : Trail.Small Γ L q (2^230) := by
  have u := Difference.trans A.facts.data A.facts.difference nc nL
    (pad qc (by decide)) (pad cl (by decide))
  have k := Force.addContext Γ (HF.Formula.mem q L)
  have p := ltFrom (A.facts.map k) (pad (extra _ nq) (by decide)) (extra _ nL)
    (get List.mem_cons_self)
  exact ⟨nq.enlarge (by decide) (by decide), (p.inlineProof u).enlarge (by decide) (by decide)⟩

private theorem actual (A : Base Γ) (lim : t.Limit f L)
    (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (nl : Pf Γ (number l) 512) (nM : Pf Γ (number M) 512)
    (nc : Pf Γ (number c) 512) (nL : Pf Γ (number L) 512)
    (cl : Pf Γ (.mem c L) 0) (sc : Pf Γ (successor v c) 0)
    (ix : Tree Γ t.slots f t.reg (addressExpr j α β γ) i 19)
    (fresh : avoids 11 (addressExpr j α β γ))
    (m : Mod Γ M i s u B) (il : Pf Γ (.mem i l) 0)
    (nq : Pf Γ (number q) 0) (qc : Pf Γ (.mem q c) 0) (prod : Pf Γ (prodF q B v) 0) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (2^230+11000) := by
  have l := Tree.checkLessWide (t:=t) (k:=0) A ix (.reg rl nl) (pad il (by decide))
    (by decide) (by decide)
  have rq : Register (t.push 11) (Fin.cases q f) 11 q := ⟨.here,rfl,rfl⟩
  have p := productWide A (rc.push q (by decide)) (rm.push q (by decide)) rq nc nM nq
    (ix.install q fresh) m sc prod
  have h := Stage.pick (j:=11) (p:=productTest (addressExpr j α β γ)) lim
    (smallQuotient A nq nc nL qc cl) p
  exact (Stage.both l h).pad (by decide)

theorem writeWide (A : Base Γ) (lim : t.Limit f L)
    (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (nl : Pf Γ (number l) 512) (nM : Pf Γ (number M) 512)
    (nc : Pf Γ (number c) 512) (nL : Pf Γ (number L) 512)
    (cl : Pf Γ (.mem c L) 0) (sc : Pf Γ (successor v c) 0) (tag : j ≤ 31)
    (az : Tree Γ t.slots f t.reg α z 16) (aa : Tree Γ t.slots f t.reg β a 16)
    (ab : Tree Γ t.slots f t.reg γ b 16)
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
  exact actual (A.map a) (lim.map g) (rl.map g) (rc.map g) (rm.map g)
    (Values.num a nl) (Values.num a nM) (Values.num a nc) (Values.num a nL)
    (Values.carry a cl) (Values.succMap a sc) ix fresh (m.map a) (Values.carry a il)
    (Values.num e nq) (Values.carry e qc) (Unpair.prodMap e prod) small

theorem write (A : Base Γ) (lim : t.Limit f L)
    (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (nl : Pf Γ (number l) 512) (nM : Pf Γ (number M) 512)
    (nc : Pf Γ (number c) 512) (nL : Pf Γ (number L) 512)
    (cl : Pf Γ (.mem c L) 0) (sc : Pf Γ (successor v c) 0) (tag : j ≤ 31)
    (az : Tree Γ t.slots f t.reg α z 3) (aa : Tree Γ t.slots f t.reg β a 3)
    (ab : Tree Γ t.slots f t.reg γ b 3)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (addr : Address Γ j i z a b h r w)
    (m : Mod Γ M i s u B) (il : Pf Γ (.mem i l) 0) (div : Strong.Pf Γ (Div B v) d) :
    Fits Γ (t.view f (MatrixEval.Table.row j α β γ)) (max d (2^230 + 2^226) + 2^224) :=
  writeWide A lim rl rc rm nl nM nc nL cl sc tag
    (az.raise (by decide)) (aa.raise (by decide)) (ab.raise (by decide)) fz fa fb addr m il div

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

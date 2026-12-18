import Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticScan
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticCan
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeGuard
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableWrite

/-! # Reading and writing the numerical evaluation table

The address is a genuine arithmetic expression. At a bounded quantifier
its first field contains the full source comparison. Check the same
expression both in the length test and under the fresh quotient slot.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Row.MP (sat satMap)
open HistoryAgreement (background)

variable {G : HF.Formula 1} {σ : Fin 6 → Fin n}
  {ν z p u o τ S H W : Fin n}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.Rejection
open Row.Rejection.Probe.Logic.Special
open Row.MP.Witness.Reach.Pure (Mod Div divSizeSmall divRename)
open Counter (Known addressExpr divisor payload)
open private Counter.knownTree Counter.amount
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open Calc (avoids)
open GraphKit (depth_and)
open Strong (extra)
variable {B₀ : SortContext sig} {k : Nat} {t : Stage B₀ m} {f : Fin m → Fin n}
   {α β γ : E} {good : HF.Formula 1}

private theorem divisorKnown (rm : Flag.Register t f 4 M) (md : Mod Γ M i s u B)
    (ix : Tree Γ t.slots f t.reg α i 20) :
    Known Γ t.slots f t.reg (divisor α) B (2^233) := by
  have a : Pf Γ (successor i s) 24 := md.first.enlarge (by decide) (by decide)
  have b := md.product.enlarge (show AddSeed.K ≤ Strong.K by decide) (show 0 ≤ 24 by decide)
  have c : Pf Γ (successor u B) 24 := md.last.enlarge (by decide) (by decide)
  intro _ _ _ ext
  exact Known.pad (e:=2^233) (Known.next
    (Known.mul (Known.reg rm) (Known.next (Counter.knownTree ix) a) b) c)
    (by unfold Counter.amount;decide) ext

private theorem divisorAt (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (md : Mod Γ M i s u B)
    (rc : Flag.Register t f 3 c) (rm : Flag.Register t f 4 M)
    (ix : Tree Γ t.slots f t.reg α i 20) (fresh : avoids 11 α)
    (src : Pf Γ (t.view f (.ex 11 (payload (divisor α)))) 24)
    (sm : depth (t.view f (.ex 11 (payload (divisor α)))) ≤ 2^245) :
    Pf Γ (Div B v) (2^233+2^231+200) := by
  refine Counter.openAccount (d:=2^233+2^231) src sm ((divSizeSmall ..).trans (by decide)) ?_
  intro m' Δ g e q nq h size
  rw [divRename]
  let f' : Fin (m+1) → Fin m' := Fin.cases q (g ∘ f)
  have a : Flag.Register (t.push 11) f' 11 q := ⟨.here,rfl,rfl⟩
  have mod : Known Δ (t.push 11).slots f' (t.push 11).reg (divisor α) (g B) (2^233) :=
    divisorKnown (t:=t.push 11) (f:=f') ((rm.map g).push q (by decide))
      (md.map e) ((ix.map e).install q fresh)
  exact Known.divide (st:=t.push 11) (f:=f') (d:=2^233) (A.map e) (md.map e) nq
    (DecoderArithmetic.Values.succMap e sc) ((rc.map g).push q (by decide)) a mod h size

/-- Obtain membership in W even when the length test was discharged
    against a compound expression rather than a bare register. -/
theorem readMember (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (laws : Pf Γ (TableInduction.rows member (fun _ => W) l M v) 0)
    (nl : AddSeed.Pf Γ (number l) 0)
    (rl : Flag.Register t f 2 l) (rc : Flag.Register t f 3 c) (rm : Flag.Register t f 4 M)
    (az : Tree Γ t.slots f t.reg α z 17)
    (aa : Tree Γ t.slots f t.reg β a 17) (ab : Tree Γ t.slots f t.reg γ b 17)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ) (tag : k ≤ 31)
    (addr : Address Γ k i z a b h r w) (md : Mod Γ M i s u B)
    (src : Pf Γ (t.view f (MatrixEval.Table.row k α β γ)) 0)
    (sm : depth (t.view f (MatrixEval.Table.row k α β γ)) ≤ 2^245) : Pf Γ (.mem i W) (2^235) := by
  refine pad (Counter.withAddress (t:=t) (d:=2^234+2^232) A tag az aa ab addr ?_) (by decide)
  intro Δ e ix
  let idx := addressExpr k α β γ
  let low := t.view f (.lt idx (.var 2))
  let check := t.view f (.ex 11 (payload (divisor idx)))
  have q := carry e src
  rw [renameId] at q
  change Pf Δ (andF low check) 0 at q
  change depth (andF low check) ≤ 2^245 at sm
  have cost : price (andF low check) ≤ Strong.K := by unfold price Strong.K;omega
  rw [depth_and] at sm
  have fresh : avoids 11 idx := ⟨trivial,fz,fa,fb⟩
  have lit := divisorAt (A.map e) (DecoderArithmetic.Values.succMap e sc) (md.map e)
    rc rm ix fresh (q.right cost) (by change depth check ≤ 2^245;omega)
  have j := Force.addContext Δ low
  have le : Pf (low::Δ) (.mem i l) (2^233) :=
    Tree.readWideAt (t:=t) (f:=f) (k:=0) (A.map (Force.comp e j)) (ix.map j)
      (.reg rl (AddSeed.pad (DecoderArithmetic.Values.num (Force.comp e j) nl) (by decide)))
      (get List.mem_cons_self) (by change depth low ≤ 2^245; omega) (by decide) (by decide)
  let H := HF.Formula.mem i l
  have ad := Force.addContext Δ H
  have tr : Force.extend id Γ (H::Δ) := Force.comp e ad
  have saved := carry tr laws
  rw [renameId] at saved
  have proof := TableInduction.read (of_decide_eq_true rfl) saved (md.map tr)
    (AddSeed.get List.mem_cons_self)
  have small : depth member ≤ 1000 := of_decide_eq_true rfl
  have size := TableInduction.equationSize (σ:=fun _ => W) small v i B
  have u : Pf (H::Δ) (.mem i W) (2^233+2^231+201) :=
    ap (proof.left (Strong.fit (size.trans (by decide)))) (extra H lit)
  exact pad (u.inlineProof (le.inlineProof (q.left cost))) (by decide)

theorem Bounded.writeMember (bound : Bounded Γ good W l)
    (A : Base Γ) (lim : t.Limit f L)
    (laws : Pf Γ (TableInduction.rows member (fun _ => W) l M v) 0)
    (rl : Flag.Register t f 2 l) (rc : Flag.Register t f 3 c) (rm : Flag.Register t f 4 M)
    (nm : AddSeed.Pf Γ (number M) 0)
    (nc : AddSeed.Pf Γ (number c) 0) (nL : AddSeed.Pf Γ (number L) 0)
    (cl : AddSeed.Pf Γ (.mem c L) 0) (sc : AddSeed.Pf Γ (successor v c) 0)
    (az : Tree Γ t.slots f t.reg α z 16)
    (aa : Tree Γ t.slots f t.reg β a 16) (ab : Tree Γ t.slots f t.reg γ b 16)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ) (tag : k ≤ 31)
    (addr : Address Γ k i z a b h r w) (md : Mod Γ M i s u B)
    (hit : Pf Γ (.mem i W) 0) : Fits Γ (t.view f (MatrixEval.Table.row k α β γ)) (2^231) := by
  intro size
  let H := HF.Formula.mem i l
  have e := Force.addContext Γ H
  have low : AddSeed.Pf (H::Γ) H 0 := AddSeed.get List.mem_cons_self
  have proof := TableInduction.read (of_decide_eq_true rfl) (extra H laws) (md.map e) low
  have small : depth member ≤ 1000 := of_decide_eq_true rfl
  have cost := TableInduction.equationSize (σ:=fun _ => W) small v i B
  have div := ap (proof.right (Strong.fit (cost.trans (by decide)))) (extra H hit)
  have out := Counter.writeWide (A.map e) lim rl rc rm
    (AddSeed.pad (AddSeed.extra H bound.nl) (by decide))
    (AddSeed.pad (AddSeed.extra H nm) (by decide))
    (AddSeed.pad (AddSeed.extra H nc) (by decide))
    (AddSeed.pad (AddSeed.extra H nL) (by decide))
    (AddSeed.extra H cl) (AddSeed.extra H sc) tag
    (az.map e) (aa.map e) (ab.map e) fz fa fb (addr.map e) (md.map e) low div size
  exact pad (out.inlineProof (bound.low md.ni hit)) (by decide)
end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end

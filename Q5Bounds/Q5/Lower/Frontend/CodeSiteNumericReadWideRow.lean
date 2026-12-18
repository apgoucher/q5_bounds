import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReadWide
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonAllocate
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputDivision
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOpenRow
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableWrite

/-! # Reading a row with a compound address in a numerical scan

Use the same tree both to check the length guard and to read the
divisor inside the fresh quotient slot. The bounded product then
returns the predicate registered at this address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and)
open MatrixEval (E)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage)
open Row.Rejection.Probe.Calc (Tree avoids)
open Strong (Pf pad carry get extra)
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.Rejection
open Row.Rejection.Probe.Logic.Special
open Row.MP.Witness.Reach.Pure (Mod Div divSizeSmall divRename)
open Counter (Known addressExpr divisor payload)
open private Counter.knownTree Counter.amount
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m k : Nat} {Γ : List (HF.Formula n)} {P : HF.Formula 5} {σ : Fin 4 → Fin n}
  {R l M c v i s u B z a b h r w : Fin n}
  {B₀ : SortContext sig} {t : Stage B₀ m} {f : Fin m → Fin n} {α β γ : E}

private theorem wideDivisorKnown (rm : Flag.Register t f 4 M) (md : Mod Γ M i s u B)
    (ix : Tree Γ t.slots f t.reg α i 320) :
    Known Γ t.slots f t.reg (divisor α) B (2^237) := by
  have a : Pf Γ (successor i s) 24 := md.first.enlarge (by decide) (by decide)
  have b := md.product.enlarge (show AddSeed.K ≤ Strong.K by decide) (show 0 ≤ 24 by decide)
  have c : Pf Γ (successor u B) 24 := md.last.enlarge (by decide) (by decide)
  intro _ _ _ ext
  exact Known.pad (e:=2^237) (Known.next
    (Known.mul (Known.reg rm) (Known.next (Counter.knownTree ix) a) b) c)
    (by unfold Counter.amount;decide) ext

private theorem wideDivisorAt (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (md : Mod Γ M i s u B)
    (rc : Flag.Register t f 3 c) (rm : Flag.Register t f 4 M)
    (ix : Tree Γ t.slots f t.reg α i 320) (fresh : avoids 11 α)
    (src : Pf Γ (t.view f (.ex 11 (payload (divisor α)))) 24)
    (sm : depth (t.view f (.ex 11 (payload (divisor α)))) ≤ 2^245) :
    Pf Γ (Div B v) (2^237+2^231+200) := by
  refine Counter.openAccount (d:=2^237+2^231) src sm ((divSizeSmall ..).trans (by decide)) ?_
  intro m' Δ g e q nq h size
  rw [divRename]
  let f' : Fin (m+1) → Fin m' := Fin.cases q (g ∘ f)
  have a : Flag.Register (t.push 11) f' 11 q := ⟨.here,rfl,rfl⟩
  have mod : Known Δ (t.push 11).slots f' (t.push 11).reg (divisor α) (g B) (2^237) :=
    wideDivisorKnown (t:=t.push 11) (f:=f') ((rm.map g).push q (by decide))
      (md.map e) ((ix.map e).install q fresh)
  exact Known.divide (st:=t.push 11) (f:=f') (d:=2^237) (A.map e) (md.map e) nq
    (DecoderArithmetic.Values.succMap e sc) ((rc.map g).push q (by decide)) a mod h size

theorem Sheet.readRow320 (sheet : Sheet Γ P σ R l M c v) (A : Base Γ)
    (rl : Flag.Register t f 2 l) (rc : Flag.Register t f 3 c) (rm : Flag.Register t f 4 M)
    (az : Tree Γ t.slots f t.reg α z 317)
    (aa : Tree Γ t.slots f t.reg β a 317) (ab : Tree Γ t.slots f t.reg γ b 317)
    (fz : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ) (tag : k ≤ 31)
    (addr : Address Γ k i z a b h r w) (md : Mod Γ M i s u B)
    (src : Pf Γ (t.view f (MatrixEval.Table.row k α β γ)) 0)
    (sm : depth (t.view f (MatrixEval.Table.row k α β γ)) ≤ 2^245) : Pf Γ (Strong.test P σ i) (2^239) := by
  refine pad (Counter.withAddress (t:=t) (d:=2^238+2^232) A tag az aa ab addr ?_) (by decide)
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
  have lit := wideDivisorAt (A.map e) (DecoderArithmetic.Values.succMap e sheet.step) (md.map e)
    rc rm ix fresh (q.right cost) (by change depth check ≤ 2^245;omega)
  have j := Force.addContext Δ low
  have le : Pf (low::Δ) (.mem i l) (2^237) :=
    Tree.readLt320 (t:=t) (f:=f) (k:=0) (A.map (Force.comp e j)) (ix.map j)
      (.reg rl (AddSeed.pad (DecoderArithmetic.Values.num (Force.comp e j) sheet.nl) (by decide)))
      (get List.mem_cons_self) (by change depth low ≤ 2^245; omega) (by decide) (by decide)
  let H := HF.Formula.mem i l
  have ad := Force.addContext Δ H
  have tr : Force.extend id Γ (H::Δ) := Force.comp e ad
  have u := (sheet.map tr).packed.read (md.map tr) (AddSeed.get List.mem_cons_self) (extra H lit)
  exact pad (u.inlineProof (le.inlineProof (q.left cost))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end

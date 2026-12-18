import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReadWideRow
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProof

/-! # Recovering the existential address from a positive row

The row is checked in an extension where the tag, address and modulus
are actual numbers. Only the address escapes, existentially quantified
in the original table's entry formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Probe.Logic.Special
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open DecoderArithmetic.Values (num)
open Root.Proof (entryF entryMap entrySize entered)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {W R l M v c a b x : Fin n} {α β γ : E} {p : P}

theorem Sheet.readEntry320 (table : Sheet Γ Root.member (fun _ => W) R l M c v)
    (A : Base Γ) (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (hk : k ≤ 1) (tx : Tree Γ t.slots f t.reg α x 317)
    (ta : Tree Γ t.slots f t.reg β a 317) (tb : Tree Γ t.slots f t.reg γ b 317)
    (fx : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (src : Pf Γ (t.view f (MatrixEval.Table.row k α β γ)) 0)
    (size : depth (t.view f (MatrixEval.Table.row k α β γ)) ≤ 2^245) :
    Pf Γ (entryF k W x a b) (2^239+24000) := by
  let N := (entryF k W x a b).imp .bot
  let e := Force.addContext Γ N
  have no : Pf (N::Γ) N 0 := get List.mem_cons_self
  have bad : Pf (N::Γ) .bot (2^239+22000) := by
    refine pad (Counter.chooseLabel (Q:=.bot) (j:=k) (d:=2^239+16000)
      (A.map e) (by omega) (of_decide_eq_true rfl) ?_) (by omega)
    intro m₁ Δ₁ g₁ j₁ h nh tag
    let j := Force.comp e j₁
    refine pad (Counter.locate (k:=k) (d:=2^239+100) (A.map j)
      (AddSeed.pad (num j table.nm) (by decide)) (AddSeed.pad nh (by decide))
      (AddSeed.pad tag (by decide)) (num j tx.numeric) (num j ta.numeric) (num j tb.numeric) ?_)
      (by omega)
    intro o Θ r j₂ i u y s q t' addr md
    let all := Force.comp j j₂
    have source := carry all src
    rw [Stage.view,Line.rename_comp] at source
    have hit : Pf Θ (.mem i (r (g₁ W))) (2^239) :=
      (table.map all).readRow320 (t:=t) (A.map all)
        (rl.map _) (rc.map _) (rm.map _) (tx.map all) (ta.map all) (tb.map all)
        fx fa fb (by omega : k ≤ 31) addr md source
        (by rw [Stage.view,depth_rename] at size ⊢;exact size)
    have h := carry (Force.comp j₁ j₂) no
    unfold N at h
    rw [rename,entryMap,rename] at h
    exact pad (ap h (entered hk addr hit)) (by omega)
  have small := entrySize hk W x a b
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [N,price,K,depth]
  omega

theorem Sheet.requireEntry320 (table : Sheet Γ Root.member (fun _ => W) R l M c v)
    (A : Base Γ) (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (hk : k ≤ 1) (tx : Tree Γ t.slots f t.reg α x 317)
    (ta : Tree Γ t.slots f t.reg β a 317) (tb : Tree Γ t.slots f t.reg γ b 317)
    (fx : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Pf Θ (entryF k W x a b) 0 → Fits Θ (t.view f p) d) :
    Fits Γ (t.view f (.imp (MatrixEval.Table.row k α β γ) p)) (max d (2^239+24000)+6) := by
  let H := t.view f (MatrixEval.Table.row k α β γ)
  let D := entryF k W x a b
  change Fits Γ (H.imp (t.view f p)) _
  intro size
  have hs := size
  rw [depth] at hs
  let e := Force.addContext Γ H
  have z := (table.map e).readEntry320 (t:=t) (f:=f) (A.map e) rl rc rm hk
    (tx.map e) (ta.map e) (tb.map e) fx fa fb (get List.mem_cons_self)
    (by change depth H ≤ _;omega)
  have hd : depth D ≤ 190 := entrySize hk W x a b
  have act := (go (Force.addContext Γ D) (get List.mem_cons_self)).imp
    (by rw [depth];omega)
  exact (ap (extra H act) z).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end

import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProof

/-! # Reading an arbitrary term or formula row of an evaluation

A bounded divisibility test implies membership of its address in the
chosen set. Introduce the address existential before returning to the
semantic rule, so the implication uses only the original fields.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

theorem Frame.read (B : Frame Γ good W L l M v c t f) (hk : k ≤ 1)
    (tx : Tree Γ t.slots f t.reg α x 17)
    (ta : Tree Γ t.slots f t.reg β a 17)
    (tb : Tree Γ t.slots f t.reg γ b 17)
    (fx : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (src : Pf Γ (t.view f (MatrixEval.Table.row k α β γ)) 0)
    (size : depth (t.view f (MatrixEval.Table.row k α β γ)) ≤ 2^245) :
    Pf Γ (entryF k W x a b) (2^236) := by
  let N := (entryF k W x a b).imp .bot
  let e := Force.addContext Γ N
  have no : Pf (N::Γ) N 0 := get List.mem_cons_self
  have bad : Pf (N::Γ) .bot (2^235+100000) := by
    refine pad (Counter.chooseLabel (Q:=.bot) (j:=k) (d:=2^235+16000)
      (B.base.map e) (by omega) (of_decide_eq_true rfl) ?_) (by omega)
    intro m₁ Δ₁ g₁ j₁ h nh tag
    let j := Force.comp e j₁
    refine pad (Counter.locate (k:=k) (d:=2^235+100) (B.base.map j)
      (AddSeed.pad (num j B.nm) (by decide)) (AddSeed.pad nh (by decide))
      (AddSeed.pad tag (by decide)) (num j tx.numeric) (num j ta.numeric) (num j tb.numeric) ?_)
      (by omega)
    intro o Θ r j₂ i u y s p q addr md
    let all := Force.comp j j₂
    have D := B.map all
    have source := carry all src
    rw [Stage.view,Line.rename_comp] at source
    have hit := readMember (t:=t) D.base D.step D.laws D.ready.nl D.rl D.rc D.rm
      (tx.map all) (ta.map all) (tb.map all) fx fa fb (by omega : k ≤ 31)
      addr md source (by rw [Stage.view,depth_rename] at size ⊢;exact size)
    have h := carry (Force.comp j₁ j₂) no
    unfold N at h
    rw [rename,entryMap,rename] at h
    exact pad (ap h (entered hk addr hit)) (by omega)
  have small := entrySize hk W x a b
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [N,price,K,depth]
  omega

theorem Frame.require (B : Frame Γ good W L l M v c t f) (hk : k ≤ 1)
    (tx : Tree Γ t.slots f t.reg α x 17)
    (ta : Tree Γ t.slots f t.reg β a 17)
    (tb : Tree Γ t.slots f t.reg γ b 17)
    (fx : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Pf Θ (entryF k W x a b) 0 → Fits Θ (t.view f p) d) :
    Fits Γ (t.view f (.imp (MatrixEval.Table.row k α β γ) p)) (max d (2^236)+6) := by
  let H := t.view f (MatrixEval.Table.row k α β γ)
  let D := entryF k W x a b
  change Fits Γ (H.imp (t.view f p)) _
  intro size
  have hs := size
  rw [depth] at hs
  let e := Force.addContext Γ H
  have z := (B.map e).read hk (tx.map e) (ta.map e) (tb.map e) fx fa fb
    (get List.mem_cons_self) (by change depth H ≤ _;omega)
  have hd : depth D ≤ 190 := entrySize hk W x a b
  have act := (go (Force.addContext Γ D) (get List.mem_cons_self)).imp
    (by rw [depth];omega)
  exact (ap (extra H act) z).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end

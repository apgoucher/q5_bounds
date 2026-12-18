import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProof

/-! # Writing a child of an evaluated expression -/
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

open Row.Unary.Alignment (takeBoth)
open Probe.Logic.Special.Alignment (withAddress)
open Row.MP.Witness.Reach.Grow (outputGuard)

theorem withEntry {Q : HF.Formula n} (hk : k ≤ 1) (p : Pf Γ (entryF k W x a b) e)
    (sz : depth Q ≤ 2000)
    (go : ∀ {o : Nat} {Δ : List (HF.Formula o)} {g : Fin n → Fin o},
      Force.extend g Γ Δ → ∀ i h r w,
      AddSeed.Pf Δ (number i) 0 → Pf Δ (.mem i (g W)) 0 →
      Address Δ k i (g x) (g a) (g b) h r w → Pf Δ (rename g Q) d) :
    Pf Γ Q (e+d+3000) := by
  refine pad (takeBoth (Q:=Q) (d:=24+(2048+d)+200) p ((entrySize hk ..).trans (by decide)) sz ?_)
    (by omega)
  intro Θ j hit ix
  refine withAddress (d:=24+(2048+d)) ix hk (by rw [depth_rename];exact sz) ?_
  intro m Δ g i h r w addr
  rw [Line.rename_comp]
  let H := number (g 0)
  let P := pairF h r (g 0)
  let u := Force.addContext Δ P
  let q := Force.addContext (P::Δ) H
  have n := outputGuard (x:=h) (y:=r) (z:=g 0) (Γ:=P::Δ) (AddSeed.get List.mem_cons_self)
  have a := go (Force.comp (Force.comp j i) (Force.comp u q))
    (g 0) h r w (AddSeed.get List.mem_cons_self)
    (extra H (extra P (carry i hit))) (addr.map (Force.comp u q))
  exact (a.inlineProof (n.enlarge (by decide) le_rfl)).inlineProof addr.outer

theorem Frame.write (B : Frame Γ good W L l M v c t f) (hk : k ≤ 1)
    (tx : Tree Γ t.slots f t.reg α x 16)
    (ta : Tree Γ t.slots f t.reg β a 16)
    (tb : Tree Γ t.slots f t.reg γ b 16)
    (fx : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (src : Pf Γ (entryF k W x a b) d) :
    Fits Γ (t.view f (MatrixEval.Table.row k α β γ)) (d+2^232) := by
  intro size
  let P := t.view f (MatrixEval.Table.row k α β γ)
  let N := P.imp .bot
  let e := Force.addContext Γ N
  have no : Pf (N::Γ) N 0 := get List.mem_cons_self
  have bad : Pf (N::Γ) .bot (d+2^231+9000) := by
    refine pad (withEntry (Q:=.bot) (d:=2^231+2+5300) hk
      (extra N src) (of_decide_eq_true rfl) ?_) (by omega)
    intro o Δ g j i h r w ni hit addr
    let i₀ := Force.comp e j
    refine Counter.factorAt (d:=2^231+2) (B.base.map i₀) (num i₀ (AddSeed.pad B.nm (by decide))) ni ?_
    intro u Θ g' j' s y z md
    let h' := Force.comp i₀ j'
    let H := B.map h'
    have q := H.ready.writeMember H.base H.lim H.laws H.rl H.rc H.rm H.nm H.nc H.nL H.lc H.step
      (tx.map h') (ta.map h') (tb.map h') fx fa fb (by omega : k ≤ 31)
      (addr.map j') md (carry j' hit)
    have r := carry (Force.comp j j') no
    unfold N P at r
    rw [rename,Stage.view,Line.rename_comp,rename] at r
    exact pad (ap r (q (by rw [Stage.view,depth_rename] at size ⊢;exact size))) (by omega)
  apply bad.impI.classical.enlarge _ (by omega)
  change depth P ≤ _ at size
  simp only [N,price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end

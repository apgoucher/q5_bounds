import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarWrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableSum

/-! # One source guard controls all three output coordinates -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Stage
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction DecoderArithmetic
open Strong (Pf K pad carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Probe.Logic.Special
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open DecoderArithmetic.Values (num)

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {W R l M v c L a b x : Fin n} {α β γ : E} {p q : P}

theorem guard320 (A : Base Γ)
    (tr : Tree Γ t.slots f t.reg (.var 14) R 312)
    (tx : Tree Γ t.slots f t.reg α x 312)
    (ta : Tree Γ t.slots f t.reg β a 312)
    (tb : Tree Γ t.slots f t.reg γ b 312)
    (go : ∀ {m' : Nat} {Δ : List (HF.Formula m')} {g : Fin n → Fin m'}, Force.extend g Γ Δ →
      Pf Δ (.mem (g x) (g R)) (2^225) → Pf Δ (.mem (g a) (g R)) (2^225) →
      Pf Δ (.mem (g b) (g R)) (2^225) → Fits Δ (t.view (g ∘ f) q) d) :
    Fits Γ (t.view f (.imp (.lt (MatrixEval.Table.plus (MatrixEval.Table.plus α β) γ)
      (.var 14)) q)) (max d (2^237)+50000) := by
  intro size
  let expr := MatrixEval.Table.plus (MatrixEval.Table.plus α β) γ
  let P := t.view f (.lt expr (.var 14))
  let Q := t.view f q
  let N := Q.imp .bot
  change depth (P.imp Q) ≤ 2^245 at size
  rw [depth] at size
  let cost := max d (2^237)
  suffices bad : Pf (N::P::Γ) .bot (cost+24000) by
    have src : Pf (P::Γ) Q (cost+24100) := by
      refine bad.impI.classical.enlarge ?_ (by omega)
      simp only [price,N,Strong.K,depth]
      omega
    change Pf Γ (P.imp Q) _
    refine src.impI.enlarge ?_ (by unfold cost; omega)
    simp only [price,Strong.K,depth]
    omega
  have s := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) N)
  refine pad (Counter.add (d:=cost+20500) (A.map s)
    (num s tx.numeric) (num s ta.numeric) ?_) (by omega)
  intro Δ i np first
  have u := Force.comp s i
  refine pad (Counter.add (d:=cost+17101) (A.map u) (AddSeed.pad np (by decide))
    (num u tb.numeric) ?_) (by omega)
  intro Θ k ny last
  have twice := Force.comp i k
  have ext := Force.comp u k
  have test := carry twice (get (Γ:=N::P::Γ) (p:=P) (d:=0) (.tail _ List.mem_cons_self))
  have no := carry twice (get (Γ:=N::P::Γ) (p:=N) (d:=0) List.mem_cons_self)
  unfold N Q at no
  unfold P at test
  rw [Stage.view,Line.rename_comp] at test
  rw [rename,rename,Stage.view,Line.rename_comp] at no
  have fst := AddSeed.pad (Unpair.plusMap k first) (show 0 ≤ 48 by decide)
  have snd := AddSeed.pad last (show 0 ≤ 48 by decide)
  have mid := Tree.add (AddSeed.pad (num k np) (by decide)) fst (tx.map ext) (ta.map ext)
  have total := Tree.add (AddSeed.pad ny (by decide)) snd mid ((tb.map ext).raise (by decide : 312 ≤ 313))
  have less := Tree.readLt320 (t:=t) (A.map ext) total (tr.map ext) test
    (by have aux : depth (t.view f (.lt expr (.var 14))) ≤ 2^245 := by change depth P ≤ 2^245;omega
        rw [Stage.view,depth_rename] at aux ⊢; exact aux) (by decide) (by decide)
  let H := HF.Formula.mem (0 : Fin (n+2)) R.succ.succ
  have bump := Force.addContext Θ H
  have full := Force.comp ext bump
  obtain ⟨sx,sa,sb⟩ := Counter.separateSum (A.map full)
    (num full tx.numeric) (num full ta.numeric) (AddSeed.pad (num (Force.comp k bump) np) (by decide))
    (num full tb.numeric) (AddSeed.pad (num bump ny) (by decide)) (num full tr.numeric)
    (AddSeed.extra H fst) (AddSeed.extra H snd) (AddSeed.get List.mem_cons_self)
  have w := go full (sx.enlarge (by decide) le_rfl) (sa.enlarge (by decide) le_rfl)
    (sb.enlarge (by decide) le_rfl)
  have answer := w (by
    have aux : depth (t.view f q) ≤ 2^245 := by change depth Q ≤ 2^245; omega
    rw [Stage.view,depth_rename] at aux ⊢; exact aux)
  exact (less.cut (ap (extra H no) answer)).enlarge (of_decide_eq_true rfl) (by unfold cost;omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Stage
end

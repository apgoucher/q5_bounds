import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarExecute

/-! # Supply the four register slots and run the complete syntax scan -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index.Grammar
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
variable {n m d e k : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {W R l M v c L a b x : Fin n} {α β γ : E} {p q : P}
variable {o : Nat} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}
    {η : Nat → Fin n}

open Trail (Small start)
variable {S : Fin n}

private theorem fourSlots (h : Closed Γ W) (A : Base Γ)
    (sheet : Sheet Γ Root.member (fun _ => W) R l M c v)
    (win : Window Γ L R l M c) (lim : t.Limit f L) (radius : Register t f 14 R)
    (len : Register t f 2 l) (val : Register t f 3 c) (factor : Register t f 4 M)
    (j z x y : Fin n) (hj : Small Γ L j 0) (hz : Small Γ L z 0)
    (hx : Small Γ L x 0) (hy : Small Γ L y 0) :
    Fits Γ (((t.two 15 16).two 17 18).view (Stage.args4 f j z x y) body.render) (2^240) := by
  let r : Nat → Fin n := fun i => if i = 15 then j else if i = 16 then z else if i = 17 then x else y
  have p : Regs Γ ((t.two 15 16).two 17 18) (Stage.args4 f j z x y) r 18 := by
    intro i lo hi
    rcases (show i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨⟨.there (.there (.there .here)),rfl,rfl⟩,hj.num.arithmetic⟩
    · exact ⟨⟨.there (.there .here),rfl,rfl⟩,hz.num.arithmetic⟩
    · exact ⟨⟨.there .here,rfl,rfl⟩,hx.num.arithmetic⟩
    · exact ⟨⟨.here,rfl,rfl⟩,hy.num.arithmetic⟩
  have frame : Frame Γ W ((t.two 15 16).two 17 18) (Stage.args4 f j z x y) r L R l M c v :=
    ⟨A,sheet,win,p,((((lim.push j 15).push z 16).push x 17).push y 18),
      ((((radius.push j (by decide)).push z (by decide)).push x (by decide)).push y (by decide)),
      ((((len.push j (by decide)).push z (by decide)).push x (by decide)).push y (by decide)),
      ((((val.push j (by decide)).push z (by decide)).push x (by decide)).push y (by decide)),
      ((((factor.push j (by decide)).push z (by decide)).push x (by decide)).push y (by decide))⟩
  refine (execute frame bodyOk.1 ?_).pad (by have := bodyOk.2;omega)
  intro o Δ g i
  exact h i (g ∘ r) (fun k low high => (p.map i k low high).2)

theorem checked (A : Base Γ) (h : Closed Γ S) (X x r w : Fin n) :
    Index.Grammar Γ Root.member (fun _ => S) X x r w := by
  intro o Δ g i R l M c v L sheet win
  let f := index (g X) (g x) (g r) (g w) L R l c M
  have lim : tested.Limit f L :=
    ((((((start L (g w) (g X)).push (g x) 9).push (g r) 10).push R 14).push l 2).push c 3).push M 4
  have rr : Register tested f 14 R := ⟨.there (.there (.there .here)),rfl,rfl⟩
  have rl : Register tested f 2 l := ⟨.there (.there .here),rfl,rfl⟩
  have rc : Register tested f 3 c := ⟨.there .here,rfl,rfl⟩
  have rm : Register tested f 4 M := ⟨.here,rfl,rfl⟩
  rw [renderBody]
  refine Fits.pad (Stage.twice (i:=15) (j:=16) (d:=2^240+16) lim ?_) (by decide)
  intro m Θ k a j z hj hz
  refine Stage.twice (i:=17) (j:=18) (d:=2^240) (t:=tested.two 15 16)
    (f:=Stage.args2 (k ∘ f) j z) (((lim.map k).push j 15).push z 16) ?_
  intro o' Φ b u xx yy hx hy
  rw [Stage.args2Map]
  let E := Force.comp a u
  have t := Force.comp i E
  have old : Closed Φ (b (k (g S))) := fun e => h (Force.comp t e)
  exact fourSlots old (A.map t) (sheet.map E) (win.map E) (lim.map (b ∘ k))
    (rr.map _) (rl.map _) (rc.map _) (rm.map _) (b j) (b z) xx yy
    (hj.map u) (hz.map u) hx hy

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index.Grammar
end

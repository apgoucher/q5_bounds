import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagParse
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagLow
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagPremise

/-! # Reading the length test of a flag in both directions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open Strong (Pf pad carry extra get)
open Probe.Calc (Tree)
open Item1SchemaChallenge (sig)
open YesMetaZFC.Logic FirstOrder
open SetArithmetic (rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private DecoderArithmetic.Path.boundMap from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

variable {n m : Nat} {Γ : List (HF.Formula n)}
    {B : SortContext sig} {s : Trail.Stage B m} {f : Fin m → Fin n} {k : Nat}
    {a l o i j p t z : Fin n}

private theorem lowSize (r : Trail.Prepared s) (f : Fin m → Fin n) (k : Nat) :
    depth (s.view f (low k)) ≤ 2^50 :=
  (r.bound f (low k)).trans (of_decide_eq_true rfl)

theorem writeLow (A : Base Γ) (r : Trail.Prepared s)
    (u : Register s f k a) (v : Register s f 2 l)
    (b : IndexRows Γ a l o i j p t z) : Pf Γ (s.view f (low k)) (2^230) := by
  have g : Tree Γ s.slots f s.reg (.var 2) l 0 := .reg v b.nl.arithmetic
  exact Tree.checkLess (t:=s) A (b.tree u) g b.lt.arithmetic (by decide) (by decide)
    ((lowSize r f k).trans (by decide))

theorem indexCompare (A : Base Γ) (r : Trail.Prepared s)
    (u : Register s f k a) (v : Register s f 2 l)
    (na : Pf Γ (number a) 512) (nl : Pf Γ (number l) 512) :
    Comparison Γ (DecoderArithmetic.Path.bound a l) (s.view f (low k)) := by
  constructor
  · intro bound
    refine pad (openIndex (Q:=s.view f (low k)) (h:=2^230) A na nl bound
      (lowSize r f k) ?_) (by decide)
    intro m Δ g j o i j' p t z rows
    rw [Trail.Stage.view,Line.rename_comp]
    exact writeLow (A.map j) r (u.map g) (v.map g) rows
  · intro h
    let P := (DecoderArithmetic.Path.bound a l).imp .bot
    have g := Force.addContext Γ P
    have no : Pf (P::Γ) P 0 := get List.mem_cons_self
    have bad : Pf (P::Γ) .bot (2^232+401+2^228) := by
      refine openLow (d:=2^232+401) (A.map g) r v (extra P h) ?_
      intro m Δ α j x _ lt t st
      refine parseIndex (d:=401) (A.map (Force.comp g j)) s.slots (α ∘ f) s.reg
        (k:=k) (a:=α a) (z:=x) (u.map α) t st ?_
      intro m' Θ β y o i j' p w eo ei ej first middle last
      have L : Pf Θ (.mem (β x) (β (α l))) 0 :=
        (DecoderArithmetic.Values.carry y lt).enlarge (by decide) le_rfl
      have c := closePairs (A.map (Force.comp g (Force.comp j y))) eo ei ej first middle last L
      have neg := carry (Force.comp j y) no
      unfold P at neg
      rw [rename,DecoderArithmetic.Path.boundMap,rename] at neg
      exact Strong.ap neg c
    apply bad.impI.classical.enlarge _ (by decide)
    have sm := MP.Witness.Reach.Grow.small a l
    simp only [P,price,depth,Strong.K]
    omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end

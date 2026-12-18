import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialRead

/-! # Setting the current bit by multiplication -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

private theorem sameSucc (A : Base Γ)
    (e : Pf Γ (.eq i r) 0) (x : Pf Γ (successor i s) 0) (y : Pf Γ (successor r a) 0) :
    Pf Γ (.eq a s) 1440 := by
  have E := A.facts.data.basis.env
  have m := Unpair.shiftSucc E (pad e (by decide)) (pad x (by decide))
  let S := successor r s
  exact (AddAdvance.sameSucc (b:=s) (E.push S) (extra S (pad y (by decide)))
    (get List.mem_cons_self)).inlineProof m

theorem sameFactor (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M r a u B)
    (eq : Pf Γ (.eq i r) 0) : Pf Γ (.eq B D) 30000 := by
  have E := A.facts.data.basis.env
  have t := sameSucc A eq m.first b.first
  have p := rewriteMul A (pad (E.refl M) (by decide)) (pad t (by decide))
    (pad (E.refl u) (by decide)) (pad b.product (by decide))
  let P := prodF M s u
  let e := Force.addContext Γ P
  have h := (Unpair.LeftProof.sameMul (u:=z) (v:=u) (x:=M) (y:=s)
    (A.map e).facts.data (A.map e).facts.compare
    (extra P (pad m.product (by decide))) (get List.mem_cons_self)).inlineProof p
  let Q := HF.Formula.eq z u
  have y := sameSucc (i:=z) (r:=u) (A.map (Force.addContext Γ Q)) (get List.mem_cons_self)
    (extra Q m.last) (extra Q b.last)
  exact pad (y.inlineProof h) (by decide)

theorem Bit.set (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M r a u B)
    (eq : Pf Γ (.eq i r) 0) (rh : Pf Γ (.mem r H) 0)
    (nv : Pf Γ (number v) 512) (p : Pf Γ (prodF B v w) 0) :
    Pf Γ (Bit D H i a w) 40000 := by
  have E := A.facts.data.basis.env
  have g := sameFactor A m b eq
  let T := HF.Formula.eq B D
  have y := rewriteMul (A.map (Force.addContext Γ T)) (get (p:=T) List.mem_cons_self)
    (extra T (pad (E.refl v) (by decide))) (extra T (pad (E.refl w) (by decide)))
    (extra T (pad p (by decide)))
  have t := divIntro nv (y.inlineProof g)
  have ij := ap (E.mem (E.symm eq) (E.refl a)) (AddAdvance.selfMember E (pad b.first (by decide)))
  have ih := ap (E.mem (E.symm eq) (E.refl H)) rh
  have h := ij.andI ih (of_decide_eq_true rfl)
  let P := Div D w
  let Q := Mark H i a
  have x : Pf Γ (P.imp Q) 35000 := by
    apply (extra P h).impI.enlarge _ (by decide)
    apply max_le le_rfl
    apply fit
    have := divSizeSmall D w
    simp only [P,depth,depth_and]
    omega
  have y : Pf Γ (Q.imp P) 35000 := by
    apply (extra Q t).impI.enlarge _ (by decide)
    apply max_le le_rfl
    apply fit
    have := divSizeSmall D w
    simp only [depth,Q,Mark,depth_and]
    omega
  exact pad (x.andI y (fit ((Bit.size ..).trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end

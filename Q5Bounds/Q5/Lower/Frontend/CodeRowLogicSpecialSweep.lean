import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSkip
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSet

/-! # Preservation of the prefix while setting the next table bit -/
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

private theorem untouched (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M r a u B)
    (h : Pf Γ (Common l M) 0) (nl : Pf Γ (number l) 512)
    (nv : Pf Γ (number v) 512) (p : Pf Γ (prodF B v w) 0)
    (il : Pf Γ (.mem i l) 0) (rl : Pf Γ (.mem r l) 0)
    (ne : Pf Γ ((HF.Formula.eq i r).imp .bot) 0)
    (t : Pf Γ (Bit D H i r v) 1000) : Pf Γ (Bit D H i a w) (2^232+2^229+10000) := by
  let P := Div D w
  let Q := Mark H i a
  let ep := Force.addContext Γ P
  have s := pull (w:=w) (A.map ep) (m.map ep) (b.map ep)
    (extra P h) (extra P nl) (extra P nv) (extra P p) (extra P il) (extra P rl)
    (extra P ne) (get List.mem_cons_self)
  have l := Mark.forward (extra P b.first) (Bit.read (extra P t) s)
  let X := HF.Formula.eq i r
  let Y := HF.Formula.mem i H
  have bad : Pf Γ (X.imp (Y.imp .bot)) 100 := by
    have g := ap (extra X ne) (get (d:=0) List.mem_cons_self)
    exact (extra Y g).impI.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have g := Mark.reverse (extra Q b.first) (extra Q bad) (get (d:=0) List.mem_cons_self)
  have f := Bit.write (extra Q t) g
  let V := Div D v
  let e := Force.comp (Force.addContext Γ Q) (Force.addContext (Q::Γ) V)
  have y := (push (D:=D) (A.map e) (get List.mem_cons_self) (extra V (extra Q p))).inlineProof f
  have x : Pf Γ (P.imp Q) (2^232+2^229+6000) := by
    apply l.impI.enlarge _ (by decide)
    apply max_le le_rfl
    apply fit
    have := divSizeSmall D w
    simp only [P,depth,Mark,depth_and]
    omega
  have z : Pf Γ (Q.imp P) (2^232+2^229+6000) := by
    apply y.impI.enlarge _ (by decide)
    apply max_le le_rfl
    apply fit
    have := divSizeSmall D w
    simp only [depth,Q,Mark,depth_and]
    omega
  exact pad (x.andI z (fit ((Bit.size ..).trans (by decide)))) (by decide)

private theorem sweep (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M r a u B)
    (h : Pf Γ (Common l M) 0) (nl : Pf Γ (number l) 512)
    (nv : Pf Γ (number v) 512) (p : Pf Γ (prodF B v w) 0)
    (il : Pf Γ (.mem i l) 0) (rl : Pf Γ (.mem r l) 0)
    (rh : Pf Γ (.mem r H) 0)
    (t : Pf Γ (Bit D H i r v) 1000) : Pf Γ (Bit D H i a w) (2^232+2^229+12000) := by
  let P := HF.Formula.eq i r
  let Q := P.imp .bot
  let e := Force.addContext Γ P
  let j := Force.addContext Γ Q
  have y := Bit.set (A.map e) (m.map e) (b.map e) (get List.mem_cons_self)
    (extra P rh) (extra P nv) (extra P p)
  have n := untouched (A.map j) (m.map j) (b.map j) (extra Q h) (extra Q nl)
    (extra Q nv) (extra Q p) (extra Q il) (extra Q rl) (get List.mem_cons_self) (extra Q t)
  have split : Pf Γ (orF P Q) 2 :=
    (get (Γ:=Q::Γ) (p:=Q) (d:=0) List.mem_cons_self).impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (Unpair.splitAt split y n (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    ((Bit.size ..).trans (by decide))) (by decide)

theorem Stage.multiply (A : Base Γ) (b : Mod Γ M r a u B) (h : Pf Γ (Common l M) 0)
    (nl : Pf Γ (number l) 512) (nv : Pf Γ (number v) 512) (p : Pf Γ (prodF B v w) 0)
    (rl : Pf Γ (.mem r l) 0) (rh : Pf Γ (.mem r H) 0) (t : Pf Γ (Stage l M H r v) 0) :
    Pf Γ (Stage l M H a w) (2^232+2^229+12032) := by
  refine Stage.intro (d:=2^232+2^229+12000) l M H a w ?_
  intro m Δ f e i s z D mod il
  have t' := carry e t
  have h' := carry e h
  rw [Stage.map] at t'
  rw [Common.map] at h'
  exact sweep (A.map e) mod (b.map e) h' (Values.num e nl) (Values.num e nv)
    (Unpair.prodMap e p) il (carry e rl) (carry e rh) (Stage.hit t' mod il)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end

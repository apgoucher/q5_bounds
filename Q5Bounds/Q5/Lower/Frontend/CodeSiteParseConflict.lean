import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleConflict
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCancel

/-! # A compiled path modulus with positive scale cannot divide one

Read the positive witness from the compiled 'multiple' formula and the
zero predecessor from the compiled numeral. The existing arithmetic
cancellation proof applies to these actual witnesses and their product.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf get ap pad extra)
open Values (fit room carry bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open Row.MP.Witness.Reach.Pure
open Row.Rejection.Probe.Logic.Finite (notOne)
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_prod Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private DecoderArithmetic.Path.multipleMap DecoderArithmetic.Path.boundMap
  DecoderArithmetic.Path.outputMap from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen
variable {D t r w : Fin n}

private theorem conflictStep (A : Base Γ) (mark : Mod Γ M i s z D)
    (nv : Pf Γ (number v) 0) (small : Pf Γ (.mem x M) 59)
    (one : Pf Γ (numeralF v 1) 0) (bad : Pf Γ (Div D v) 0) :
    Pf Γ .bot (2^230+160) := by
  rw [numeralF,numeralF] at one
  refine pad (useSlot (p:=.bot) (e:=2^230+100) one (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ k vz
  let L := HF.Formula.mem x.succ M.succ
  let S := successor 0 v.succ
  let e := Force.comp (Force.addContext Δ L) (Force.addContext (L::Δ) S)
  let h := Force.comp k e
  have no := carry h bad
  rw [divRename] at no
  have t := notOne (x:=x.succ) (y:=0) (A.map h) (mark.map h)
    (pad (Values.num h nv) (by decide)) (get (.tail _ List.mem_cons_self))
    (carry e (vz.left (of_decide_eq_true rfl))) (get List.mem_cons_self) no
  exact pad ((t.inlineProof (extra L (vz.right (of_decide_eq_true rfl)))).inlineProof
    (carry k small)) (by decide)

private theorem conflict (A : Base Γ) (mark : Mod Γ M i s z D) (nv : Pf Γ (number v) 0)
    (pos : Pf Γ (Multiple.positive M) 24)
    (one : Pf Γ (numeralF v 1) 0) (bad : Pf Γ (Div D v) 0) : Pf Γ .bot (2^230+300) := by
  unfold Multiple.positive at pos
  rw [numeralF] at pos
  refine pad (openTwo (T:=.bot) (e:=2^230+160) pos (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ e _ eq mem
  have E := (A.map e).facts.data.basis.env
  have one' := carry e one
  rw [Line.rename_num] at one'
  have div := carry e bad
  rw [divRename] at div
  exact conflictStep (A.map e) (mark.map e) (Values.num e nv) (ap (E.mem (E.refl 1) eq) mem)
    one' div

theorem noDivision (A : Base Γ) (src : Pf Γ (modulus a M D) 0)
    (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 0)
    (nv : Pf Γ (number v) 0) (one : Pf Γ (numeralF v 1) 0)
    (nx : Pf Γ (number x) 0) (mul : Pf Γ (prodF D x v) 0) : Pf Γ .bot (2^231) := by
  let T := Div D v
  have b := divIntro (pad nx (by decide)) mul
  refine pad (Deriv.inlineProof (v:=T) (d:=2^230+10300) ?_ b) (by decide)
  let e := Force.addContext Γ T
  refine openModulus (Q:=.bot) (d:=2^230+300) (A.map e)
    (extra T src) (of_decide_eq_true rfl) ?_
  intro m Δ f j i s z _ mark
  let k := Force.comp e j
  have one' := carry k one
  rw [Line.rename_num] at one'
  have div := carry j (get (Γ:=T::Γ) (p:=Div D v) (d:=0) List.mem_cons_self)
  rw [divRename] at div
  have u : Pf Γ (andF (Multiple.positive M) (Multiple.check l M)) 0 := multi
  have sm : price (andF (Multiple.positive M) (Multiple.check l M)) ≤ AddSeed.K := by
    apply fit
    have h := depth_rename (SetArithmetic.two l M) (DecoderArithmetic.Path.multiple 0 1)
    rw [DecoderArithmetic.Path.multipleMap] at h
    exact h.le.trans (by decide +kernel)
  have pos := carry k (u.left sm)
  simp only [Multiple.positive,Line.rename_ex,Line.rename_and,Line.rename_num,rename] at pos
  exact conflict (A.map k) mark (Values.num k nv) pos one' div

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end

import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutput
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagLow

/-! # Recovering the length test at an already parsed address -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (Slots rename three)
open GraphKit (depth depth_ex depth_rename depth_and)
open MatrixEval (Arg E P)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Calc (test openRegister openLiteral)
open Flag.Read (Reg)
open Unread (Output)
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open private Flag.registerBound from Q5Bounds.Q5.Lower.Frontend.CodeRowFlagLow
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {st : Trail.Stage B m}

theorem Known.low (A : Base Γ) (a : Known Γ st.slots f st.reg α i (2^230)) (r : Reg st.slots f st.reg j l)
    (h : Pf Γ (st.view f (.lt α (.var j))) 0)  (sm : depth (st.view f (.lt α (.var j))) ≤ 2^245) :
    Pf Γ (.mem i l) (2^230+600) := by
  let N := (HF.Formula.mem i l).imp .bot
  let e := Force.addContext Γ N
  have bad : Pf (N::Γ) .bot (2^230+500) := by
    have v := extra N h
    change Pf _ (Calc.test st.slots f (MatrixEval.Limited.compareAt st.reg α (.var j) true)) 0 at v
    change depth (Calc.test st.slots f (MatrixEval.Limited.compareAt st.reg α (.var j) true)) ≤ _ at sm
    rw [MatrixEval.Limited.compareAt] at v sm
    refine Calc.openBound (d:=2^230+260) v sm le_rfl ?_
    intro m₁ Δ g j₁ x _ left tail size small
    refine Calc.openBound (d:=2^230+20) tail small le_rfl ?_
    intro m₂ Θ k j₂ y _ right cmp _ _
    let u := Force.comp j₁ j₂
    let t := Force.comp e u
    have A' := A.map t
    obtain ⟨i',hi,hl⟩ := r
    have eq := openRegister (s:=st.slots.bind) (ρ:=wks st.reg)
      (f:=k ∘ Fin.cases x (g ∘ f)) (x:=y) (y:=k (g l))
      A' j (.there i') (by rw [wks,hi]; rfl) (by rw [← hl]; rfl) right
    rw [Calc.test,if_pos rfl,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,Probe.ltAtMap] at cmp
    have bound := Flag.registerBound (x:=k x) A' cmp eq
    have ix := a (Force.comp e j₁) (A.map (Force.comp e j₁)) st.slots (g ∘ f) st.reg x
      (fun r => Unread.Reg.map r g) left size
    have iy : Pf Θ (.eq (k x) (k (g i))) (2^230) := carry j₂ ix
    have direct := ap (Order.AtRank.mem (by decide) A'.eq iy
      (Order.AtRank.refl (by decide) A'.eq (k (g l)))) bound
    have no : Pf Θ ((HF.Formula.mem (k (g i)) (k (g l))).imp .bot) 0 :=
      carry u (get List.mem_cons_self)
    exact Strong.pad (ap no direct) (by decide)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

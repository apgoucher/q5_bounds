import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerRows

/-! # Both forms of the trigger, using one comparison theorem

At the full height take both own cuts. At a proper coordinate use the
actual cut in the test and produce the image cut as a witness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in regularF dep_step dep_con)
open PinBuild
variable {s r j u h X q z Y W : Fin n}
open private Five.inRank Five.fixedLow Five.gaps from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Five.currentPair from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMono

open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (limitStage)

open private sendCons from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerRows
open private introduceTest from Q5Bounds.Q5.Lower.Frontend.CodeComposeTrigger
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

variable {o : Fin n}
theorem Response.belowOf (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerBasis Ω Γ o)
    (sl : Pf Γ (cutF y ρ Y) 0) : Pf Γ (stepF g ρ t Y) (2^230) := by
  have yy : Hit Γ (cutF y ρ Y) 24 := ⟨pad sl (by decide),Order.Compose.small (dep_cut ..)⟩
  have cap := cutBound (pad z.stage.regular (by decide)) (rawOfMember z.data.target z.hy) yy
  have lt := (unpack z.main).left.pf
  have iy := fromLower z.stage.ground (ordOfReg z.stage.frame.reg)
    (Decide.NameChild.existsLevel lt) cap
  apply pad (d:=2^229+86) _ (by decide)
  refine Order.Compose.build (d:=2^229) (pad lt (by decide)) (pad iy (by decide))
    (pad (unpack z.main).right.right.left.pf (by decide)) ?_
  intro m Δ j l τ w lt co test
  have v := z.map l
  exact sendCons (v.sendsOf (TriggerBasis.map scope l) lt co test) (yy.shiftCut l)
    (evalAt v.main lt co test)

attribute [local irreducible] regularF stepF cutF inLevelF ordinalFormula raw
theorem Prompt.triggerStepOf (z : Prompt Γ g s B D η δ X V M H e p y b)
    (scope : TriggerBasis Ω Γ o)
    (main : Pf Γ (stepF g δ t M) 0) (sel : Pf Γ (stepF g δ t p) 0)
    (base : Pf Γ (stepF g δ t b) 0) : Pf Γ (stepF g δ t y) (2^232) := by
  have o := PinBuild.ordinal (t:=δ) (pad z.top.regular (by decide))
  have q := Five.fixedLow (t:=δ) (y:=M) z.top.ground o (pad (unpack main).right.left.pf (by decide))
  have w := Five.fixedLow (t:=δ) (y:=y) z.top.ground o (pad (Five.inRank z.data.target z.hy) (by decide))
  let C' := cutF M δ M
  let P := cutF y δ y
  have u : Force.extend id Γ (P :: C' :: Γ) := Force.comp (Joint.push Γ C') (Joint.push _ P)
  have a : Response (P :: C' :: Γ) g s B D η δ X V M H e p y b δ V t M :=
    ⟨z.map u,z.top.map u,get (.tail _ List.mem_cons_self),
      stepCarry u main,stepCarry u sel,stepCarry u base,fun _ _ h => pad h (by decide)⟩
  have v := a.belowOf (Y:=y) (TriggerBasis.map scope u) (get List.mem_cons_self)
  have w' : Pf (C' :: Γ) P (2^101) := extra C' w
  have v' : Pf (C' :: Γ) (stepF g δ t y) (2^101+2^230) := v.inlineProof w'
  exact pad (v'.inlineProof q) (by decide)

theorem Response.belowAt (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerInputs Ω Γ o)
    (sl : Pf Γ (cutF y ρ Y) 0) : Pf Γ (stepF g ρ t Y) (2^230) :=
  z.belowOf (TriggerInputs.basis scope) sl

theorem Prompt.triggerStepAt (z : Prompt Γ g s B D η δ X V M H e p y b)
    (scope : TriggerInputs Ω Γ o)
    (main : Pf Γ (stepF g δ t M) 0) (sel : Pf Γ (stepF g δ t p) 0)
    (base : Pf Γ (stepF g δ t b) 0) : Pf Γ (stepF g δ t y) (2^232) :=
  z.triggerStepOf (TriggerInputs.basis scope) main sel base

theorem Response.below (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (sl : Pf Γ (cutF y ρ Y) 0) : Pf Γ (stepF g ρ t Y) (2^230) :=
  z.belowAt (TriggerInputs.fromScope scope) sl

theorem Prompt.triggerStep (z : Prompt Γ g s B D η δ X V M H e p y b)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (main : Pf Γ (stepF g δ t M) 0) (sel : Pf Γ (stepF g δ t p) 0)
    (base : Pf Γ (stepF g δ t b) 0) : Pf Γ (stepF g δ t y) (2^232) :=
  z.triggerStepAt (TriggerInputs.fromScope scope) main sel base

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

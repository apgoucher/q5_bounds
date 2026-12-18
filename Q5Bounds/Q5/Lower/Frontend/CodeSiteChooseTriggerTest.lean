import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerPrompt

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

open private introduceTest from Q5Bounds.Q5.Lower.Frontend.CodeComposeTrigger
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

attribute [local irreducible] stepF regularF cutF inLevelF ordinalFormula
private theorem Prompt.inTest (z : Prompt Γ g s B D η δ X V M H e p y b)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (K : Stage Γ g τ T) (lt : Pf Γ (.mem τ δ) 0)
    (test : Pf Γ (Order.Compose.test g M τ t) 0)
    (sel : Pf Γ (stepF g τ t p) 0) (base : Pf Γ (stepF g τ t b) 0)
    (sl : Pf Γ (cutF y τ Y) 0) :
    Pf Γ (Order.Compose.test g y τ t) (2^231) := by
  let P := andF (cutF M.succ τ.succ 0) (tripleF g.succ τ.succ t.succ 0)
  let A := cutF M.succ τ.succ 0
  let R := stepF g.succ τ.succ t.succ 0
  let u := added P Γ
  have j : Force.extend Fin.succ Γ (R :: A :: P :: Γ.map (rename Fin.succ)) :=
    Force.comp u (Force.comp (Joint.push _ A) (Joint.push _ R))
  have v : Hit Γ (ex P) 0 := ⟨test,Order.Compose.small (depthTest ..)⟩
  have z' := z.map j
  have h := ((Joint.historyRow (z.top.map u).history (carry u lt) t.succ 0).left.ap
    v.opened.right.pf).pf
  have a : Response (R :: A :: P :: Γ.map (rename Fin.succ)) g.succ s.succ B.succ
      D.succ η.succ δ.succ X.succ V.succ M.succ H.succ e.succ p.succ y.succ b.succ τ.succ
      T.succ t.succ 0 :=
    ⟨z',K.map j,get (.tail _ List.mem_cons_self),get List.mem_cons_self,
      stepCarry j sel,stepCarry j base,by
        intro m Δ f l x hx
        exact pad (Order.Compose.trans (ordOfReg (z'.top.map l).frame.reg)
          (carry (Force.comp j l) lt) hx) (by decide)⟩
  have cut := carry j sl
  rw [renCut] at cut
  have r := a.below (Force.comp scope j) cut
  have hit := ((Joint.historyRow z'.top.history (carry j lt) t.succ Y.succ).right.ap r).pf
  have b' := introduceTest (g:=g.succ) (t:=τ.succ) (r:=t.succ) (y:=y.succ) (b:=Y.succ) cut hit
  have c := (b'.inlineProof (extra A h)).inlineProof v.opened.left.pf
  apply pad (d:=max 0 (24+(max 31 24+1+(max 31 (2^230)+1+36))) + 48) _ (by decide)
  refine v.elim (p:=Order.Compose.test g y τ t) ?_ (Order.Compose.small (depthTest ..))
  rw [renTest]
  exact done c

theorem Prompt.trigger (z : Prompt Γ g s B D η δ X V M H e p y b)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g M τ t) 0)
    (sel : Pf Γ (stepF g τ t p) 0) (base : Pf Γ (stepF g τ t b) 0) :
    Pf Γ (Order.Compose.test g y τ t) (2^232) := by
  let A := inLevelF y δ
  let P := cutF y.succ τ.succ 0
  have h := (Order.Compose.cut (x:=y) (s:=δ) (z.top.ground.push A)
    (get List.mem_cons_self) (extra A lt) (extra A co) y).inlineProof (Five.inRank z.data.target z.hy)
  have v : Hit Γ (ex P) (203+2^144) :=
    ⟨h,by rw [depth_ex]; unfold P; have d := dep_cut y.succ τ.succ 0; omega⟩
  apply pad (d:=2^231+48+4000) _ (by decide)
  refine z.top.lower (η:=τ) (d:=2^231+48) (pad (regularAt co) (by decide))
    (pad lt (by decide)) (Order.Compose.small (depthTest ..)) ?_
  intro m Δ f l T K lt'
  have w := v.map l
  simp only [P,Line.rename_ex,renCut] at w
  let r := added (cutF (f y).succ (f τ).succ 0) Δ
  let j := Force.comp l r
  have a := carry j test
  rw [renTest] at a
  have u := (z.map j).inTest (Force.comp scope j) (K.map r) (carry r lt')
    a (stepCarry j sel) (stepCarry j base) w.opened.pf
  refine w.elim (p:=rename f (Order.Compose.test g y τ t)) (e:=2^231) ?_
    ((depth_rename ..).le.trans (Order.Compose.small (depthTest ..)))
  rw [Line.rename_comp,renTest]
  exact done u

attribute [local irreducible] coordinateF Order.Compose.test entry
theorem First.trigger (z : First Γ f g X U V h u)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (lt : Pf Γ (.mem τ (f 15)) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g u τ t) 0)
    (hp : Pf Γ (.mem p (f 8)) 0) (hy : Pf Γ (.mem y (f 2)) 0)
    (edge : Pf Γ (entry (f 10) p y) 0) (sel : Pf Γ (stepF g τ t p) 0)
    (cut : Pf Γ (cutF y (f 13) r) 0) (low : Pf Γ (stepF g τ t r) 0) :
    Pf Γ (Order.Compose.test g y τ t) (2^232) :=
  (z.prompt scope laws hp hy edge cut).trigger scope lt co test sel low

theorem First.triggerStep (z : First Γ f g X U V h u)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (main : Pf Γ (stepF g (f 15) t u) 0)
    (hp : Pf Γ (.mem p (f 8)) 0) (hy : Pf Γ (.mem y (f 2)) 0)
    (edge : Pf Γ (entry (f 10) p y) 0) (sel : Pf Γ (stepF g (f 15) t p) 0)
    (cut : Pf Γ (cutF y (f 13) r) 0) (low : Pf Γ (stepF g (f 15) t r) 0) :
    Pf Γ (stepF g (f 15) t y) (2^232) :=
  (z.prompt scope laws hp hy edge cut).triggerStep scope main sel low

theorem Second.trigger (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (lt : Pf Γ (.mem τ (f 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g q τ t) 0)
    (hp : Pf Γ (.mem p (f 4)) 0) (hy : Pf Γ (.mem y (f 0)) 0)
    (edge : Pf Γ (entry (f 10) p y) 0) (sel : Pf Γ (stepF g τ t p) 0)
    (cut : Pf Γ (cutF y (f 15) r) 0) (low : Pf Γ (stepF g τ t r) 0) :
    Pf Γ (Order.Compose.test g y τ t) (2^232) :=
  (z.prompt scope laws hp hy edge cut).trigger scope lt co test sel low

theorem Second.triggerStep (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (main : Pf Γ (stepF g (f 16) t q) 0)
    (hp : Pf Γ (.mem p (f 4)) 0) (hy : Pf Γ (.mem y (f 0)) 0)
    (edge : Pf Γ (entry (f 10) p y) 0) (sel : Pf Γ (stepF g (f 16) t p) 0)
    (cut : Pf Γ (cutF y (f 15) r) 0) (low : Pf Γ (stepF g (f 16) t r) 0) :
    Pf Γ (stepF g (f 16) t y) (2^232) :=
  (z.prompt scope laws hp hy edge cut).triggerStep scope main sel low

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

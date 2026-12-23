import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerPrompt

/-! Send a firing to a common test at a proper coordinate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF regularF)
open PinBuild
variable {s r j u h X q z Y W : Fin n}
open private Five.inRank from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight

open private introduceTest from Q5Bounds.Q5.Lower.Frontend.CodeComposeTrigger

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

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

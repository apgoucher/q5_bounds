import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecond
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseUp

/-! # The retained valid head of the second mix -/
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
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (dep_con coordinateF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GroundRules (Ready)
open private Five.registeredClosed from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour
variable {X h u q : Fin n}

open GraphKit.Orders (relationF dep_step)
open private Five.atHistory from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseUp
open private Five.inRank Five.fixedLow from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

theorem Second.oldStep (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ) :
    Pf Γ (stepF g (f 15) u u) (2^226) := by
  let P := relationF (f 15) u u
  have a := ap (PinBuild.readCarrier (tables scope).v.carrier u).1 z.valid
  have b := Five.atHistory (Force.comp scope (Joint.push Γ P))
    (pad (extra P z.chain.middle.regular) (by decide))
    (pad (extra P z.chain.middle.history) (by decide)) (x:=u) (y:=u)
    (get List.mem_cons_self)
  exact pad (b.inlineProof a) (by decide)

theorem headSub (cut : Pf Γ (cutF q η u) 0) : Pf Γ (sub u q) 256 := by
  have a := (Hit.mk cut (Order.Compose.small (dep_cut ..))).fresh.left.start.left
  exact pad ((done a.pf).imp.all (of_decide_eq_true rfl)) (by decide)

private theorem belowAt (k : Ground Γ) (hist : Pf Γ (Order.history g δ) 0)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (later : Pf Γ (.mem η τ) 0) (nu : Pf Γ (inLevelF u η) 203)
    (sub₀ : Pf Γ (sub u q) 256) (cut : Hit Γ (cutF q τ a) 24)
    (r : Pf Γ (tripleF g τ t a) 24) : Pf Γ (stepF g τ t u) (2^121) := by
  have s : Pf Γ (stepF g τ t a) 64 := pad ((Joint.historyRow hist lt t a).left.ap r).pf
    (by decide)
  have o := ordOfReg (regularAt co)
  have rank := Order.Compose.mono k o (Decide.NameChild.existsLevel (unpack s).left.pf) later nu
  have c := Five.fixedLow k (pad o (by decide)) rank
  let R := cutF u τ u
  have l := Joint.cutSub (extra R sub₀)
    (a:=u) ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩ (cut.under R)
  have v := Joint.shrink (extra R s) l (pad (extra R rank) (by decide))
  exact pad (v.inlineProof c) (by decide)

/-- At a later coordinate the earlier cut of q is its own restriction.
Only the test on q and the validity of u are needed. -/
theorem Second.belowHead (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (lt : Pf Γ (.mem τ (f 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g q τ t) 0) (later : Pf Γ (.mem (f 15) τ) 0) :
    Pf Γ (stepF g τ t u) (2^124) := by
  let P := andF (cutF q.succ τ.succ 0) (tripleF g.succ τ.succ t.succ 0)
  have j := added P Γ
  have w := z.map j
  have s : Hit Γ (ex P) 0 := ⟨test,Order.Compose.small (depthTest ..)⟩
  have c := carry j co
  rw [renCoord] at c
  have a := belowAt w.chain.top.ground w.chain.top.history (carry j lt) c
    (carry j later) (Five.inRank (tables (Force.comp scope j)).v.carrier w.valid)
    (headSub w.last) s.opened.left (t:=t.succ) s.opened.right.pf
  apply pad (d:=max 0 (2^121)+48) _ (by decide)
  refine s.elim (e:=2^121) ?_ (Order.Compose.small (dep_step ..))
  rw [renameStep]
  exact done a

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end


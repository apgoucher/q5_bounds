import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerShift

/-! # A common trigger for the full mix and its proper restrictions

Keep both restrictions explicit. The high branch is the only one that
needs a mixed row. The source guard is activated by the test, and the
selector was transported down to that very test. -/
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

structure Prompt (Γ : List (HF.Formula n)) (g s B D η δ X V M H e p y b : Fin n) : Prop where
  data : SupportData Γ B D s η δ
  bottom : Stage Γ g η X
  top : Stage Γ g δ V
  lim : Pf Γ (rename (fun _ => η) limitStage) 512
  mix : Pf Γ (spec M V H B D η e) 0
  hp : Pf Γ (.mem p B) 0
  hy : Pf Γ (.mem y D) 0
  link : Pf Γ (entry e p y) 0
  low : Pf Γ (cutF y η b) 0

theorem Prompt.map {l : Fin n → Fin m} (h : Prompt Γ g s B D η δ X V M H e p y b)
    (i : Force.extend l Γ Δ) :
    Prompt Δ (l g) (l s) (l B) (l D) (l η) (l δ) (l X) (l V) (l M) (l H) (l e) (l p) (l y) (l b) := by
  have a := carry i h.lim
  have q := carry i h.mix
  have z := carry i h.low
  rw [Line.rename_comp] at a
  rw [specMap] at q
  rw [renCut] at z
  exact ⟨h.data.map i,h.bottom.map i,h.top.map i,a,q,carry i h.hp,carry i h.hy,carry i h.link,z⟩

structure Response (Γ : List (HF.Formula n)) (g s B D η δ X V M H e p y b ρ U t C : Fin n)
    : Prop extends Prompt Γ g s B D η δ X V M H e p y b where
  stage : Stage Γ g ρ U
  restrict : Pf Γ (cutF M ρ C) 0
  main : Pf Γ (stepF g ρ t C) 0
  sel : Pf Γ (stepF g ρ t p) 0
  base : Pf Γ (stepF g ρ t b) 0
  lower : ∀ {m} {Δ : List (HF.Formula m)} {l : Fin n → Fin m}, Force.extend l Γ Δ →
    ∀ j, Pf Δ (.mem j (l ρ)) 0 → Pf Δ (.mem j (l δ)) 566

theorem Response.map {l : Fin n → Fin m} (h : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (i : Force.extend l Γ Δ) :
    Response Δ (l g) (l s) (l B) (l D) (l η) (l δ) (l X) (l V) (l M) (l H) (l e) (l p)
      (l y) (l b) (l ρ) (l U) (l t) (l C) := by
  have r := carry i h.restrict
  rw [renCut] at r
  exact ⟨h.toPrompt.map i,h.stage.map i,r,stepCarry i h.main,stepCarry i h.sel,stepCarry i h.base,
    fun a => h.lower (Force.comp i a)⟩

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
private theorem Response.sendLate {o : Fin n} (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerBasis Ω Γ o)
    (K : Stage Γ g τ T) (lt : Pf Γ (.mem τ ρ) 0)
    (later : Pf Γ (.mem η τ) 0) (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (ix : Pf Γ (.mem i τ) 0) (nx : Pf Γ (inLevelF x τ) 0)
    (na : Pf Γ (inLevelF a τ) 0) (src : Pf Γ (hasF y τ i x a) 0)
    (run : Pf Γ (tripleF g τ r a) 24) :
    Pf Γ (fires g C τ r i x) (2^226) := by
  have st := z.data.below (ordOfReg K.frame.reg) later
  have np : Pf Γ (inLevelF p τ) (2^100+1024) :=
    Order.Compose.mono K.ground (ordOfReg K.frame.reg)
      (z.stage.frame.below (pad lt (by decide))).existsLevel st (Five.inRank z.data.source z.hp)
  have rp := rawOfMember z.data.source z.hp
  have sel := stepSelectorOf scope z.stage K lt z.sel test np rp
  have ta := ((Joint.historyRow z.stage.history lt r a).left.ap run).pf
  have high := z.lower (l:=id) (Δ:=Γ) (fun _ h => by rwa [renameId]) τ lt
  let A := HF.Formula.mem τ δ
  let N := inLevelF p τ
  let P := stepF g τ r p
  let F := stepF g τ r a
  let l := Force.comp (Joint.push Γ A)
    (Force.comp (Joint.push _ N) (Force.comp (Joint.push _ P) (Joint.push _ F)))
  have z' := z.map l
  have f' := TriggerBasis.map scope l
  have v := fireTailCut (g:=g) (t:=r) (a:=a) (x:=x) (i:=i)
    z'.data.laws (TriggerBasis.pair f') (TriggerBasis.union f') (K.map l).frame z'.top.frame
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (carry l ix)
    (Rank.carryIn l nx) (Rank.carryIn l na) (get (.tail _ (.tail _ List.mem_cons_self)))
    z'.mix z'.hp z'.hy z'.link (carry l later) (carry l src) z'.top.history
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) z'.stage.frame
    (carry l lt) z'.restrict
  have out := (v.inlineProof (extra P (extra N (extra A ta)))).inlineProof (extra N (extra A sel))
  exact pad ((out.inlineProof (extra A np)).inlineProof high) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

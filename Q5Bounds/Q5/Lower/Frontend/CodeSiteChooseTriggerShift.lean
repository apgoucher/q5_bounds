import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecond
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerCut
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSelector

/-! A test below the main comparison extends the selector at any later
coordinate. Restrict to the coordinate and compose in the same history. -/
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

/-- The trigger uses only the input theory. It works both with the five
retained pairs and at a local cutoff inside the expanded head context. -/
abbrev TriggerInputs (Ω : List (HF.Formula 1)) (Γ : List (HF.Formula n)) (o : Fin n) :=
  Order.Inputs (setupTheory Ω) Γ o

variable {o : Fin n}

theorem TriggerInputs.fromScope (scope : Force.extend f (context (setupTheory Ω)) Γ) :
    TriggerInputs Ω Γ (f 18) :=
  fun _ h => original scope _ (.tail _ h)

theorem TriggerInputs.map (scope : TriggerInputs Ω Γ o) {l : Fin n → Fin m}
    (j : Force.extend l Γ Δ) : TriggerInputs Ω Δ (l o) := by
  intro u hu
  have h := j _ (scope u hu)
  rw [Line.rename_comp] at h
  exact h

theorem TriggerInputs.pair (scope : TriggerInputs Ω Γ o) : pairLaw n ∈ Γ := by
  have p : closedAtInput (PureZFCore.sentence .pairing) ∈ setupTheory Ω := inputPairing _
  have h := scope _ p
  rw [closedAtInput,Line.rename_comp, show (fun _ : Fin 1 => o) ∘ Fin.elim0 =
    Fin.elim0 from funext fun i => i.elim0] at h
  exact h

theorem TriggerInputs.union (scope : TriggerInputs Ω Γ o) : Unions Γ := by
  have h := scope _ (unionAtInput Ω)
  rw [closedAtInput,Line.rename_comp, show (fun _ : Fin 1 => o) ∘ Fin.elim0 =
    Fin.elim0 from funext fun i => i.elim0] at h
  exact h

theorem unionsAt (scope : Force.extend f (context (setupTheory Ω)) Γ) : Unions Γ :=
  (TriggerInputs.fromScope scope).union

/-- A trigger only reads the pair and union laws and an order proof.
The latter may be checked over a smaller list of sentences at the
initial site, before installing the full verification theory. -/
structure TriggerBasis (Ω : List (HF.Formula 1)) (Γ : List (HF.Formula n)) (o : Fin n) : Prop where
  inputs : Order.Inputs Ω Γ o
  steps : Order.Steps Ω
  pair : pairLaw n ∈ Γ
  union : Unions Γ

theorem TriggerBasis.map (a : TriggerBasis Ω Γ o) {l : Fin n → Fin m}
    (j : Force.extend l Γ Δ) : TriggerBasis Ω Δ (l o) := by
  refine ⟨?_,a.steps,j _ a.pair,a.union.map j⟩
  intro u hu
  have h := j _ (a.inputs u hu)
  rw [Line.rename_comp] at h
  exact h

theorem TriggerInputs.basis (a : TriggerInputs Ω Γ o) :
    TriggerBasis (setupTheory Ω) Γ o :=
  ⟨a,Order.fromOrdinary (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (setupOrder Ω),TriggerInputs.pair a,TriggerInputs.union a⟩

theorem nextStepOf (scope : TriggerBasis Ω Γ o)
    (Z : Stage Γ g τ T) (l : Pf Γ (stepF g τ r a) 64)
    (k : Pf Γ (stepF g τ a p) (2^158)) :
    Pf Γ (stepF g τ r p) (2^225+5) := by
  let σ : Fin 6 → Fin n := Fin.cases τ (Fin.cases g (Fin.cases r
    (Fin.cases a (Fin.cases p (fun _ => o)))))
  have u := carry (scope.inputs.fill σ rfl) scope.steps.compose
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at u
  exact ap (ap (ap (ap (ap u Z.regular) Z.history) l) (stepSelf k)) k

theorem stepSelectorOf (scope : TriggerBasis Ω Γ o)
    (Z : Stage Γ g ρ U) (K : Stage Γ g τ T) (lt : Pf Γ (.mem τ ρ) 0)
    (sel : Pf Γ (stepF g ρ t p) 0) (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (np : Pf Γ (inLevelF p τ) (2^100+1024)) (rp : Hit Γ (raw p) 203) :
    Pf Γ (stepF g τ r p) (2^225+53) := by
  let P := andF (cutF t.succ τ.succ 0) (tripleF g.succ τ.succ r.succ 0)
  have v : Hit Γ (ex P) 0 := ⟨test,Order.Compose.small (depthTest ..)⟩
  let i := added P Γ
  let R := cutF p.succ τ.succ p.succ
  let b := Joint.push (P :: Γ.map (rename Fin.succ)) R
  let e := Force.comp i b
  have h := Five.fixedLow Z.ground (pad (ordOfReg K.frame.reg) (by decide)) np
  have w := carry i h
  rw [renCut] at w
  have a := orderedStep (g:=g.succ) (s:=ρ.succ) (t:=τ.succ) (x:=t.succ) (y:=p.succ)
    (b:=p.succ) ((Z.map e).ground) (pad (K.map e).regular (by decide))
    (pad (Z.map e).regular (by decide)) (carry e lt) (stepCarry e sel) (rp.shiftRaw e)
    (v.opened.left.under R) ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩
  have l := ((Joint.historyRow (Z.map i).history (carry i lt) r.succ 0).left.ap v.opened.right.pf).pf
  refine v.elim (p:=stepF g τ r p) (e:=2^225+5) ?_ (Order.Compose.small (dep_step ..))
  rw [renameStep]
  exact done (nextStepOf (TriggerBasis.map scope i) (K.map i)
    (pad l (by decide)) (pad (a.inlineProof w) (by decide)))

theorem nextStepAt (scope : TriggerInputs Ω Γ o)
    (Z : Stage Γ g τ T) (l : Pf Γ (stepF g τ r a) 64)
    (k : Pf Γ (stepF g τ a p) (2^158)) :
    Pf Γ (stepF g τ r p) (2^225+5) :=
  nextStepOf (TriggerInputs.basis scope) Z l k

theorem stepSelectorAt (scope : TriggerInputs Ω Γ o)
    (Z : Stage Γ g ρ U) (K : Stage Γ g τ T) (lt : Pf Γ (.mem τ ρ) 0)
    (sel : Pf Γ (stepF g ρ t p) 0) (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (np : Pf Γ (inLevelF p τ) (2^100+1024)) (rp : Hit Γ (raw p) 203) :
    Pf Γ (stepF g τ r p) (2^225+53) :=
  stepSelectorOf (TriggerInputs.basis scope) Z K lt sel test np rp

theorem nextStep (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (Z : Stage Γ g τ T) (l : Pf Γ (stepF g τ r a) 64)
    (k : Pf Γ (stepF g τ a p) (2^158)) :
    Pf Γ (stepF g τ r p) (2^225+5) :=
  nextStepAt (TriggerInputs.fromScope scope) Z l k

theorem stepSelector (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (Z : Stage Γ g ρ U) (K : Stage Γ g τ T) (lt : Pf Γ (.mem τ ρ) 0)
    (sel : Pf Γ (stepF g ρ t p) 0) (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (np : Pf Γ (inLevelF p τ) (2^100+1024)) (rp : Hit Γ (raw p) 203) :
    Pf Γ (stepF g τ r p) (2^225+53) :=
  stepSelectorAt (TriggerInputs.fromScope scope) Z K lt sel test np rp

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

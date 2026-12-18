import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistorySource

/-! # The two transfer statements for the old image

The proof of the move statement may return an ordinary existential
at the starting condition. Density for each later challenge follows
by restriction and opening that existential. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {α : Fin 7 → Fin n}
  {E x r C T C' B' r' x' : Fin n}

open HeadForcing.Dependent (History)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

def Replies (Γ : List (HF.Formula n)) (w : Site n) (q η Y B : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i T, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Pf Δ (History (w.map f) (f q) i (f Y) T) (2^248+2^247+10214) →
      Pf Δ (tr (f q) (f w.carrier) (f w.order) (three (f B) T (f Y)) Coverage.nextF)
        (2^250+2^247)

theorem Replies.map (u : Replies Γ w q η Y B) (j : Force.extend f Γ Δ) :
    Replies Δ (w.map f) (f q) (f η) (f Y) (f B) :=
  fun k => u (comp j k)

structure Scope (Γ : List (HF.Formula n)) (α : Fin 7 → Fin n)
    (p t η r x C B T C' B' r' x' q : Fin n) : Prop where
  laws : Ready Γ PathName.rules
  aux : Ready Γ Coverage.auxiliary
  graph : Initial.Context Γ (α 0) (α 1) (α 2) (α 3) (α 4) (α 5) (α 6)
  stage : Pf Γ (atIndex GraphKit.Orders.both (α 5)) (2^241)
  old : LocalFailure Γ (α 1) (α 5) p t η r x C B T
  images : Images Γ (α 0) C B r x (α 6) C' B' r' x'
  low : SiteAt Γ C B (α 5)
  high : SiteAt Γ C' B' (α 6)
  here : Pf Γ (.mem q C) 0
  step : Pf Γ (entry B q p) (2^239+32)
  pieces : Pieces Γ q C B r x t
  early : Short.Rules Γ ⟨C,B,q⟩
  later : Short.Rules Γ ⟨C',B',q⟩
  there : Pf Γ (.mem q C') 0

theorem Scope.map (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (i : Force.extend f Γ Δ) :
    Scope Δ (f ∘ α) (f p) (f t) (f η) (f r) (f x) (f C) (f B) (f T)
      (f C') (f B') (f r') (f x') (f q) := by
  have t' := carry i s.stage
  rw [atIndex,Line.rename_comp] at t'
  exact ⟨s.laws.map i,s.aux.map i,s.graph.map i,t',s.old.map i,s.images.map i,s.low.map i,
    s.high.map i,carry i s.here,carry i s.step,s.pieces.map i,s.early.map i,s.later.map i,
    carry i s.there⟩

theorem Receive.reply (go : Receive Γ w q η B X E x) (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512)
    (sub : Pf Γ (contains w q Y X) (2^247))
    (next : Coverage.Answers Γ w q η Y B) (src : Certifies Γ w Y E x) :
    Pf Γ .bot (2^250+2^246) := by
  have j : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ h => h
  exact go j q Y vq (pad (Force.ap (C.O.refl q) vq) (by decide)) sub next src

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end

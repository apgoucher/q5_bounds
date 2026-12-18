import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReply

/-! # Budget for the answer to every shorter history

Discharge the three hypotheses and generalize over the ordinal, its
check and the proposed history. A single cut on the resulting sentence
keeps the cost of the history mix outside the path recursion. -/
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

  {d : Nat} {a i U E x : Fin n}

open HeadForcing.Dependent (History)
open SetArithmetic (rename)
open Force (get ap)
open Q5Bounds.Choice (seqFormula)
open Hierarchy.FirstHead (renameAtomic)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

namespace Replies

private def clause (w : Site n) (q η Y B a i U : Fin n) :=
  (HF.Formula.mem a η).imp ((checkAt i a).imp ((History w q i Y U).imp
    (tr q w.carrier w.order (three B U Y) Coverage.nextF)))

private def complete (w : Site n) (q η Y B : Fin n) :=
  let j : Fin n → Fin (n+3) := Fin.succ ∘ Fin.succ ∘ Fin.succ
  HF.Formula.all (.all (.all (clause (w.map j) (j q) (j η) (j Y) (j B) 2 1 0)))

private theorem clauseSize (w : Site n) (q η Y B a i U : Fin n) :
    depth (clause w q η Y B a i U) ≤ 800 := by
  have a₁ := Decide.checkDepth i a
  have b : depth (History w q i Y U) ≤ 640 :=
    (forceDepth (seqFormula (0:Fin 3) 1 2) q w.carrier w.order (three U i Y)).trans
      (by decide +kernel)
  have c : depth (tr q w.carrier w.order (three B U Y) Coverage.nextF) ≤ 640 :=
    (forceDepth Coverage.nextF q w.carrier w.order (three B U Y)).trans (by decide +kernel)
  unfold clause
  rw [depth,depth,depth,depth]
  omega

private theorem completeSize (w : Site n) (q η Y B : Fin n) :
    depth (complete w q η Y B) ≤ 900 := by
  let j : Fin n → Fin (n+3) := Fin.succ ∘ Fin.succ ∘ Fin.succ
  have := clauseSize (w.map j) (j q) (j η) (j Y) (j B) 2 1 0
  unfold j at this
  rw [complete,depth,depth,depth]
  omega

private theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w q η Y B a i U) =
      clause (w.map f) (f q) (f η) (f Y) (f B) (f a) (f i) (f U) := by
  simp only [clause,rename,Decide.renCheck,History,tr,
    renameAtomic,SetArithmetic.three_map]
  rfl

private theorem discharge {P Q : HF.Formula n} (size : depth (P.imp Q) ≤ 900)
    (a : Pf (P :: Γ) Q d) : Pf Γ (P.imp Q) (d+2) :=
  a.impI.enlarge (max_le le_rfl (capGap (size.trans (by decide)))) le_rfl

private theorem wrap {P : HF.Formula (n+1)} (size : depth (.all P) ≤ 900)
    (a : Pf (Γ.map (rename Fin.succ)) P d) : Pf Γ (.all P) (d+4) :=
  a.allI.enlarge (max_le le_rfl (capGap (size.trans (by decide)))) le_rfl

private theorem fresh (Γ : List (HF.Formula n)) :
    Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h

private theorem atNames (h : Replies Γ w q η Y B) (a i U : Fin n) :
    Pf Γ (clause w q η Y B a i U) (2^250+2^247+6) := by
  let Δ := History w q i Y U :: checkAt i a :: HF.Formula.mem a η :: Γ
  have k : Force.extend id Γ Δ :=
    Atoms.EqLogic.keep fun _ z => .tail _ (.tail _ (.tail _ z))
  have r := h k a i U (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := clauseSize w q η Y B a i U
  unfold clause at sz ⊢
  rw [depth,depth,depth,depth] at sz
  exact discharge (by rw [depth,depth,depth,depth]; omega)
    (discharge (by rw [depth,depth]; omega) (discharge (by rw [depth]; omega) r))

private theorem close (h : Replies Γ w q η Y B) :
    Pf Γ (complete w q η Y B) (2^250+2^247+18) := by
  have sz := completeSize w q η Y B
  rw [complete,depth,depth,depth] at sz
  have j := comp (fresh Γ) (comp (fresh _) (fresh _))
  unfold complete
  exact wrap (by rw [depth,depth,depth]; omega)
    (wrap (by rw [depth,depth]; omega)
      (wrap (by rw [depth]; omega) (atNames (h.map j) 2 1 0)))

private theorem read (h : Pf Γ (complete w q η Y B) 0) (j : Force.extend f Γ Δ)
    (a i U : Fin m) : Pf Δ (clause (w.map f) (f q) (f η) (f Y) (f B) a i U) 6 := by
  have sz := completeSize w q η Y B
  have r := carry j h
  unfold complete at r
  rw [complete,depth,depth,depth] at sz
  have r₁ := r.specialise a (capGap (by rw [depth,depth,depth]; omega))
  have r₂ := r₁.specialise i (capGap (by rw [depth,depth]; omega))
  have r₃ := r₂.specialise U (capGap (by rw [depth]; omega))
  rw [clauseMap] at r₃
  exact r₃

theorem finish (h : Replies Γ w q η Y B) (go : Receive Γ w q η B X E x)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (sub : Pf Γ (contains w q Y X) (2^247)) (src : Certifies Γ w Y E x) :
    Pf Γ .bot (2^250+2^247+24) := by
  let P := complete w q η Y B
  have j := Force.addContext Γ P
  have cv := Order.extra P vq
  have ans : Coverage.Answers (P :: Γ) w q η Y B := by
    refine Coverage.answers (C.map j) cv ?_
    intro m Δ f k a i T lt ck hist
    have r := read (w:=w) (q:=q) (η:=η) (Y:=Y) (B:=B) (get List.mem_cons_self) k a i T
    exact pad (ap (ap (ap r lt) ck) hist) (by decide)
  have go' : Receive (P :: Γ) w q η B X E x := go.map j
  have out := Receive.reply go' (C.map j) cv (Order.extra P sub) ans (src.map j)
  apply ((close h).cut out).enlarge _ (by decide)
  have sz := completeSize w q η Y B
  simp only [price,depth,Force.K]
  omega

end Replies

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end

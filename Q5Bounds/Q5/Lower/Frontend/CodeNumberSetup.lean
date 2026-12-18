import Q5Bounds.Q5.Lower.Frontend.CodeUnionSeparation
import Q5Bounds.Q5.Lower.Frontend.CodeSetDeductions

/-! # Two closed ground facts for decomposition of a number -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical.Local.Vacant (closedAtSetup)
open CodeInduction CodeInduction.ForcedFinish
open Line (read)
open RawAccessibleNames (guard)
open VonNeumannArithmetic (andF ex)
open GraphKit (depth)
open Proof
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Positive.closedRank from Q5Bounds.Q5.Lower.Frontend.CodePositiveOmega
open private Line.Ground.shiftRead from Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder

namespace NumberSetup

def predicate : HF.Formula 5 :=
  andF ((HF.Formula.eq 0 1).imp .bot) ((HF.Formula.mem 1 0).imp .bot)

def separation := RawSeparate.sepF predicate
def seed : HF.Formula 0 := ex (LaverWA0.VonNeumannArithmetic.inductiveSet 0)

theorem separationAtSetup : Deduction start (read separation Fin.elim0) (2^256) 16323 :=
  closedAtSetup (p:=separation) (RawSeparate.sepGround (P:=predicate) (by decide))

theorem seedDepth : depth seed = 20 := by decide +kernel

private theorem branch {F : Ctx} (Γ : Assumptions F) :
    Deduction (Positive.slice F :: liftHyps .raw Γ)
      ((read seed Fin.elim0).weakenFree Kind.raw) 32768 7 := by
  let Δ := Positive.slice F :: liftHyps .raw Γ
  have a : Deduction Δ (Positive.slice F) 0 0 := .hyp .here
  have c := Positive.closedRank (top : Raw (.raw :: F))
  have s := Positive.namesRank (top : Raw (.raw :: F))
  have g : Deduction Δ (guard top) 32768 1 := by
    apply a.left.enlarge _ le_rfl
    simp only [formulaRank,rank_guard]; omega
  have h : Deduction Δ (Positive.closed top) 32768 2 := by
    apply a.right.left.enlarge _ le_rfl
    simp only [formulaRank,rank_guard]; omega
  rw [Line.Ground.shiftRead,show Line.Ground.old ∘ (Fin.elim0 : Fin 0 → Raw F) = Fin.elim0
    from funext (fun i => i.elim0)]
  refine Line.CheckChild.exI (p:=LaverWA0.VonNeumannArithmetic.inductiveSet 0)
    (d:=1) (e:=2) (by decide +kernel) g ?_
  rw [show Fin.cases (top : Raw (.raw :: F)) (Fin.elim0 : Fin 0 → Raw (.raw :: F)) =
    (fun _ : Fin 1 => top) from funext (Fin.cases rfl fun i => i.elim0)]
  exact h

theorem seedAtSetup : Deduction start (read seed Fin.elim0) (2^253) (2^253) := by
  apply (numeralSet.exE (b:=Positive.slice base) (q:=read seed Fin.elim0)
    (branch start)).enlarge _ (by decide)
  have c := Positive.closedRank (top : Raw (.raw :: base))
  have s := Positive.namesRank (top : Raw (.raw :: base))
  have r : formulaRank (read seed (Fin.elim0 : Fin 0 → Raw base)) ≤ 98 :=
    (Line.read_rank ..).trans (by rw [seedDepth])
  simp only [Positive.slice,formulaRank,rank_guard]; omega

end NumberSetup

variable {Ω : List (HF.Formula 1)}

def withNumbers (Ω : List (HF.Formula 1)) :=
  closedAtInput NumberSetup.separation :: closedAtInput NumberSetup.seed :: Ω

theorem Background.withNumbers (h : Background Ω) : Background (SetProof.withNumbers Ω) :=
  (h.consClosed NumberSetup.seedAtSetup (by decide) (by decide)).consClosed
    NumberSetup.separationAtSetup le_rfl (by decide)

theorem numbersKept {q : HF.Formula 1} (h : q ∈ Ω) : q ∈ withNumbers Ω :=
  .tail _ (.tail _ h)

theorem numberSeparation (Ω : List (HF.Formula 1)) :
    closedAtInput NumberSetup.separation ∈ withNumbers Ω := .head _

theorem numberSeed (Ω : List (HF.Formula 1)) :
    closedAtInput NumberSetup.seed ∈ withNumbers Ω := .tail _ (.head _)

end Q5Bounds.Frontend.SetProof
end

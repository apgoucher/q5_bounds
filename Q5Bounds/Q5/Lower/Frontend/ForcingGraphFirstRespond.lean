import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstCombine

/-! # A counterexample to forced dependent choice yields three names

The three applications of implication introduction below pick progressively
stronger conditions. Inhabitation and totality descend at the respective
choices, hence all three tests concern one final condition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Q5Bounds.Choice (solution dcFormula)
open Hierarchy.FirstHead (failureF recordF failureDepth forced renameForced withCheck
  success successDepth)
open Prepared (telescope shiftSlots closeBlock telescopeDepth)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

variable {t : Fin n}

/-- A forcing statement on shorter lengths only. Names for the set and
relation are dummy slots in this statement. -/
def Earlier (Γ : List (HF.Formula n)) (C D t : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p R X, Pf Δ (.mem p (f C)) 0 → Pf Δ (tr p (f C) (f D) (three R X (f t)) previous) cost

theorem Earlier.map {f : Fin n → Fin m} (i : Force.extend f Γ Δ)
    (h : Earlier Γ C D t) : Earlier Δ (f C) (f D) (f t) :=
  fun j => h (comp i j)

def NoFailure (Γ : List (HF.Formula n)) (C D t : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p R X, Pf Δ (.mem p (f C)) 0 →
      Pf Δ (forced p (f C) (f D) R X (f t)) (cost+8000) → Pf Δ .bot (cost+9000)

theorem NoFailure.map {f : Fin n → Fin m} (i : Force.extend f Γ Δ)
    (h : NoFailure Γ C D t) : NoFailure Δ (f C) (f D) (f t) :=
  fun j => h (comp i j)

def instanceF : HF.Formula 3 := nonemptyF.imp (Q5Bounds.Choice.total.imp solution)

theorem respond (l : Chain Γ C D) (low : Earlier Γ C D t) (no : NoFailure Γ C D t)
    (p R X : Fin n) :
    Pf Γ (tr p C D (three R X t) instanceF) (cost+9000+10+10+10) := by
  unfold instanceF
  apply introAt _ (by decide +kernel)
  intro m Δ f i q hq _ hx
  apply introAt _ (by decide +kernel)
  intro a Λ g j r hr rq rule
  have e := comp i j
  have inhabited := down (l.map e) .arrow (by decide +kernel)
    (carry j hq) hr rq (carryAt j hx)
  change Pf Λ (tr r _ _ _ (.imp denial .bot)) _
  apply introAt _ (by decide +kernel)
  intro b Θ h k s hs sr fail
  have v := comp e k
  have ch := l.map v
  have a₁ := down ch .arrow (by decide +kernel) (carry k hr) hs sr (carryAt k inhabited)
  have a₂ := down ch (.every .arrow) (by decide +kernel) (carry k hr) hs sr (carryAt k rule)
  have sh : h ∘ g ∘ f ∘ three R X t =
      three (h (g (f R))) (h (g (f X))) (h (g (f t))) := by
    simp only [SetArithmetic.three_map]
  simp only [sh] at a₁ a₂ fail
  have w := low v s (h (g (f R))) (h (g (f X))) hs
  exact no v s _ _ hs (introduced ch hs w (pad a₁ (by decide)) (pad a₂ (by decide)) fail)

theorem decideAt (l : Chain Γ C D) (low : Earlier Γ C D t) (no : NoFailure Γ C D t)
    (p : Fin n) : Pf Γ (tr p C D (fun _ => t) dcFormula) (cost+9030+4+4) := by
  apply introEvery (by decide +kernel)
  intro m Δ f i X
  apply introEvery (by decide +kernel)
  intro a Λ g j R
  have e := comp i j
  have h := respond (l.map e) (Earlier.map e low) (NoFailure.map e no) (g (f p)) R (g X)
  have z : Fin.cases R (g ∘ Fin.cases X (f ∘ fun _ : Fin 1 => t)) =
      three R (g X) (g (f t)) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  rw [z]
  exact h

theorem decided (l : Chain Γ C D) (low : Earlier Γ C D t) (no : NoFailure Γ C D t) :
    Pf Γ (rename (three C D t) allForceDC) (cost+9038+6) := by
  let Θ := HF.Formula.mem 0 C.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Θ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have body := decideAt (l.map i) (Earlier.map i low) (NoFailure.map i no) 0
  have h := Critical.forceDepth dcFormula (0 : Fin (n+1)) C.succ D.succ
    (fun _ : Fin 1 => t.succ)
  have c : depth dcFormula ≤ 100 := by decide +kernel
  rw [allForceDC,rename,rename,rename,renameAtomic]
  have eq : (Fin.cases 0 (Fin.succ ∘ three C D t) : Fin 4 → Fin (n+1)) ∘
      Atomic.slots = (fun _ : Fin 1 => t.succ) := funext (Fin.cases rfl fun i => i.elim0)
  rw [eq]
  apply body.impI.allI.enlarge _ le_rfl
  simp only [tr,price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end


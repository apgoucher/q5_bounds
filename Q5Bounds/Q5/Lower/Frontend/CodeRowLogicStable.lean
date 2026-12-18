import Q5Bounds.Q5.Lower.Frontend.CodeRowTester
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistributionMap
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFees
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround

/-! # The two positions needing invariance under stack extension

The antecedent in tag 22 and the consequent of the consequent in
tag 24 both lie outside all quantifiers. Keep their actual paths in
the parsed formula. Syntactic sharing alone gives no permission to
move the evaluation of a subformula to another assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

def Position (Γ : List (HF.Formula n)) (k : Nat) (a x : Fin n) : Prop :=
  if k = 2 then ∃ b, Imp Γ a x b else ∃ b c d, Imp Γ a b c ∧ Imp Γ c d x

def step (k : Nat) (prior next : HF.Formula n) :=
  if k = 2 then prior.imp next else next.imp prior

def Stable (ps : List (HF.Formula 5)) (k : Nat) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps →
    Tester MatrixEval.RejectPath.Inst.bad Γ f → Pf Γ (numeralF (f 5) (20+k)) 0 →
    ∀ x, Position Γ k (f 10) x →
    ∀ h τ, Pf Γ (.mem h (f (site 2))) 0 → Pf Γ (ordered h (f 9) τ) 0 →
    Pf Γ (.mem τ (f (site 2))) 0 →
    Pf Γ (step k (sat (f (site 2)) (f (site 3)) x (f 9))
      (sat (f (site 2)) (f (site 3)) x τ)) (2^234)

private theorem shiftImp (i : Force.extend g Γ Δ) (h : Imp Γ a x y) :
    Imp Δ (g a) (g x) (g y) := by
  obtain ⟨t,r,nx,ny,tag,outer,inner⟩ := h
  exact ⟨g t,g r,MP.numMap i nx,MP.numMap i ny,MP.Tag.mapLit i tag,
    MP.Tag.mapPair i outer,MP.Tag.mapPair i inner⟩

theorem Position.map (h : Position Γ k a x) (i : Force.extend g Γ Δ) :
    Position Δ k (g a) (g x) := by
  unfold Position at *
  split <;> rename_i eq
  · rw [if_pos eq] at h
    obtain ⟨b,q⟩ := h
    exact ⟨g b,shiftImp i q⟩
  · rw [if_neg eq] at h
    obtain ⟨b,c,d,p,q⟩ := h
    exact ⟨g b,g c,g d,shiftImp i p,shiftImp i q⟩

def each (k : Nat) (U D σ x : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ)
    (.all (.imp (ordered 1 σ.succ.succ 0)
      (step k (sat U.succ.succ D.succ.succ x.succ.succ σ.succ.succ)
        (sat U.succ.succ D.succ.succ x.succ.succ 0)))))

theorem Stable.every (s : Stable ps k) (e : Force.extend f seeded Γ)
    (paid : Paid Γ ps) (test : Tester MatrixEval.RejectPath.Inst.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) (20+k)) 0)
    (h : Position Γ k (f 10) x) :
    Pf Γ (each k (f (site 2)) (f (site 3)) (f 9) x) (2^234+8500) := by
  let U := f (site 2)
  let p := HF.Formula.mem 0 U.succ
  let q := ordered 1 (f 9).succ.succ 0
  let r := HF.Formula.mem 0 U.succ.succ
  let Δ := p :: Γ.map (rename Fin.succ)
  let Θ := q :: Δ.map (rename Fin.succ)
  have i := Force.comp (Strong.bind Γ p) (Strong.bind Δ q)
  have head : Pf Δ p 0 := get List.mem_cons_self
  have added : Pf Θ r 8448 := liveStack (h:=1) (x:=(f 9).succ.succ) (τ:=0)
    (decoderGround.map (Force.comp e i)) (carry (Force.comp e i) liveAssignment)
    (Strong.raise q head) (get List.mem_cons_self)
  have j := Force.comp i (Force.addContext Θ r)
  have tag' := MP.Tag.mapLit j tag
  have out := s (Force.comp e j) (paid.map j) (test.map j) tag' _ (h.map j) 1 0
    (extra r (Strong.raise q head)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have result := out.inlineProof added
  apply result.impI.allI.impI.allI.enlarge
  · by_cases b : k = 2 <;>
      simp only [price,p,q,Strong.K,Function.comp_apply,id_eq,step,b,↓reduceIte,depth,satDepth,
        DecoderLookup.orderedDepth] <;> omega
  · decide

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end

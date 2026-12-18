import Q5Bounds.Q5.Lower.Frontend.CodeTotalBuild
import Q5Bounds.Q5.Lower.Frontend.CodeBoundedWitness

/-! # One common step, including the final application at the high level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Goal done Hit renIn)
open Order.Compose.Rank (Layer)
open Decide
variable {ν α β : Fin n}
open Order.Compose (lowerOfIn lowerBound lowerDepth)
variable {L : Fin n}

structure Inputs (Γ : List (HF.Formula n)) (t : Target) (b M G T : Fin n) : Prop where
  high : CheckRank.Frame Γ b M
  law : Pf Γ (graph t G M T) 0
  closed : Pf Γ (Reverse.pairClosure M) 0
  pairs : Order.pairLaw n ∈ Γ
  sep : Order.closed n (PathSeparate.sepF (imagePredicate t)) ∈ Γ
  matchesAt : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ ν, Pf Δ (.mem ν (f b)) 24 → Below Δ (f G) ν →
      ∀ v, Pf Δ (inLevelF v ν) 24 → Pf Δ (image t (f G) (f T) ν v) (2^230)

theorem Inputs.map (a : Inputs Γ t b M G T) (i : Force.extend f Γ Δ) :
    Inputs Δ t (f b) (f M) (f G) (f T) := by
  have r : Pf Δ (Reverse.pairClosure (f M)) 0 := carry i a.closed
  refine ⟨a.high.map i,carryGraph i a.law,r,Graph.carryPair i a.pairs,?_,?_⟩
  · have h := i _ a.sep
    rw [Order.closed, Line.rename_comp, show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
      from funext (fun j => j.elim0)] at h
    exact h
  · intro l Θ g j
    have u := a.matchesAt (comp i j)
    simp only [Function.comp_apply] at u
    exact u

private theorem Inputs.advance (a : Inputs Γ t b M G T)
    (s : Stage Γ b M α) (prev : Pf Γ (previous G b α) 0)
    (l : Pf Γ (inLevelF x α) 0) (va : Pf Γ (.mem ν α) 24)
    (vb : Pf Γ (.mem ν b) 24) (bd : Pf Γ (Order.Compose.bounded x ν) 24) :
    Pf Γ (value G α x) (2^234) := by
  refine build s a.law a.closed a.pairs a.sep l va vb bd ?_
  intro m Δ f i v h
  have u : Below Γ G ν := by
    intro r Θ g j
    exact usePrev prev s.layer a.high va vb j
  exact a.matchesAt i (f ν) (carry i vb) (u.map i) v h

/-- Open the rank bound once. Even the extra cut on ν∈b transports
both receipts from that opening by the same context map. -/
theorem Inputs.step (a : Inputs Γ t b M G T)
    (s : Stage Γ b M α) (prev : Pf Γ (previous G b α) 0)
    (l : Pf Γ (inLevelF x α) 0) : Pf Γ (value G α x) (2^234+51) := by
  have u := lowerOfIn (s.layer.ground.uniformAt s.layer.ordinal) l
  refine pad (Witness.use (Q:=value G α x) (e:=2^234+3) u ?_
    ((valueSize ..).trans (by decide)) ?_) (by decide)
  · have k := lowerDepth x α
    rw [lowerBound,depth_ex] at k
    omega
  intro m Δ f i ν w
  rw [renValue]
  have b₀ := s.smaller i ν w.mem
  have j := Force.addContext Δ (.mem ν (f b))
  have r := w.map j
  have p := carry i prev
  rw [renPrev] at p
  have e := (a.map i).map j
  refine cite (Q:=value (f G) (f α) (f x)) (e:=2^234) b₀ (of_decide_eq_true rfl) ((valueSize ..).trans (by decide)) ?_
  exact e.advance ((s.map i).map j) (extra _ p)
    (extra _ (Order.Compose.Rank.carryIn i l)) r.mem (get List.mem_cons_self) r.bounded

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end

import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRankAtHeight

/-! # The seed belongs to the image of the domain

Apply only the transferred implication into the domain at s. Its two guards say that s
is a subset of the image of λ and has order type λ. The same image
of D used in this equation witnesses a hit in the graph of the trace. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take pad ap move specialize R)
open Measure.Seed
open Superhuge (subset bijective mapOn)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {j l s J x y p : Fin n}
    {ρ : Fin 7 → Fin n}

open Two (orderType)

def receives (D k l : Fin n) : HF.Formula n :=
  .all (.imp (andF (subset 0 l.succ) (orderType 0 k.succ)) (.mem 0 D.succ))

namespace Inclusion
variable {D' L' : Fin n}

-- Slots are the trace, D, its image, λ, the image of λ and the seed.
private def tests : List (HF.Formula 6) :=
  [entry 0 1 2,receives 2 3 4,subset 5 4,orderType 5 3]

private theorem small : ∀ q ∈ tests, depth q ≤ 1024 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem atSeed : Pr tests (hit 0 5 1) 100 := by
  have image : Pr tests (entry 0 1 2) 0 := take List.mem_cons_self
  have law : Pr tests (receives 2 3 4) 0 := take (List.get_mem tests (1 : Fin 4))
  have sub : Pr tests (subset 5 4) 0 := take (List.get_mem tests (2 : Fin 4))
  have otp : Pr tests (orderType 5 3) 0 := take (List.get_mem tests (3 : Fin 4))
  have test : Pr tests (.imp (andF (subset 5 4) (orderType 5 3)) (.mem 5 2)) 2 :=
    specialize law 5 (small _ (List.get_mem tests (1 : Fin 4)))
  have body := sub.andI otp (by decide +kernel)
  have mem : Pr tests (.mem 5 2) 27 := pad (ap test body) (by decide)
  let P : HF.Formula 7 := andF (entry 1 2 0) (.mem 6 0)
  have a : Pr tests (ex P) 63 :=
    Deriv.exI 2 (image.andI mem (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact pad a (by decide)

attribute [local irreducible] tr

theorem domainHit {m : Fin n} (laws : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (liveD : Pf Γ (Force.named w D') T) (liveL : Pf Γ (Force.named w L') T)
    (liveM : Pf Γ (Force.named w m) T)
    (image : Pf Γ (tr w p (three (ρ 5) (ρ 4) D') (entry 0 1 2)) h)
    (law : Pf Γ (tr w p (three D' m L') (receives 0 1 2)) h)
    (sub : Pf Γ (tr w p (two (ρ 6) L') (subset 0 1)) h)
    (otp : Pf Γ (tr w p (two (ρ 6) m) (orderType 0 1)) h)
    (room : 2*T ≤ h) : Pf Γ (tr w p ρ (hit 5 6 4)) (h+2000) := by
  let σ : Fin 6 → Fin n := Fin.cases (ρ 5) (Fin.cases (ρ 4) (Fin.cases D'
    (three m L' (ρ 6))))
  have env : Bundle.Ready Γ w p σ tests h := by
    refine ⟨⟨fun q i => ?_⟩,vp,?_⟩
    · simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at i
      rcases i with rfl|rfl|rfl|rfl
      · rw [show entry (0 : Fin 6) 1 2 = rename (three 0 1 2) (entry 0 1 2)
          from rfl,Force.trRename,SetArithmetic.three_map]
        exact image
      · rw [show receives (2 : Fin 6) 3 4 = rename (three 2 3 4) (receives 0 1 2)
          from rfl,Force.trRename,SetArithmetic.three_map]
        exact law
      · rw [show subset (5 : Fin 6) 4 = rename (two 5 4) (subset 0 1) from rfl,
          Force.trRename,SetArithmetic.two_map]
        exact sub
      · rw [show orderType (5 : Fin 6) 3 = rename (two 5 3) (orderType 0 1) from rfl,
          Force.trRename,SetArithmetic.two_map]
        exact otp
    · exact Fin.cases (names 5) (Fin.cases (names 4) (Fin.cases liveD
        (Fin.cases liveM (Fin.cases liveL (fun _ => names 6)))))
  have t := env.force atSeed le_rfl (fun a i => (small a i).trans (by decide)) laws room
  rw [hit,Force.trRename,SetArithmetic.three_map] at t ⊢
  exact t

end Inclusion

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end

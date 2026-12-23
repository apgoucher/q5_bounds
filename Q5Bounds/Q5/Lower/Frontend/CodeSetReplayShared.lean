import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstFrame

/-! # Paying for a list of supplied laws by maximum height

Introduce each expensive law as a raw assumption. Transport the set
proof using only the cheap supply and those assumptions, then discharge
each assumption by a separate cut. The rank check at every cut involves
the same final conclusion, even for a long list of laws.
-/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction.Line (read)
open Source (Deduction)
open RawAccessibleNames (guard)
variable {n k r d h b : Nat} {F : Ctx} {Γ : Assumptions F}
    {Δ Φ : List (HF.Formula n)} {p : HF.Formula n} {ρ : Fin n → Raw F}

theorem Deriv.transportSplit (a : Deriv (Δ ++ Φ) p r d) (room : r ≤ k)
    (base : Supply Γ ρ Φ k b)
    (laws : ∀ u ∈ Δ, Deduction Γ (read u ρ) k h)
    (cost : ∀ u ∈ Δ, price u ≤ k) (goal : price p ≤ k) :
    Deduction Γ (read p ρ) k (max h (b+d) + 3*Δ.length) := by
  induction Δ generalizing Φ Γ b h with
  | nil =>
    exact (a.transport room base).enlarge le_rfl (by omega)
  | cons u Δ ih =>
    have body : Deriv (Δ ++ u :: Φ) p r d := by
      apply a.weaken
      intro v hv
      simp only [List.mem_append,List.mem_cons] at hv ⊢
      rcases hv with (h | h) | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    have small := (readPrice u ρ).trans (cost u List.mem_cons_self)
    have target := (readPrice p ρ).trans goal
    have sub := ih (h:=h+1) body (base.assume u)
      (fun v mv => (laws v (List.mem_cons_of_mem _ mv)).weaken _)
      (fun v mv => cost v (List.mem_cons_of_mem _ mv))
    apply ((laws u List.mem_cons_self).cut sub).enlarge
    · rw [formulaRank]; omega
    · rw [List.length_cons]; omega

theorem Deriv.transportShared (a : Deriv Δ p r d) (room : r ≤ k)
    (s : Supply Γ ρ Δ k h) (live : ∀ i, Deduction Γ (guard (ρ i)) k b)
    (cost : ∀ u ∈ Δ, price u ≤ k) (goal : price p ≤ k) :
    Deduction Γ (read p ρ) k (max h (b+d) + 3*Δ.length) := by
  have core : Supply Γ ρ [] k b := ⟨live,fun _ h => False.elim (List.not_mem_nil h)⟩
  have a' : Deriv (Δ ++ []) p r d := by rw [List.append_nil]; exact a
  exact a'.transportSplit room core s.facts cost goal

namespace GraphCollect.Assemble.Gap.Early.Index.DC
open CodeInduction
open GraphKit (ambient depth)
open Hierarchy.FirstHead (bad)
open Stored (D)

private theorem closeShared {Θ : List (HF.Formula 3)} {u : HF.Formula 3}
    (s : Supply tables positioned Θ Force.K h)
    (cost : ∀ v ∈ Θ, price v ≤ Force.K)
    (proof : Force.Pf Θ (u.imp .bot) d)
    (budget : max h (24+d) + 3*Θ.length ≤ ceiling)
    (size : depth u ≤ 623) :
    D tables (ambient (u.imp .bot) positioned) ceiling := by
  have q : price (u.imp .bot) ≤ Force.K := by
    rw [price,depth,depth]; unfold Force.K; omega
  have t := proof.transportShared le_rfl s liveAtTables cost q
  rw [Line.read_ambient] at t
  exact t.enlarge le_rfl budget

/-- A pure exclusion proof at the actual carrier, order and first rank.
All closed induction instances and the first-stage order law may be
supplied at the same high bound. -/
theorem noContainerOfShared {Θ : List (HF.Formula 3)}
    (s : Supply tables positioned Θ Force.K h)
    (cost : ∀ u ∈ Θ, price u ≤ Force.K)
    (proof : Force.Pf Θ ((bad 2).imp .bot) d)
    (budget : max h (24+d) + 3*Θ.length ≤ ceiling) :
    D tables (ambient ((bad 2).imp .bot) positioned) ceiling := by
  exact closeShared s cost proof budget (Hierarchy.FirstHead.badDepth (2 : Fin 3))

end GraphCollect.Assemble.Gap.Early.Index.DC
end Q5Bounds.Frontend.SetProof

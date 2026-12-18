import Q5Bounds.Q5.Lower.Frontend.CodeGroundList
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectOpen

/-! # Carrying the same registrations into the two open graph scopes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundRules
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical (context)
open CodeInduction
open CodeInduction.ForcedFinish.Link.Accept.Natural (shift)
open GraphKit (ambient)
open Force (K Pf)

variable {F : Ctx} {Δ : Assumptions F} {n d h : Nat}
  {Γ : List (HF.Formula n)} {rs : List Rule} {ρ : Fin n → Raw F}

def Funded (Δ : Assumptions F) (rs : List Rule) (h : Nat) : Prop :=
  ∀ r ∈ rs, Deduction Δ (ambient r.sentence Fin.elim0) K h

theorem atInput (rs : List Rule) : Funded context rs (2^253+4700) := by
  intro r _
  exact r.proof.enlarge (r.rankOk.trans (by decide)) r.heightOk

theorem Funded.fresh (a : Funded Δ rs h) (p : Form (.raw :: F)) :
    Funded (p :: liftHyps .raw Δ) rs (h+2) := by
  intro r i
  have t := (a r i).lift .raw
  rw [shift] at t
  have e : (fun j : Fin 0 => (Fin.elim0 j : Raw F).weakenFree Kind.raw) =
      Fin.elim0 := funext fun i => i.elim0
  rw [e] at t
  exact t.weaken _

theorem opened (rs : List Rule) : Funded GraphCollect.opened rs (2^253+4704) :=
  ((atInput rs).fresh _).fresh _

def extendBy (rs : List Rule) (Γ : List (HF.Formula n)) :=
  rs.map (fun r => Order.closed n r.sentence) ++ Γ

theorem ready (rs : List Rule) (Γ : List (HF.Formula n)) : Ready (extendBy rs Γ) rs :=
  fun _ hr => List.mem_append_left _ (List.mem_map_of_mem
    (f:=fun r => Order.closed n r.sentence) hr)

/-- The pure proof may use all of the new laws and all of the original
hypotheses under the very same assignment. -/
theorem Funded.supply (a : Funded Δ rs h) (b : Supply Δ ρ Γ K d) :
    Supply Δ ρ (extendBy rs Γ) K (max h d) := by
  refine ⟨fun j => (b.live j).enlarge le_rfl (le_max_right ..), ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with i | i
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp i
    rw [Order.closed, Line.read_rename, Line.read_ambient,
      show ρ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun j => j.elim0]
    exact (a r hr).enlarge le_rfl (le_max_left ..)
  · exact (b.facts _ i).enlarge le_rfl (le_max_right ..)

theorem Funded.run {X : HF.Formula n} {e : Nat}
    (a : Funded Δ rs h) (b : Supply Δ ρ Γ K d)
    (p : Pf (extendBy rs Γ) X e) : Deduction Δ (ambient X ρ) K (max h d + e) := by
  rw [← Line.read_ambient]
  exact p.transport le_rfl (a.supply b)

end Q5Bounds.Frontend.SetProof.GroundRules
end

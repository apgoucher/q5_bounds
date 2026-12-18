import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionOpen
import Q5Bounds.Q5.Lower.Frontend.CodeInitialOrder

/-! # Exclusion in the seven-name graph context

Only the contradiction with one concrete, bounded failure is needed.
The local argument receives the graph at the actual witness assignment,
the first order law, and any additional paid inputs under that assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit
open GraphKit.Premise (atIndex)
open Force (Pf K pad carry comp)
open Measure.Pinned (registered)
open Hierarchy.FirstHead (bad)
open Source.Forcing.Realize.Critical (container)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private theorem costs {n} (E : Fin n) (P : HF.Formula 2) (s : depth P ≤ 510)
    (p : HF.Formula n) (hp : p ∈ [registered E (.move (ex P)),registered E (.reflect P),
      registered E (.move (boundedBy P))]) : price p ≤ K := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  all_goals
    apply capGap
    rw [registered,depth_rename]
    apply (Clause.depth_law _).trans
    simp only [Clause.complexity,Clause.arity,boundedBy,depth_and,depth_ex,depth,depth_rename]
    omega

theorem priceTests {n} (E : Fin n) (p : HF.Formula n) (hp : p ∈ testsAt E) : price p ≤ K :=
  costs E container short p hp

def Challenge (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex Orders.both (f 5)) (2^241) →
    ∀ p t η r x C D T, LocalFailure Γ (f 1) (f 5) p t η r x C D T → Pf Γ .bot (2^251)

theorem pure {Θ Φ : List (HF.Formula 7)}
    (c : Initial.Context Θ 0 1 2 3 4 5 6)
    (o : Pf Θ (atIndex Orders.both 5) (2^241)) (body : Challenge Φ) :
    Pf (testsAt 0 ++ Φ ++ Θ) ((bad 5).imp .bot) (2^252) := by
  let Ξ := testsAt 0 ++ Φ ++ Θ
  have j : Force.extend id Θ Ξ := by
    intro p hp
    rw [renameId]
    exact List.mem_append_right _ hp
  have i : Force.extend id Φ Ξ := by
    intro p hp
    rw [renameId]
    exact List.mem_append_left _ (List.mem_append_right _ hp)
  have inc : ∀ p ∈ testsAt (0 : Fin 7), p ∈ Ξ :=
    fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  refine pad (eliminate (d:=2^251) (c.toCore.map j) inc ?_) (by decide)
  intro n Γ f h
  have ord := carry (comp j h) o
  rw [renIndex] at ord
  exact body (comp i h) (c.map (comp j h)) ord

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end

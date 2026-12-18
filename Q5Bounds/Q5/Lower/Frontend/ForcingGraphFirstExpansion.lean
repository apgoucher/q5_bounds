import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstMember
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedCut
import Q5Bounds.Q5.Lower.Frontend.CodeChainInput

/-! # From the equality expansion at the actual site to localization

Two closed instances of ordinary induction are paid before opening the
tables. They yield reflexivity and transitivity on the active children of
the names. Equality substitution then applies to the unrestricted DC test.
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

open Foundation.AtomicInduction (Predicate reflexiveTest transitiveTest instanceFor
  progressFor moveIH reflexivity transitivity)
open Source.Forcing.Realize.Critical (context)
open Hierarchy.FirstHead (withCheck withLength locate)
open Atoms.EqLogic (Expansion)
open Line.Ground (inductionF)
open Foundation.Chain (box atomicProof twice)
open GraphKit (ambient)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {Ω : List (HF.Formula 0)}

def schema (A : Predicate) :=
  box (box (Foundation.Chain.atomic A site))

def add (Ω : List (HF.Formula 0)) :=
  Foundation.close (inductionF (schema reflexiveTest)) ::
  Foundation.close (inductionF (schema transitiveTest)) :: Ω

theorem fitsSchema (A : Predicate) : depth (schema A) ≤ 2^251 :=
  twice (u:=Foundation.Chain.atomic A site) ((A.small _ _).trans (by decide))

theorem addPaid (a : Grounded Ω) : Grounded (add Ω) := by
  intro P h
  rcases List.mem_cons.mp h with rfl|h
  · exact (GroundRules.inductionAt (schema reflexiveTest) (by decide) (fitsSchema _)).enlarge (by decide) (by decide)
  rcases List.mem_cons.mp h with rfl|h
  · exact (GroundRules.inductionAt (schema transitiveTest) (by decide) (fitsSchema _)).enlarge (by decide) (by decide)
  exact a P h

private theorem growWorld : Force.extend id (world Ω) (world (add Ω)) := by
  intro P h
  rw [renameId]
  rcases List.mem_cons.mp h with rfl|h
  · exact .head _
  rcases List.mem_cons.mp h with rfl|h
  · exact .tail _ (.head _)
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  apply List.mem_map_of_mem
  rcases List.mem_cons.mp hp with rfl|hp
  · exact .head _
  rcases List.mem_cons.mp hp with rfl|hp
  · exact .tail _ (.head _)
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  apply List.mem_map_of_mem
  simp only [failureFrame,add,List.map_cons,List.cons_append,List.mem_cons] at hv ⊢
  tauto

private theorem liftFrame : Force.extend (Fin.succ ∘ Fin.succ) (failureFrame Ω) (world Ω) :=
  comp (f:=Fin.succ) (g:=Fin.succ) (Δ:=withLength (failureFrame Ω))
    (fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i)))
    (fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i)))

private theorem ground (A : Predicate) (inList : Foundation.close (inductionF (schema A)) ∈ Ω) :
    Pf (world Ω) (instanceFor A site) (2^243) := by
  apply atomicProof A (failureEq.map liftFrame)
  refine Foundation.reopen ?_ (by decide) ?_
  · rw [Line.Ground.depth_induction]
    exact (Nat.add_le_add_right (fitsSchema A) 5).trans (by decide)
  · let P := Foundation.close (inductionF (schema A))
    have h : Order.closed 3 P ∈ failureFrame Ω := .tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem inList)))))))
    have u := liftFrame _ h
    rw [Order.closed,Line.rename_comp,show (Fin.succ ∘ Fin.succ : Fin 3 → Fin 5) ∘
      (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0] at u
    exact u

private theorem atNew {A : Predicate} {f : Fin 5 → Fin n}
    (e : Force.extend f (world Ω) Γ) (h : Pf (world Ω) (instanceFor A site) (2^243)) :
    Pf Γ (instanceFor A (site.map f)) (2^243) := by
  have t := carry e h
  simp only [instanceFor,progressFor,rename,moveIH,A.move] at t ⊢
  exact t

theorem locateOfExpansion (a : FundedOrder) (paid : Grounded Ω)
    (o : Force.Preorder (world Ω) site) (s : Expansion (world Ω) site) :
    Stored.D tables (ambient locate positioned) ceiling := by
  have t : Force.Preorder (world (add Ω)) site := o.map growWorld
  have u : Expansion (world (add Ω)) site := s.map growWorld
  refine locateOfData a (addPaid paid) t ⟨Atoms.Equation.lawsAt t u,u,?_⟩
  intro m Δ f i
  exact ⟨reflexivity (t.map i) (u.map i) (atNew i (ground reflexiveTest (.head _))),
    transitivity (t.map i) (u.map i) (atNew i (ground transitiveTest (.tail _ (.head _))))⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end


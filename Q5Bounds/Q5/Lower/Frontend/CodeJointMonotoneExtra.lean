import Q5Bounds.Q5.Lower.Frontend.CodeJointArithmetic

/-! # Supplying additional closed Separation laws at a single joint site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Mono
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force DecoderArithmetic
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
variable {Ω : List (HF.Formula 1)} {ps : List (HF.Formula 5)}

open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

namespace Extra

def install (ps : List (HF.Formula 5)) (Ω : List (HF.Formula 1)) :=
  ps.map (fun p => closedAtInput (Filter.law p)) ++ Ω

def row (ps : List (HF.Formula 5)) :=
  ps.map (fun p => Order.closed 5 (RawSeparate.sepF p)) ++ Commutative.rowTheory 5

theorem background (s : ∀ p ∈ ps, depth p ≤ 9000) (h : Background Ω) :
    Background (install ps Ω) := by
  intro a i
  rcases List.mem_append.mp i with i | i
  · obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
    exact h.consClosed (Filter.atSetup (s p j)) (by decide) (by decide) _ List.mem_cons_self
  exact h _ i

theorem contains (ps : List (HF.Formula 5)) (Ω : List (HF.Formula 1)) :
    ∀ p ∈ ps, closedAtInput (Filter.law p) ∈ install ps Ω :=
  fun _ i => List.mem_append_left _
    (List.mem_map_of_mem (f:=fun p => closedAtInput (Filter.law p)) i)

theorem depthSeparation (p : HF.Formula 5) :
    depth (Order.closed 5 (RawSeparate.sepF p)) = depth p + 16 := by
  rw [Order.closed,depth_rename]
  simp only [RawSeparate.sepF,Atoms.Equation.closeFive,depth_ex,depth_and,depth_rename,depth]
  omega

theorem rowDepth (s : ∀ p ∈ ps, depth p ≤ 210) :
    ∀ a ∈ row ps, depth a ≤ 2^246 := by
  intro a i
  rcases List.mem_append.mp i with i | i
  · obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
    rw [depthSeparation]
    have k := s p j
    omega
  exact Commutative.rowDepth 5 a i

/-- Additional ground formulas may occur anywhere after the two leading
arithmetic laws. In particular an image law can intervene. -/
theorem assemble (s : ∀ p ∈ ps, depth p ≤ 210)
    (h : ∀ p ∈ ps, closedAtInput (Filter.law p) ∈ Ω)
    (i : Nonempty (SitePlan (Joint.theoryAt Ω)))
    (o : Orders (Joint.augment Ω)) (r : Row.Input.Remaining (row ps)) :
    SetupProofs (withCollection (base (full (Joint.augment Ω)))) (row ps) := by
  have ready : Filter.Ready (above (Joint.augment Ω)) := Filter.Bounded.ready (Orders.bounded o)
  have k := ready.fixed
  have diff := Orders.extra o Difference.small (.tail _ List.mem_cons_self)
  have comm := Orders.extra o Commutative.small List.mem_cons_self
  have old : ∀ p ∈ Commutative.rowTheory 5, p ∈ row ps :=
    fun _ j => List.mem_append_right _ j
  refine ⟨i,Commutative.fromRow old r,rowDepth s,?_,equationsAt k⟩
  intro a j
  rcases List.mem_append.mp j with j | j
  · obtain ⟨p,u,rfl⟩ := List.mem_map.mp j
    rw [Order.closed,Force.trRename,
      show progressSlots ∘ Fin.elim0 = Fin.elim0 from funext fun z => z.elim0]
    exact Orders.extra o (s p u) (.tail _ (.tail _ (h p u)))
  exact Commutative.forcedRow k ready.separated diff comm a j

end Extra

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Mono
end

import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathDense
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionChoose

/-! # Every legal successor belongs to the recorded range -/
set_option pp.maxSteps 1600
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing.Dependent (openEx)
open HeadForcing.Normal (takeMember takeRight)
open Atoms.EqLogic (memAt)
open Decide (denyMem carryNotMem)
open private Q5Bounds.Choice.SetForcing.Paths.pathF Q5Bounds.Choice.SetForcing.Paths.pickF Q5Bounds.Choice.SetForcing.Paths.availableF
  from Q5Bounds.Choice.LongPaths
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q i b η Y B F S T t : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def rest : HF.Formula 7 :=
  andF (entry 4 0 2) (ex (andF (.mem 0 7) (andF (entry 6 0 3)
    (.all (.imp (.mem 0 1) (.imp (Q5Bounds.Choice.SetForcing.Paths.availableF 5 6 7 2 0) .bot))))))

theorem nextMember (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (h : Pf Γ (nextAt w p i b Y B F S) d) :
    Pf Γ (memAt w p b Y) (max d (2^245)+5000) := by
  let N := max d (2^245)
  have sm := nextDepth.trans (by decide : 76 ≤ 140)
  refine pad (Decide.regular (σ:=two b Y) (d:=N+4100) A vp (.mem 0 1) (by decide) ?_)
    (by unfold N Force.T; omega)
  intro m Δ f j v vv low deny
  rw [SetArithmetic.two_map] at deny
  have v' := carryValid j vp
  have yes := carry j h
  rw [nextMap] at yes
  have now := descend (a:=nextF) (O.map j) .arrow sm v' vv (pad low (by decide)) yes
  let P := Q5Bounds.Choice.SetForcing.Paths.pathF (3:Fin 7) 4 6 5 0 1
  let Q := andF (HF.Formula.mem (2:Fin 7) 3) rest
  have sz : depth (andF P Q) ≤ 140 := by
    change depth (ex (andF P Q)) ≤ 140 at sm
    rw [GraphKit.depth_ex] at sm; omega
  refine pad (openEx (a:=andF P Q) (e:=N+1600) (O.map j) vv sm now ?_)
    (by unfold N; omega)
  intro l Λ g r q s vq qv both
  have j₁ := comp j r
  have vq' := pad vq (by decide : 0 ≤ 512)
  refine pad (takeRight (a:=P) (b:=Q) (e:=N+1300) (O.map j₁) vq' sz both ?_)
    (by unfold N; omega)
  intro u Ξ y z t vt tq chosen
  have j₂ := comp j₁ z
  have vt' := pad vt (by decide : 0 ≤ 512)
  have v₁ := carryValid (comp r z) vv
  have q₁ := carryValid z vq'
  have edge₁ := carryEdge z qv
  have tv := chainJoin (O.map j₂) v₁ q₁ vt' tq edge₁
  refine pad (takeMember (j:=2) (u:=3) (b:=rest) (e:=N+1000) (A.map j₂) (O.map j₂)
    vt' (by decide +kernel) chosen ?_) (by unfold N; omega)
  intro k Θ a l' x vx xt member _
  have back := comp (comp r z) l'
  have v₂ := carryValid back vv
  have t₂ := carryValid l' vt'
  have live := pad vx (by decide : 0 ≤ 512)
  have edge₂ := carryEdge l' tv
  have xv := chainJoin (O.map (comp j back)) v₂ t₂ live xt edge₂
  have denied := carryNotMem back deny
  exact pad (denyMem live xv denied member) (by unfold N; omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

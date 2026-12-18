import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionAllocation
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionWrite

/-! # Delivering a chosen checked value from the concrete path -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Site Pf edge checkAt pad ap carry comp carryValid carryEdge)
open GraphKit (depth depth_rename)
open DC.First
open HeadForcing.Dependent (Link)
open HeadForcing.Dependent.Transition (pairAt link)
open Hierarchy.FirstHead (renameAtomic)
open Atoms.Equation (child joinIntro)
open Decide.Graph (carryPair)

variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q i a b η Y B F S H T t : Fin n}

/-- The checked index and the active value fit the two supports used
at allocation. They need not be available at allocation time. -/
theorem Allocated.insert (tab : Allocated Γ w t η q Y B F S T)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (unq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512) (low : Pf Γ (edge w p q) (2^246))
    (parent : Pf Γ (checkAt t η) 512) (lt : Pf Γ (.mem a η) 512) (ck : Pf Γ (checkAt i a) 512)
    (y : Pf Γ (Atoms.EqLogic.active w p b Y) 512) (go : Pf Γ (nextAt w p i b Y B F S) d) :
    Pf Γ (Link w p T i b) (max d (2^248)+9000) := by
  obtain ⟨I,H,bi,gr,u⟩ := tab.witnesses
  obtain ⟨D,M,L,ε,bd,mix,union,c⟩ := gr.data
  have ix := Decide.Graph.realiseAt w p E pair zero unq parent lt ck
  have xI := (Atoms.Equation.child (w:=w) (D:=I) (s:=p) (u:=i)
    (Order.extra (Atoms.EqLogic.active w p i t) bi) (Force.get List.mem_cons_self)).inlineProof ix
  have yD := (Atoms.Equation.child (w:=w) (D:=D) (s:=p) (u:=b)
    (Order.extra (Atoms.EqLogic.active w p b Y) bd) (Force.get List.mem_cons_self)).inlineProof y
  have xl := joinIntro union (E.leftMem mix) xI
  have yl := joinIntro union (E.rightMem mix) yD
  have sz := Source.Forcing.Realize.Critical.forceDepth (entry 0 1 2)
    p w.carrier w.order (three T i b)
  have n₂ : depth (entry (0:Fin 3) 1 2) = 24 := by decide +kernel
  rw [n₂] at sz
  refine pad (c.withPair (Q:=Link w p T i b) (d:=max d (2^248)+8000)
    (k:=2^246) A O E pair vp (pad xl (by decide)) (pad yl (by decide))
    (sz.trans (by decide)) ?_) (by omega)
  intro m Δ f j z pr room
  have moved := carry j go
  rw [nextMap] at moved
  let e := max d (2^248)+6200
  have result := write (d:=e) (carryName u j) (A.map j) (O.map j) (carryPair j pair)
    (carryValid j vp) (pad (carryEdge j low) (by unfold e; omega))
    (pad (carry j lt) (by unfold e; omega)) (pad (Decide.carryCheck j ck) (by unfold e; omega))
    (pad pr (by unfold e; omega)) (pad moved (by unfold e; omega))
    (fun l v r a b => pad (room l v r a b) (by unfold e; omega))
  unfold Link tr
  rw [renameAtomic,SetArithmetic.three_map]
  exact pad result (by unfold e; omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

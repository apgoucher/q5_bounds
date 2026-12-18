import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathMember
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionCandidate

/-! # Publishing every forced legal move at each checked index

A fresh representative for the value may be chosen after the
refinement. Only the literal child enters the bounded table.
The final entry refers again to the caller's original value.
-/
set_option pp.maxSteps 1600
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing.Dependent (Link)
open HeadForcing.Dependent.Transition
open private accompany from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionCandidate
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q i b η a Y B F S T t : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Allocated.toLink (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (pq : Pf Γ (edge w p q) (2^245))
    (parent : Pf Γ (checkAt t η) 512) (lt : Pf Γ (.mem a η) 512) (ck : Pf Γ (checkAt i a) 512)
    (yes : Pf Γ (nextAt w p i b Y B F S) d) :
    Pf Γ (Link w p T i b) (max d (2^248)+18000) := by
  let k := max d (2^248)
  have bound : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have sm := nextDepth.trans (by decide : 76 ≤ 140)
  have mem := nextMember C.A C.O vp yes
  refine pad (regularEx (σ:=three T i b) (d:=k+15000) (e:=k+17000) C.O bound ?_) (by unfold k; omega)
  intro m Δ f j v vv low take
  have mc := Foundation.carryMem j mem
  refine pad (Foundation.witness (k:=k+16000) mc vv (pad low (by decide)) ?_) (by unfold k; omega)
  intro u Θ g h r y vr rv act eq
  have back := comp j h
  have L := C.map back
  have v₁ := carryValid h vv
  have p₁ := carryValid back vp
  have q₁ := carryValid back vq
  have e₁ := carryEdge h low
  have rp := chainJoin L.O p₁ v₁ vr rv e₁
  have rq := chainJoin L.O q₁ p₁ vr rp (carryEdge back pq)
  have moves := carry back yes
  rw [nextMap] at moves
  have later := descend (a:=nextF) L.O .arrow sm p₁ vr (pad rp (by decide)) moves
  obtain ⟨forw,rev⟩ := accompany L.A vr eq (g (f i)) (g (f Y)) (g (f B)) (g (f F)) (g (f S)) (g (f T))
  have next := ap (forw.transfer L.A vr (by decide) sm) later
  have t₁ := Decide.carryCheck back parent
  have i₁ := Decide.carryCheck back ck
  have child := (tab.map back).insert L.A L.O L.E L.pair L.zero L.uniq vr
    (pad rq (by decide)) t₁ (carry back lt) i₁ act next
  have out := ap (rev.transfer L.A vr (by decide) bound) child
  refine pad (take h r vr (pad rv (by decide)) ?_) (by unfold k; omega)
  rw [SetArithmetic.three_map]
  exact pad out (by unfold k; omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

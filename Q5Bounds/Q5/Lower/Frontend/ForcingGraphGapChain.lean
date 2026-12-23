import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapPack
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapNext

/-! # Completing the chain of six stages
After the second reflection the source stages are x < u. Their
respective images are a < v. The final stage b is the image of a.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open Source.Forcing.Realize (dcStage)
open Source.Forcing.Realize.Critical (stageDepth)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R L : Fin n}
  {P : HF.Formula 1} {p q : HF.Formula n}

open Premise (atIndex)
variable {a b t : Fin n}

structure Second (Γ : List (HF.Formula n)) (E W R κ l L x a : Fin n) : Prop
    extends BaseRows Γ E W R κ l L where
  xw : Pf Γ (.mem x W) 128
  kx : Pf Γ (.mem κ x) 300
  mid : ∃ j, Pf Γ (entry E κ j) 0 ∧ Pf Γ (entry E j l) 0 ∧ Pf Γ (.mem j x) 128
  top : Pf Γ (atIndex dcStage l) 128
  px : Pf Γ (atIndex dcStage x) 128
  xa : Pf Γ (entry E x a) 0

theorem Second.map (s : Second Γ E W R κ l L x a) (i : Force.extend f Γ Δ) :
    Second Δ (f E) (f W) (f R) (f κ) (f l) (f L) (f x) (f a) := by
  have t := carry i s.px
  rw [renIndex] at t
  obtain ⟨j,start,edge,low⟩ := s.mid
  have r := carry i s.top
  rw [renIndex] at r
  exact ⟨s.toBaseRows.map i,carry i s.xw,carry i s.kx,
    ⟨f j,carry i start,carry i edge,carry i low⟩,r,t,carry i s.xa⟩

structure First (Γ : List (HF.Formula n)) (E W R κ l L x a u : Fin n) : Prop
    extends Second Γ E W R κ l L x a where
  uw : Pf Γ (.mem u W) 128
  xu : Pf Γ (.mem x u) 128
  pu : Pf Γ (atIndex dcStage u) 128

theorem First.map (s : First Γ E W R κ l L x a u) (i : Force.extend f Γ Δ) :
    First Δ (f E) (f W) (f R) (f κ) (f l) (f L) (f x) (f a) (f u) := by
  have t := carry i s.pu
  rw [renIndex] at t
  exact ⟨s.toSecond.map i,carry i s.uw,carry i s.xu,t⟩

theorem First.done (s : First Γ E W R κ l L x a u) (uv : Pf Γ (entry E u v) 0)
    (ab : Pf Γ (entry E a b) 0) : Pf Γ (Goal E) 1000 := by
  have aa := applyOne (stageDepth.trans (by decide)) s.send s.xa s.px
  have av := applyOne (stageDepth.trans (by decide)) s.send uv s.pu
  have bb := applyOne (stageDepth.trans (by decide)) s.send ab aa
  have ku := ordinalStep s.pu s.xu s.kx
  have ul := s.below s.uw s.pu
  obtain ⟨_,kj,jl,jx⟩ := s.mid
  have ju := ordinalStep s.pu s.xu jx
  have la := s.moveMem jl s.xa jx
  have aV := s.moveMem s.xa uv s.xu
  have ua := ordinalStep aa la ul
  have vb := s.moveMem uv ab ua
  exact s.close kj jl ju s.top s.pu (pad aa (by decide)) (pad av (by decide)) (pad bb (by decide))
    (pad ku (by decide)) (pad ul (by decide)) (pad la (by decide)) (pad aV (by decide))
    (pad vb (by decide)) uv ab

theorem First.finish (s : First Γ E W R κ l L x a u) : Pf Γ (Goal E) 1100 := by
  apply pad (openImage (h:=1050) (s.domainLeft s.uw) (goalDepth E) ?_) (by decide)
  intro m Δ f i v uv
  rw [renGoal]
  have t := s.map i
  apply pad (openImage (h:=1000) (t.call (t.moveMem t.xa t.left t.xw))
    (goalDepth (f E)) ?_) (by decide)
  intro n' Θ g j b ab
  rw [renGoal]
  exact (t.map j).done (v:=g v) (b:=b) (carry j uv) ab

theorem Second.finish (s : Second Γ E W R κ l L x a) (lt : Pf Γ (entry E l t) 0) :
    Pf Γ (Goal E) 1150 := by
  let context : Fixed Γ E W R l t := ⟨s.toArea,lt,s.top⟩
  apply pad (openStage (h:=1100) (context.next s.xa s.xw s.px) (goalDepth E) ?_) (by decide)
  intro m Δ f i u uw xu pu
  rw [renGoal]
  exact First.finish ⟨s.map i,uw,xu,pu⟩

private theorem backMember (s : BaseRows Γ E W R κ l L)
    (xy : Pf Γ (entry E x y) 0) (uv : Pf Γ (entry E u v) 0)
    (h : Pf Γ (.mem y v) d) : Pf Γ (.mem x u) (max d 124 + 1) := by
  have q := applyTwo (P:=.mem 0 1) (by decide) s.relate xy uv
  have r : Pf Γ ((HF.Formula.mem y v).imp (.mem x u)) 124 :=
    q.right (of_decide_eq_true rfl)
  exact pad (ap r h) (by omega)

theorem BaseRows.second (s : BaseRows Γ E W R κ l L)
    (lt : Pf Γ (entry E l t) 0) {b : Fin n}
    (k₁ : Pf Γ (entry E κ b) 0) (k₂ : Pf Γ (entry E b l) 0) :
    Pf Γ (Goal E) 1250 := by
  have mid := applyOne (stageDepth.trans (by decide)) s.send k₁ s.stageK
  have top := applyOne (stageDepth.trans (by decide)) s.send k₂ mid
  have bw := backMember s k₂ s.left s.old
  have bl := s.below bw mid
  have kb := backMember s k₁ k₂ bl
  let context : Fixed Γ E W R l t := ⟨s.toArea,lt,top⟩
  have stage := context.next k₂ (pad bw (by decide)) (pad mid (by decide))
  apply pad (openStage (h:=1200) stage (goalDepth E) ?_) (by decide)
  intro m Δ f i x xw bx px
  rw [renGoal]
  have h := s.map i
  have kx := ordinalStep px bx (show Pf Δ (.mem (f κ) (f b)) 130 from carry i kb)
  apply pad (openImage (h:=1150) (h.domainLeft xw) (goalDepth (f E)) ?_) (by decide)
  intro n' Θ g j a xa
  rw [renGoal]
  have v := carry j px
  have z := carry (Force.comp i j) top
  rw [renIndex] at v z
  have w : Second Θ _ _ _ _ _ _ (g x) a :=
    ⟨h.map j,carry j xw,pad (carry j kx) (by decide),
     ⟨g (f b),carry (Force.comp i j) k₁,carry (Force.comp i j) k₂,carry j bx⟩,z,v,xa⟩
  exact w.finish (t:=g (f t)) (carry (Force.comp i j) lt)

theorem BaseRows.gaps (s : BaseRows Γ E W R κ l L) : Pf Γ (Goal E) 1500 := by
  apply pad (openStep s.sendK (p:=Goal E) (h:=1300) (goalDepth E) ?_) (by decide)
  intro m Δ f i b k₁ k₂
  rw [renGoal]
  have c := s.map i
  apply pad (openImage (h:=1250) (c.call c.old) (goalDepth (f E)) ?_) (by decide)
  intro m' Θ g j t lt
  rw [renGoal]
  exact (c.map j).second lt (b:=g b) (carry j k₁) (carry j k₂)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end

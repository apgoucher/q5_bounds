import Q5Bounds.Q5.Lower.Frontend.ForcingCrossProgress

/-! # Ordinary induction on a twice strengthened atomic comparison -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and)
open GraphKit.Orders (cutF edgeF carrierF dep_edge dep_relation dep_set)
open Force (Pf K get ap pad carry comp T Site)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private shortCut from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion
open Atoms.EqLogic (eqAt memAt included)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
open Foundation.Chain (eval box)
open Line.Ground (beforeF inductionF progressiveF)
attribute [local irreducible] Force.tr

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u p a b c : Fin n} {f : Fin n → Fin m} {A : Site n}
  {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}

open Foundation (close reopenAt)
open Foundation.Chain (boxDepth evalDepth ordinaryInput mapEval trim joinBox splitBox)
open Line.Ground (depth_induction)

def J : HF.Formula 7 := box (box P)

theorem boxBound : depth (box P) ≤ 106 := (boxDepth P).trans (Nat.add_le_add_right smallP 6)

theorem boundJ : depth J ≤ 112 := (boxDepth (box P)).trans (Nat.add_le_add_right boxBound 6)

theorem inductionDepth : depth (inductionF J) ≤ 117 := by
  rw [depth_induction]
  exact Nat.add_le_add_right boundJ 5

/-- The only extra instance used by this comparison is a closed instance
of ordinary induction, derived in the original raw theory. -/
theorem inductionBackground (b : Background Ω) : Background (ordinaryInput P :: Ω) :=
  b.consClosed (Foundation.ordinary J (by decide) (boundJ.trans (by decide))) le_rfl le_rfl

theorem openLaw (i : Force.extend α (head Ω) Γ) (ind : ordinaryInput P ∈ Ω) (R S : Fin n) :
    Pf Γ (rename (params α R S) (inductionF J)) 12 := by
  have k : closedAtInput (close (inductionF J)) ∈ setupTheory (insert Ω) :=
    setupKept (.tail _ (.tail _ ind))
  have h : Order.closed n (close (inductionF J)) ∈ Γ := ((headClosed _).map i) _ k
  exact reopenAt (params α R S) (p:=inductionF J)
    ((Nat.add_le_add_right inductionDepth 6).trans (by decide)) h

/-- An instance of P carries both predecessor boxes in the same context. -/
private theorem strengthenAt (t : Tables Γ Ω α R S)
    (ih : Pf Γ (priorAt α R S x) 0) :
    Pf Γ (eval J (params α R S) x) (2*T+1101) := by
  have v := trim (u:=box P) (boxBound.trans (by decide)) (boundJ.trans (by decide)) ih
  have r := trim (u:=P) (smallP.trans (by decide)) (boxBound.trans (by decide)) v
  have p₀ := joinBox (smallP.trans (by decide)) (stepP t ih) r
  exact joinBox (boxBound.trans (by decide)) p₀ v

private theorem advance (t : Tables Γ Ω α R S) :
    Pf Γ (rename (params α R S) (progressiveF J)) (2*T+1107) := by
  let B := priorAt (Fin.succ ∘ α) R.succ S.succ 0
  have i := Order.added B Γ
  have h := strengthenAt (x:=0) (t.map i) (get List.mem_cons_self)
  have d : depth (rename (params α R S) (progressiveF J)) ≤ 430 := by
    rw [depth_rename]
    have b := inductionDepth
    rw [inductionF,depth] at b
    omega
  have g : Goal Γ (rename (params α R S) (progressiveF J)) (2*T+1107) := by
    rw [progressiveF,rename,paramsMap,rename]
    exact (done h).imp.all
  exact g d

theorem atNameP (t : Tables Γ Ω α R S) (ind : ordinaryInput P ∈ Ω) (x : Fin n) :
    Pf Γ (eval P (params α R S) x) (2*T+1158) := by
  have z := openLaw t.introHead ind R S
  rw [inductionF,rename] at z
  have j := ap z (advance t)
  have b : depth (rename (params α R S) (.all J)) ≤ 430 := by
    rw [depth_rename,depth]
    exact (Nat.succ_le_succ boundJ).trans (by decide)
  rw [rename,paramsMap] at j b
  have h := (Hit.mk j b).atSlot x
  change Hit Γ (rename (SetProof.atSlot x)
    (eval J (params (Fin.succ ∘ α) R.succ S.succ) 0)) _ at h
  rw [mapEval,← paramsMap (α:=α) (R:=R) (S:=S) Fin.succ,
    show SetProof.atSlot x ∘ (Fin.succ ∘ params α R S) = params α R S
    from rfl] at h
  have q := (splitBox (u:=box P) (boxBound.trans (by decide)) h.pf).1
  exact (splitBox (u:=P) (smallP.trans (by decide)) q).1

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal
end

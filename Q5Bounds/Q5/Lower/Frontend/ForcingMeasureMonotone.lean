import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSlice

/-! # Monotonicity from reflection and the complement slice

Suppose A ⊆ B, with both subsets of D. If A is hit and B is missed, the
complement receipt gives a hit on C = A ∖ B. Since C ⊆ A ⊆ D, reflection
produces a member of C. It lies in B by C ⊆ A ⊆ B, contradicting the
other half of the slice equation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset notF)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open CodeInduction
open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private parts from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSlice

variable {n m : Nat} {Γ : List (HF.Formula n)} {D J s l a b c : Fin n}

private theorem mapReflects (f : Fin n → Fin m) (D J s : Fin n) :
    rename f (reflects D J s) = reflects (f D) (f J) (f s) := by
  simp only [reflects,inhabited,rename,mapSub,mapHit,Line.rename_ex]
  rfl

private theorem noPoint (inside : Pr Γ (subset c b) 106)
    (outside : Pr Γ (every .complement c b) 96) (point : Pr Γ (inhabited c) 108) :
    Pr Γ .bot 158 := by
  let Δ := HF.Formula.mem 0 c.succ :: Γ.map (rename Fin.succ)
  have x : Pr Δ (.mem 0 c.succ) 0 := take List.mem_cons_self
  have yes := inside.fresh.weaken (Θ:=Δ) (fun _ i => .tail _ i)
  have no := outside.fresh.weaken (Θ:=Δ) (fun _ i => .tail _ i)
  have bad : Pr Δ .bot 110 := ((no.mp x).mp (yes.mp x)).enlarge (by measure_bound) le_rfl
  exact point.exE (q:=.bot) bad (by measure_bound) (by measure_bound)

private theorem impossibleReceipt (r : Pr Γ (reflects D J s) 0)
    (t : Pr Γ (receipt .complement J s a b c) 0)
    (ad : Pr Γ (subset a D) 0) (ab : Pr Γ (subset a b) 0)
    (ha : Pr Γ (hit J s a) 0) (nb : Pr Γ (notF (hit J s b)) 0) :
    Pr Γ .bot 158 := by
  obtain ⟨ca,outside⟩ := parts (t.left (by measure_bound))
  have hitC := ap (ap (t.right (by measure_bound)) ha) nb
  have reflect := specialize r c (by measure_bound)
  simp only [mapSub,rename,mapHit] at reflect
  have point : Pr Γ (inhabited c) 108 := ap (ap reflect (subTrans ca ad)) hitC
  exact noPoint (subTrans ca ab) outside point

private theorem complementContradiction (r : Pr Γ (reflects D J s) 0)
    (t : Pr Γ (ex (receipt .complement J.succ s.succ a.succ b.succ 0)) 6)
    (ad : Pr Γ (subset a D) 0) (ab : Pr Γ (subset a b) 0)
    (ha : Pr Γ (hit J s a) 0) (nb : Pr Γ (notF (hit J s b)) 0) :
    Pr Γ .bot 206 := by
  let Δ := receipt .complement J.succ s.succ a.succ b.succ 0 :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ j => .tail _ (List.mem_map_of_mem j)
  have r' := move i r
  have ha' := move i ha
  have nb' := move i nb
  rw [mapReflects] at r'
  rw [mapHit] at ha'
  rw [notF,rename,mapHit,rename] at nb'
  have bad := impossibleReceipt (c:=0) (b:=b.succ) r' (take List.mem_cons_self)
    (move i ad) (move i ab) ha' nb'
  exact t.exE (q:=.bot) bad (by measure_bound) (by measure_bound)

/-- The two universal trace tests suffice, without a measure or any equality law. -/
theorem monotoneOfComplement (r : Pr Γ (reflects D J s) 0)
    (t : Pr Γ (slice .complement D J s l) 0) : Pr Γ (monotone D J s) 232 := by
  let Θ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let Δ := notF (hit J.succ.succ s.succ.succ 0) :: hit J.succ.succ s.succ.succ 1 ::
    subset 1 0 :: subset 0 D.succ.succ :: subset 1 D.succ.succ :: Θ
  have j : ∀ v ∈ Θ, v ∈ Δ := fun _ i => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ i))))
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ :=
    Force.comp (f:=Fin.succ) (Δ:=Γ.map (rename Fin.succ)) (fun _ u => List.mem_map_of_mem u)
      (fun _ u => j _ (List.mem_map_of_mem u))
  have r' := move i r
  rw [mapReflects] at r'
  have ad : Pr Δ (subset 1 D.succ.succ) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have bd : Pr Δ (subset 0 D.succ.succ) 0 :=
    take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have ab : Pr Δ (subset 1 0) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have ha : Pr Δ (hit J.succ.succ s.succ.succ 1) 0 := take (.tail _ List.mem_cons_self)
  have nb : Pr Δ (notF (hit J.succ.succ s.succ.succ 0)) 0 := take List.mem_cons_self
  have witness : Pr Δ (ex (receipt .complement J.succ.succ.succ s.succ.succ.succ 2 1 0)) 6 :=
    (((t.fresh.fresh.weaken j).mp ad).mp bd).enlarge (by measure_bound) le_rfl
  have bad := complementContradiction (a:=1) (b:=0) r' witness ad ab ha nb
  exact bad.impI.classical.impI.impI.impI.impI.allI.allI.enlarge (by measure_bound) le_rfl

end Q5Bounds.Frontend.SetProof.Measure.Seed
end

import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierBound
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMatch

/-! # Only the high coordinates need the bound on moved indices

An arrow is impossible outside the prescribed interval by its projections.
The original bound itself then witnesses bounded support.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open Order.Compose.Joint.Ordinals (Inputs)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Force (N)
variable {t c p q u i j : Fin n}

private inductive Outside (Γ : List (HF.Formula n)) (b c t : Fin n) : Prop
  | low (h : Pf Γ (.mem t c) 0)
  | above (h : Pf Γ (N (.mem t b)) 0)

private theorem Outside.map (a : Outside Γ b c t) (i : Force.extend f Γ Δ) :
    Outside Δ (f b) (f c) (f t) := by
  cases a with
  | low h => exact .low (carry i h)
  | above h => exact .above (carry i h)

private theorem excluded (E : EqEnv Γ) (d : Pf Γ (Table.defines S M b c p q) 0)
    (o : Outside Γ b c t) (e : Pf Γ (tripleF S t i j) 0) : Pf Γ .bot 9201 := by
  have h := Table.projections E d e
  cases o with
  | low u => exact ap h.2.1 u
  | above u => exact ap u h.1

private theorem off (E : EqEnv Γ) (d : Pf Γ (Table.defines S M b c p q) 0)
    (o : Outside Γ b c t) (m : Pf Γ (.mem u t) 24) :
    Pf Γ (boundedSupport S t) 10000 := by
  let P := incident S.succ.succ t.succ.succ 1 0
  let A := tripleF S.succ.succ t.succ.succ 1 0
  let B := tripleF S.succ.succ t.succ.succ 0 1
  let Ξ := P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have i := comp (Order.Compose.up Γ) (Order.added P _)
  have l := comp i (plusHyp Ξ A)
  have r := comp i (plusHyp Ξ B)
  have dl := carry l d
  have dr := carry r d
  rw [Table.renDefines] at dl dr
  have a := excluded (E.map l) dl (o.map l) (i:=1) (j:=0) (get List.mem_cons_self)
  have b := excluded (E.map r) dr (o.map r) (i:=0) (j:=1) (get List.mem_cons_self)
  have k := Switch.casesIncident (S:=S.succ.succ) (τ:=t.succ.succ) (i:=1) (j:=0)
    (get (d:=0) (Γ:=Ξ) List.mem_cons_self) (of_decide_eq_true rfl) a b
  have z : Pf Ξ (.mem 1 u.succ.succ) 9231 := Switch.fromFalse k (of_decide_eq_true rfl)
  have w : Goal Γ (movedBelow S t u) 9241 := (done z).imp.all.all
  have h : Goal Γ (boundedSupport S t) 9277 := by
    apply Goal.witness (P:=andF (.mem 0 t.succ) (movedBelow S.succ t.succ 0)) u
    exact (done m).leftRight w
  exact pad (h ((boundedDepth ..).trans (by decide))) (by decide)

theorem limitedOfHigh (o : Inputs Γ) (d : Pf Γ (Table.defines S M b c p q) 0)
    (h : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t, Pf Δ (.mem t (f b)) 0 → Pf Δ (N (.mem t (f c))) 0 → Pf Δ (coordinateF t) 0 →
        Pf Δ (boundedSupport (f S) t) (2^230)) : Limited Γ S := by
  intro m Δ f i t u co ut
  refine limitOfBound (o.map i) co ut ?_
  let A := HF.Formula.mem t (f b)
  let B := HF.Formula.mem t (f c)
  have sm := (boundedDepth (f S) t).trans (show 70 ≤ 430 by decide)
  have k := carry i d
  rw [Table.renDefines] at k
  have E := (o.map i).ground.equality
  refine pad (Total.byShape (Q:=boundedSupport (f S) t) A (of_decide_eq_true rfl) sm
    (d:=2^230+20) (e:=10000) ?_ ?_) (by decide)
  · refine Total.byShape (Q:=boundedSupport (f S) t) B (of_decide_eq_true rfl) sm
      (d:=10000) (e:=2^230) ?_ ?_
    · exact off ((E.push A).push B) (extra B (extra A k)) (.low (get List.mem_cons_self))
        (extra B (extra A ut))
    · have x := comp (comp i (plusHyp Δ A)) (plusHyp (A :: Δ) (N B))
      exact h x t (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
        (extra (N B) (extra A co))
  · exact off (E.push (N A)) (extra (N A) k) (.above (get List.mem_cons_self)) (extra (N A) ut)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end

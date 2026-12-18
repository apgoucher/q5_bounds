import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSeed
import Q5Bounds.Q5.Lower.Frontend.CodeOrderTransport

/-! # Reflection from a single missed empty set

Take a fixed empty z missed by the trace. A hit on A ⊆ D puts A in M by
the defining equation. If A is uninhabited, extensionality gives A = z.
Transporting membership in M and using the equation again forces a hit on z.
This uses no assumption of functionality for the trace.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset notF both)
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)
open CodeInduction
open Order.AtRank (extra)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {M D J s z a : Fin n}

def missEmpty (J s : Fin n) : HF.Formula n :=
  ex (andF (empty 0) (notF (hit J.succ s.succ 0)))

private theorem depthEmpty (a : Fin n) : depth (empty a) = 2 := of_decide_eq_true rfl

theorem missEmptyDepth (J s : Fin n) : depth (missEmpty J s) ≤ 512 := by
  simp only [missEmpty,depth_ex,depth_and,depthEmpty]
  measure_bound

theorem mapMissEmpty (f : Fin n → Fin m) (J s : Fin n) :
    rename f (missEmpty J s) = missEmpty (f J) (f s) := by
  simp only [missEmpty,Line.rename_ex,Line.rename_and,notF,rename,mapHit]
  rfl

private theorem emptyStep (h : Pr Γ (empty a) 24) (z : Fin n) :
    Pr (Γ.map (rename Fin.succ)) (.imp (.mem 0 a.succ) (.mem 0 z.succ)) 39 := by
  let x := HF.Formula.mem 0 a.succ
  let Δ := x :: Γ.map (rename Fin.succ)
  have y : Pr Δ x 0 := take List.mem_cons_self
  have no : Pr Δ (notF x) 26 := (h.fresh.weaken (fun _ i => .tail _ i)).enlarge
    (of_decide_eq_true rfl) le_rfl
  have bad := extra (notF (.mem 0 z.succ)) (ap no y)
  exact bad.impI.classical.impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem emptyEqual (ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ha : Pr Γ (empty a) 24) (hz : Pr Γ (empty z) 24) : Pr Γ (.eq a z) 68 := by
  have step := (emptyStep ha z).andI (emptyStep hz a) (of_decide_eq_true rfl)
  have same := (step.allI (Δ:=Γ)).enlarge (show _ ≤ R from of_decide_eq_true rfl) le_rfl
  have t : Pr Γ (.all (.all (.imp
      (.all (both (.mem 0 2) (.mem 0 1))) (.eq 1 0)))) 0 := take ext
  have x := specialize t a (of_decide_eq_true rfl)
  exact ap (specialize x z (of_decide_eq_true rfl)) same

private theorem definitionAt (d : Pr Γ (defines M D J s) 0) (a : Fin n) :
    Pr Γ (both (.mem a M) (andF (subset a D) (hit J s a))) 2 := by
  have i := specialize d a (by measure_bound)
  simp only [both,Line.rename_and,mapSub,mapHit,rename] at i
  exact i

private theorem missedOutside (d : Pr Γ (defines M D J s) 0)
    (miss : Pr Γ (notF (hit J s z)) 24) : Pr Γ (notF (.mem z M)) 54 := by
  let x := HF.Formula.mem z M
  have y : Pr (x :: Γ) x 0 := take List.mem_cons_self
  have test := (definitionAt d z).left (by measure_bound)
  have h := (ap (extra x test) y).right (by measure_bound)
  exact (ap (extra x miss) h).impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem emptyConflict (e : Order.EqEnv Γ)
    (ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (d : Pr Γ (defines M D J s) 0) (hz : Pr Γ (empty z) 24)
    (miss : Pr Γ (notF (hit J s z)) 24)
    (ad : Pr Γ (subset a D) 0) (ha : Pr Γ (hit J s a) 0)
    (no : Pr Γ (notF (inhabited a)) 0) : Pr Γ .bot 80 := by
  have emptyA : Pr Γ (empty a) 24 := no.classical.enlarge (of_decide_eq_true rfl) (by decide)
  have eq := emptyEqual ext emptyA hz
  have inside := ap ((definitionAt d a).right (by measure_bound)) (ad.andI ha (by measure_bound))
  have same := Order.AtRank.mem (by decide) e eq (Order.AtRank.refl (by decide) e M)
  exact ap (missedOutside d miss) (ap same inside)

private theorem mapDefinesF (f : Fin n → Fin m) (M D J s : Fin n) :
    rename f (defines M D J s) = defines (f M) (f D) (f J) (f s) := by
  simp only [defines,Line.rename_and,both,mapSub,mapHit,rename]
  rfl

/-- A single named empty witness suffices even before existential discharge. -/
theorem reflectsAtEmpty (e : Order.EqEnv Γ)
    (ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (d : Pr Γ (defines M D J s) 0) (hz : Pr Γ (empty z) 24)
    (miss : Pr Γ (notF (hit J s z)) 24) : Pr Γ (reflects D J s) 98 := by
  let Δ := notF (inhabited 0) :: hit J.succ s.succ 0 :: subset 0 D.succ ::
    Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ :=
    fun _ i => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem i)))
  have d' := move j d
  have miss' := move j miss
  rw [mapDefinesF] at d'
  rw [notF,rename,mapHit,rename] at miss'
  have bad := emptyConflict (Γ:=Δ) (a:=0) (z:=z.succ) (e.map j) (j _ ext) d' (move j hz) miss'
    (take (.tail _ (.tail _ List.mem_cons_self))) (take (.tail _ List.mem_cons_self))
    (take List.mem_cons_self)
  exact bad.impI.classical.impI.impI.allI.enlarge (by measure_bound) le_rfl

theorem reflectsOfEmpty (e : Order.EqEnv Γ)
    (ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (d : Pr Γ (defines M D J s) 0) (u : Pr Γ (missEmpty J s) 0) :
    Pr Γ (reflects D J s) 146 := by
  let f := andF (empty (0 : Fin (n+1))) (notF (hit J.succ s.succ 0))
  let Δ := f :: Γ.map (rename Fin.succ)
  have r : Pr Δ f 0 := take List.mem_cons_self
  have j : Force.extend Fin.succ Γ Δ := fun _ i => .tail _ (List.mem_map_of_mem i)
  have d' := move j d
  rw [mapDefinesF] at d'
  have t := reflectsAtEmpty (z:=0) (e.map j) (j _ ext) d'
    (r.left (by simp only [price,depth_and,depthEmpty]; measure_bound))
    (r.right (by simp only [price,depth_and,depthEmpty]; measure_bound))
  apply u.exE (q:=reflects D J s) _ (by simp only [price,depth_ex,depth_and,depthEmpty]; measure_bound) (by measure_bound)
  simp only [reflects,inhabited,rename,mapSub,mapHit,Line.rename_ex]
  exact t

end Q5Bounds.Frontend.SetProof.Measure.Seed
end

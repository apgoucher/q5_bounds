import Q5Bounds.Q5.Lower.Frontend.CodeAddSeed
import Q5Bounds.Q5.Lower.Frontend.CodeTermMulRules

/-! # The initial product

Use the same graph construction with the empty index as initial value.
The multiplication step, like the addition step, is vacuous at this index.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact seedF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}

open private LaverWA0.VonNeumannArithmetic.steps LaverWA0.VonNeumannArithmetic.iterate
  LaverWA0.VonNeumannArithmetic.times from Q5Bounds.Theory.VonNeumannArithmetic
open private inside ground close from Q5Bounds.Q5.Lower.Frontend.CodeAddSeed

namespace multiply

private abbrev data : HF.Formula 3 := andF (entry 0 1 1) (functional 0)
private abbrev Δ := data :: inside.map (rename Fin.succ)

private theorem iteration :
    Pf Δ (LaverWA0.VonNeumannArithmetic.iterate (empty 1) (plus 1 0 2) 2 1 1) 200 := by
  have t : Pf Δ data 0 := get List.mem_cons_self
  have e := t.left (by decide +kernel)
  have f := t.right (by decide +kernel)
  have z : Pf Δ (empty 1) 0 := get (.tail _ List.mem_cons_self)
  have step : Pf Δ (LaverWA0.VonNeumannArithmetic.steps (plus 1 0 2) 0 2 1) 19 :=
    vacuous z (by decide +kernel)
  have a := f.andI step (by decide +kernel)
  have c := e.andI (e.andI a (by decide +kernel)) (by decide +kernel)
  have b := z
  have block := z.andI (b.andI c (by decide +kernel)) (by decide +kernel)
  have inner : Pf Δ (ex (andF (empty 2) (andF (empty 0)
      (andF (entry 1 2 0) (andF (entry 1 2 2)
        (andF (functional 1) (LaverWA0.VonNeumannArithmetic.steps (plus 1 0 2) 1 3 2))))))) 156 :=
    Deriv.exI 1 block (by decide +kernel)
  have outer : Pf Δ (ex (ex (andF (empty 1) (andF (empty 0)
      (andF (entry 2 1 0) (andF (entry 2 3 3)
        (andF (functional 2) (LaverWA0.VonNeumannArithmetic.steps (plus 1 0 2) 2 4 3)))))))) 168 :=
    Deriv.exI 1 inner (by decide +kernel)
  refine pad (d:=180) ?_ (by decide)
  unfold LaverWA0.VonNeumannArithmetic.iterate
  exact Deriv.exI 0 outer (by decide +kernel)

private theorem lifted :
    Deriv (andF (entry 0 (Fin.succ 0) (Fin.succ 0)) (functional 0) :: inside.map (rename Fin.succ))
      (rename Fin.succ (LaverWA0.VonNeumannArithmetic.iterate (empty 1) (plus 1 0 2) 1 0 0)) K 200 := by
  change Pf Δ (LaverWA0.VonNeumannArithmetic.iterate (empty 1) (plus 1 0 2) 2 1 1) 200
  exact iteration

private theorem body : Pf inside (LaverWA0.VonNeumannArithmetic.times 1 0 0) 808 := by
  have a := (ground.oneEntry 0 0).exE
    (q:=LaverWA0.VonNeumannArithmetic.iterate (empty 1) (plus 1 0 2) 1 0 0)
    lifted (by decide +kernel) (by decide +kernel)
  have x : Pf inside (number 1) 0 := get (.tail _ List.mem_cons_self)
  have z := ground.zero (x:=0) (get List.mem_cons_self)
  have r := z.andI a (by decide +kernel)
  exact x.andI (z.andI r (by decide +kernel)) (by decide +kernel)

theorem initial : Pf theory GroundMatrix.Terms.Multiplication.seedF 820 :=
  close body (by decide +kernel)

end multiply

/-- The closed multiplication seed in the original setup context. -/
theorem mulSeed : Fact start GroundMatrix.Terms.Multiplication.seedF cap :=
  (multiply.initial.transport le_rfl supply).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.AddSeed
end

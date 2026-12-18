import Q5Bounds.Q5.Lower.UniformCost
import Q5Bounds.Q5.Lower.GraphOrderClauses

/-! # The cost of installing both orders and projections -/
namespace Q5Bounds.Q5.Lower.GraphKit.Orders

open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
variable {n : Nat}
theorem dep_raw : depth rawF ≤ 300 := by
  simp only [rawF,coordinateF,regularF,inLevelF,depth,depth_ex,depth_and,depth_rename]
  decide +kernel

theorem dep_cut (p σ d : Fin n) : depth (cutF p σ d) ≤ 70 := by
  simp only [cutF,inLevelF,depth,depth_and,depth_ex,depth_rename]
  decide +kernel

open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest

theorem dep_triple (g p x y : Fin n) : depth (Certificate.tripleF g p x y) ≤ 60 := by
  simp only [Certificate.tripleF,depth_and,depth_ex,entry]
  exact of_decide_eq_true rfl

theorem dep_fire (g p τ r i y : Fin n) :
    depth (Q5Bounds.Choice.SetForcing.Term.fireF g p τ r i y) ≤ 80 := by
  simp only [Q5Bounds.Choice.SetForcing.Term.fireF,depth_and,depth_ex]
  have t := dep_triple g.succ τ.succ r.succ 0
  have h : depth (Term.hasF p.succ τ.succ i.succ y.succ 0) ≤ 60 := of_decide_eq_true rfl
  omega

theorem dep_con (g p q τ r : Fin n) : depth (Term.consistentF g p q τ r) ≤ 160 := by
  simp only [Term.consistentF,depth_and,depth]
  have a := dep_fire g.succ.succ p.succ.succ τ.succ.succ r.succ.succ 1 0
  have b := dep_fire g.succ.succ q.succ.succ τ.succ.succ r.succ.succ 1 0
  have c := dep_fire g.succ.succ.succ p.succ.succ.succ τ.succ.succ.succ r.succ.succ.succ 2 0
  omega

theorem dep_coord (x : Fin n) : depth (coordinateF x) ≤ 200 := by
  simp only [coordinateF,depth_rename,depth_and,depth,limitStage,above]
  decide +kernel

theorem dep_in (x a : Fin n) : depth (inLevelF x a) ≤ 60 := by
  simp only [inLevelF,depth_and,depth_ex,depth_rename,depth]
  decide +kernel

theorem dep_step (g σ p q : Fin n) : depth (stepF g σ p q) ≤ 340 := by
  have co := dep_coord (0 : Fin (n+1))
  have con := dep_con g.succ.succ p.succ.succ q.succ.succ 1 0
  have tr := dep_triple g.succ.succ.succ (Fin.succ (Fin.succ 0)) (Fin.succ 0) 0
  have c := dep_cut (Fin.succ (Fin.succ (Fin.succ p))) (Fin.succ (Fin.succ 0)) 0
  simp only [stepF,depth,depth_ex,depth_and,depth_rename]
  have r := dep_raw
  have a := dep_in p σ
  have b := dep_in q σ
  omega

theorem dep_relation (σ p q : Fin n) : depth (relationF σ p q) ≤ 380 := by
  have s := dep_step (0 : Fin (n+1)) σ.succ p.succ q.succ
  have t := dep_step (Fin.succ (Fin.succ (Fin.succ (0 : Fin (n+1))))) 2 1 0
  have u := dep_triple (Fin.succ (Fin.succ (Fin.succ (0 : Fin (n+1))))) 2 1 0
  simp only [relationF,StageTest.template,StageTest.historyTemplate,depth,depth_ex,depth_and]
  omega

theorem dep_set (φ : HF.Formula 2) (h : depth φ ≤ 420) : depth (setF φ) ≤ 430 := by
  simp only [setF,depth,depth_and,depth_rename]
  omega

theorem dep_edge : depth edgeF ≤ 420 := by
  have ab := dep_relation (3 : Fin 4) 1 0
  have bb := dep_relation (3 : Fin 4) 0 0
  have t : depth (ordered 1 0 2 : HF.Formula 4) ≤ 60 := by decide +kernel
  simp only [edgeF,depth_ex,depth_and]
  omega

end Q5Bounds.Q5.Lower.GraphKit.Orders

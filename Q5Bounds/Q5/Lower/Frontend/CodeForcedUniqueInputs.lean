import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueLaw
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticUniqueness

/-! # Uniqueness from the single closed comparison principle

Instantiate the forced index law's source at the two unrelated graphs.
Apply the universal statement at the endpoint and read the final entries.
The pure environment contains only this law and the five equality laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Source
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open Iteration (inside test first advance testDepth)
variable {n : Nat} {Γ : List (HF.Formula n)} {g h u v y : Fin n}
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

def theory := Indices.law :: NumberLaws.Pure.theory

theorem compareOutputs (law : Order.closed n Indices.law ∈ Γ)
    (num : Pf Γ (number y) 48) (init : Pf Γ (first y g h) 760)
    (step : Pf Γ (advance y g h) 8000) (l : Pf Γ (entry g y u) 96)
    (r : Pf Γ (entry h y v) 96) : Pf Γ (.eq u v) 8348 := by
  have a : Pf Γ (rename Fin.elim0 (universals 0 3 Indices.clauses)) 0 := get law
  have b : Pf Γ ((first y g h).imp ((advance y g h).imp (.all
      (.imp (number 0) (test y.succ g.succ h.succ 0))))) 6 :=
    Deriv.specialiseBlock (n:=0) (m:=3) (p:=Indices.clauses) (ρ:=Fin.elim0)
      a (three y g h) (fun i => i.elim0)
      (by have := Indices.depthClauses; unfold price K cap; omega)
  have z : Pf Γ ((number y).imp (test y g h y)) 8003 := by
    apply ((ap (ap b init) step).allE y).enlarge _ le_rfl
    simp only [price,depth,AddAdvance.numDepth,testDepth,K,cap]
    exact of_decide_eq_true rfl
  have t := ap z num
  have m : Pf (.mem (0 : Fin (n+1)) y.succ :: Γ.map (rename Fin.succ)) (.mem 0 y.succ) 0 :=
    get List.mem_cons_self
  have self : Pf Γ (inside y y) 6 :=
    m.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  have both := ap t self
  have p : Pf Γ ((entry g y u).imp ((entry h y v).imp (.eq u v))) (8009) :=
    ((both.allE u).allE v).enlarge
      (by simp only [price,depth_rename,depth,entryDepth]; exact of_decide_eq_true rfl) (by omega)
  exact pad (ap (ap p l) r) (by omega)

theorem method : Iteration.Opening.Method theory := by
  have law : Order.closed 0 Indices.law ∈ theory := by
    rw [Order.closed,show (Fin.elim0 : Fin 0 → Fin 0) = id from funext (fun i => i.elim0),
      renameId]
    exact List.mem_cons_self
  refine ⟨NumberLaws.Pure.basis.push _,?_⟩
  intro m Δ y g h u v save
  exact compareOutputs (save _ law)

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Source
end

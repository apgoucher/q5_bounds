import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewMono

/-! # Appending the value at a new argument -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

theorem resultDepth (k : Operation) (x z : Fin n) : depth (result k x z) ≤ 100 := by
  rw [result,depth_ex,depth_and]
  have := goodDepth k (0 : Fin (n+1))
  have := entDepth 0 x.succ z.succ
  omega

theorem compute (A : Pf Γ (good k g) d) (B : Pf Γ (entry g a z) e) :
    Pf Γ (result k a z) (max d e+36) := by
  refine Goal.witness (P:=andF (good k 0) (entry 0 a.succ z.succ)) g ?_ (small (resultDepth ..))
  rw [Line.rename_and,goodMap,entryEq]
  exact (done A).leftRight (done B)

theorem extend (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (union : Unions Γ) (old : Pf Γ (good k g) 593) (row : Pf Γ (rows k g a z) 451) :
    Pf Γ (result k a z) 5099 := by
  let P := ordered a.succ z.succ 0
  let Q := adjoin g.succ.succ 1 0
  let Λ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j := Order.added Q Λ
  have po : Hit Γ (ex P) 228 := ⟨Order.makePairs pair a z,by
    rw [depth_ex]
    have c : depth P ≤ 60 := ordDepth ..
    omega⟩
  have ga : Hit Λ (ex Q) 600 :=
    ⟨adjoinExists (E.map i) (i _ pair) (union.map i) g.succ 0,of_decide_eq_true rfl⟩
  have u := carry (comp i j) old
  have w := carry j po.opened.pf
  rw [goodMap] at u
  unfold P at w
  rw [orderedEq] at w
  have t := carry (comp i j) row
  rw [rowsMap] at t
  have A := adjoinGood (d:=871) (E.map (comp i j)) (pad u (by decide))
    (pad ga.opened.pf (by decide)) (pad w (by decide))
    (rowsMono (subsetOfAdjoin ga.opened.pf) t)
  have B := adjoinEntry (E.map (comp i j)) ga.opened.pf w
  have ans := compute A B
  have y : Goal Λ (result k a.succ z.succ) 5051 := by
    refine ga.elim (e:=5003) ?_
    rw [resultMap]
    exact done ans
  refine po.elim (e:=5051) ?_ (small (resultDepth ..))
  rw [resultMap]
  exact y

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end

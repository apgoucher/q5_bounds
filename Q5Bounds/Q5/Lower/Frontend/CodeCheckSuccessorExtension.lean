import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinExists

/-! # Introducing the graph and ordered-pair witnesses of a check

The row proof only has to know the inclusion of the original graph.
Consequently the continuation may use an arbitrary adjoined entry.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp)
open Order.Compose (Hit Goal done sub)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {g h p t a b x y z : Fin n}

open Atoms.Equation (Unions)

/-- Construct a check by adjoining one ordered pair to a good graph.
The row proof may also be used with the empty graph or a family graph. -/
theorem checkByExtension (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (union : Unions Γ) (a z : Fin n) (old : Pf Γ (good g) d)
    (row : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ q h, Pf Δ (adjoin (f g) q h) 0 → Pf Δ (rows h (f a) (f z)) e) :
    Pf Γ (Force.checkAt z a) (max d e+4228) := by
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
  have t := row (comp i j) 1 0 ga.opened.pf
  have r := adjoinCheck (d:=max d e) (E.map (comp i j)) (pad u (by omega))
    (pad ga.opened.pf (by omega)) (pad w (by omega)) (pad t (by omega))
  have y : Goal Λ (Force.checkAt z.succ a.succ) (max 600 (max d e+4132)+48) := by
    refine ga.elim ?_
    rw [renCheck]
    exact done r
  apply pad (d:=max 228 (max 600 (max d e+4132)+48)+48) _ (by omega)
  refine po.elim (e:=max 600 (max d e+4132)+48) ?_ (checkDepth ..)
  rw [renCheck]
  exact y

end Q5Bounds.Frontend.SetProof.Decide.Graph
end

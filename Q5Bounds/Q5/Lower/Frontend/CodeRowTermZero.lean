import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductBase

/-! # The default value of a term belongs to the region -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Strong (Pf pad ap get)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n : Nat} {Γ : List (HF.Formula n)} {U i : Fin n}

theorem inRegion (G : Ground Γ U) (ni : Pf Γ (number i) 512) :
    Pf Γ (.mem i U) 513 := by
  have r := G.closed
  have d : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and,Line.rename_and] at r d
  have f := r.right (Strong.fit (by omega))
  rw [depth_and] at d
  have l : Pf Γ (.all (.imp (number 0) (.mem 0 U.succ))) 144 :=
    f.left (Strong.fit (by omega))
  have u : Pf Γ ((number i).imp (.mem i U)) 146 :=
    (l.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap u ni

theorem zero (A : Base Γ) (G : Ground Γ U) :
    Pf Γ (ex (andF (.mem 0 U.succ) (empty 0))) 8192 := by
  have z := (DecoderArithmetic.Values.zero A.facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  let P := andF (number (0 : Fin (n+1))) (empty 0)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have h := inRegion (i:=0) (G.map (Strong.bind Γ P))
    (pad (t.left (of_decide_eq_true rfl)) (by decide))
  have b := h.andI (t.right (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact pad (z.exE (q:=ex (andF (.mem 0 U.succ) (empty 0)))
    (b.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end

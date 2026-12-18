import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailLimit

/-! # Controlling the price of the row tested after each register assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {a b : HF.Formula n} {B : SortContext sig} {f : Fin m → Fin n}

open private Line.ScreenDepth.Ready Line.ScreenDepth.Ready.form
  Line.ScreenDepth.Ready.assignAt Line.ScreenDepth.init Line.ScreenDepth.childCost
  Line.ScreenDepth.reportBound from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth
open Line.ScreenDepth (cost)
variable {u : Stage B m} {p : P}

structure Prepared (u : Stage B m) : Prop where
  reg : Line.ScreenDepth.Ready u.reg
  lim : Line.ScreenDepth.Small u.lim 0

theorem Prepared.start : Prepared initial := ⟨Line.ScreenDepth.init,.var .here⟩

theorem Prepared.push (g : Prepared u) (i : Nat) : Prepared (u.push i) :=
  ⟨Line.ScreenDepth.Ready.assignAt g.reg i,g.lim.shifted⟩

theorem Prepared.bound (g : Prepared u) (f : Fin m → Fin n) (p : P) :
    depth (u.view f p) ≤ 1000 + 400 * cost p := by
  rw [Stage.view,depth_rename]
  exact Line.ScreenDepth.Ready.form g.reg g.lim p u.slots

def Local (p : P) : Prop := cost p ≤ 80000000

theorem tagLocal : Local badTag := by unfold Local; decide +kernel
theorem mpLocal : Local badMP := by unfold Local; decide +kernel
theorem childLocal : Local child := Line.ScreenDepth.childCost

theorem Local.price (h : Local p) :
    depth (Line.searchF (report p)) ≤ 2^245 := by
  have k := Line.ScreenDepth.reportBound p
  exact (Line.ScreenDepth.search_depth _).trans (by unfold Local at h; omega)

theorem Local.step (h : Local p) (v : Prepared u) (f : Fin m → Fin n) :
    depth (u.view f (MatrixEval.RejectPath.step p)) ≤ 2^50 := by
  apply (v.bound ..).trans
  have k := Line.ScreenDepth.reportBound p
  unfold Local at h
  simp only [report,cost] at k
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end

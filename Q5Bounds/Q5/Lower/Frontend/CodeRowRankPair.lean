import Q5Bounds.Q5.Lower.Frontend.CodeRowRankLevel

/-! # Each unordered pair uses one increase of the level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Choice.SetForcing.Term (rowF)
open GraphKit.Orders (coordinateF inLevelF regularF dep_in)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {σ : Fin n → Fin m} {s t a b c x y z u v w j : Fin n}

namespace Rank

theorem doubleRank (lo : Layer Γ s) (hi : Layer Γ t) (i : Pf Γ (.mem s t) 24)
    (h : Pf Γ (doubleton x y z) 48) (a : Pf Γ (inLevelF x s) d)
    (b : Pf Γ (inLevelF y s) d) :
    Pf Γ (inLevelF z t) (max d (2^100)+620) := by
  have low := lowerOfBound i (boundedDouble lo h a b)
  exact pad (fromLower hi.ground hi.ordinal hi.existsLevel low) (by omega)

theorem pairRank (lo : Layer Γ s) (mid : Layer Γ u) (hi : Layer Γ t)
    (sm : Pf Γ (.mem s u) 24) (mt : Pf Γ (.mem u t) 24)
    (h : Hit Γ (ordered x y z) 48) (a : Pf Γ (inLevelF x s) d)
    (b : Pf Γ (inLevelF y s) d) :
    Pf Γ (inLevelF z t) (max d (2^100)+1400) := by
  let P := andF (doubleton x.succ.succ x.succ.succ 1)
    (andF (doubleton x.succ.succ y.succ.succ 0) (doubleton 1 0 z.succ.succ))
  have hit : Hit Γ (ex (ex P)) 48 := h
  have j := Force.comp (added (ex P) Γ) (added P _)
  have a' := carryIn j a
  have b' := carryIn j b
  have sm' : Pf (P :: (ex P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (.mem s.succ.succ u.succ.succ) 24 := Force.carry j sm
  have mt' : Pf (P :: (ex P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (.mem u.succ.succ t.succ.succ) 24 := Force.carry j mt
  have h' := hit.opened.opened
  have first := doubleRank (lo.map j) (mid.map j) sm' (pad h'.left.pf (by decide)) a' a'
  have second := doubleRank (lo.map j) (mid.map j) sm' h'.right.left.pf a' b'
  have out := doubleRank (mid.map j) (hi.map j) mt' h'.right.right.pf first second
  apply pad (d:=max 48 (max d (2^100)+1320)+48) _ (by omega)
  refine hit.elim (e:=max d (2^100)+1320) ?_ (small (dep_in ..))
  rw [renIn]
  apply Goal.raise (d:=max 0 (max d (2^100)+1260)+48) _ (by omega)
  refine hit.opened.elim (e:=max d (2^100)+1260) ?_
  rw [renIn]
  exact (done out).raise (by omega)

end Rank
end Q5Bounds.Frontend.SetProof.Order.Compose
end

import Q5Bounds.Q5.Lower.Frontend.CodeRowRankLevel

/-! # Descending from a name to the first component of an entry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.NameChild
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get ap pad)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Frontend.SetProof.Order Q5Bounds.Frontend.SetProof.Order.Compose
variable {n m d e r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {σ : Fin n → Fin m} {s t a b c x y z u v w : Fin n}

private theorem existsLevel (i : Pf Γ (inLevelF x t) e) :
    Hit Γ (ex (level t.succ 0)) (max e 36+48) := by
  have h := Hit.mk i (small (dep_in ..))
  have size : depth (ex (level t.succ 0)) ≤ 430 := by
    rw [depth_ex]
    have a := levelDepth t.succ 0
    omega
  refine ⟨h.elim (e:=36) ?_ size,size⟩
  rw [Line.rename_ex,renLevel]
  apply Goal.witness (P:=level t.succ.succ 0) 0
  rw [renLevel]
  exact done h.opened.left.pf

/-- A parent in the level supplies the level computation needed for monotonicity. -/
theorem down (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (i : Pf Γ (inLevelF x t) e) (j : Pf Γ (.mem y x) r) :
    Pf Γ (inLevelF y t) (max (max d e) (max r (2^100)) + 1200) := by
  let P := andF (.mem 0 t.succ) (bounded x.succ 0)
  have low := Hit.mk (lowerOfIn (k.uniformAt o) i) (small (lowerDepth ..))
  have f := added P Γ
  have v := low.opened.right.atSlot y.succ
  rw [rename,renIn] at v
  have member : Pf (P :: Γ.map (rename Fin.succ)) (.mem y.succ x.succ) r :=
    Force.carry f j
  have ord := Force.carry f o
  rw [renOrd] at ord
  have inside := mono (k.next P) ord ((existsLevel i).shiftExists f)
    low.opened.left.pf (v.ap member).pf
  apply pad (d:=max (max (max (2^100+2) d+1) e+128)
      (max (max d e) (max r (2^100)) + 1120)+48) _ (by omega)
  refine low.elim (e:=max (max d e) (max r (2^100)) + 1120) ?_ (small (dep_in ..))
  rw [renIn]
  exact (done inside).raise (by omega)

private theorem first (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (i : Pf Γ (inLevelF z t) e) (h : Hit Γ (ordered y a z) 24) :
    Pf Γ (inLevelF y t) (max (max d e) (2^100)+2500) := by
  let P := andF (doubleton y.succ.succ y.succ.succ 1)
    (andF (doubleton y.succ.succ a.succ.succ 0) (doubleton 1 0 z.succ.succ))
  have hit : Hit Γ (ex (ex P)) 24 := h
  have f := Force.comp (added (ex P) Γ) (added P _)
  have k' := k.map f
  have ord := Force.carry f o
  rw [renOrd] at ord
  have parts := hit.opened.opened
  have outer := k'.equality.leftMem parts.right.right.pf
  have inner := k'.equality.leftMem (pad parts.left.pf (by decide))
  have a := down k' ord (Rank.carryIn f i) outer
  have b := down k' ord a inner
  apply pad (d:=max 24 (max (max d e) (2^100)+2448)+48) _ (by omega)
  refine hit.elim (e:=max (max d e) (2^100)+2448) ?_ (small (dep_in ..))
  rw [renIn]
  apply Goal.raise (d:=max 0 (max (max d e) (2^100)+2400)+48) _ (by omega)
  refine hit.opened.elim (e:=max (max d e) (2^100)+2400) ?_
  rw [renIn]
  exact (done b).raise (by omega)

theorem entryRank (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (i : Pf Γ (inLevelF x t) e) (j : Pf Γ (entry x y c) r) :
    Pf Γ (inLevelF y t) (max (max d e) (max r (2^100)) + 3800) := by
  let P := andF (ordered y.succ c.succ 0) (.mem 0 x.succ)
  have hit : Hit Γ (ex P) r := ⟨j,of_decide_eq_true rfl⟩
  have f := added P Γ
  have ord := Force.carry f o
  rw [renOrd] at ord
  have step := down (k.next P) ord (Rank.carryIn f i) hit.opened.right.pf
  have out := first (k.next P) ord step hit.opened.left
  apply pad (d:=max r (max (max d e) (2^100)+3700)+48) _ (by omega)
  refine hit.elim (e:=max (max d e) (2^100)+3700) ?_ (small (dep_in ..))
  rw [renIn]
  exact (done out).raise (by omega)

end Q5Bounds.Frontend.SetProof.Decide.NameChild
end

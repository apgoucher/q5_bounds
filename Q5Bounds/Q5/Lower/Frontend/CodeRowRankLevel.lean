import Q5Bounds.Q5.Lower.Frontend.CodeComposeMono
import Q5Bounds.Q5.Lower.Frontend.CodeOrderDoubleton

/-! # Opening the levels used to bound a term row -/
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

structure Layer (Γ : List (HF.Formula n)) (t : Fin n) : Prop where
  ground : Ground Γ
  ordinal : Pf Γ (ordinalFormula t) 160
  existsLevel : Hit Γ (ex (level t.succ 0)) 600

structure Top (Γ : List (HF.Formula n)) (t : Fin n) : Prop where
  ground : Ground Γ
  coord : Pf Γ (coordinateF t) 0
  existsLevel : Hit Γ (ex (level t.succ 0)) 296

theorem carryIn (f : Force.extend σ Γ Δ) (i : Pf Γ (inLevelF x t) d) :
    Pf Δ (inLevelF (σ x) (σ t)) d := by
  have k := Force.carry f i
  rwa [renIn] at k

theorem Layer.map (h : Layer Γ t) (f : Force.extend σ Γ Δ) : Layer Δ (σ t) :=
  ⟨h.ground.map f,Force.carry f h.ordinal,h.existsLevel.shiftExists f⟩

theorem Top.map (h : Top Γ t) (f : Force.extend σ Γ Δ) : Top Δ (σ t) := by
  have k := Force.carry f h.coord
  rw [renCoord] at k
  exact ⟨h.ground.map f,k,h.existsLevel.shiftExists f⟩

theorem Top.here (h : Top Γ t) : Layer Γ t :=
  ⟨h.ground,pad (ordOfReg (regularAt h.coord)) (by decide),h.existsLevel.pad (by decide)⟩

theorem Top.below (h : Top Γ t) (i : Pf Γ (.mem c t) 24) : Layer Γ c := by
  have ord := ordinalDown (ordOfReg (regularAt h.coord)) i
  have lev := h.existsLevel
  let P := level t.succ 0
  have r := levelBelow lev.opened.pf (t:=c.succ) (Force.carry (added P Γ) i)
  have d : depth (ex (level c.succ 0)) ≤ 430 := by
    rw [depth_ex]
    have a := levelDepth c.succ 0
    omega
  refine ⟨h.ground,pad ord (by decide),?_,d⟩
  apply pad (d:=max 296 248+48) _ (by decide)
  refine lev.elim (e:=248) ?_ d
  rw [Line.rename_ex,renLevel]
  exact done r

theorem Top.limit (h : Top Γ t) (i : Pf Γ (.mem c t) 24) :
    Hit Γ (ex (andF (.mem c.succ 0) (.mem 0 t.succ))) 99 := by
  have r := Hit.mk (regularAt h.coord) (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p : Hit Γ (.all (.imp (.mem 0 t.succ)
      (ex (andF (.mem 1 0) (.mem 0 t.succ.succ))))) 96 := r.right.right.left
  exact (p.atSlot c).ap i

theorem Layer.unif (h : Layer Γ t) : Hit Γ (uniform t) (2^100+3) :=
  h.ground.uniformAt h.ordinal

theorem Layer.contains (h : Layer Γ t) (i : Pf Γ (.mem c t) d) :
    Pf Γ (inLevelF c t) (max d (2^100)+256) := by
  let P := level t.succ 0
  have j := h.unif.push P
  rw [renUniform] at j
  have v := h.existsLevel.opened.pf
  have law := (j.values v).left.atSlot c.succ
  have mem : Pf (P :: Γ.map (rename Fin.succ)) (.mem c.succ 0) (max (2^100+32) d+1) :=
    ap law.pf (Force.carry (added P Γ) i)
  apply pad (d:=max 600 (max (2^100+32) d+1+36)+48) _ (by omega)
  refine h.existsLevel.elim (e:=max (2^100+32) d+1+36) ?_ (small (dep_in ..))
  rw [renIn]
  exact done (inOfMem v mem)

private theorem useEq (k : EqEnv Γ) (a : Pf Γ (.mem x u) d) (z : Fin n) :
    Pf (.eq z x :: Γ) (.mem z u) (max 15 d+1) := by
  have f := k.push (.eq z x)
  have eq : Pf (.eq z x :: Γ) (.eq z x) 0 := get List.mem_cons_self
  exact ap (f.mem (f.symm eq) (f.refl u)) (extra _ a)

theorem subsetDouble (k : EqEnv Γ) (h : Pf Γ (doubleton x y z) 48)
    (a : Pf Γ (.mem x u) d) (b : Pf Γ (.mem y u) d) :
    Pf Γ (sub z u) (max d 80 + 40) := by
  let p := HF.Formula.mem 0 z.succ
  have k' := k.next p
  have r : Pf (p :: Γ.map (rename Fin.succ)) (doubleton x.succ y.succ z.succ) 48 :=
    Force.carry (added p Γ) h
  have cases := doubletonOut r (w:=0) (get (d:=0) List.mem_cons_self)
  have m : Pf (p :: Γ.map (rename Fin.succ)) (.mem x.succ u.succ) d := Force.carry (added p Γ) a
  have l : Pf (p :: Γ.map (rename Fin.succ)) (.mem y.succ u.succ) d := Force.carry (added p Γ) b
  have out := orCases cases (useEq k' m 0) (useEq k' l 0) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad ((done out).imp.all (of_decide_eq_true rfl)) (by omega)

theorem boundedDouble (k : Layer Γ t) (h : Pf Γ (doubleton x y z) 48)
    (a : Pf Γ (inLevelF x t) d) (b : Pf Γ (inLevelF y t) d) :
    Pf Γ (bounded z t) (max d (2^100) + 320) := by
  let P := level t.succ 0
  have j := k.unif.push P
  rw [renUniform] at j
  have v := k.existsLevel.opened.pf
  have f := added P Γ
  have eq := k.ground.equality.next P
  have r : Pf (P :: Γ.map (rename Fin.succ)) (doubleton x.succ y.succ z.succ) 48 :=
    Force.carry f h
  have m := memOfIn j v (carryIn f a)
  have l := memOfIn j v (carryIn f b)
  have sub := subsetDouble eq r m l
  let q := HF.Formula.mem 0 z.succ.succ
  have v' := Force.carry (added q (P :: Γ.map (rename Fin.succ))) v
  rw [renLevel] at v'
  have hit := (Hit.mk sub (of_decide_eq_true rfl)).fresh.start
  have out := inOfMem v' hit.pf
  apply pad (d:=max 600 (max d (2^100)+256)+48) _ (by omega)
  refine k.existsLevel.elim (e:=max d (2^100)+256) ?_ (small (boundedDepth ..))
  rw [renBounded]
  exact ((done out).imp.all).raise (by omega)

end Rank
end Q5Bounds.Frontend.SetProof.Order.Compose
end

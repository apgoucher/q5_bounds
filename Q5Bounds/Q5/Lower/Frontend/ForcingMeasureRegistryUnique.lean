import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryTwo
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAgreeRows

/-! # Uniqueness for the graph components defined by a set equation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open GraphKit
open Source.Forcing.Realize (tests)
open SetArithmetic (two three)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {P : HF.Formula 2} {x z u v b j : Fin n}

open Force (get ap)

structure Equality (Γ : List (HF.Formula n)) : Prop where
  eq : Order.EqEnv Γ
  ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ

theorem Equality.map (h : Equality Γ) (i : Force.extend f Γ Δ) : Equality Δ :=
  ⟨h.eq.map i,i _ h.ext⟩

theorem setShape (P : HF.Formula 2) (x u : Fin n) :
    binary (Orders.setF P) x u =
      .all (andF (.imp (.mem 0 x.succ) (binary P 0 u.succ))
        (.imp (binary P 0 u.succ) (.mem 0 x.succ))) := by
  simp only [binary,Orders.setF,rename,Line.rename_and,Line.rename_comp,SetArithmetic.two_map]
  rfl

private theorem inclusion (sm : depth P ≤ 470)
    (hx : Pf Γ (binary (Orders.setF P) x u) h)
    (hy : Pf Γ (binary (Orders.setF P) y u) h) :
    Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 x.succ) (.mem 0 y.succ)) (h+30) := by
  rw [setShape] at hx hy
  let Δ := HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have a : Pf Δ (.mem 0 x.succ) 0 := get List.mem_cons_self
  have left := hx.fresh.enlarge (show _ ≤ K by
    simp only [price,K,depth,depth_and,binary,depth_rename]; omega) le_rfl
  have right := hy.fresh.enlarge (show _ ≤ K by
    simp only [price,K,depth,depth_and,binary,depth_rename]; omega) le_rfl
  have l := left.left (by simp only [price,K,depth,depth_and,binary,depth_rename]; omega)
  have r := right.right (by simp only [price,K,depth,depth_and,binary,depth_rename]; omega)
  have b := Force.ap (Order.extra _ r) (Force.ap (Order.extra _ l) a)
  exact b.impI.enlarge (of_decide_eq_true rfl) (by omega)

theorem Equality.unique (E : Equality Γ) (sm : depth P ≤ 470)
    (hx : Pf Γ (binary (Orders.setF P) x u) h)
    (hy : Pf Γ (binary (Orders.setF P) y u) h) : Pf Γ (.eq x y) (h+59) := by
  have z := (inclusion sm hx hy).andI (inclusion sm hy hx) (of_decide_eq_true rfl)
  have g := (Deriv.allI (Δ:=Γ) z).enlarge (show _ ≤ K from of_decide_eq_true rfl) le_rfl
  have ext := Decide.CheckUnique.extAt (get (d:=0) E.ext) x y
  have v := Force.ap ext g
  exact Force.pad v (by omega)

theorem Equality.rewriteEntry (E : Equality Γ) (xz : Pf Γ (.eq x z) (h+59))
    (yv : Pf Γ (.eq y v) (h+59)) (xy : Pf Γ (entry e x y) 0) :
    Pf Γ (entry e z v) (h+417) := by
  let Q : HF.Formula 3 := entry 0 1 2
  have d : depth Q = 24 := rfl
  have t := E.eq.substitute Q (d.le.trans (by decide))
    (d:=h+59) (three e x y) (three e z v)
    (Fin.cases (Force.pad (E.eq.refl e) (by omega)) (Fin.cases xz (fun _ => yv)))
  have b := Force.ap t xy
  exact Force.pad b (by rw [d]; omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end

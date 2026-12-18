import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftLive
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildContext

/-! # Doubletons belong to the region
For live x and y, take a common bound b for their elements. Both x and
y belong to the power set of b, so {x,y} belongs to the next power set.
Only the region assumptions are used here, before pair closure is known.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct.Bounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open Row.Unary.Lookup (powerLaw contains)
open Row.Rejection.Trail.Native (casesAt)
open Superhuge (subset both)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y z a b c p w : Fin n} {P : HF.Formula n}

structure Region (Γ : List (HF.Formula n)) (U : Fin n) : Prop where
  proof : Pf Γ (rename (fun _ => U) Line.regionF) 0
  eq : Order.EqEnv Γ

theorem Region.map (A : Region Γ U) (e : Force.extend f Γ Δ) : Region Δ (f U) := by
  have h := carry e A.proof
  rw [Line.rename_comp] at h
  exact ⟨h,A.eq.map e⟩

open private Strong.narrow from Q5Bounds.Q5.Lower.Frontend.CodeStrongAgreement

private theorem parts (A : Region Γ U) :
    Pf Γ (rename (fun _ => U) Line.downF) 24 ∧
    Pf Γ (rename (fun _ => U) Line.powersF) 48 ∧
    Pf Γ (rename (fun _ => U) Line.commonF) 72 := by
  have r := A.proof
  have hs : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at r hs
  obtain ⟨h,a⟩ := Strong.narrow _ r hs
  obtain ⟨k,c⟩ := Strong.narrow _ h a
  exact ⟨r.left (fit (by omega)),h.left (fit (by omega)),k.left (fit (by omega))⟩

theorem down (A : Region Γ U) (j : Pf Γ (.mem a U) 24)
    (k : Pf Γ (.mem x a) d) : Pf Γ (.mem x U) (max 29 d+1) := by
  have h : Pf Γ (.imp (.mem a U) (.imp (.mem x a) (.mem x U))) 28 :=
    (((parts A).1.allE a).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (ap h j) k

private theorem power (A : Region Γ U) (j : Pf Γ (.mem a U) 24)
    (bdy : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ c, Pf Δ (.mem c (f U)) 24 → Pf Δ (powerLaw (f a) c) 24 →
      Pf Δ (rename f (.mem p U)) d) : Pf Γ (.mem p U) (max 51 d+48) := by
  let B := andF (.mem 0 U.succ) (powerLaw a.succ 0)
  have h : Pf Γ (.imp (.mem a U) (ex B)) 50 :=
    ((parts A).2.1.allE a).enlarge (of_decide_eq_true rfl) le_rfl
  have t : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  exact (ap h j).exE (q:=.mem p U) (bdy (Strong.bind Γ B) 0 (t.left (of_decide_eq_true rfl))
    (t.right (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem cover (A : Region Γ U) (j : Pf Γ (.mem x U) 2000) (k : Pf Γ (.mem y U) 2000)
    (bdy : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ c, Pf Δ (.mem c (f U)) 24 →
      Pf Δ (subset (f x) c) 48 → Pf Δ (subset (f y) c) 48 → Pf Δ (rename f (.mem p U)) d) :
    Pf Γ (.mem p U) (max 2002 d+48) := by
  let B := andF (subset x.succ 0) (subset y.succ 0)
  let C := andF (.mem 0 U.succ) B
  have h : Pf Γ (.imp (.mem x U) (.imp (.mem y U) (ex C))) 76 :=
    (((parts A).2.2.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl
  have t : Pf (C :: Γ.map (rename Fin.succ)) C 0 := get List.mem_cons_self
  have u := t.right (of_decide_eq_true rfl)
  exact (ap (ap h j) k).exE (q:=.mem p U)
    (bdy (Strong.bind Γ C) 0 (t.left (of_decide_eq_true rfl))
      (u.left (of_decide_eq_true rfl)) (u.right (of_decide_eq_true rfl)))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem moveMem (E : Order.EqEnv Γ) (j : Pf Γ (.mem x a) 51)
    (eq : Pf Γ (.eq y x) 0) : Pf Γ (.mem y a) 52 :=
  ap (Order.AtRank.mem (by decide) E (Order.AtRank.symm (by decide) E eq)
    (Order.AtRank.refl (by decide) E a)) j

private theorem subsetOf (E : Order.EqEnv Γ)
    (b : Pf Γ (doubleton x y z) 0) (jx : Pf Γ (.mem x a) 51) (jy : Pf Γ (.mem y a) 51) :
    Pf Γ (subset z a) 112 := by
  let H := HF.Formula.mem 0 z.succ
  let Δ := H :: Γ.map (rename Fin.succ)
  have e := Strong.bind Γ H
  have v : Pf Δ (doubleton x.succ y.succ z.succ) 0 := carry e b
  let R := orF (.eq 0 x.succ) (.eq 0 y.succ)
  have l : Pf Δ R 27 :=
    ap (((v.allE 0).enlarge (show _ ≤ K from of_decide_eq_true rfl) le_rfl).left
      (of_decide_eq_true rfl)) (get (d:=0) List.mem_cons_self)
  have i := Force.comp e (Force.addContext Δ R)
  have t : Pf Δ (.mem 0 a.succ) 103 := by
    refine (casesAt (Q:=.mem 0 a.succ) (P:=.eq 0 x.succ) (R:=.eq 0 y.succ)
      (d:=52) (get (Γ:=R :: Δ) List.mem_cons_self) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) ?_ ?_).inlineProof l
    · exact moveMem (x:=x.succ) ((E.map i).push _) (extra _ (carry i jx)) (get List.mem_cons_self)
    · exact moveMem (x:=y.succ) ((E.map i).push _) (extra _ (carry i jy)) (get List.mem_cons_self)
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem doubletonLive (A : Region Γ U) (b : Pf Γ (doubleton x y z) 0)
    (hx : Pf Γ (.mem x U) 2000) (hy : Pf Γ (.mem y U) 2000) :
    Pf Γ (.mem z U) 2050 := by
  refine cover A hx hy (d:=300) ?_
  intro m Δ f e c l a v
  refine power (p:=f z) (A.map e) l (d:=252) ?_
  intro k Θ g h p live law
  have mx := ap ((contains law (g (f x))).right (of_decide_eq_true rfl)) (carry h a)
  have my := ap ((contains law (g (f y))).right (of_decide_eq_true rfl)) (carry h v)
  have C := (A.map e).map h
  have small := subsetOf (x:=g (f x)) (y:=g (f y)) (z:=g (f z)) (a:=p)
    C.eq (carry (Force.comp e h) b) mx my
  refine power (p:=g (f z)) C live (d:=204) ?_
  intro s Ξ u i v l t
  have a := ap ((contains t (u (g (f z)))).right (of_decide_eq_true rfl)) (carry i small)
  exact pad (down (C.map i) l a) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Construct.Bounds
end

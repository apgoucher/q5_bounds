import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRankAtHeight
import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueExt

/-! # The ambient ordinal comparison from two instances of set induction

The outer induction compares an ordinal with every other ordinal.
The inner induction proves reverse inclusion under the two negative
comparison hypotheses. Both inductions take place in the same universe.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open CodeInduction
open Line.Ground (inductionF beforeF progressiveF)
open Superhuge (subset both uncountableCardinal)
open Q5Bounds.Frontend.SetProof.Order (closed EqEnv)
open SetArithmetic (rename two)
open private Line.downF from Q5Bounds.Q5.Lower.Frontend.CodeRegion

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z t : Fin n}

/-- Include irreflexivity, needed also at the larger checked ordinal. -/
def contrast (x : Fin n) : HF.Formula n :=
  andF ((HF.Formula.mem x x).imp .bot)
    ((ordinalFormula x).imp (.all ((ordinalFormula 0).imp
      (.imp ((HF.Formula.mem x.succ 0).imp .bot)
        (.imp ((HF.Formula.mem 0 x.succ).imp .bot) (.eq x.succ 0))))))

def outer : HF.Formula 3 := contrast 0
def inner : HF.Formula 3 := .imp (.mem 0 2) (.mem 0 1)
def reverseLaw : HF.Formula 0 := .all (.all (inductionF inner))

def prior (x : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 x.succ) (contrast 0))

structure Logic (Γ : List (HF.Formula n)) : Prop where
  eqs : EqEnv Γ
  ext : Pr Γ (closed n GroundMatrix.Equality.extF) 0
  ind : Pr Γ (closed n reverseLaw) 0

theorem Logic.map (A : Logic Γ) (i : Force.extend f Γ Δ) : Logic Δ := by
  have ext := move i A.ext
  have ind := move i A.ind
  exact ⟨A.eqs.map i, ext, ind⟩

theorem transfer (A : Logic Γ) (h : Pr Γ (.eq x y) d) (j : Pr Γ (.mem x z) 0) :
    Pr Γ (.mem y z) (max d 2 + 11) := by
  have r := Order.AtRank.refl (k:=R) (by decide) A.eqs z
  exact ap (Order.AtRank.mem (by decide) A.eqs h r) j

theorem fromSubsets (A : Logic Γ) (i : Pr Γ (subset x y) d) (j : Pr Γ (subset y x) e) :
    Pr Γ (.eq x y) (max d e + 31) := by
  have ext : Pr Γ (.imp (.all (both (.mem 0 x.succ) (.mem 0 y.succ))) (.eq x y)) 4 :=
    ((A.ext.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl
  have a : Pr (Γ.map (rename Fin.succ)) (.imp (.mem 0 x.succ) (.mem 0 y.succ)) (d+2) :=
    i.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have b : Pr (Γ.map (rename Fin.succ)) (.imp (.mem 0 y.succ) (.mem 0 x.succ)) (e+2) :=
    j.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have p := (a.andI b (of_decide_eq_true rfl)).allI.enlarge
    (r:=R) (of_decide_eq_true rfl) le_rfl
  exact pad (ap ext p) (by omega)

theorem trans (o : Pr Γ (ordinalFormula x) 0) (i : Pr Γ (.mem y x) 0)
    (j : Pr Γ (.mem z y) 0) : Pr Γ (.mem z x) 30 := by
  have s := specialize (o.left (of_decide_eq_true rfl)) y (of_decide_eq_true rfl)
  exact ap (specialize (ap s i) z (of_decide_eq_true rfl)) j

theorem memberOrdinal (o : Pr Γ (ordinalFormula x) 0) (i : Pr Γ (.mem y x) 0) :
    Pr Γ (ordinalFormula y) 86 := by
  have members := o.right (of_decide_eq_true rfl)
  have first : Pr Γ (transitiveFormula y) 27 :=
    ap (specialize members y (of_decide_eq_true rfl)) i
  let Δ := HF.Formula.mem 0 y.succ :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := Order.added _ _
  have child := trans (x:=x.succ) (y:=y.succ) (z:=0)
    (move j o) (move j i) (take List.mem_cons_self)
  have second : Pr Δ (transitiveFormula 0) 31 :=
    ap (specialize (move j members) 0 (of_decide_eq_true rfl)) child
  exact pad (first.andI (second.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl)
    (of_decide_eq_true rfl)) (by decide)

/-- A member of X outside Z would make Z a member of X. -/
theorem contained (A : Logic Γ) (h : Pr Γ (prior x) 0)
    (o : Pr Γ (ordinalFormula x) 0) (u : Pr Γ (ordinalFormula z) 86)
    (out : Pr Γ (.imp (.mem z x) .bot) 0) : Pr Γ (subset x z) 124 := by
  let Δ := (HF.Formula.mem (0 : Fin (n+1)) z.succ).imp .bot ::
    HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ a => .tail _ (.tail _ (List.mem_map_of_mem a))
  have mx : Pr Δ (.mem 0 x.succ) 0 := take (.tail _ List.mem_cons_self)
  have no : Pr Δ (.imp (.mem 0 z.succ) .bot) 0 := take List.mem_cons_self
  have ox : Pr Δ (ordinalFormula x.succ) 0 := move i o
  have notin : Pr Δ (.imp (.mem z.succ 0) .bot) 33 := by
    have j := Force.addContext Δ (.mem z.succ 0)
    exact (ap (move j (move i out))
      (trans (move j ox) (move j mx) (take List.mem_cons_self))).impI.enlarge
        (of_decide_eq_true rfl) le_rfl
  have c : Pr Δ (contrast 0) 3 :=
    ap (specialize (move i h) 0 (of_decide_eq_true rfl)) mx
  have a := ap (c.right (of_decide_eq_true rfl)) (memberOrdinal ox mx)
  have oz : Pr Δ (ordinalFormula z.succ) 86 := move i u
  have b := ap (specialize a z.succ (of_decide_eq_true rfl)) oz
  have same : Pr Δ (.eq 0 z.succ) 92 := ap (ap b no) notin
  have bad := ap (move i out) (transfer (A.map i) same mx)
  exact bad.impI.classical.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
end

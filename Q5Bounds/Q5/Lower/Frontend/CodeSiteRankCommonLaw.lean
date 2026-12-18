import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankResidual
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRules

/-! # Common bounds from two fixed laws of the rank

Fix x and y in the named universe U. Use its pairing law to obtain
a member p of U containing x and y, using reflexivity at both points.
Use the union law of U on p to get a member z of U. For any ambient
t in x, transitivity puts t in U. Thus the restricted union test
can be instantiated at this very t, and x witnesses its inner
existential. This proves x ⊆ z. Repeat with y and return z.

Both existential eliminations below use exactly the guarded negated
universal that occurs in the relativized formulas. No witness is
chosen outside the continuation in which the two laws are available.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Measure (Pr R ask askI take specialize move)
open Superhuge (both subset)
open private Line.downF Line.commonF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y p z t : Fin n} {P : HF.Formula (n+1)}

def refl : HF.Formula n := .all (.eq 0 0)
def down (U : Fin n) : HF.Formula n :=
  .all (.all (.imp (.mem 1 U.succ.succ) (.imp (.mem 0 1) (.mem 0 U.succ.succ))))
def pair (U x y p : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ)
    (both (.mem 0 p.succ) (orF (.eq 0 x.succ) (.eq 0 y.succ))))
def union (U p z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ)
    (both (.mem 0 z.succ) (ask U.succ (andF (.mem 0 p.succ.succ) (.mem 1 0)))))
def pairs (U : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (.all (.imp (.mem 0 U.succ.succ)
    (ask U.succ.succ (pair U.succ.succ.succ 2 1 0)))))
def unions (U : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (ask U.succ (union U.succ.succ 1 0)))
def bound (U x y : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 U.succ) (andF (subset x.succ 0) (subset y.succ 0)))

theorem pairAt : pairs (0 : Fin 1) = Prepared.Tag.closedAt (PureZFCore.sentence .pairing) := rfl
theorem unionAt : unions (0 : Fin 1) = Prepared.Tag.closedAt (PureZFCore.sentence .union) := rfl

def openAt (Γ : List (HF.Formula n)) (U : Fin n) (P : HF.Formula (n+1)) :=
  P :: HF.Formula.mem 0 U.succ :: Γ.map (rename Fin.succ)

theorem enter (Γ : List (HF.Formula n)) (U : Fin n) (P : HF.Formula (n+1)) :
    Force.extend Fin.succ Γ (openAt Γ U P) :=
  fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i))

theorem reject (u : Pr Γ (ask U P) d) (small : depth P ≤ 512)
    (bad : Pr (openAt Γ U P) .bot e) : Pr Γ .bot (max d (e+8)+1) := by
  have h : Pr Γ (.all (.imp (.mem 0 U.succ) (.imp P .bot))) (e+8) := by
    unfold openAt at bad
    apply bad.impI.impI.allI.enlarge _ le_rfl
    simp only [price,depth,Measure.R]
    omega
  exact Measure.ap u h

private theorem choose (a : Pr Γ (pair U x y p) 0) (live : Pr Γ (.mem t U) 0)
    (h : Pr Γ (orF (.eq t x) (.eq t y)) 16) : Pr Γ (.mem t p) 28 := by
  have atom : Pr Γ ((HF.Formula.mem t U).imp
      (both (.mem t p) (orF (.eq t x) (.eq t y)))) 2 :=
    specialize a t (of_decide_eq_true rfl)
  exact Measure.ap ((Measure.ap atom live).right (of_decide_eq_true rfl)) h

theorem first (r : Pr Γ refl 0) (a : Pr Γ (pair U x y p) 0) (h : Pr Γ (.mem x U) 0) :
    Pr Γ (.mem x p) 28 := by
  apply choose a h
  have eq : Pr Γ (.eq x x) 2 := specialize r x (of_decide_eq_true rfl)
  let D := HF.Formula.imp (.eq x x) .bot
  let E := HF.Formula.imp (.eq x y) .bot
  have bad : Pr (D :: Γ) .bot 3 :=
    Measure.ap (take (d:=0) List.mem_cons_self) (eq.weaken (fun _ i => .tail _ i))
  have no : Pr (E :: D :: Γ) .bot 3 := bad.weaken (fun _ i => .tail _ i)
  exact no.impI.classical.impI.enlarge (of_decide_eq_true rfl) (by decide)

theorem second (r : Pr Γ refl 0) (a : Pr Γ (pair U x y p) 0) (h : Pr Γ (.mem y U) 0) :
    Pr Γ (.mem y p) 28 := by
  apply choose a h
  have eq : Pr Γ (.eq y y) 2 := specialize r y (of_decide_eq_true rfl)
  have yes : Pr ((HF.Formula.imp (.eq y x) .bot) :: Γ) (.eq y y) 2 :=
    eq.weaken (fun _ i => .tail _ i)
  exact yes.impI.enlarge (of_decide_eq_true rfl) (by decide)

theorem includeOne (a : Pr Γ (down U) 0) (b : Pr Γ (union U p z) 0)
    (old : Pr Γ (.mem x U) 0) (h : Pr Γ (.mem x p) 28) :
    Pr Γ (subset x z) 65 := by
  let D := HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := fun _ j => .tail _ (List.mem_map_of_mem j)
  have lo : Pr D (down U.succ) 0 := move i a
  have m : Pr D (.mem 0 x.succ) 0 := take List.mem_cons_self
  have v : Pr D (.mem x.succ U.succ) 0 := move i old
  have r : Pr D ((HF.Formula.mem x.succ U.succ).imp
      ((HF.Formula.mem 0 x.succ).imp (.mem 0 U.succ))) 4 :=
    specialize (specialize lo x.succ (of_decide_eq_true rfl)) 0 (of_decide_eq_true rfl)
  have l := Measure.ap (Measure.ap r v) m
  have u : Pr D (union U.succ p.succ z.succ) 0 := move i b
  let C := andF (HF.Formula.mem 0 p.succ.succ) (.mem 1 0)
  have q : Pr D ((HF.Formula.mem 0 U.succ).imp (both (.mem 0 z.succ) (ask U.succ C))) 2 :=
    specialize u 0 (of_decide_eq_true rfl)
  have c : Pr D (andF (.mem x.succ p.succ) (.mem 0 x.succ)) 52 :=
    (move i h).andI m (of_decide_eq_true rfl)
  have witness := askI (v:=C) x.succ v c (of_decide_eq_true rfl)
  have joined := Measure.ap ((Measure.ap q l).right (of_decide_eq_true rfl)) witness
  exact joined.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Common
end

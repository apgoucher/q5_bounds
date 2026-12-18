import Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceNumbers
import Q5Bounds.Q5.Lower.Frontend.CodeSearchNumberLaws

/-! # Numerical outputs from equality and Extensionality

Given an arbitrary inductive set, its empty member agrees with the
claimed zero, and a successor member agrees with the claimed successor.
Transport those memberships to obtain the universal number test.
This proof needs neither an inductive set as an axiom nor Pairing.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth)
variable {n : Nat} {Γ : List (HF.Formula n)}

namespace Pure
open AddSeed
open AddAdvance (induct)
open private AddAdvance.succIncl AddAdvance.nextMember
  from Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceNumbers
variable {x y z : Fin n}

def theory : List (HF.Formula 0) :=
  [Order.eqRefl,Order.eqSymm,Order.eqTrans,Order.eqMem,GroundMatrix.Equality.extF]

structure Basis (Γ : List (HF.Formula n)) : Prop where
  eq : Order.EqEnv Γ
  ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ

theorem basis : Basis theory := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · exact List.mem_cons_self
  · exact .tail _ List.mem_cons_self
  · exact .tail _ (.tail _ List.mem_cons_self)
  · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
  · exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem Basis.fresh (s : Basis Γ) : Basis (Γ.map (rename Fin.succ)) :=
  ⟨s.eq.fresh,List.mem_map_of_mem s.ext⟩

theorem Basis.push (s : Basis Γ) (p : HF.Formula n) : Basis (p :: Γ) :=
  ⟨s.eq.push p,.tail _ s.ext⟩

private theorem byMembers (s : Basis Γ)
    (l : Pf (Γ.map (rename Fin.succ)) ((HF.Formula.mem 0 x.succ).imp (.mem 0 y.succ)) 300)
    (r : Pf (Γ.map (rename Fin.succ)) ((HF.Formula.mem 0 y.succ).imp (.mem 0 x.succ)) 300) :
    Pf Γ (.eq x y) 340 := by
  have both := l.andI r (of_decide_eq_true rfl)
  have ext : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
    (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp s.ext
  exact (((ext.allE x).allE y).mp both.allI).enlarge (of_decide_eq_true rfl) (by decide)

private theorem emptyEq (s : Basis Γ) (a : Pf Γ (empty x) 24) (b : Pf Γ (empty y) 24) :
    Pf Γ (.eq x y) 340 := by
  have u := vacuous (t:=.mem 0 y.succ) a (of_decide_eq_true rfl)
  have v := vacuous (t:=.mem 0 x.succ) b (of_decide_eq_true rfl)
  exact byMembers s (u.fresh.enlarge (of_decide_eq_true rfl) (by decide))
    (v.fresh.enlarge (of_decide_eq_true rfl) (by decide))

private theorem succEq (s : Basis Γ) (a : Pf Γ (successor z x) 24)
    (b : Pf Γ (successor z y) 24) : Pf Γ (.eq x y) 340 := by
  have a' : Pf (Γ.map (rename Fin.succ)) (successor z.succ x.succ) 24 := a.subst Fin.succ
  have b' : Pf (Γ.map (rename Fin.succ)) (successor z.succ y.succ) 24 := b.subst Fin.succ
  exact byMembers s (AddAdvance.succIncl a' b' 0) (AddAdvance.succIncl b' a' 0)

private theorem move (s : Basis Γ) (a : Pf Γ (.eq x y) 340) (b : Pf Γ (.mem x z) 24) :
    Pf Γ (.mem y z) 351 :=
  ap (Order.AtRank.mem (by decide) s.eq a (Order.AtRank.refl (by decide) s.eq z)) b

theorem emptyNumber (s : Basis Γ) (a : Pf Γ (empty x) 24) : Pf Γ (number x) 512 := by
  let Q := induct (0 : Fin (n+1))
  let P := andF (empty (0 : Fin (n+2))) (HF.Formula.mem 0 1)
  let D := P :: (Q :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have k : Pf (Q :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have p : Pf D P 0 := get List.mem_cons_self
  have u : Basis D := (s.fresh.push Q).fresh.push P
  have a' : Pf D (empty x.succ.succ) 24 := AddSeed.raise P (AddSeed.raise Q a)
  have l := emptyEq u (p.left (of_decide_eq_true rfl)) a'
  have w := move u l (p.right (of_decide_eq_true rfl))
  have b := (k.left (of_decide_eq_true rfl)).exE (q:=.mem x.succ 0) w
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact b.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem succNumber (s : Basis Γ) (a : Pf Γ (number x) 512)
    (b : Pf Γ (successor x y) 24) : Pf Γ (number y) 600 := by
  let Q := induct (0 : Fin (n+1))
  let P := andF (successor x.succ.succ 0) (HF.Formula.mem 0 1)
  let D := P :: (Q :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have k : Pf (Q :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have p : Pf D P 0 := get List.mem_cons_self
  have u : Basis D := (s.fresh.push Q).fresh.push P
  have b' : Pf D (successor x.succ.succ y.succ.succ) 24 := AddSeed.raise P (AddSeed.raise Q b)
  have l := succEq u (p.left (of_decide_eq_true rfl)) b'
  have w := move u l (p.right (of_decide_eq_true rfl))
  have v := AddAdvance.nextMember (a:=x.succ) (AddSeed.raise Q a) k
  have t := v.exE (q:=.mem y.succ 0) w (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem equalNumber (s : Basis Γ) (a : Pf Γ (number x) 0) (b : Pf Γ (.eq y x) 0) :
    Pf Γ (number y) 298 := by
  have ag : Order.AtRank.Agree K Γ (fun _ : Fin 1 => x) (fun _ => y) 5 :=
    fun _ => ⟨Order.AtRank.symm (by decide) s.eq b,pad b (by decide)⟩
  have i : Pf Γ ((number x).imp (number y)) 297 :=
    Order.AtRank.congr s.eq (number (0 : Fin 1)) (of_decide_eq_true rfl) _ _ ag (by decide)
  exact ap i a

theorem eqn : Pf theory equal 310 := by
  let E := (basis.fresh.push (number 0)).fresh.push (.eq 0 1)
  have h := equalNumber (x:=1) (y:=0) E (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact h.impI.allI.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem base : Pf theory zero 518 := by
  have h := emptyNumber (x:=0) (basis.fresh.push (empty 0)) (get List.mem_cons_self)
  exact h.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem step : Pf theory succ 612 := by
  let E := (basis.fresh.fresh.push (number 0)).push (successor 0 1)
  have h := succNumber (x:=0) (y:=1) E (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact h.impI.impI.allI.allI.enlarge (of_decide_eq_true rfl) le_rfl

end Pure
end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end

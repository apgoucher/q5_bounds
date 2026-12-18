import Q5Bounds.Q5.Lower.Frontend.CodeRowTermEquation
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBase

/-! # Uniqueness of a variable's value

A real unique lookup rules out the empty default. If no unique
lookup exists, both outputs are empty and extensionality identifies
them.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad get ap extra carry fit room bind)
open GuardRewrite (Bi)
open GuardRewrite.Lookup (raw original originalOnly originalDepth originalOnlyDepth tripleDepth rawDepth)
open DecoderLookup (iffF iffDepth child childDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth)
open MP.Witness.Reach (Base)
open private Line.rename_and Line.rename_or Line.rename_comp Line.rename_number Line.rename_ex
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U L T x y z a b r s σ τ u v : Fin n}

open private soleMap from Q5Bounds.Q5.Lower.Frontend.CodeRowTermTableMap
open Unary.Lookup (rawMap)

private def anyUnique (U σ a : Fin n) :=
  ex (originalOnly U.succ σ.succ a.succ 0)

private theorem givesUnique (o : Pf Γ (originalOnly U σ a x) 0) :
    Pf Γ (anyUnique U σ a) 12 := by
  unfold anyUnique
  refine Deriv.exI x ?_ (fit (by rw [depth_ex,originalOnlyDepth]; decide))
  rw [soleMap]
  exact o

private theorem forceReal (o : Pf Γ (originalOnly U σ a x) 0)
    (c : Pf Γ (choice U σ a y) (variableCost+49)) :
    Pf Γ (originalOnly U σ a y) (variableCost+90) := by
  let R := originalOnly U σ a y
  let N := R.imp .bot
  let Q := anyUnique U σ a
  have sm : price (andF (empty y) (Q.imp .bot)) ≤ Strong.K := by
    have z : depth (empty y) = 2 := rfl
    apply fit
    simp only [Q,anyUnique,depth_and,z,depth,depth_ex,originalOnlyDepth]
    decide
  have h : Pf (N::Γ) (andF (empty y) (Q.imp .bot)) (variableCost+50) :=
    ap (extra N c) (get (d:=0) List.mem_cons_self)
  have bad := ap (h.right sm) (extra N (givesUnique o))
  exact bad.impI.classical.enlarge
    (max_le (max_le le_rfl (fit (by
      change depth (((originalOnly U σ a y).imp .bot).imp .bot) ≤ _
      simp only [depth,originalOnlyDepth]
      decide))) (fit ((originalOnlyDepth U σ a y).le.trans (by decide)))) (by decide)

private def allOther (U σ a x : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 U.succ).imp
    ((raw σ.succ a.succ 0).imp (.eq 0 x.succ)))

private theorem allOtherSize (U σ a x : Fin n) : depth (allOther U σ a x) ≤ 300 := by
  simp only [allOther,depth,rawDepth]; decide

private theorem others (o : Pf Γ (originalOnly U σ a x) 0) (y : Fin n) :
    Pf Γ ((HF.Formula.mem y U).imp ((raw σ a y).imp (.eq y x))) 50 := by
  have r : Pf Γ (andF (raw σ a x) (allOther U σ a x)) 24 :=
    o.right (fit ((originalOnlyDepth U σ a x).le.trans (by decide)))
  have sz := allOtherSize U σ a x
  have t : Pf Γ (allOther U σ a x) 48 :=
    r.right (fit (by rw [depth_and,rawDepth]; omega))
  have test := (t.allE y).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename,rename,rename,rawMap,rename] at test
  exact test

private theorem matchesLookup (o : Pf Γ (originalOnly U σ a x) 0)
    (c : Pf Γ (choice U σ a y) (variableCost+49)) :
    Pf Γ (.eq y x) (variableCost+160) := by
  have ok := forceReal o c
  have sm := fit ((originalOnlyDepth U σ a y).le.trans (show 197 ≤ 4000 by decide))
  have r : Pf Γ (andF (raw σ a y) (allOther U σ a y)) (variableCost+114) := ok.right sm
  have sz := allOtherSize U σ a y
  have u := r.left (fit (by rw [depth_and,rawDepth]; omega))
  exact pad (ap (ap (others o y) (ok.left sm)) u) (by decide)

private theorem emptyValues (A : Base Γ)
    (nx : Pf Γ ((originalOnly U σ a x).imp .bot) 0)
    (cx : Pf Γ (choice U σ a x) (variableCost+49))
    (cy : Pf Γ (choice U σ a y) (variableCost+49)) :
    Pf Γ (.eq y x) (2^231-64) := by
  let N := (anyUnique U σ a).imp .bot
  have sz (z : Fin n) : price (andF (empty z) N) ≤ Strong.K := by
    have hz : depth (empty z) = 2 := rfl
    apply fit
    simp only [N,anyUnique,depth_and,hz,depth,depth_ex,originalOnlyDepth]
    decide
  have t : Pf Γ (andF (empty x) N) (variableCost+50) := ap cx nx
  let O := originalOnly U σ a y
  have no : Pf Γ (O.imp .bot) (variableCost+77) :=
    (ap (extra O (t.right (sz _))) (givesUnique (x:=y) (get List.mem_cons_self))).impI.enlarge
      (max_le le_rfl (fit (by simp only [O,depth,originalOnlyDepth]; decide))) le_rfl
  have fx := t.left (sz _)
  have fy := (ap cy no).left (sz _)
  have e := (A.facts.data.basis.env.push (empty y)).push (empty x)
  have u := e.emptyEq (x:=y) (y:=x) (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get List.mem_cons_self)
  have w := u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have p := ((extra (empty y) fx).cut w).enlarge (show _ ≤ Strong.K by
    exact of_decide_eq_true rfl) le_rfl
  exact (fy.cut p).enlarge (of_decide_eq_true rfl) (by decide)

theorem fromUnique (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (ta : Pf Γ (tagged i a r) 0) (hi : i ≤ 1)
    (o : Pf Γ (originalOnly U σ a x) 0) :
    Pf Γ (tripleF T a σ x) (2^231) := by
  have z := variableEquation A G h live na ta hi x
  have l : Pf Γ (.mem x U) 24 := o.left (fit ((originalOnlyDepth U σ a x).le.trans (by decide)))
  have v : Trail.Fits Γ (terminal U σ a x) (24+24) :=
    (Trail.done l).and ((Trail.done o).left _)
  exact pad (ap (z.right (variableRoom ..)) (v ((terminalShort ..).trans (by decide)))) (by decide)

private theorem choiceOf (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (ta : Pf Γ (tagged i a r) 0) (hi : i ≤ 1)
    (b : Pf Γ (tripleF T a σ y) 0) :
    Pf Γ (choice U σ a y) (variableCost+49) := by
  have z := variableEquation A G h live na ta hi y
  exact (ap (z.left (variableRoom ..)) b).right (fit ((terminalShort ..).trans (by decide)))

theorem uniqueOutput (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (ta : Pf Γ (tagged i a r) 0) (hi : i ≤ 1)
    (o : Pf Γ (originalOnly U σ a x) 0)
    (b : Pf Γ (tripleF T a σ y) 0) : Pf Γ (.eq y x) (2^231) :=
  pad (matchesLookup o (choiceOf A G h live na ta hi b)) (by decide)

theorem variableUnique (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (ta : Pf Γ (tagged i a r) 0) (hi : i ≤ 1)
    (b : Pf Γ (tripleF T a σ y) 0)
    (c : Pf Γ (tripleF T a σ x) 0) : Pf Γ (.eq y x) (2^231) := by
  let P := originalOnly U σ a x
  have cx := choiceOf A G h live na ta hi c
  have cy := choiceOf A G h live na ta hi b
  refine pad (termCases (p:=P) (d:=variableCost+160) (e:=2^231-64)
    (by unfold P;rw [originalOnlyDepth];decide) (of_decide_eq_true rfl) ?_ ?_) (by decide)
  · exact matchesLookup (get List.mem_cons_self) (extra P cy)
  · exact emptyValues (A.map (Force.addContext Γ (P.imp .bot))) (get List.mem_cons_self)
      (extra _ cx) (extra _ cy)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end

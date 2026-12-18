import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagCompare

/-! # Comparing the entire successor expression in a flag

A compiler for bounded arithmetic can work directly on the graph of
q * modulus + 1 at D. When D is S(w), regularity proves that the
intermediate product was w. No separate numerical assumption on this
intermediate witness is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P)
open MatrixEval.RejectPath (flag)
open MP.Witness.Reach (Base)
open Trail (Stage Small Setup)
open Item1SchemaChallenge (sig)
open Strong (Pf pad)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {a l D M w L Z X r r' b i h j v x y : Fin n}
    {B : SortContext sig} {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat}

open GraphKit (depth depth_ex depth_and)
open SetArithmetic (rename three)
open DecoderArithmetic
open private Line.rename_ex Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {q : Fin n}

def value (a M q D : Fin n) :=
  ex (andF (result a.succ M.succ 0 q.succ) (successor 0 D.succ))

theorem valueSize (a M q D : Fin n) : depth (value a M q D) ≤ 600 := by
  have s := resultSize a.succ M.succ 0 q.succ
  rw [value,depth_ex,depth_and,AddAdvance.succDepth]
  omega

theorem writeValue (step : Pf Γ (successor w D) 48)
    (r : Pf Γ (result a M w q) d) : Pf Γ (value a M q D) (max d 48+36) := by
  refine Deriv.exI w ?_ (Strong.fit ((valueSize ..).trans (by decide)))
  rw [Line.rename_and,resultMap]
  have s := resultSize a M w q
  have k : price (andF (result a M w q) (successor w D)) ≤ Strong.K := by
    apply Strong.fit
    rw [depth_and,AddAdvance.succDepth]; omega
  exact r.andI step k

private theorem predecessor (A : Base Γ) (p : AddSeed.Pf Γ (successor x D) 0)
    (q : AddSeed.Pf Γ (successor y D) 0) : AddSeed.Pf Γ (.eq x y) 600 := by
  have E := A.facts.data.basis.env
  have a := AddSeed.pad p (show 0 ≤ 256 by decide)
  have b := AddSeed.pad q (show 0 ≤ 256 by decide)
  have left := AddSeed.ap (AddAdvance.successorTest b x).1 (AddAdvance.selfMember E a)
  have right := AddSeed.ap (AddAdvance.successorTest a y).1 (AddAdvance.selfMember E b)
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  have clash : AddSeed.Pf Γ (.imp (.mem x y) (.imp (.mem y x) .bot)) 4 :=
    ((no.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl
  let P := HF.Formula.mem x y
  have stop := AddSeed.ap (AddSeed.extra P clash) (AddSeed.get (d:=0) List.mem_cons_self)
  have back := AddSeed.ap (AddSeed.extra P right) stop
  exact AddSeed.pad (Unpair.splitAt left ((E.push P).symm back)
    (AddSeed.get (d:=0) List.mem_cons_self) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem samePred (A : Base Γ) (p : Pf Γ (successor x D) 24)
    (q : Pf Γ (successor y D) 48) : Pf Γ (.eq x y) 672 := by
  let U := successor x D
  let V := successor y D
  let j := Force.comp (Force.addContext Γ U) (Force.addContext (U :: Γ) V)
  have z := predecessor (x:=x) (y:=y) (D:=D) (A.map j)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  exact ((z.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (Strong.extra U q)).inlineProof p

private def four (a b c d : Fin n) : Fin 4 → Fin n :=
  Fin.cases c (three a b d)

private theorem replaceProduct (A : Base Γ) (e : Pf Γ (.eq x w) 672)
    (r : Pf Γ (result a M x q) 24) : Pf Γ (result a M w q) 7400 := by
  have agree : Order.AtRank.Agree Strong.K Γ (four a M x q) (four a M w q) 677 := by
    refine Fin.cases ?_ (fun j => ?_)
    · exact ⟨pad e (by decide),Order.AtRank.symm (by decide) A.eq e⟩
    · have z := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq (three a M q j)
      exact ⟨pad z (by decide),pad z (by decide)⟩
  have sm := resultSize (1 : Fin 4) 2 0 3
  have z := Order.AtRank.congr A.eq (result 1 2 0 3) (by unfold Strong.K;omega)
    _ _ agree (by decide)
  rw [resultMap,resultMap] at z
  exact pad (Strong.ap z r) (by omega)

theorem readValue (A : Base Γ) (step : Pf Γ (successor w D) 48)
    (r : Pf Γ (value a M q D) d) : Pf Γ (result a M w q) (max d 7400+48) := by
  let U := andF (result a.succ M.succ 0 q.succ) (successor 0 D.succ)
  have j := Strong.bind Γ U
  have z : Pf (U :: Γ.map (rename Fin.succ)) U 0 := Strong.get List.mem_cons_self
  have c : price U ≤ Strong.K := by
    apply Strong.fit
    have b := valueSize a M q D
    change depth (ex U) ≤ 600 at b
    rw [depth_ex] at b; omega
  refine r.exE (p:=U) ?_ (Strong.room ((valueSize ..).trans (by decide)))
    (Strong.room ((resultSize ..).trans (by decide)))
  rw [resultMap]
  have e := samePred (x:=0) (y:=w.succ) (D:=D.succ) (A.map j) (z.right c) (Strong.carry j step)
  exact replaceProduct (A.map j) e (z.left c)

/-- Transport across the comparison of the full term at D. The
remaining expression proof does not need access to w. -/
theorem compareProduct {Q : HF.Formula n} (A : Base Γ) (step : Pf Γ (successor w D) 48)
    (toExpr : Pf Γ (value a M q D) 572 → Pf Γ Q (2^232))
    (fromExpr : Pf Γ Q 48 → Pf Γ (value a M q D) (2^232)) :
    Comparison Γ (result a M w q) Q :=
  ⟨fun r => pad (toExpr (writeValue step r)) (by decide),
    fun h => pad (readValue A step (fromExpr h)) (by decide)⟩

theorem ofExpressions
    (bound : ∀ {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
      {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat} {a l : Fin n},
      Base Γ → Trail.Prepared t → Register t ρ k a → Register t ρ 2 l →
      Pf Γ (number a) 512 → Pf Γ (number l) 512 →
      Comparison Γ (DecoderArithmetic.Path.bound a l) (t.view ρ (low k)))
    (product : ∀ {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
      {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat} {a D M q : Fin n},
      Base Γ → Trail.Prepared t → Register t ρ k a → Register t ρ 3 D →
      Register t ρ 4 M → Register t ρ 11 q →
      Pf Γ (number a) 512 → Pf Γ (number D) 512 → Pf Γ (number M) 512 → Pf Γ (number q) 48 →
      (Pf Γ (value a M q D) 572 → Pf Γ (t.view ρ (equality k)) (2^232)) ∧
      (Pf Γ (t.view ρ (equality k)) 48 → Pf Γ (value a M q D) (2^232))) :
    Arithmetic := by
  refine ⟨@bound,?_⟩
  intro n m Γ B t ρ k a l w D M q A g regs r num nq
  have p := product A g regs.index regs.dividend regs.factor r num.na num.nd num.nm nq
  exact compareProduct A num.step p.1 p.2

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end

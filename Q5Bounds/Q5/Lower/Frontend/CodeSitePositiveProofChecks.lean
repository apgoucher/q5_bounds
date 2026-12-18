import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofConstant
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofZero

/-! # The obligations for the finite answer table

The single semantic law used for a row has one free variable W.
The arithmetic carrier, the length, and the registers are supplied
only when running the corresponding bounded test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0
open VonNeumannArithmetic (andF)
open GraphKit (depth depth_and)
open MatrixEval (E P bvar equal ltCode op exCode allCode)
open MatrixEval.Coding (pair)
open MatrixEval.Table (x y a b u v z t f one plus times out yes tm atom connective binder
  someChild allChildren testTerms testFormulas)
variable {good : HF.Formula 1} {G : HF.Formula 1} {Ω : List (HF.Formula 1)}

def tailTest : P :=
  MatrixEval.Table.two (.imp (t (bvar (plus x one)) (pair y a) b) (t (bvar x) a b))

def nextTest : P :=
  MatrixEval.Table.unary (.imp (t (MatrixEval.succ x) a b) (out (.both (t x a u) (.eq b (plus u one)))))

def notTest : P :=
  MatrixEval.Table.unary (.imp (f (pair (.lit 4) x) a b)
    (out (.both (f x a u) (.iff (yes b) (.neg (yes u))))))

structure TermChecks (good : HF.Formula 1) : Prop where
  tail : Check good tailTest (2^242)
  next : Check good nextTest (2^242)
  add : Check good (tm 2 (plus u v)) (2^242)
  mul : Check good (tm 3 (times u v)) (2^242)

def basic := andF (andF headLaw zeroLaw) (andF (constLaw true) (constLaw false))

def specification (rest : HF.Formula 1) := andF basic rest

theorem basicSize : depth basic ≤ 220 := by
  have s := headSize
  have t := zeroSize
  have p := constSize true
  have q := constSize false
  rw [basic,depth_and,depth_and,depth_and]
  omega

variable {rest : HF.Formula 1}

theorem specSize (small : depth rest ≤ 996) : depth (specification rest) ≤ 1000 := by
  have h := basicSize
  rw [specification,depth_and]
  omega

open Strong (Pf K pad fit)
open SetArithmetic (rename)
open GraphKit (depth_rename depth_and)
open CodeInduction
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem basicRules (small : depth rest ≤ 996) :
    Clause (specification rest) headLaw ∧ Clause (specification rest) zeroLaw ∧
      ∀ value, Clause (specification rest) (constLaw value) := by
  have get {n} {Γ : List (HF.Formula n)} {W : Fin n}
      (u : Pf Γ (accepts (specification rest) W) 0) :
      Pf Γ (accepts headLaw W) 2048 ∧ Pf Γ (accepts zeroLaw W) 2048 ∧
      Pf Γ (accepts (constLaw true) W) 2048 ∧ Pf Γ (accepts (constLaw false) W) 2048 := by
    have h := specSize small
    have k := h
    rw [specification,depth_and,basic,depth_and,depth_and,depth_and] at k
    rw [accepts,specification,Line.rename_and] at u
    have a := u.left (fit (by rw [depth_and,depth_rename,depth_rename];rw [specification,depth_and] at h;omega))
    rw [basic,Line.rename_and] at a
    have cost : price (andF (accepts (andF headLaw zeroLaw) W)
        (accepts (andF (constLaw true) (constLaw false)) W)) ≤ K :=
      fit (by simp only [accepts,depth_and,depth_rename];omega)
    have l : Pf Γ (rename (fun _ => W) (andF headLaw zeroLaw)) 48 := a.left cost
    have r : Pf Γ (rename (fun _ => W) (andF (constLaw true) (constLaw false))) 48 := a.right cost
    rw [Line.rename_and] at l r
    exact ⟨pad (l.left (fit (by simp only [depth_and,depth_rename];omega))) (by decide),
      pad (l.right (fit (by simp only [depth_and,depth_rename];omega))) (by decide),
      pad (r.left (fit (by simp only [depth_and,depth_rename];omega))) (by decide),
      pad (r.right (fit (by simp only [depth_and,depth_rename];omega))) (by decide)⟩
  refine ⟨fun u => (get u).1,fun u => (get u).2.1,?_⟩
  intro value n Γ W u
  cases value
  · exact (get u).2.2.2
  · exact (get u).2.2.1

structure FormulaChecks (good : HF.Formula 1) : Prop where
  eq : Check good (atom (equal x y) a (.eq u v)) (2^242)
  lt : Check good (atom (ltCode x y) (pair z a) (.lt u v)) (2^242)
  neg : Check good notTest (2^242)
  conj : Check good (connective 5 (.both (yes u) (yes v))) (2^242)
  disj : Check good (connective 6 (.either (yes u) (yes v))) (2^242)
  imply : Check good (connective 7 (.imp (yes u) (yes v))) (2^242)
  iff : Check good (connective 8 (.iff (yes u) (yes v))) (2^242)
  some : Check good (binder (exCode x y) (someChild one) (allChildren z)) (2^242)
  all : Check good (binder (allCode x y) (allChildren one) (someChild z)) (2^242)

theorem TermChecks.checked (c : TermChecks (specification rest)) (small : depth rest ≤ 996) :
    Check (specification rest) testTerms (2^243) := by
  obtain ⟨head,zero,_⟩ := basicRules small
  exact Check.pad (Check.both (checkHead head) (Check.both c.tail (Check.both (checkZero zero)
    (Check.both c.next (Check.both c.add c.mul))))) (by decide)

theorem FormulaChecks.checked (c : FormulaChecks (specification rest)) (small : depth rest ≤ 996) :
    Check (specification rest) testFormulas (2^243) := by
  obtain ⟨_,_,constant⟩ := basicRules small
  exact Check.pad (Check.both (checkConst true (constant true))
    (Check.both (checkConst false (constant false))
    (Check.both c.eq (Check.both c.lt (Check.both c.neg
    (Check.both c.conj (Check.both c.disj (Check.both c.imply
    (Check.both c.iff (Check.both c.some c.all)))))))))) (by decide)

theorem verification (small : depth rest ≤ 996) (prepare : Prepare Ω G (specification rest))
    (terms : TermChecks (specification rest)) (formulas : FormulaChecks (specification rest)) :
    Verification Ω G :=
  ⟨specification rest,specSize small,prepare,tests (terms.checked small) (formulas.checked small)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end

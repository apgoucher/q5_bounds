import Q5Bounds.Q5.Lower.GraphHierarchy
import Q5Bounds.Theory.StructuralRecursion

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two rename)
open Q5Bounds.Theory

def computation (op : HF.Formula 2) : HF.Formula 2 :=
  rename (two 1 0) (StructuralRecursion.template op)

def rankFormula := computation (orF (.mem 0 1) (.eq 0 1))
def levelFormula := computation (.all (.imp (.mem 0 1) (.mem 0 2)))
def fixedHierarchyTests := hierarchyTests rankFormula levelFormula

/-- There are two tests per graph and two more for the region sets. -/
theorem fixedHierarchyTests_size : size fixedHierarchyTests ≤ 486 := by
  have bound (φ : HF.Formula 2) (d : Nat) (eq : depth φ = d) :
      (failureTest (.imp φ .bot)).size ≤ 8*d + 68 ∧ (ambientTest φ).size ≤ 8*d + 74 := by
    have a := failureTest_bound (.imp φ .bot)
    have b := ambientTest_bound φ
    rw [depth,depth,eq] at a
    omega
  have r := bound rankFormula 47 (by decide +kernel)
  have l := bound levelFormula 47 (by decide +kernel)
  have s := bound singleFormula 7 (by decide +kernel)
  have cons {t : Test} {ts : List Test} {n : Nat} (h : t.size ≤ n)
      (k : size ts ≤ n) : size (t::ts) ≤ n + 6 := Nat.add_le_add_right (max_le h k) _
  exact cons (show levelReflection.size ≤ 480 by rw [levelReflection_size]; decide)
    (cons (show levelTransfer.size ≤ 474 by rw [levelTransfer_size]; decide)
    (cons (r.1.trans (show 8*47+68 ≤ 468 by decide))
    (cons (r.2.trans (show 8*47+74 ≤ 462 by decide))
    (cons (l.1.trans (show 8*47+68 ≤ 456 by decide))
    (cons (l.2.trans (show 8*47+74 ≤ 450 by decide))
    (cons (s.1.trans (show 8*7+68 ≤ 444 by decide))
    (cons (s.2.trans (show 8*7+74 ≤ 438 by decide))
       (show size [] ≤ 438 by decide))))))))

end Q5Bounds.Q5.Lower.GraphKit

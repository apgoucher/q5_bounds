import Q5Bounds.Q5.Lower.Frontend.CodeRegisteredMP
import Q5Bounds.Q5.Lower.Frontend.CodeStrongAgreement

/-! # The numerical witnesses and the implication used by the MP row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

open Search.Reflection.Operation.Forward.Joint.Lookup (rows)
open Children (up bindSlots answer)
open Recognize (inside child site twoChildren budget)
open private join from Q5Bounds.Q5.Lower.Frontend.CodeRecognizeChild

abbrev laws := rows [DecoderLookup.mpTest]
abbrev branch := HF.Formula.eq 5 3 :: Rejection.tableOf laws
abbrev shifted : Fin 6 → Fin 21 := up 4 ∘ site

def readImp (D c b a : Fin n) := rename (Decoder.four D c b a) decoder.imp

/-- Four witnesses l, r, B, C. The last test uses just the numerical parser. -/
def parsed : HF.Formula 21 :=
  andF (child shifted 11 3 1) (andF (child shifted 11 2 0)
    (andF (number 14) (readImp (shifted 3) 0 1 14)))

abbrev opened := inside branch 4 parsed

def Needed := Pf branch (bindSlots 4 parsed) (2^245)

def arrow (U D c b a s : Fin n) :=
  let read := fun i => rename (Decoder.four U D i s) Line.satF
  (read c).imp ((read b).imp (read a))

def Logical := Pf opened (arrow (shifted 2) (shifted 3) 0 1 14 13) (2^245)

theorem readDepth (D c b a : Fin n) : depth (readImp D c b a) ≤ 300 := by
  rw [readImp,depth_rename]
  decide +kernel

theorem parsedDepth : depth parsed ≤ 950 := by
  have u := Recognize.childDepth shifted 11 3 1
  have v := Recognize.childDepth shifted 11 2 0
  have t := readDepth (shifted 3) 0 1 14
  simp only [parsed,depth_and,DecoderLookup.numberDepth]
  omega

private theorem release (k : Nat) {x y : HF.Formula (n+k)}
    (a : Pf Γ (bindSlots k x) d)
    (inSize : depth x + 3*k ≤ 2000) (outSize : depth y + 3*k ≤ 2000)
    (b : Pf (inside Γ k x) y e) :
    Pf Γ (bindSlots k y) (max d e+60*k+3) := by
  induction k generalizing e with
  | zero =>
    rw [inside] at b
    rw [bindSlots] at a ⊢
    exact pad (ap (Recognize.close (by omega) (by omega) b) a) (by omega)
  | succ k ih =>
    rw [inside] at b
    have h := (Recognize.topField Γ k (ex x)).exE (q:=ex y)
      (b.exFresh (fit (by rw [depth_ex]; omega)))
      (room (by rw [depth_ex]; omega)) (room (by rw [depth_ex]; omega))
    exact pad (ih (x:=ex x) (y:=ex y) a (by rw [depth_ex]; omega)
      (by rw [depth_ex]; omega) h) (by omega)

theorem atNode :
    Pf opened (number 1) 512 ∧ Pf opened (number 0) 512 ∧
    Pf opened (number 14) 512 ∧ Pf opened (readImp (shifted 3) 0 1 14) 96 := by
  have t := Recognize.topField branch 4 parsed
  have z := parsedDepth
  unfold parsed at t z
  obtain ⟨l,u,i⟩ := Quantified.separate t z
  obtain ⟨r,w,j⟩ := Quantified.separate u i
  obtain ⟨a,h,_⟩ := Quantified.separate w j
  have guard {y v : Fin 21} {d : Nat} (c : Pf opened (child shifted 11 y v) d) :
      Pf opened (number v) (d+72) := by
    have sm := Recognize.childDepth shifted 11 y v
    unfold Recognize.child at c sm
    obtain ⟨_,c,sm⟩ := Quantified.separate c (sm.trans (by decide))
    obtain ⟨_,c,sm⟩ := Quantified.separate c sm
    exact (Quantified.separate c sm).1
  exact ⟨pad (guard l) (by decide),pad (guard r) (by decide),
    pad a (by decide),pad h (by decide)⟩

/-- The exact second field of Rejection.TestsFor for the registered row. -/
theorem fromLogical (p : Needed) (m : Logical) :
    Children.D (.eq 5 3 :: Rejection.tableOf laws) (twoChildren site 10 9 7) budget := by
  let q := Recognize.mpFacts shifted 14 13 11 3 2 1 0
  have sm : depth q ≤ 950 := (Recognize.mpAt shifted 14 13 12 11 3 2 1 0).input
  have t := Recognize.topField branch 4 parsed
  have z := parsedDepth
  unfold parsed at t z
  obtain ⟨l,u,i⟩ := Quantified.separate t z
  have r := (Quantified.separate u i).1
  have c : Pf opened q (2^245+48) := join (pad l (by decide)) (pad r (by decide)) m sm
  exact pad (release 4 (x:=parsed) (y:=q) p (by have := parsedDepth; omega)
    (by omega) c) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP
end

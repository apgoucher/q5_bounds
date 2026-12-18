import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastRules
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProof
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericDecode
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPairGraph
import Q5Bounds.Q5.Lower.Frontend.CodeSetSpecialise

/-! # The formula component of the grammar set

A formula address must give an answer at every matching emission and
every assignment. Keep the output bit arbitrary, so a caller can use
its own representative of zero or one. Both polarities are needed when
checking compound formulas.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.MP (sat satMap)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {π : Fin 6 → Fin n} {ν H S : Fin n}

open Source.Forcing.Decoder (four four_map)
open HistoryAgreement.Graph (Ground)

namespace Proof.Scan.Truth
variable {U D A : Fin n} {R : HF.Formula 5}

def signed (good : HF.Formula 1) (U D x b σ y o : Fin n) : HF.Formula n :=
  andF ((sat U D b σ).imp ((numeralF o 1).imp (CanHit good 1 x y o)))
    (((sat U D b σ).imp .bot).imp ((numeralF o 0).imp (CanHit good 1 x y o)))

def clause (good : HF.Formula 1) (i H U T D N z x b σ y o : Fin n) : HF.Formula n :=
  (index 1 i N z x).imp <| (entryF 1 H z x b).imp <|
  (number N).imp <| (number z).imp <| (numeralF z 0).imp <|
  (number x).imp <| (number b).imp <| (number y).imp <| (number o).imp <|
  (Assigned good T σ N z y).imp <| signed good U D x b σ y o

def each (U : Fin n) (p : HF.Formula (n+1)) := HF.Formula.all (.imp (.mem 0 U.succ) p)

def formula (good : HF.Formula 1) : HF.Formula 5 :=
  each 2 <| each 3 <| each 4 <| each 5 <| each 6 <| each 7 <| each 8 <|
    clause good 7 8 9 10 11 6 5 4 3 2 1 0

/-- The term part shares all four parameters and the same grammar set. -/
def test (good : HF.Formula 1) (term : HF.Formula 5) := andF (formula good) term

theorem signedMap (g : Fin n → Fin m) :
    rename g (signed good U D x b σ y o) =
    signed good (g U) (g D) (g x) (g b) (g σ) (g y) (g o) := by
  simp only [signed, Line.rename_and, rename, satMap, Line.rename_num, canHitMap]

theorem clauseMap (g : Fin n → Fin m) :
    rename g (clause good i H U T D N z x b σ y o) =
    clause good (g i) (g H) (g U) (g T) (g D) (g N) (g z) (g x) (g b) (g σ) (g y) (g o) := by
  simp only [clause, rename, indexMap, entryMap, Line.rename_number, Line.rename_num,
    assignedMap, signedMap]

theorem signedSize (sg : depth good ≤ 1000) (U D x b σ y o : Fin n) :
    depth (signed good U D x b σ y o) ≤ 1140 := by
  have h := canHitSize sg (k:=1) (by decide) x y o
  have z : depth (numeralF o 0) ≤ 250 := by simp only [numeralF]; exact of_decide_eq_true rfl
  have w : depth (numeralF o 1) ≤ 250 := by simp only [numeralF]; exact of_decide_eq_true rfl
  simp only [signed,depth_and,depth,Row.MP.satDepth]
  omega

private theorem step {P Q : HF.Formula n} {r k : Nat}
    (a : depth P ≤ r) (b : depth Q ≤ k) : depth (P.imp Q) ≤ max r k + 1 := by
  rw [depth]
  exact Nat.succ_le_succ (max_le_max a b)

theorem clauseSize (sg : depth good ≤ 1000) (i H U T D N z x b σ y o : Fin n) :
    depth (clause good i H U T D N z x b σ y o) ≤ 1200 := by
  have h := signedSize sg U D x b σ y o
  have r := assignedSize sg T σ N z y
  have v := indexSize (j:=1) (by decide) i N z x
  have t := entrySize (k:=1) (by decide) H z x b
  have w : depth (numeralF z 0) ≤ 250 := by simp only [numeralF]; exact of_decide_eq_true rfl
  have num (v : Fin n) : depth (number v) ≤ 19 := (AddAdvance.numDepth v).le
  exact (step v (step t (step (num N) (step (num z) (step w (step (num x) (step (num b)
    (step (num y) (step (num o) (step r h)))))))))).trans (by decide)

theorem formulaSize (sg : depth good ≤ 1000) : depth (formula good) ≤ 1240 := by
  have h := clauseSize (n:=12) sg 7 8 9 10 11 6 5 4 3 2 1 0
  have next {j} {p : HF.Formula (j+1)} {d : Nat} (u : Fin j) (l : depth p ≤ d) :
      depth (each u p) ≤ d + 2 := by
    simp only [each,depth]
    omega
  exact (next 2 (next 3 (next 4 (next 5 (next 6 (next 7 (next 8 h))))))).trans (by decide)

private theorem inner {p : HF.Formula (m+1)} {u : Fin m} {h : Nat}
    (t : depth (each u p) ≤ h) : depth p ≤ h := by
  simp only [each,depth] at t
  omega

private theorem next {p : HF.Formula (m+1)} {ρ : Fin m → Fin n} {u : Fin m}
    (a : Pf Γ (rename ρ (each u p)) d) (arg : Fin n) (l : Pf Γ (.mem arg (ρ u)) e)
    (sz : depth (each u p) ≤ 4000) :
    Pf Γ (rename (Fin.cases arg ρ) p) (max (d+2) e+1) := by
  have h := a.specialise arg (fit sz)
  rw [rename, rename] at h
  exact ap h l

open private live from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPairGraph

theorem applyFormula (sg : depth good ≤ 1000) (gr : Ground Γ U)
    (ev : Pf Γ (Strong.test (formula good) (four H U T D) i) 75)
    (nN : AddSeed.Pf Γ (number N) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (nx : AddSeed.Pf Γ (number x) 0) (nb : AddSeed.Pf Γ (number b) 0)
    (ls : Pf Γ (.mem σ U) 0) (ny : AddSeed.Pf Γ (number y) 0)
    (no : AddSeed.Pf Γ (number o) 0) :
    Pf Γ (clause good i H U T D N z x b σ y o) 2100 := by
  have h := formulaSize sg
  unfold Strong.test formula at ev
  unfold formula at h
  have p := next ev N (live gr (AddSeed.pad nN (by decide))) (h.trans (by decide))
  have h := inner h
  have p := next p z (live gr (AddSeed.pad nz (by decide))) (h.trans (by decide))
  have h := inner h
  have p := next p x (live gr (AddSeed.pad nx (by decide))) (h.trans (by decide))
  have h := inner h
  have p := next p b (live gr (AddSeed.pad nb (by decide))) (h.trans (by decide))
  have h := inner h
  have p := next p σ ls (by omega)
  have h := inner h
  have p := next p y (live gr (AddSeed.pad ny (by decide))) (h.trans (by decide))
  have h := inner h
  have p := next p o (live gr (AddSeed.pad no (by decide))) (by omega)
  rw [clauseMap] at p
  exact pad p (by decide)

theorem size (sg : depth good ≤ 1000) (sr : depth R ≤ 3000) :
    depth (test good R) ≤ 3010 := by
  rw [test,depth_and]
  have := formulaSize sg
  omega

theorem read (sg : depth good ≤ 1000) (sr : depth R ≤ 3000)
    (law : Pf Γ (Strong.law (test good R) A S (four H U T D)) 0)
    (hit : Pf Γ (.mem i S) 0) :
    Pf Γ (Strong.test (formula good) (four H U T D) i) 75 ∧
    Pf Γ (Strong.test R (four H U T D) i) 75 := by
  have v := (Least.readAt ((size sg sr).trans (by decide)) law hit).2
  unfold Strong.test test at v
  rw [Line.rename_and] at v
  have h := formulaSize sg
  exact ⟨v.left (fit (by simp only [depth_and,depth_rename]; omega)),
    v.right (fit (by simp only [depth_and,depth_rename]; omega))⟩

private theorem up {p : HF.Formula n} (h : AddSeed.Pf Γ p 0) : Pf Γ p 0 :=
  h.enlarge (by decide) le_rfl

/-- Read both answers before choosing a polarity. This also works on
the children of a negation or of a bounded quantifier. -/
theorem answers (sg : depth good ≤ 1000) (sr : depth R ≤ 3000)
    (gr : Ground Γ U) (law : Pf Γ (Strong.law (test good R) A S (four H U T D)) 0)
    (nN : AddSeed.Pf Γ (number N) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nx : AddSeed.Pf Γ (number x) 0) (nb : AddSeed.Pf Γ (number b) 0)
    (ny : AddSeed.Pf Γ (number y) 0) (no : AddSeed.Pf Γ (number o) 0)
    (grammar : Hit Γ S N z x) (emission : Hit Γ H z x b)
    (ls : Pf Γ (.mem σ U) 0) (a : Pf Γ (Assigned good T σ N z y) 0) :
    Pf Γ (signed good U D x b σ y o) 2200 := by
  obtain ⟨i,_,_,_,addr,hit⟩ := grammar
  obtain ⟨j,_,_,_,addr',hit'⟩ := emission
  have h := applyFormula sg gr (read sg sr law hit).1 nN nz nx nb ls ny no
  have v := ap (ap h (addr.read (by decide))) (entered (by decide) addr' hit')
  have w := ap (ap (ap v (up nN)) (up nz)) (up zero)
  have t := ap (ap (ap (ap w (up nx)) (up nb)) (up ny)) (up no)
  exact pad (ap t a) (by decide)

theorem formulaAnswer (sg : depth good ≤ 1000) (sr : depth R ≤ 3000)
    (gr : Ground Γ U) (law : Pf Γ (Strong.law (test good R) A S (four H U T D)) 0) :
    FormulaAnswer Γ good H S U T D := by
  intro m Δ f e N z x b σ y o nN nz zero nx nb ny no one gram emit ls asn pos
  have w := carry e law
  rw [Strong.renameLaw, four_map] at w
  have v := answers sg sr (gr.map e) w nN nz zero nx nb ny no gram emit ls asn
  exact pad (ap (ap (v.left (fit ((signedSize sg ..).trans (by decide)))) pos) (up one))
    (by decide)

end Proof.Scan.Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root

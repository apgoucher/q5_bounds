import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftSpec
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeCases

/-! # Reading a graph recording the transferred free variables -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}

theorem freeTagMap (f : Fin n → Fin m) :
    rename f (tagged 1 a i) = tagged 1 (f a) (f i) := by
  rw [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

namespace ShiftGraph

def point (T t h N s i a x : Fin n) :=
  iffF (entry s a x) (andF (.mem i N) (shiftValue T t h i x))

theorem pointMap (f : Fin n → Fin m) :
    rename f (point T t h N s i a x) =
      point (f T) (f t) (f h) (f N) (f s) (f i) (f a) (f x) := by
  simp only [point,iffF,Line.rename_and,rename,Order.renameEntry,shiftValueMap]

theorem pointSize (T t h N s i a x : Fin n) :
    depth (point T t h N s i a x) ≤ 920 := by
  have := shiftValueDepth T t h i x
  simp only [point,iffDepth,entryDepth,depth_and,depth]
  omega

theorem atValue (g : Pf Γ (shiftGraph T t h N s) 0) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (tagged 1 a i) 0) (x : Fin n) :
    Pf Γ (iffF (entry s a x) (andF (.mem i N) (shiftValue T t h i x))) 600 := by
  change Pf Γ (.all (.imp (number 0) (.all (.imp (tagged 1 0 1)
    (.all (point T.succ.succ.succ t.succ.succ.succ h.succ.succ.succ N.succ.succ.succ
      s.succ.succ.succ 2 1 0)))))) 0 at g
  have a₁ := (g.allE i).enlarge (max_le le_rfl (fit ((shiftGraphDepth ..).trans
    (by decide)))) le_rfl
  have atI : Pf Γ (.all (.imp (tagged 1 0 i.succ)
      (.all (point T.succ.succ t.succ.succ h.succ.succ N.succ.succ s.succ.succ
      i.succ.succ 1 0)))) 513 := by
    rw [rename,Line.rename_number,rename,rename,freeTagMap,rename,pointMap] at a₁
    exact ap a₁ ni
  have atC : Pf Γ (.all (point T.succ t.succ h.succ N.succ s.succ i.succ a.succ 0)) 516 := by
    have c := (atI.allE a).enlarge (max_le le_rfl (fit (by
      have := MP.Tag.tagSize (k:=1) (by decide) 0 i.succ
      have := pointSize T.succ.succ t.succ.succ h.succ.succ N.succ.succ s.succ.succ i.succ.succ 1 0
      simp only [depth]
      omega))) le_rfl
    rw [rename,freeTagMap,rename,pointMap] at c
    exact ap c tag
  have b := (atC.allE x).enlarge (max_le le_rfl (fit (by
    have := pointSize T.succ t.succ h.succ N.succ s.succ i.succ a.succ 0
    rw [depth]; omega))) le_rfl
  rw [pointMap] at b
  exact pad b (by decide)

end ShiftGraph

def alt (T t i x : Fin n) :=
  ex (andF (number 0) (andF (successor 0 i.succ)
    (ex (andF (tagged 1 0 1) (tripleF T.succ.succ 0 t.succ.succ x.succ.succ)))))

theorem shiftCases (p : Pf Γ (shiftValue T t h i x) 0) (sz : depth P ≤ 1500)
    (base : Pf (andF (empty i) (.eq x h) :: Γ) P d)
    (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j c, Pf Δ (number j) 0 → Pf Δ (successor j (f i)) 0 →
      Pf Δ (tagged 1 c j) 0 → Pf Δ (tripleF (f T) c (f t) (f x)) 0 →
      Pf Δ (rename f P) d) :
    Pf Γ P (d+400) := by
  let W := alt T t i x
  let Q := andF (tagged 1 (0 : Fin (n+2)) 1)
    (tripleF T.succ.succ 0 t.succ.succ x.succ.succ)
  let R := andF (number (0 : Fin (n+1))) (andF (successor 0 i.succ) (ex Q))
  let H := R :: (W :: Γ).map (rename Fin.succ)
  let S := number (0 : Fin (n+1))
  let U := successor 0 i.succ
  let Ξ := U :: S :: H
  let A := tagged 1 (0 : Fin (n+2)) 1
  let B := tripleF T.succ.succ 0 t.succ.succ x.succ.succ
  have tagSmall : depth A ≤ 150 := tagOneSize ..
  have sq : depth Q ≤ 160 := by
    change depth (andF A B) ≤ 160
    rw [depth_and,show depth B = 30 from rfl]; omega
  have su : depth (andF U (ex Q)) ≤ 170 := by
    rw [depth_and,depth_ex,show depth U = 7 from rfl]; omega
  have sr : depth R ≤ 180 := by
    change depth (andF S (andF U (ex Q))) ≤ 180
    rw [depth_and,show depth S = 19 from rfl]; omega
  have sw : depth W ≤ 190 := by
    change depth (ex R) ≤ 190
    rw [depth_ex]; omega
  have sw' : depth (orF (andF (empty i) (.eq x h)) W) ≤ 800 := by
    exact (shiftTight T t h i x).trans (by decide)
  refine pad (Rejection.Trail.Native.casesAt (R:=W) (d:=d+300) p
    sw' (room (sz.trans (by decide))) (pad base (by omega)) ?_) (by omega)
  let Φ := Q :: Ξ.map (rename Fin.succ)
  have j := Force.comp (Force.addContext Γ W) (bind (W :: Γ) R)
  have k := Force.comp j (Force.comp (Force.addContext H S) (Force.addContext (S::H) U))
  have l := Force.comp (bind Ξ Q) (Force.comp (Force.addContext Φ A) (Force.addContext (A::Φ) B))
  have l₀ := Force.comp k l
  have sz' : price (rename Fin.succ P) + 64 ≤ Strong.K := room (by rw [depth_rename]; omega)
  have u : Pf Ξ S 0 := get (.tail _ List.mem_cons_self)
  have w : Pf Ξ U 0 := get List.mem_cons_self
  have t₁ := step l₀ 1 0 (carry l u) (carry l w)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have v : Pf Φ Q 0 := get List.mem_cons_self
  have k₁ : Pf Φ (rename Fin.succ (rename Fin.succ P)) (24+(24+d)) := by
    rw [Line.rename_comp]
    exact (t₁.inlineProof (extra A (v.right (fit (sq.trans (by decide)))))).inlineProof
      (v.left (fit (sq.trans (by decide))))
  have a : Pf H R 0 := get List.mem_cons_self
  have b := a.right (fit (sr.trans (by decide)))
  have c := b.right (fit (su.trans (by decide)))
  have z := (extra U (extra S c)).exE (q:=rename Fin.succ P)
    k₁ (room (by rw [depth_ex]; omega)) sz'
  have o := (z.inlineProof (extra S (b.left (fit (su.trans (by decide)))))).inlineProof
    (a.left (fit (sr.trans (by decide))))
  have v : Pf (W :: Γ) W 0 := get List.mem_cons_self
  exact pad (v.exE (p:=R) (q:=P) o (room (sw.trans (by decide))) (room (sz.trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment

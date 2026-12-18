import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTableMap
import Q5Bounds.Q5.Lower.Frontend.CodeRowPropEquations
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPHistory

/-! # Formula and term comparison over two assignment slots -/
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

def equalAt (T s t a x : Fin n) : HF.Formula n :=
  .all (.imp (tripleF T.succ a.succ s.succ 0) (tripleF T.succ x.succ t.succ 0))

theorem equalMap (f : Fin n → Fin m) :
    rename f (equalAt T s t a x) = equalAt (f T) (f s) (f t) (f a) (f x) := by
  rw [equalAt,rename,rename,tripleMap,tripleMap]
  rfl

theorem equalSize (T s t a x : Fin n) : depth (equalAt T s t a x) = 32 := rfl

def answer (formula : Bool) (U T D a x s t : Fin n) :=
  if formula then law (sat U D a s) (sat U D x t) else equalAt T s t a x

theorem answerMap (f : Fin n → Fin m) :
    rename f (answer formula U T D a x s t) =
      answer formula (f U) (f T) (f D) (f a) (f x) (f s) (f t) := by
  cases formula
  · exact equalMap f
  · simp only [answer,↓reduceIte,law,Line.rename_and,rename,satMap]

theorem answerSize (formula : Bool) (U T D a x s t : Fin n) :
    depth (answer formula U T D a x s t) ≤ 200 := by
  cases formula <;>
    simp only [answer,Bool.false_eq_true,↓reduceIte,equalSize,law,depth_and,depth,satDepth] <;> decide

def row (formula : Bool) (U T D a x : Fin n) (R : HF.Formula (n+2)) :=
  HF.Formula.all (.all (.imp R (answer formula U.succ.succ T.succ.succ D.succ.succ
    a.succ.succ x.succ.succ 1 0)))

theorem rowSize (formula : Bool) (U T D a x : Fin n) (small : depth R ≤ 1500) :
    depth (row formula U T D a x R) ≤ 1503 := by
  have h := answerSize formula U.succ.succ T.succ.succ D.succ.succ a.succ.succ x.succ.succ 1 0
  rw [row,depth,depth,depth]
  omega

theorem rowUse (h : Pf Γ (row formula U T D a x R) d) (small : depth R ≤ 1500)
    (u : Pf Γ (rename (Fin.cases t (Fin.cases s id)) R) e) :
    Pf Γ (answer formula U T D a x s t) (max d e+10) := by
  have sz := rowSize formula U T D a x small
  have g := (h.allE s).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at g
  rw [row,depth] at sz
  have w := (g.allE t).enlarge (max_le le_rfl (fit (by
    rw [depth,depth_rename]
    rw [depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,answerMap] at w
  have eq : atSlot t ∘ Fin.cases 0 (Fin.succ ∘ atSlot s) =
      Fin.cases t (Fin.cases s id) := funext (Fin.cases rfl fun _ => rfl)
  rw [eq] at w
  exact pad (ap w u) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment

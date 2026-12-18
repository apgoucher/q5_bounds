import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPort

/-! # Applying captured variable comparisons at the actual two codes -/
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
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}

variable {k k' : Nat}

private theorem taggedRename (f : Fin n → Fin m) (k : Nat) (a b : Fin n) :
    rename f (tagged k a b) = tagged k (f a) (f b) := by
  rw [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

theorem portUse (hk : k ≤ 28) (hl : k' ≤ 28) (p : Pf Γ (port k k' T s t i j) d)
    (ta : Pf Γ (tagged k a i) 0) (tb : Pf Γ (tagged k' b j) 0) :
    Pf Γ (equalAt T s t a b) (d+60) := by
  have sz := portDepth hk hl T s t i j
  have g := (p.allE a).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at g
  rw [port,depth] at sz
  have w := (g.allE b).enlarge (max_le le_rfl (fit (by
    rw [depth,depth_rename]
    rw [depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,rename,equalMap] at w
  have eq : atSlot b ∘ Fin.cases 0 (Fin.succ ∘ atSlot a) =
      Fin.cases b (Fin.cases a id) := funext (Fin.cases rfl fun _ => rfl)
  rw [eq] at w
  rw [taggedRename,taggedRename] at w
  exact pad (ap (ap w ta) tb) (by omega)

theorem equalUse (p : Pf Γ (equalAt T s t a b) d) (v : Pf Γ (tripleF T a s x) e) :
    Pf Γ (tripleF T b t x) (max d e+6) := by
  have u := (p.allE x).enlarge (max_le le_rfl (fit (p:=equalAt T s t a b) (by rw [equalSize]; decide))) le_rfl
  rw [rename,tripleMap,tripleMap] at u
  exact pad (ap u v) (by omega)

theorem oldBoundUse (p : Pf Γ (oldBound T s t z) d) (v : Pf Γ (.mem i z) 0) :
    Pf Γ (port 0 0 T s t i i) (d+60) := by
  have u := (p.allE i).enlarge (max_le le_rfl (fit (p:=oldBound T s t z) (by have sz := matchSize z T z z s t; simp only [matchAt,depth_and] at sz; omega))) le_rfl
  rw [rename,rename,portMap] at u
  exact pad (ap u v) (by omega)

theorem oldHeadUse (p : Pf Γ (oldHead T s t z) d) (v : Pf Γ (empty i) 0) :
    Pf Γ (port 1 0 T s t i z) (d+60) := by
  have u := (p.allE i).enlarge (max_le le_rfl (fit (p:=oldHead T s t z) (by have sz := matchSize z T z z s t; simp only [matchAt,depth_and] at sz; omega))) le_rfl
  rw [rename,portMap] at u
  exact pad (ap u v) (by omega)

theorem oldFreeUse (p : Pf Γ (oldFree T s t N) d) (nj : Pf Γ (number j) 0)
    (step : Pf Γ (successor j i) 0) (lt : Pf Γ (.mem i N) 0) :
    Pf Γ (port 1 1 T s t i j) (d+60) := by
  have u := (p.allE j).enlarge (max_le le_rfl (fit (p:=oldFree T s t N) (by have sz := matchSize N T N N s t; simp only [matchAt,depth_and] at sz; omega))) le_rfl
  rw [rename,Line.rename_number,rename] at u
  have g := ap u nj
  have w := (g.allE i).enlarge (max_le le_rfl (fit (by
    rw [depth,depth_rename]
    have sp := portDepth (k:=1) (k':=1) (by decide) (by decide)
      T.succ.succ s.succ.succ t.succ.succ 0 1
    have st : depth (successor (1 : Fin (n+2)) 0) = 7 := rfl
    simp only [depth]
    omega))) le_rfl
  rw [Line.rename_comp,rename,rename,rename,portMap] at w
  exact pad (ap (ap w step) lt) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment

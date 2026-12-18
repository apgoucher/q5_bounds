import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagOpen

/-! # Shifted assignments for generalisation

A bound slot below the depth is unchanged on the two sides. Old free
slot zero moves to the bound slot at depth, while old free slot i+1
moves to free slot i. Both sides read their own stack in the same term
directory. No concrete witness for a term code is baked into the test.
-/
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
open Source.Forcing.Arithmetic.Test (tagged)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def port (k l : Nat) (T s t i j : Fin n) : HF.Formula n :=
  .all (.all (.imp (tagged k 1 i.succ.succ) (.imp (tagged l 0 j.succ.succ)
    (equalAt T.succ.succ s.succ.succ t.succ.succ 1 0))))

def oldBound (T s t z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 z.succ) (port 0 0 T.succ s.succ t.succ 0 0))

def oldHead (T s t z : Fin n) : HF.Formula n :=
  .all (.imp (empty 0) (port 1 0 T.succ s.succ t.succ 0 z.succ))

def oldFree (T s t N : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.all (.imp (successor 1 0)
    (.imp (.mem 0 N.succ.succ) (port 1 1 T.succ.succ s.succ.succ t.succ.succ 0 1)))))

def matchAt (U T N z s t : Fin n) :=
  andF (.mem s U) (andF (.mem t U) (andF (oldFree T s t N)
    (andF (oldBound T s t z) (oldHead T s t z))))

def matchTwo (U T N z : Fin n) :=
  matchAt U.succ.succ T.succ.succ N.succ.succ z.succ.succ 1 0

def compare (formula : Bool) (U T D N z a x : Fin n) :=
  row formula U T D a x (matchTwo U T N z)

variable {k k' : Nat}

theorem portDepth (hk : k ≤ 28) (hl : k' ≤ 28) (T s t i j : Fin n) :
    depth (port k k' T s t i j) ≤ 815 := by
  have := MP.Tag.tagSize hk 1 i.succ.succ
  have := MP.Tag.tagSize hl 0 j.succ.succ
  simp only [port,depth,equalSize]
  omega

theorem matchSize (U T N z s t : Fin n) : depth (matchAt U T N z s t) ≤ 850 := by
  have a := portDepth (k:=0) (k':=0) (by decide) (by decide) T.succ s.succ t.succ 0 0
  have b := portDepth (k:=1) (k':=0) (by decide) (by decide) T.succ s.succ t.succ 0 z.succ
  have c := portDepth (k:=1) (k':=1) (by decide) (by decide)
    T.succ.succ s.succ.succ t.succ.succ 0 1
  have ni {m : Nat} (x : Fin m) : depth (number x) = 19 := rfl
  have zi {m : Nat} (x : Fin m) : depth (empty x) = 2 := rfl
  have si {m : Nat} (x y : Fin m) : depth (successor x y) = 7 := rfl
  simp only [matchAt,oldFree,oldHead,oldBound,depth_and,depth,ni,zi,si]
  omega

theorem portMap (f : Fin n → Fin m) :
    rename f (port k k' T s t i j) = port k k' (f T) (f s) (f t) (f i) (f j) := by
  simp only [port,rename,tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair,equalMap]
  rfl

theorem freeMap (f : Fin n → Fin m) :
    rename f (oldFree T s t N) = oldFree (f T) (f s) (f t) (f N) := by
  simp only [oldFree,rename,Line.rename_number,portMap]
  rfl

theorem boundMap (f : Fin n → Fin m) :
    rename f (oldBound T s t z) = oldBound (f T) (f s) (f t) (f z) := by
  simp only [oldBound,rename,portMap]
  rfl

theorem headMap (f : Fin n → Fin m) :
    rename f (oldHead T s t z) = oldHead (f T) (f s) (f t) (f z) := by
  simp only [oldHead,rename,portMap]
  rfl

theorem matchMap (f : Fin n → Fin m) :
    rename f (matchAt U T N z s t) = matchAt (f U) (f T) (f N) (f z) (f s) (f t) := by
  simp only [matchAt,Line.rename_and,rename,freeMap,boundMap,headMap]

theorem compareMap (f : Fin n → Fin m) :
    rename f (compare formula U T D N z a x) =
    compare formula (f U) (f T) (f D) (f N) (f z) (f a) (f x) := by
  rw [compare,row,rename,rename,rename,matchTwo,matchMap,answerMap]
  rfl

theorem compareUse (h : Pf Γ (compare formula U T D N z a x) d)
    (u : Pf Γ (matchAt U T N z s t) e) :
    Pf Γ (answer formula U T D a x s t) (max d e+10) := by
  apply rowUse (s:=s) (t:=t) h ((matchSize ..).trans (by decide))
  rw [matchTwo,matchMap]
  exact u

theorem compareIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ s t,
    Pf Δ (matchAt (f U) (f T) (f N) (f z) s t) 0 →
    Pf Δ (answer formula (f U) (f T) (f D) (f a) (f x) s t) d) :
    Pf Γ (compare formula U T D N z a x) (d+10) := by
  let R := matchTwo U T N z
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (bind H R)
  have p := body j 1 0 (get List.mem_cons_self)
  have size := rowSize formula U T D a x (R:=R) ((matchSize ..).trans (by decide))
  have q := p.impI.allI.allI
  apply q.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [row,depth] at size
  simp only [depth,R,matchTwo,Function.comp_apply] at size ⊢
  unfold Strong.K
  omega

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment

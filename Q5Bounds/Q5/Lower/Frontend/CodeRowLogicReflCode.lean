import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflApply

/-! # One separation predicate for both kinds of substitution rows

An index is the pairing of the kind, depth, input and output in that
order. Quantifying over its possible readings avoids any choice of a
decoding function. For a specified reading, pair cancellation makes
this test equivalent to the corresponding semantic comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

def index (k : Nat) (i z a b : Fin n) :=
  ex (andF (pairF a.succ b.succ 0) (MP.Tag.binary k i.succ z.succ 0))

def atIndex (insert form : Bool) (i U T D x : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (index (if form then 1 else 0) i.succ.succ.succ 2 1 0)
    (row insert form U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ x.succ.succ.succ 2 1 0))))

def member (insert : Bool) (i U T D x : Fin n) :=
  andF (atIndex insert false i U T D x) (atIndex insert true i U T D x)

def code (insert : Bool) : HF.Formula 5 := member insert 0 1 2 3 4

theorem indexMap (g : Fin n → Fin m) (j : Nat) :
    rename g (index j i z a b) = index j (g i) (g z) (g a) (g b) := by
  simp only [index,MP.Tag.binary,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair]
  rfl

theorem atIndexMap (g : Fin n → Fin m) :
    rename g (atIndex insert form i U T D x) =
      atIndex insert form (g i) (g U) (g T) (g D) (g x) := by
  simp only [atIndex,rename,indexMap,rowMap]
  rfl

theorem memberMap (g : Fin n → Fin m) :
    rename g (member insert i U T D x) = member insert (g i) (g U) (g T) (g D) (g x) := by
  simp only [member,Line.rename_and,atIndexMap]

theorem testCode (insert : Bool) (i U T D x : Fin n) :
    Strong.test (code insert) (Decoder.four U T D x) i = member insert i U T D x := by
  rw [Strong.test,code,memberMap]
  rfl

theorem indexSizeUpTo {j : Nat} (hj : j ≤ 4) (i z a b : Fin n) :
    depth (index j i z a b) ≤ 180 := by
  have h := Rejection.Probe.literalSizeAll (0 : Fin (n+3)) j
  simp only [index,MP.Tag.binary,tagged,depth_ex,depth_and,MP.Tag.size]
  omega

theorem indexSize {j : Nat} (hj : j ≤ 1) (i z a b : Fin n) :
    depth (index j i z a b) ≤ 180 := indexSizeUpTo (hj.trans (by decide)) i z a b

theorem atIndexSize (insert form : Bool) (i U T D x : Fin n) :
    depth (atIndex insert form i U T D x) ≤ 201 := by
  have q := indexSize (j:=if form then 1 else 0) (by split <;> decide) i.succ.succ.succ 2 1 0
  have w := rowSize insert form U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ
    x.succ.succ.succ 2 1 0
  simp only [atIndex,depth]
  omega

theorem memberSize (insert : Bool) (i U T D x : Fin n) :
    depth (member insert i U T D x) ≤ 205 := by
  have a := atIndexSize insert false i U T D x
  have b := atIndexSize insert true i U T D x
  rw [member,depth_and]
  omega

theorem codeSize (insert : Bool) : depth (code insert) ≤ 205 := memberSize ..

structure Address (Γ : List (HF.Formula n)) (k : Nat) (i z a b h r w : Fin n) : Prop where
  label : Pf Γ (numeralF h k) 24
  outer : Pf Γ (pairF h r i) 24
  middle : Pf Γ (pairF z w r) 24
  inner : Pf Γ (pairF a b w) 24

variable {j : Nat} {h w : Fin n}

theorem Address.map (q : Address Γ j i z a b h r w) (e : Force.extend g Γ Δ) :
    Address Δ j (g i) (g z) (g a) (g b) (g h) (g r) (g w) :=
  ⟨mapLit e q.label, mapPair e q.outer, mapPair e q.middle, mapPair e q.inner⟩

theorem Address.readUpTo (q : Address Γ j i z a b h r w) (hj : j ≤ 4) :
    Pf Γ (index j i z a b) 132 := by
  have v : Build Γ (index j i z a b) Strong.K 132 := by
    unfold index
    apply Build.one w
    rw [Line.rename_and,Line.rename_pair,MP.Tag.binary,Line.rename_ex,Line.rename_and,Line.rename_pair,
      tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
    refine Build.and (e:=96) (done q.inner) ?_
    apply Build.one r
    rw [Line.rename_and,Line.rename_pair,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
    refine Build.and (e:=60) (done q.middle) ?_
    apply Build.one h
    rw [Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done q.label).and (done q.outer)
  exact v (fit ((indexSizeUpTo hj ..).trans (by decide)))

theorem Address.read (q : Address Γ j i z a b h r w) (hj : j ≤ 1) :
    Pf Γ (index j i z a b) 132 := q.readUpTo (hj.trans (by decide))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end

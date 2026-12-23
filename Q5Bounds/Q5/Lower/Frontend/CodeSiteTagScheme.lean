import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMember

/-! # A single finite test for ZF schema bodies and sentences

The first tag selects a transfer row or a validity row. Inside a
transfer row, the key encodes the parameter count, the binder depth
and whether the right argument list contains an extra variable. The
universal alignment test mentions only the latter two. The parameter
bound is needed by the arithmetic scanner, not by the test itself. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

def shift (k : Bool) (i j : Fin n) : HF.Formula n :=
  if k then successor i j else .eq i j

def pairOf (T s t i j : Fin n) : HF.Formula n :=
  .all (.all (.imp (number 1) (.imp (number 0)
    (.imp (tagged 0 1 i.succ.succ) (.imp (tagged 0 0 j.succ.succ)
      (same T.succ.succ s.succ.succ t.succ.succ 1 0))))))

def far (k : Bool) (T s t z : Fin n) : HF.Formula n :=
  .all (.all (.imp (number 1) (.imp ((HF.Formula.mem 1 z.succ.succ).imp .bot)
    (.imp (shift k 1 0) (pairOf T.succ.succ s.succ.succ t.succ.succ 1 0)))))

def halves (k : Bool) (T s t i j h : Fin n) :=
  andF (bound T s t (if k then j else i)) (far k T s t h)

def window (k : Bool) (T s t z : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (successor z.succ.succ.succ 2) (.imp (successor 2 1)
    (.imp (successor 1 0)
      (halves k T.succ.succ.succ s.succ.succ.succ t.succ.succ.succ 2 1 0))))))

def agrees (k : Bool) (U T s t z : Fin n) :=
  andF (.mem s U) (andF (.mem t U) (window k T s t z))

def body (k : Bool) (U T D z a b : Fin n) : HF.Formula n :=
  .all (.all (.imp (agrees k U.succ.succ T.succ.succ 1 0 z.succ.succ)
    (payload true U.succ.succ T.succ.succ D.succ.succ 1 0 a.succ.succ b.succ.succ)))

def branch (k : Bool) (U T D z a b : Fin n) : HF.Formula n :=
  .all (.all (.imp (MP.Tag.binary (if k then 1 else 0) z.succ.succ 1 0)
    (body k U.succ.succ T.succ.succ D.succ.succ 0 a.succ.succ b.succ.succ)))

def valid (U D a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (sat U.succ D.succ a.succ 0))

def row (form : Bool) (U T D z a b : Fin n) :=
  if form then valid U D a
  else andF (branch false U T D z a b) (branch true U T D z a b)

def onIndex (form : Bool) (i U T D : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (Probe.Logic.Special.Alignment.index (if form then 1 else 0) i.succ.succ.succ 2 1 0)
    (row form U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ 2 1 0))))

def member (i U T D : Fin n) := andF (onIndex false i U T D) (onIndex true i U T D)

def code : HF.Formula 5 := member 0 1 2 3

theorem pairOfSize (T s t i j : Fin n) : depth (pairOf T s t i j) ≤ 156 := by
  have x := tagSmall 0 (by decide) 1 i.succ.succ
  have y := tagSmall 0 (by decide) 0 j.succ.succ
  simp only [pairOf,depth,sameSize,DecoderLookup.numberDepth]
  omega

theorem farSize (k : Bool) (T s t z : Fin n) : depth (far k T s t z) ≤ 161 := by
  have x := pairOfSize T.succ.succ s.succ.succ t.succ.succ 1 0
  have h : depth (shift k (1 : Fin (n+2)) 0) ≤ 7 := by cases k <;> exact of_decide_eq_true rfl
  simp only [far,depth,DecoderLookup.numberDepth]
  omega

theorem halvesSize (k : Bool) (T s t i j h : Fin n) : depth (halves k T s t i j h) ≤ 164 := by
  have := boundSize T s t (if k then j else i)
  have := farSize k T s t h
  rw [halves,depth_and]
  omega

theorem windowSize (k : Bool) (T s t z : Fin n) : depth (window k T s t z) ≤ 170 := by
  have := halvesSize k T.succ.succ.succ s.succ.succ.succ t.succ.succ.succ 2 1 0
  have ss {m} (i j : Fin m) : depth (successor i j) = 7 := rfl
  simp only [window,depth,ss]
  omega

theorem agreesSize (k : Bool) (U T s t z : Fin n) : depth (agrees k U T s t z) ≤ 176 := by
  have := windowSize k T s t z
  simp only [agrees,depth_and,depth]
  omega

theorem bodySize (k : Bool) (U T D z a b : Fin n) : depth (body k U T D z a b) ≤ 197 := by
  have := agreesSize k U.succ.succ T.succ.succ 1 0 z.succ.succ
  have := payloadSize true U.succ.succ T.succ.succ D.succ.succ 1 0 a.succ.succ b.succ.succ
  simp only [body,depth]
  omega

theorem binarySize (k : Bool) (z x y : Fin n) :
    depth (MP.Tag.binary (if k then 1 else 0) z x y) ≤ 160 := by
  have := tagSmall (if k then 1 else 0) (by split <;> decide) z.succ 0
  rw [MP.Tag.binary,depth_ex,depth_and,MP.Tag.size]
  omega

theorem branchSize (k : Bool) (U T D z a b : Fin n) : depth (branch k U T D z a b) ≤ 200 := by
  have := bodySize k U.succ.succ T.succ.succ D.succ.succ 0 a.succ.succ b.succ.succ
  have := binarySize k z.succ.succ 1 0
  simp only [branch,depth]
  omega

theorem validSize (U D a : Fin n) : depth (valid U D a) = 191 := by
  simp only [valid,depth,satDepth]
  rfl

theorem rowSize (form : Bool) (U T D z a b : Fin n) : depth (row form U T D z a b) ≤ 203 := by
  have := branchSize true U T D z a b
  have := branchSize false U T D z a b
  cases form <;> simp only [row,↓reduceIte,Bool.false_eq_true,validSize,depth_and] <;> omega

theorem onIndexSize (form : Bool) (i U T D : Fin n) : depth (onIndex form i U T D) ≤ 207 := by
  have := indexSize (j:=if form then 1 else 0) (by split <;> decide) i.succ.succ.succ 2 1 0
  have := rowSize form U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ 2 1 0
  simp only [onIndex,depth]
  omega

theorem memberSize (i U T D : Fin n) : depth (member i U T D) ≤ 210 := by
  have := onIndexSize true i U T D
  have := onIndexSize false i U T D
  rw [member,depth_and]
  omega

theorem codeSize : depth code ≤ 210 := memberSize ..

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end

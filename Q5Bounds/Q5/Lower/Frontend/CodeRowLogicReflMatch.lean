import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflRequest

/-! # Rows of a substitution table

Two stacks agree on all free variables, and on the bound slots strictly
below the current depth. When substitution is enabled, the next bound
slot on the left agrees with the chosen open term on the right.
Term comparison quantifies over both outputs, giving uniqueness as well
as transfer. Consequently the two directions of formula comparison use
the same term table.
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

/-- Every pair of outputs agrees. Term totality supplies existence. -/
def same (T s t a b : Fin n) : HF.Formula n :=
  .all (.all (.imp (tripleF T.succ.succ a.succ.succ s.succ.succ 1)
    (.imp (tripleF T.succ.succ b.succ.succ t.succ.succ 0) (.eq 1 0))))

def variableAt (k : Nat) (T s t i : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.imp (tagged k 0 i.succ)
    (same T.succ s.succ t.succ 0 0)))

def free (T s t : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (variableAt 1 T.succ s.succ t.succ 0))

def bound (T s t z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 z.succ) (variableAt 0 T.succ s.succ t.succ 0))

def hole (insert : Bool) (T s t z x : Fin n) : HF.Formula n :=
  if insert then .all (.imp (number 0) (.imp (tagged 0 0 z.succ)
    (same T.succ s.succ t.succ 0 x.succ)))
  else .imp .bot .bot

def aligned (insert : Bool) (U T x z s t : Fin n) : HF.Formula n :=
  andF (.mem s U) (andF (.mem t U)
    (andF (free T s t) (andF (bound T s t z) (hole insert T s t z x))))

def payload (form : Bool) (U T D s t a b : Fin n) : HF.Formula n :=
  if form then law (sat U D a s) (sat U D b t) else same T s t a b

def row (insert form : Bool) (U T D x z a b : Fin n) : HF.Formula n :=
  .all (.all (.imp (aligned insert U.succ.succ T.succ.succ x.succ.succ z.succ.succ 1 0)
    (payload form U.succ.succ T.succ.succ D.succ.succ 1 0 a.succ.succ b.succ.succ)))

theorem sameMap (g : Fin n → Fin m) :
    rename g (same T s t a b) = same (g T) (g s) (g t) (g a) (g b) := by
  simp only [same,rename,tripleMap]
  rfl

theorem variableMap (g : Fin n → Fin m) (j : Nat) :
    rename g (variableAt j T s t i) = variableAt j (g T) (g s) (g t) (g i) := by
  simp only [variableAt,rename,Line.rename_number,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair,sameMap]
  rfl

theorem freeMap (g : Fin n → Fin m) : rename g (free T s t) = free (g T) (g s) (g t) := by
  simp only [free,rename,Line.rename_number,variableMap]
  rfl

theorem boundMap (g : Fin n → Fin m) :
    rename g (bound T s t z) = bound (g T) (g s) (g t) (g z) := by
  simp only [bound,rename,variableMap]
  rfl

theorem holeMap (g : Fin n → Fin m) :
    rename g (hole insert T s t z x) = hole insert (g T) (g s) (g t) (g z) (g x) := by
  cases insert
  · rfl
  · simp only [hole,↓reduceIte,rename,Line.rename_number,tagged,Line.rename_ex,
      Line.rename_and,Line.rename_num,Line.rename_pair,sameMap]
    rfl

theorem alignedMap (g : Fin n → Fin m) :
    rename g (aligned insert U T x z s t) =
      aligned insert (g U) (g T) (g x) (g z) (g s) (g t) := by
  simp only [aligned,Line.rename_and,rename,freeMap,boundMap,holeMap]

theorem payloadMap (g : Fin n → Fin m) :
    rename g (payload form U T D s t a b) =
      payload form (g U) (g T) (g D) (g s) (g t) (g a) (g b) := by
  cases form
  · exact sameMap g
  · simp only [payload,↓reduceIte,law,Line.rename_and,rename,MP.satMap]

theorem rowMap (g : Fin n → Fin m) :
    rename g (row insert form U T D x z a b) =
      row insert form (g U) (g T) (g D) (g x) (g z) (g a) (g b) := by
  simp only [row,rename,alignedMap,payloadMap]
  rfl

theorem sameSize (T s t a b : Fin n) : depth (same T s t a b) = 34 := by
  simp only [same,depth,GuardRewrite.Lookup.tripleDepth]
  rfl

theorem tagSmall (i : Nat) (h : i ≤ 1) (a z : Fin n) :
    depth (tagged i a z) ≤ 150 := by
  rw [tagged,depth_ex,depth_and,MP.Tag.size]
  have := literalSizeAll (0 : Fin (n+1)) i
  omega

theorem varSize (i : Nat) (h : i ≤ 1) (T s t z : Fin n) :
    depth (variableAt i T s t z) ≤ 158 := by
  have := tagSmall i h 0 z.succ
  simp only [variableAt,depth,sameSize,DecoderLookup.numberDepth]
  omega

theorem freeSize (T s t : Fin n) : depth (free T s t) ≤ 160 := by
  have := varSize 1 (by decide) T.succ s.succ t.succ 0
  simp only [free,depth,DecoderLookup.numberDepth]
  omega

theorem boundSize (T s t z : Fin n) : depth (bound T s t z) ≤ 160 := by
  have := varSize 0 (by decide) T.succ s.succ t.succ 0
  simp only [bound,depth]
  omega

theorem holeSize (insert : Bool) (T s t z x : Fin n) :
    depth (hole insert T s t z x) ≤ 158 := by
  have := tagSmall 0 (by decide) 0 z.succ
  cases insert <;>
    simp only [hole,↓reduceIte,Bool.false_eq_true,depth,DecoderLookup.numberDepth,sameSize] <;>
    omega

theorem alignedSize (insert : Bool) (U T x z s t : Fin n) :
    depth (aligned insert U T x z s t) ≤ 180 := by
  have := holeSize insert T s t z x
  have := boundSize T s t z
  have := freeSize T s t
  simp only [aligned,depth_and,depth]
  omega

theorem payloadSize (form : Bool) (U T D s t a b : Fin n) :
    depth (payload form U T D s t a b) ≤ 194 := by
  cases form <;> simp only [payload,Bool.false_eq_true,↓reduceIte,sameSize,
    law,depth_and,depth,satDepth] <;> decide

theorem rowSize (insert form : Bool) (U T D x z a b : Fin n) :
    depth (row insert form U T D x z a b) ≤ 197 := by
  have := alignedSize insert U.succ.succ T.succ.succ x.succ.succ z.succ.succ 1 0
  have := payloadSize form U.succ.succ T.succ.succ D.succ.succ 1 0 a.succ.succ b.succ.succ
  simp only [row,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end

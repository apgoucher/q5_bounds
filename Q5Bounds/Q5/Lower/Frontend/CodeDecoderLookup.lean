import Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

/-! # Temporary decoder lookup and the two retained tables

For a stack s and code i, store every result x of lookup as the triple
(i,s,x) in L. The term step still tests uniqueness among the live
outputs. The extra free slot for L is lifted along with U and s even
inside the default branch. Restricting this step to numerical codes
will be the job of the table read and history arguments. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderLookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)

open Source.Forcing Source.Forcing.Arithmetic.Test
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextF
  from Q5Bounds.Q5.Lower.Frontend.TermRead
variable {n : Nat}

def iffF (p q : HF.Formula n) := andF (.imp p q) (.imp q p)

def onlyF (L U s i x : Fin n) :=
  andF (.mem x U) (andF (tripleF L i s x) (.all (.imp (.mem 0 U.succ)
    (.imp (tripleF L.succ i.succ s.succ 0) (.eq 0 x.succ)))))

def child : HF.Formula 2 :=
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextF 0 1

def stepF (L U s g i x : Fin n) :=
  andF (.mem x U) (orF (ex (andF (rename (two i.succ 0) child) (entry g.succ 0 x.succ)))
    (andF (.imp (ex (rename (two i.succ 0) child)) .bot) (orF (onlyF L U s i x)
      (andF (empty x) (.imp (ex (onlyF L.succ U.succ s.succ i.succ 0)) .bot)))))

def matchesF (L U s g i : Fin n) : HF.Formula n :=
  .all (iffF (entry g.succ i.succ 0) (stepF L.succ U.succ s.succ g.succ i.succ 0))

def histF (L U s g i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (matchesF L.succ U.succ s.succ g.succ 0))

def readF (L U s i x : Fin n) :=
  ex (andF (histF L.succ U.succ s.succ 0 i.succ)
    (stepF L.succ U.succ s.succ 0 i.succ x.succ))

/-- In the scope of i, s, x, v, use v = (s,x) and the tested object = (i,v). -/
def tripleTest (p : HF.Formula 9) : HF.Formula 5 :=
  ex (ex (ex (ex (andF (VonNeumannArithmetic.ordered 3 0 4)
    (andF (VonNeumannArithmetic.ordered 2 1 0) p)))))

def lookupTest := tripleTest (rename (three 2 3 1) Terms.lookup)

/-- Free slots after the tested object are U and L. -/
def termTest := tripleTest (readF 6 5 2 3 1)

def atomTest : HF.Formula 3 :=
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms

/-- The first disjunct records the root at the nonnumerical key U. -/
def record (i s U T r : Fin n) :=
  orF (andF (.eq i U) (.eq s r))
    (andF (VonNeumannArithmetic.number i) (andF (.mem s U) (rename (three s i T) atomTest)))

/-- Free slots after the tested object are U, T and r. -/
def diagramTest : HF.Formula 5 :=
  ex (ex (andF (VonNeumannArithmetic.ordered 1 0 2) (record 1 0 3 4 5)))

theorem entryDepth (a b c : Fin n) : depth (entry a b c) = 24 := rfl
theorem orderedDepth (a b c : Fin n) :
    depth (VonNeumannArithmetic.ordered a b c) = 19 := rfl
theorem numberDepth (i : Fin n) : depth (VonNeumannArithmetic.number i) = 19 := rfl
theorem onlyDepth (L U s i x : Fin n) : depth (onlyF L U s i x) = 39 := rfl
theorem childDepth : depth child = 165 := by decide +kernel
theorem atomDepth : depth atomTest = 193 := by decide +kernel
theorem lookupDepth : depth Terms.lookup = 188 := by decide +kernel

theorem iffDepth (p q : HF.Formula n) :
    depth (iffF p q) = max (depth p) (depth q) + 4 := by
  simp only [iffF,depth_and,depth]
  omega

theorem orDepth (p q : HF.Formula n) :
    depth (orF p q) = max (depth p + 1) (depth q) + 1 := by
  change depth (.imp (.imp p .bot) q) = _
  simp only [depth,Nat.max_zero]

end Q5Bounds.Frontend.SetProof.DecoderLookup
end

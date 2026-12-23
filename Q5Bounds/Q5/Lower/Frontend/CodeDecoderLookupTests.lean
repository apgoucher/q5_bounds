import Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookupDepth
import Q5Bounds.Q5.Lower.Frontend.CodePathSeparate

/-! # The eleven five-slot Separation tests for the decoder

Slot zero is the object selected by Separation. For a prefix test this
is a numerical cut. A graph argument is always a free parameter and may
lie outside the universe on which the decoder operates. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderLookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)

open Source.Forcing
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (decoder)

def numTest : HF.Formula 5 :=
  andF (number 0) (andF (.imp (.mem 0 0) .bot)
    (andF (.all (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 2)))))
      (.all (.imp (.mem 0 1) (number 0)))))

def growth : HF.Formula 5 :=
  andF (.all (.all (.all (.all (.imp (.mem 3 2) (.imp (plus 4 3 1)
      (.imp (plus 4 2 0) (.mem 1 0))))))))
    (.all (.all (.all (.imp (.mem 2 3) (.imp (prodF 2 2 1)
      (.imp (prodF 3 3 0) (.mem 1 0)))))))

def before (P : HF.Formula 6) : HF.Formula 5 := .all (.imp (.mem 0 1) P)

/-- Graphs g and f, followed by the common cut i. -/
def agreementTest := before (.imp (.mem 0 4)
  (.all (iffF (entry 3 1 0) (entry 4 1 0))))

def graph (P : HF.Formula 7) : HF.Formula 5 :=
  ex (ex (andF (VonNeumannArithmetic.ordered 1 0 2) (andF (number 1) P)))

/-- Parameters U, s, L. -/
def termGraph := graph (readF 5 3 4 1 0)

/-- Parameters U, D. -/
def formulaGraph := graph (rename (Decoder.four 3 4 1 0) Line.satF)

/-- Parameters U, s, L, g. -/
def termEq := before (matchesF 4 2 3 5 0)

/-- Parameters U, D, g. The test is the actual history of the decoder. -/
def formulaEq : HF.Formula 5 :=
  (decoder.recursion (fun _ _ : Unit => False)).historyF 1 2 3 0

/-- Prefix of the statement that the term graph g has exactly one output. -/
def total := before (ex (.all (iffF (entry 4 2 0) (.eq 0 1))))

def buildTests := [numTest, lookupTest, termTest, diagramTest]

def tests := buildTests ++ [growth, agreementTest, termGraph, formulaGraph, termEq, formulaEq, total]

theorem graphDepth (P : HF.Formula 7) (s : 19 ≤ depth P) :
    depth (graph P) = depth P + 12 := by
  simp only [graph,depth_ex,depth_and,orderedDepth,numberDepth]
  omega

theorem termGraphDepth : depth termGraph = 199 := by
  have h := readDepth (5 : Fin 7) 3 4 1 0
  exact (graphDepth _ (le_trans (by decide : 19 ≤ 187) h.ge)).trans
    (congrArg (· + 12) h)

theorem formulaGraphDepth : depth formulaGraph = 201 := by
  have t : depth Line.satF = 189 := by
    simp only [Line.satF,SyntaxStep.satF,SyntaxStep.historyF,Decoder.recursion,
      depth_and,depth_ex,depth]
    decide +kernel
  have h := (depth_rename (Decoder.four (3 : Fin 7) 4 1 0) Line.satF).trans t
  exact (graphDepth _ (le_trans (by decide : 19 ≤ 189) h.ge)).trans
    (congrArg (· + 12) h)

theorem formulaEqDepth : depth formulaEq = 184 := by decide +kernel

theorem termEqDepth : depth termEq = 182 := by
  simp only [termEq,before,depth,matchesDepth]
  rfl

theorem small {P : HF.Formula 5} (k : P ∈ tests) : depth P ≤ 209 := by
  simp only [tests,buildTests,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at k
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_trans (by decide +kernel : depth numTest ≤ 32) (by decide)
  · exact lookupTestDepth.le.trans (by decide)
  · exact termTestDepth.le.trans (by decide)
  · exact diagramTestDepth.le
  · exact le_trans (by decide +kernel : depth growth ≤ 150) (by decide)
  · exact le_trans (by decide +kernel : depth agreementTest ≤ 32) (by decide)
  · exact termGraphDepth.le.trans (by decide)
  · exact formulaGraphDepth.le.trans (by decide)
  · exact termEqDepth.le.trans (by decide)
  · exact formulaEqDepth.le.trans (by decide)
  · exact le_trans (by decide +kernel : depth total ≤ 34) (by decide)

def laws := tests.map RawSeparate.sepF

theorem lawDepth (P : HF.Formula 5) : depth (RawSeparate.sepF P) = depth P + 16 := by
  change depth (.all (.all (.all (.all (.all (PathSeparate.schema P)))))) = _
  simp only [depth,PathSeparate.schemaDepth]

theorem lawsSmall {u : HF.Formula 0} (k : u ∈ laws) : depth u ≤ 225 := by
  obtain ⟨P,i,rfl⟩ := List.mem_map.mp k
  rw [lawDepth]
  exact Nat.add_le_add_right (small i) 16

end Q5Bounds.Frontend.SetProof.DecoderLookup
end

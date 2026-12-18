import Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookup

/-! # Depth of the decoder's table predicates -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderLookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)

open Source.Forcing Source.Forcing.Arithmetic.Test
variable {n : Nat}

attribute [local irreducible] onlyF child atomTest Terms.lookup

theorem stepDepth (L U s g i x : Fin n) : depth (stepF L U s g i x) = 175 := by
  have e : depth (empty x) = 2 := rfl
  simp only [stepF,depth_and,orDepth,depth_ex,depth_rename,childDepth,entryDepth,
    onlyDepth,e,depth]
  rfl

attribute [local irreducible] stepF

theorem matchesDepth (L U s g i : Fin n) : depth (matchesF L U s g i) = 180 := by
  simp only [matchesF,depth,iffDepth,entryDepth,stepDepth]
  rfl

attribute [local irreducible] matchesF

theorem histDepth (L U s g i : Fin n) : depth (histF L U s g i) = 182 := by
  simp only [histF,depth,matchesDepth]
  rfl

attribute [local irreducible] histF

theorem readDepth (L U s i x : Fin n) : depth (readF L U s i x) = 187 := by
  simp only [readF,depth_ex,depth_and,histDepth,stepDepth]
  rfl

attribute [local irreducible] readF

theorem tripleDepth (p : HF.Formula 9) (s : 19 ≤ depth p) :
    depth (tripleTest p) = depth p + 18 := by
  simp only [tripleTest,depth_ex,depth_and,orderedDepth]
  omega

theorem lookupTestDepth : depth lookupTest = 206 := by
  have h : depth (rename (three 2 3 1 : Fin 3 → Fin 9) Terms.lookup) = 188 :=
    (depth_rename ..).trans lookupDepth
  exact (tripleDepth _ (show 19 ≤ _ from le_trans (by decide : 19 ≤ 188) h.ge)).trans
    (congrArg (· + 18) h)

theorem termTestDepth : depth termTest = 205 := by
  have h := readDepth (6 : Fin 9) 5 2 3 1
  exact (tripleDepth _ (show 19 ≤ _ from le_trans (by decide : 19 ≤ 187) h.ge)).trans
    (congrArg (· + 18) h)

theorem recordDepth (i s U T r : Fin n) : depth (record i s U T r) = 200 := by
  simp only [record,orDepth,depth_and,depth_rename,atomDepth,numberDepth,depth]
  rfl

attribute [local irreducible] record

theorem diagramTestDepth : depth diagramTest = 209 := by
  simp only [diagramTest,depth_ex,depth_and,orderedDepth,recordDepth]
  rfl

end Q5Bounds.Frontend.SetProof.DecoderLookup
end

import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagSetup
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailEnter

/-! # The two positive pairing tests for the path search

The request root and the split payload use the same comparison.
The proof-tree header uses one additional inner pair. Each register
lookup is at the stage where the operands are actually read.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {a b : HF.Formula n} {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

open MP.Witness.Reach (Base marked pointMap)
open private changeAt from Q5Bounds.Q5.Lower.Frontend.CodeRowTrailFollow
open Loaded (after pairRule)

variable {w y : Fin n}

open Source.Forcing.Arithmetic.Test (pairF)
open Q5Bounds.Frontend.SetProof.Row.Rejection.Flag (Register)
open Loaded (loaded)
variable {z t b r' : Fin n}

def single (c a b : Nat) : P :=
  .eq (.var c) (MatrixEval.Coding.pair (.var a) (.var b))

structure Comparisons : Prop where
  one {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig} {s : Stage B m}
      {f : Fin m → Fin n} {x y z : Fin n} {c a b : Nat} :
    Base Γ → Prepared s → Register s f c z → Register s f a x → Register s f b y →
    Pf Γ (number x) 0 → Pf Γ (number y) 0 → Pf Γ (number z) 0 →
    Pf Γ (pairF x y z) 0 → Pf Γ (s.view f (single c a b)) (2^232)
  two {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M i h k v t : Fin n} :
    Base Γ → Pf Γ (number i) 0 → Pf Γ (number h) 0 → Pf Γ (number k) 0 →
    Pf Γ (number v) 0 → Pf Γ (number t) 0 →
    Pf Γ (pairF k v t) 0 → Pf Γ (pairF h t i) 0 →
    Pf Γ (Probe.bad treeTest L Z X l D M i h k v) (2^232)

private theorem ready : Prepared point :=
  (((Prepared.start.push 2).push 3).push 4).push 5

private theorem extraInput (L Z X l D M r b : Fin n) :
    Register root (Fin.cases b (Fin.cases r (table L Z X l D M))) 1 X := by
  have a : Register initial (three L Z X) 1 X := ⟨.there (.there .here),rfl,rfl⟩
  exact ((((a.push (u:=2) l (by decide)).push (u:=3) D (by decide)).push
    (u:=4) M (by decide)).push (u:=5) r (by decide)).push (u:=6) b (by decide)

theorem Comparisons.first (c : Comparisons) (A : Base Γ)
    (s : Setup Γ L Z X l D M w r r' b i h k v) :
    Pf Γ (origin pairTest L Z X l D M r b) (2^239) := by
  have u := c.one (a:=6) (b:=5) (x:=b) (y:=r) A (ready.push 6) (extraInput L Z X l D M r b)
    ⟨.here,rfl,rfl⟩ ⟨.there .here,rfl,rfl⟩
    (s.nb.enlarge (by decide) le_rfl) (s.line.root.enlarge (by decide) le_rfl)
    (s.line.input.enlarge (by decide) le_rfl) (s.request.enlarge (by decide) le_rfl)
  exact pad u (by decide)

theorem Comparisons.payload (c : Comparisons) (A : Base Γ)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (nv : Pf Γ (number v) (2^230))
    (pair : Pf Γ (pairF x y v) (2^226)) :
    Pf Γ (after pairRule L Z X l D M i h k v x y) (2^234) := by
  let P := number v
  let Q := pairF x y v
  have j := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q)
  let f : Fin 12 → Fin n := Fin.cases y (Fin.cases x (Probe.pack v k h i M D l L Z X))
  have g : Register Loaded.split f 8 v :=
    ⟨.there (.there .here),rfl,rfl⟩
  have a : Prepared loaded := ((ready.push 6).push 7).push 8
  have u := c.one (a:=9) (b:=10) (x:=x) (y:=y) (A.map j) ((a.push 9).push 10) g
    ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩
    (extra Q (extra P nx)) (extra Q (extra P ny)) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact pad ((u.inlineProof (extra P pair)).inlineProof nv) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end

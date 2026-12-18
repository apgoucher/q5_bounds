import Q5Bounds.Q5.Lower.Frontend.CodeRowReportReduction
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailDepth
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReportHeader

/-! # One marked-path search for both rejection tests

The scanner selects a limit after the path parameters have been
opened. When the path reaches the failing line, the local test can
use that limit for its own bounded witnesses. Only five slots need
to be in range at this interface, independently of the body of the
test. Further bounds for pair components follow from the pair graphs.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

open MP.Witness.Reach (Base)

structure Bounded (Γ : List (HF.Formula n)) (L X i h k v : Fin n) : Prop where
  nl : Pf Γ (number L) 0
  input : Pf Γ (.mem X L) 0
  node : Pf Γ (.mem i L) 0
  head : Pf Γ (.mem h L) 0
  label : Pf Γ (.mem k L) 0
  payload : Pf Γ (.mem v L) 0

theorem Bounded.map (a : Bounded Γ L X i h k v) (e : Force.extend f Γ Δ) :
    Bounded Δ (f L) (f X) (f i) (f h) (f k) (f v) :=
  ⟨Values.num e a.nl, carry e a.input, carry e a.node, carry e a.head,
    carry e a.label, carry e a.payload⟩

theorem LineData.map (a : LineData Γ X r s i h k v) (e : Force.extend f Γ Δ) :
    LineData Δ (f X) (f r) (f s) (f i) (f h) (f k) (f v) := by
  have rt := carry e a.inputPair
  have path := carry e a.path
  have sh := carry e a.fields
  rw [Children.renamePairAt] at rt path
  rw [renameShape] at sh
  exact ⟨Values.num e a.input,Values.num e a.root,rt,carry e a.matchRoot,
    Values.num e a.node,path,Values.num e a.head,Values.num e a.label,
    Values.num e a.payload,sh⟩

def BoundedFailure (p : P) (Γ : List (HF.Formula n)) (X i h k v : Fin n) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ L Z l D M, Bounded Δ L (g X) (g i) (g h) (g k) (g v) →
      Strong.Pf Δ (bad p L Z (g X) l D M (g i) (g h) (g k) (g v)) (2^239)

def Shared :=
  ∀ {p : P}, Trail.Local p → ∀ {n : Nat} {Γ : List (HF.Formula n)} {X r r' i h k v : Fin n},
    Base Γ → LineData Γ X r r' i h k v → BoundedFailure p Γ X i h k v →
    Strong.Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (2^241)

theorem Shared.scan (a : Shared) {p : P} (hp : Trail.Local p) : Scan p := by
  intro n Γ X r r' i h k v B line fail _
  refine Strong.pad (a hp B line ?_) (by decide)
  intro m Δ g e L Z l D M _
  exact Strong.pad (fail e L Z l D M) (by decide)

theorem Shared.tags (a : Shared) : TagReport MP.laws :=
  fromScan (a.scan Trail.tagLocal)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end

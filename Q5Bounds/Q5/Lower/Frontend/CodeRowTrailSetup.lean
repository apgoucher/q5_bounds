import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailTest
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportShared

/-! # One search invocation for the two local rejection tests -/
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
  {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

variable {t w : Fin n}

open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (pairF)
variable {r' b : Fin n}

/-- All witnesses in a common context, after opening the two numerical
graphs and choosing the search limit. -/
structure Setup (Γ : List (HF.Formula n)) (L Z X l D M w r r' b i h k v : Fin n) : Prop where
  line : Probe.LineData Γ X r r' i h k v
  bound : Probe.Bounded Γ L X i h k v
  nz : AddSeed.Pf Γ (number Z) 0
  nl : AddSeed.Pf Γ (number l) 0
  nD : AddSeed.Pf Γ (number D) 0
  nw : AddSeed.Pf Γ (number w) 0
  nM : AddSeed.Pf Γ (number M) 0
  nb : AddSeed.Pf Γ (number b) 0
  step : AddSeed.Pf Γ (successor w D) 0
  small : AddSeed.Pf Γ (.mem D L) 0
  len : AddSeed.Pf Γ (.mem l L) 0
  multiple : AddSeed.Pf Γ (.mem M L) 0
  root : AddSeed.Pf Γ (.mem r L) 0
  belowB : AddSeed.Pf Γ (.mem b L) 0
  request : AddSeed.Pf Γ (pairF b r X) 0
  marked : Pf Γ (DecoderArithmetic.Path.point r l M w) 96
  path : Pf Γ (MP.Witness.Reach.step i l M w) 96

/-- The two lifted pairing tests, the lifted root flag, and the two
path transitions are the only bounded arithmetic premises of the search. -/
structure Inputs (Γ : List (HF.Formula n)) (p : P) (L Z X l D M w r b i h k v : Fin n) :
    Prop where
  pair : Pf Γ (origin pairTest L Z X l D M r b) (2^239)
  hit : Pf Γ (origin (flag 5) L Z X l D M r b) (2^239)
  tree : Pf Γ (Probe.bad treeTest L Z X l D M i h k v) (2^239)
  read : Recover Γ L Z X l D M w (2^239)
  next : Descent Γ p L Z X l D M w (2^237)

private theorem smallAt (A : Base Γ) (h : AddSeed.Pf Γ (number x) 0)
    (nL : AddSeed.Pf Γ (number L) 0) (b : AddSeed.Pf Γ (.mem x L) 0) :
    Small Γ L x (2^239) := by
  have k := Small.mkFrom A.facts (AddSeed.pad h (by decide))
    (AddSeed.pad nL (by decide)) (AddSeed.pad b (by decide))
  exact ⟨pad k.num (by decide),pad k.lt (by decide)⟩

theorem Setup.apply (s : Setup Γ L Z X l D M w r r' b i h k v)
    (A : Base Γ) (a : Local p) (localTest : Pf Γ (Probe.bad p L Z X l D M i h k v) (2^239))
    (u : Inputs Γ p L Z X l D M w r b i h k v) :
    Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (2^240+2^57) := by
  have t := s.bound.nl
  exact test A.eq a (s.nz.enlarge (by decide) (by decide))
    (t.enlarge (by decide) (by decide)) (smallAt A s.nl t s.len)
    (smallAt A s.nD t s.small) (smallAt A s.nM t s.multiple)
    (smallAt A s.line.root t s.root) (smallAt A s.nb t s.belowB) u.pair u.hit
    (smallAt A s.line.head t s.bound.head) (smallAt A s.line.label t s.bound.label)
    (smallAt A s.line.payload t s.bound.payload) u.tree localTest s.path u.read
    (fun j i y si ny h v => pad (u.next j i y si ny h v) (by decide))

def Obtain := ∀ {n : Nat} {Γ : List (HF.Formula n)} {X r r' i h k v : Fin n} {p : P},
  Base Γ → Probe.LineData Γ X r r' i h k v → Local p →
  (∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ L Z l D M w b,
    Setup Δ L Z (g X) l D M w (g r) (g r') b (g i) (g h) (g k) (g v) →
    Pf Δ (rename (fun _ => g X) (Line.searchF (report p))) (2^240+2^57)) →
  Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (2^241)

def Lifted := ∀ {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M w r r' b i h k v : Fin n}
    {p : P}, Base Γ → Local p → Setup Γ L Z X l D M w r r' b i h k v →
    Inputs Γ p L Z X l D M w r b i h k v

theorem shared (pick : Obtain) (lift : Lifted) : Probe.Shared := by
  intro p a n Γ X r r' i h k v A line fail
  refine pick A line a ?_
  intro m Δ g j L Z l D M w b s
  exact s.apply (A.map j) a (fail j L Z l D M s.bound) (lift (A.map j) a s)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end

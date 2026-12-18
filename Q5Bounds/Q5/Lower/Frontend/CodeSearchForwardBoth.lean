import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardOrigin
import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardNext

/-! # Closing both inductions on the second numerical argument

Carry the induction hypothesis through every extension of the site.
The multiplication update uses the previously obtained sum at its lower
height. Both transfers therefore fit the common comparison allowance. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_rename)
open SetArithmetic (rename two three)
open DecoderArithmetic.Values (Data rel renRel)
open GroundMatrix.Terms
open Atoms.EqLogic (eqAt)
open Decide.Numericity (Decompose)
open DecoderArithmetic.Values (closedMap addSize mulSize value)
open private Operation.supplyNumbers from Q5Bounds.Q5.Lower.Frontend.CodeSearchOutputs
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b c x y z u : Fin n} {R : HF.Formula 3}
attribute [local irreducible] Force.tr checkAt rel

variable {f : Fin n → Fin m} {G : HF.Formula 3}

theorem Cases.map (c : Cases Γ w R d) (j : Force.extend f Γ Δ) : Cases Δ (w.map f) R d :=
  ⟨fun i => c.zero (Force.comp j i),fun i => c.next (Force.comp j i)⟩

theorem Cases.transfer {e : Nat} (c : Cases Γ w R d) (s : depth R ≤ 200) (k : Decompose Γ)
    (law : Order.closed n (ax R) ∈ Γ) (budget : max d (2^248)+120 ≤ e) :
    Transfer Γ w R e := by
  intro m Δ f i p σ τ v g h
  have k' : Decompose Δ := fun j => k (Force.comp i j)
  exact pad ((c.map i).forward s k' (closedMap i law) v g h) budget

theorem transferMap (t : Transfer Γ w R d) (i : Force.extend f Γ Δ) :
    Transfer Δ (w.map f) R d := fun j => t (Force.comp i j)

theorem peelMap (t : Peel Γ R G) (i : Force.extend f Γ Δ) :
    Peel Δ R G := fun j => t (Force.comp i j)

structure Steps (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  ground : Data Γ
  separate : Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ
  rules : CheckRules Γ w
  names : Decide.Numericity.Facts Γ w
  decompose : Decompose Γ
  plus : Order.closed n (ax symbols.add) ∈ Γ
  times : Order.closed n (ax symbols.mul) ∈ Γ

theorem Steps.atZero (s : Steps Γ w) (i : Force.extend f Γ Δ) : Iteration.Opening.Data Δ :=
  ⟨(s.ground.map i).basis.env,(s.ground.map i).seed,closedMap i s.separate⟩

def AtEach (Γ : List (HF.Formula n)) (w : Site n) (P : HF.Formula 0) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p}, Pf Δ (Force.valid (w.map f) p) T → Pf Δ (tr (w.map f) p Fin.elim0 P) d

theorem Steps.sum (s : Steps Γ w) (peel : Peel Γ symbols.add Successor.R)
    (initial : AtEach Γ w Addition.seedF (80*T))
    (advance : AtEach Γ w Addition.advanceF (84*T)) :
    Transfer Γ w symbols.add (90*T) := by
  refine Cases.transfer (w:=w) (d:=86*T) (e:=90*T) ?_ addSize s.decompose s.plus (by decide)
  constructor
  · intro m Δ f j p a x b y c z v g out b₀
    exact pad (initialAdd (s.atZero j) (s.rules.map j) (s.names.map j) v g out b₀
      (initial j v)) (by decide)
  · intro m Δ f j p a x b y c z i v ih g out ib ni sb
    have old : Pf Δ (value symbols.add a i) (2^250) :=
      Operation.supplyNumbers (s.ground.map j) (g.num 0) (pad ni (by decide))
        (fun k u t => AddSeed.pad (k.sum u t) (by decide))
    exact nextAdd (s.rules.map j) (peelMap peel j) (advance j v) old v ih g out ib ni sb

theorem Steps.product (s : Steps Γ w) (prior : Transfer Γ w symbols.add (90*T))
    (peel : Peel Γ symbols.mul symbols.add)
    (initial : AtEach Γ w Multiplication.seedF (80*T))
    (advance : AtEach Γ w Multiplication.advanceF (84*T)) :
    Transfer Γ w symbols.mul (96*T) := by
  refine Cases.transfer (w:=w) (d:=94*T) (e:=96*T) ?_ mulSize s.decompose s.times (by decide)
  constructor
  · intro m Δ f j p a x b y c z v g out b₀
    exact pad (initialMul (s.atZero j) (s.rules.map j) (s.names.map j) v g out b₀
      (initial j v)) (by decide)
  · intro m Δ f j p a x b y c z i v ih g out ib ni sb
    have old : Pf Δ (value symbols.mul a i) (2^250) :=
      Operation.supplyNumbers (s.ground.map j) (g.num 0) (pad ni (by decide))
        (fun k u t => AddSeed.pad (k.mulAt u t) (by decide))
    exact nextMul (s.rules.map j) (peelMap peel j) (transferMap prior j) (advance j v) old v ih g out ib ni sb

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end

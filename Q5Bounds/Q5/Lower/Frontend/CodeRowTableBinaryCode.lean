import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstGates
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftProp
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDispatch

/-! # Assembling the two parent codes of a binary comparison

Each code uses the shared operation and its own pair of arguments.
The two child comparisons are taken from the same semantic table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad get carry extra ap)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {a b x y z k i r w q : Fin n}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
  {ρ : Fin 17 → Fin n} {μ : Mode n}

namespace Binary

def expr (a b : Nat) : E := pair (.var 20) (pair (.var a) (.var b))

structure Code (Γ : List (HF.Formula n)) (k a b r i : Fin n) : Prop where
  result : Pf Γ (number i) 512
  left : Pf Γ (number a) 512
  right : Pf Γ (number b) 512
  outer : Pf Γ (pairF k r i) 0
  inner : Pf Γ (pairF a b r) 0

theorem Code.map (c : Code Γ k a b r i) (p : Force.extend g Γ Δ) :
    Code Δ (g k) (g a) (g b) (g r) (g i) :=
  ⟨MP.numMap p c.result,MP.numMap p c.left,MP.numMap p c.right,
    MP.Tag.mapPair p c.outer,MP.Tag.mapPair p c.inner⟩

private theorem leaf {h v : Nat} (a₀ : Tree Γ t.slots f t.reg (.var h) a 3) :
    Tree Γ t.slots f t.reg (.var h) a v := by
  cases a₀ with
  | reg p num => exact .reg p num

theorem build {h l : Nat} (A : Base Γ)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (a₀ : Tree Γ t.slots f t.reg (.var h) a 3)
    (b₀ : Tree Γ t.slots f t.reg (.var l) b 3)
    (body : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ r i, Code Δ (g k) (g a) (g b) r i →
        Tree Δ t.slots (g ∘ f) t.reg (expr h l) i 3 → Pf Δ .bot d) :
    Pf Γ .bot (d+6600) := by
  refine join (d:=d+3300) A a₀.numeric b₀.numeric ?_
  intro Θ v nr inner
  refine join (d:=d) (A.map v) (DecoderArithmetic.Values.num v k₀.numeric)
    (AddSeed.pad nr (by decide)) ?_
  intro Ξ u ni outer
  have p := Force.comp v u
  have nested := MP.Tag.mapPair u (inner.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  refine body p 1 0 ⟨ni.arithmetic.enlarge (by decide) le_rfl,
    (a₀.map p).numeric.enlarge (by decide) le_rfl,(b₀.map p).numeric.enlarge (by decide) le_rfl,
    outer.enlarge (by decide) le_rfl,nested⟩ ?_
  exact Tree.node (x:=k.succ.succ) (y:=1) ni.arithmetic outer.arithmetic
    (leaf (t:=t) (k₀.map p))
    (Tree.node (x:=a.succ.succ) (y:=b.succ.succ) (DecoderArithmetic.Values.num u nr).arithmetic
      nested.arithmetic (leaf (t:=t) (a₀.map p)) (leaf (t:=t) (b₀.map p)))

theorem compare (run : Live Γ t f ρ μ z) (hj : j ∈ [5,6,7,8])
    (tag : Pf Γ (numeralF k j) 0)
    (p : Code Γ k a b r i) (p' : Code Γ k x y w q)
    (left : Pf Γ (μ.cell ρ true z a x) 0)
    (right : Pf Γ (μ.cell ρ true z b y) 0) :
    Pf Γ (μ.cell ρ true z i q) (2^232+6800) := by
  cases μ with
  | subst N V =>
    exact pad (Row.Unary.Subst.stepBinary (N:=N) (V:=V) hj run.base run.ground
      p.result p.left p.right tag p.outer p.inner
      p'.result p'.left p'.right tag p'.outer p'.inner left right) (by decide)
  | one head N =>
    exact pad (Row.Unary.Alignment.scannedBinary (head:=head) hj run.base run.ground
      p.result p.left p.right tag p.outer p.inner
      p'.result p'.left p'.right tag p'.outer p'.inner left right) (by decide)
  | inst erase insert v s c =>
    obtain ⟨_,_,_,_,_,_,_,_,data⟩ := run.table
    have proof := Alignment.stepBinary hj run.base run.ground
      p.result p.left p.right tag p.outer p.inner
      p'.result p'.left p'.right tag p'.outer p'.inner
      (Alignment.entryRow left) (Alignment.entryRow right)
    exact pad (Alignment.Directory.binary data (contextAt run.scope)
      p.outer p.inner p'.outer p'.inner left right proof) (by decide)

end Binary
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

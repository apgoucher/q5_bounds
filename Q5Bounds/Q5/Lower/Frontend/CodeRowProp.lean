import Q5Bounds.Q5.Lower.GraphWitness
import Q5Bounds.Q5.Lower.RejectLogic

/-! # The fixed propositional patterns and their truth-table directions

The finite Boolean check concerns only the syntax of the twenty
schemata. The signed tests are formulas of the set language.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Propositional
open MatrixEval.RejectPath
variable {t : Pattern → HF.Formula n}

inductive Tree where
  | x | y | z | const (v : Bool)
  | neg (p : Tree)
  | bin (op : Nat) (p q : Tree)

namespace Tree

def code : Tree → Pattern
  | .x => .x
  | .y => .y
  | .z => .z
  | .const true => .node (.lit 1) (.lit 0)
  | .const false => .node (.lit 0) (.lit 0)
  | .neg p => .node (.lit 4) p.code
  | .bin op p q => .node (.lit op) (.node p.code q.code)

def parse : Pattern → Tree
  | .x => .x
  | .y => .y
  | .z => .z
  | .node (.lit 0) (.lit 0) => .const false
  | .node (.lit 1) (.lit 0) => .const true
  | .node (.lit 4) p => .neg (parse p)
  | .node (.lit op) (.node p q) => .bin op (parse p) (parse q)
  | _ => .const false

def height : Tree → Nat
  | .neg p => p.height + 1
  | .bin _ p q => max p.height q.height + 1
  | _ => 0

def binary : Nat → Bool → Bool → Bool
  | 5, a, b => a && b
  | 6, a, b => a || b
  | 7, a, b => !a || b
  | 8, a, b => a == b
  | _, _, _ => false

def value (a b c : Bool) : Tree → Bool
  | .x => a
  | .y => b
  | .z => c
  | .const v => v
  | .neg p => !(p.value a b c)
  | .bin op p q => binary op (p.value a b c) (q.value a b c)

end Tree

def schema (k : Nat) := Tree.parse (Pattern.logical k)

theorem schema_code {k : Nat} (h : k < 20) : (schema k).code = Pattern.logical k := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rfl

theorem checked : ∀ k : Fin 20, (schema k).height ≤ 4 ∧
    ∀ a b c : Bool, (schema k).value a b c = true := by
  decide +kernel

def signed (b : Bool) (p : HF.Formula n) := if b then p else p.imp .bot

def tick : HF.Formula n := .imp .bot .bot

def lit (t : Pattern → HF.Formula n) (a b c : Bool) (p : Tree) : HF.Formula n :=
  signed (p.value a b c) (t p.code)

/-- Each condition relates a node only to immediate children. -/
def checksAt (t : Pattern → HF.Formula n) (a b c : Bool) : Tree → HF.Formula n
  | .x | .y | .z => tick
  | .const v =>  .imp tick (lit t a b c (.const v))
  | .neg p => andF ((lit t a b c p).imp (lit t a b c (.neg p))) (checksAt t a b c p)
  | .bin op p q =>
    andF ((lit t a b c p).imp ((lit t a b c q).imp (lit t a b c (.bin op p q))))
      (andF (checksAt t a b c p) (checksAt t a b c q))

def block (f : Bool → HF.Formula n) := andF (f true) (f false)

def table (t : Pattern → HF.Formula n) (p : Tree) :=
  block fun a => block fun b => block fun c => checksAt t a b c p

def Small (t : Pattern → HF.Formula n) := ∀ p, depth (t p) ≤ 800

theorem litDepth (low : Small t) (a b c : Bool) (p : Tree) :
    depth (lit t a b c p) ≤ 801 := by
  have hp := low p.code
  unfold lit signed
  split
  · omega
  · rw [depth,depth]
    omega

theorem traceDepth (low : Small t) (a b c : Bool) (p : Tree) :
    depth (checksAt t a b c p) ≤ 810+8*p.height := by
  induction p with
  | x | y | z => exact of_decide_eq_true rfl
  | const v =>
    have := litDepth low a b c (.const v)
    simp only [checksAt,tick,Tree.height,depth]
    omega
  | neg p ih =>
    have := litDepth low a b c (.neg p)
    have hp := litDepth low a b c p
    simp only [checksAt,Tree.height,depth_and,depth]
    omega
  | bin op p q ih jh =>
    have := litDepth low a b c (.bin op p q)
    have hp := litDepth low a b c p
    have hq := litDepth low a b c q
    simp only [checksAt,Tree.height,depth_and,depth]
    omega

private theorem blockDepth {f : Bool → HF.Formula n} {k : Nat}
    (h : ∀ v, depth (f v) ≤ k) : depth (block f) ≤ k+3 := by
  have x := h true
  have y := h false
  rw [block,depth_and]
  omega

theorem tableDepth (low : Small t) (p : Tree) (h : p.height ≤ 4) :
    depth (table t p) ≤ 851 := by
  refine (blockDepth (k:=848) ?_)
  intro a
  refine (blockDepth (k:=845) ?_)
  intro b
  refine (blockDepth (k:=842) ?_)
  intro c
  exact (traceDepth low a b c p).trans (by omega)

end Row.Propositional
end Q5Bounds.Frontend.SetProof
end

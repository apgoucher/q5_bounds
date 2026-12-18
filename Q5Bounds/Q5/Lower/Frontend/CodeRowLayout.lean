import Q5Bounds.Q5.Lower.Frontend.CodeRowTests

/-! # A concrete assignment of slots for the twenty propositional tests

Positions zero through two are reserved for the three variables. List
the remaining proper formula occurrences in preorder. Taking the first
index of each pattern makes repeated reads use the same variable.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Propositional
open Q5Bounds.Q5.Lower.MatrixEval.RejectPath

private def nodes : Tree → List Pattern
  | .x | .y | .z => []
  | .const v => [(Tree.const v).code]
  | .neg p => (Tree.neg p).code :: nodes p
  | .bin op p q => (Tree.bin op p q).code :: (nodes p ++ nodes q)

def names (k : Nat) : List Pattern := .x :: .y :: .z :: (nodes (schema k)).tail

theorem names_size : ∀ k : Fin 20, (names k).length ≤ 8 := by decide +kernel

private def comparePatterns (left : Pattern) : ∀ right : Pattern, Decidable (left = right) := by
  induction left with
  | x | y | z | w =>
    intro right
    cases right <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
  | lit i =>
    intro right
    cases right with
    | lit j =>
      if h : i = j then exact isTrue (congrArg Pattern.lit h)
      else exact isFalse (fun e => h (Pattern.lit.inj e))
    | _ => exact isFalse (by intro h; cases h)
  | node a b ih jh =>
    intro right
    cases right with
    | node c d =>
      cases ih c with
      | isFalse h => exact isFalse (fun e => h (Pattern.node.inj e).1)
      | isTrue h =>
        cases jh d with
        | isFalse g => exact isFalse (fun e => g (Pattern.node.inj e).2)
        | isTrue g => exact isTrue (congrArg₂ Pattern.node h g)
    | _ => exact isFalse (by intro h; cases h)

local instance : DecidableEq Pattern := comparePatterns

def Layout.canonical : Layout where
  slot k p := if p = Pattern.logical k then 15 else
    ⟨min 7 ((names k).idxOf p),by omega⟩
  root := by
    intro k _
    rw [if_pos rfl]
    rfl

theorem Layout.freshSlot {k : Nat} {p : Pattern} (h : p ≠ Pattern.logical k) :
    (canonical.slot k p).val < 8 := by
  simp only [canonical,if_neg h]
  omega

theorem Layout.recovers {k : Nat} {p : Pattern} (hk : k < 20)
    (hp : p ∈ names k) (h : p ≠ Pattern.logical k) :
    (names k)[(canonical.slot k p).val]? = some p := by
  have a : (names k).length ≤ 8 := names_size ⟨k,hk⟩
  have i := List.idxOf_lt_length_of_mem hp
  simp only [canonical,if_neg h,min_eq_right (by omega : (names k).idxOf p ≤ 7)]
  rw [List.getElem?_eq_getElem i,List.getElem_idxOf]

theorem Layout.distinct {k : Nat} {p q : Pattern} (hk : k < 20)
    (hp : p ∈ names k) (hq : q ∈ names k)
    (p' : p ≠ Pattern.logical k) (q' : q ≠ Pattern.logical k)
    (same : canonical.slot k p = canonical.slot k q) : p = q := by
  have x := recovers hk hp p'
  rw [same,recovers hk hq q'] at x
  exact (Option.some.inj x).symm

end Q5Bounds.Frontend.SetProof.Row.Propositional
end

import Q5Bounds.Q5.Lower.Frontend.CodeSetForceSite
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

/-! Simultaneously use earlier proofs as local hypotheses, paying their maximum height once. -/
namespace Q5Bounds.Frontend.SetProof.Force
open LaverWA0
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n d e : Nat} {Γ Δ : List (HF.Formula n)} {p : HF.Formula n}

structure Facts (Γ Δ : List (HF.Formula n)) (d : Nat) : Prop where
  keep : ∀ p ∈ Γ, p ∈ Δ
  supply : ∀ p ∈ Δ, Pf Γ p d

theorem Facts.base (Γ : List (HF.Formula n)) : Facts Γ Γ 0 :=
  ⟨fun _ i => i, fun _ i => get i⟩

theorem Facts.add (a : Facts Γ Δ d) (h : Pf Γ p e) : Facts Γ (p :: Δ) (max d e) := by
  refine ⟨fun _ i => .tail _ (a.keep _ i), ?_⟩
  intro q i
  rcases List.mem_cons.mp i with rfl | j
  · exact pad h (le_max_right ..)
  · exact pad (a.supply _ j) (le_max_left ..)

theorem Facts.run (a : Facts Γ Δ d)
    (body : extend id Γ Δ → (∀ {q h}, Pf Γ q h → Pf Δ q h) → Pf Δ p e) :
    Pf Γ p (d + e) := by
  have j : extend id Γ Δ := fun q i => by rw [renameId]; exact a.keep q i
  exact (body j (fun h => h.weaken a.keep)).supplyAll le_rfl a.supply

theorem Facts.memberOf (_ : extend id Γ Δ) (i : p ∈ Δ) : p ∈ Δ := i

/-- `with_facts j keep [x := a, y := b] => ...` gives a context extension `j`,
weakening `keep`, and memberships `x`, `y` suitable for `get` at any height. -/
syntax "with_facts " ident ident "[" (ident " := " term),+ "]" " => " term : term
macro_rules
  | `(with_facts $j $keep [$[$xs := $hs],*] => $body) => do
    let mut pack ← `(Facts.base _)
    for h in hs do
      pack ← `(Facts.add $pack $h)
    let mut term := body
    let mut proof ← `(List.mem_cons_self)
    for x in xs.reverse do
      term ← `(let $x := Facts.memberOf $j $proof; $term)
      proof ← `(List.Mem.tail _ $proof)
    `(Facts.run $pack (fun $j $keep => $term))

end Q5Bounds.Frontend.SetProof.Force

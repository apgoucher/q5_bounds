import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationRead

/-! # The pair bound used to insert entries in the separated check graph

For x in W and y in L, every Kuratowski pair p of x and y belongs to M.
The three inputs can be assumed at height zero. Discharge them before
applying this rule to possibly expensive proofs of membership. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Force
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {M W L x y p : Fin n}

def PairBound (Γ : List (HF.Formula n)) (M W L : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y p, Pf Δ (.mem x (f W)) 0 → Pf Δ (.mem y (f L)) 0 →
      Pf Δ (ordered x y p) 0 → Pf Δ (.mem p (f M)) (2^220)

theorem PairBound.map (b : PairBound Γ M W L) (i : Force.extend f Γ Δ) :
    PairBound Δ (f M) (f W) (f L) := fun j => b (comp i j)

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem PairBound.atPair (b : PairBound Γ M W L) (x y p : Fin n) :
    Pf Γ (.imp (.mem x W) (.imp (.mem y L) (.imp (ordered x y p) (.mem p M))))
      (2^220+6) := by
  let Θ := ordered x y p :: .mem y L :: .mem x W :: Γ
  have i : Force.extend id Γ Θ := by
    intro u hu
    rw [renameId]
    exact .tail _ (.tail _ (.tail _ hu))
  have q := b i x y p (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact q.impI.impI.impI.enlarge (of_decide_eq_true rfl) le_rfl

end Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
end

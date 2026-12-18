import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveCandidate
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMovePiece

/-! # The union of all admissible ordinal offsets is admissible

An actual entry comes from some candidate G. At every earlier index,
G has a value, and any other candidate's value agrees with it. This
permits reading all earlier values in either graph before concluding
that their union itself satisfies the recursion equation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

variable {E D a x u y : Fin n}
open Table (admissible value renAdm equalAx noSelf depGraph depEntry)
open Order.Compose (up)
open SetArithmetic (two)

private theorem backToOld (c : Candidate Γ E τ β) (e : EqEnv Γ) (ext : Ext Γ)
    (law : Order.closed n equalAx ∈ Γ) (g : Pf Γ (admissible G τ β) 0)
    (h : Pf Γ (Table.initial G i) 77) : BelowEntries Γ E G i := by
  intro m Δ f k a w lt member
  have a₀ : Hit Δ (Table.initial (f G) (f i)) 77 :=
    ⟨carry k h,of_decide_eq_true rfl⟩
  have existsOld : Pf Δ (ex (entry (f G).succ a.succ 0)) 256 :=
    pad ((a₀.atSlot a).ap lt).pf (by decide)
  refine pad ((c.map k).openEntry (Q:=entry (f G) a w) (d:=26000) member
    (of_decide_eq_true rfl) ?_) (by decide)
  intro l Θ j u H adm row
  have old := carry (comp k u) g
  rw [renAdm] at old
  exact recoverEntry (e.map (comp k u)) (ext.map (comp k u)) (comp k u _ law)
    old adm row (carry u existsOld)

theorem Candidate.admits (c : Candidate Γ E τ β) (e : EqEnv Γ) (ext : Ext Γ)
    (law : Order.closed n equalAx ∈ Γ) : Pf Γ (admissible E τ β) (2^201) := by
  refine pad (buildGraph (d:=2^200) ?_) (by decide)
  intro m Δ f u i j h
  refine pad ((c.map u).openEntry (Q:=piece (f E) (f τ) (f β) i j)
    (d:=2^192) h ((sizePiece ..).trans (by decide)) ?_) (by decide)
  intro k Θ v s G g row
  rw [renPiece]
  have p := readPiece g row
  have a := c.map (comp u s)
  have forward : BelowEntries Θ G (v (f E)) (v i) := by
    intro l Ξ w z b r _ entry
    have m := carry z g
    rw [renAdm] at m
    exact pad ((a.map z).fromEntry m entry) (by decide)
  have back : BelowEntries Θ (v (f E)) G (v i) := backToOld a (e.map (comp u s)) (ext.map (comp u s))
    (comp u s _ law) g p.right.right.left.pf
  exact carryPiece forward back (pad p.pf (by decide))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end

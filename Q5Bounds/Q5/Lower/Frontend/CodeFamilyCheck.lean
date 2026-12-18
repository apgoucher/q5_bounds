import Q5Bounds.Q5.Lower.Frontend.CodeFamilyCheckSecond
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBase
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraphLookup
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSuccessorExtension

/-! # The set of tags checks the number set

Insert each bounded check in the separated graph. Both rules at (W,U)
already hold in this graph. They persist after adjoining the pair itself,
which gives the required graph witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp checkAt)
open Order.Compose (Hit Goal done)
open CheckSeparation
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
attribute [local irreducible] checkAt

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L W S G M U x y p : Fin n}

theorem lookupOfDescription (k : Laws Γ) (bound : FamilyGraph.PairBound Γ M W L)
    (desc : Pf Γ (describe .graph M W L G) 0) : Lookup Γ G W L := by
  intro m Δ f i x y xw yl ck
  exact pad (FamilyGraph.insert (k.map i).pair (bound.map i)
    (carryDescription i desc) xw yl ck) (by decide)

theorem check (k : Laws Γ) (lo : CheckRank.Frame Γ κ L)
    (nums : Pf Γ (numbers W) 48) (cov : Pf Γ (covered W L) (2^243+2^225))
    (values : Pf Γ (describe .values L W W S) 0) (tags : Pf Γ (describe .tags L S S U) 0)
    (good : Pf Γ (Graph.good G) (2^243+2^226)) (bound : FamilyGraph.PairBound Γ M W L)
    (desc : Pf Γ (describe .graph M W L G) 0) :
    Pf Γ (checkAt U W) (2^243+2^230) := by
  have r := familyRows (lookupOfDescription k bound desc) lo nums cov values tags
  refine pad (Graph.checkByExtension (e:=2^243+2^225+578)
    k.nums.eq k.pair k.unions W U good ?_) (by decide)
  intro m Δ f i q h aj
  have u := carry i r
  rw [Graph.rowsMap] at u
  exact pad (Graph.rowsMono (Graph.subsetOfAdjoin aj) u) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.Family
end

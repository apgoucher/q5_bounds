import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomBounds
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomLinked

/-! # Linked signed computations on the two orders -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done iffF sub)
open Force (Pf K T Site get ap pad carry comp)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private GraphKit.Table.testF from Q5Bounds.Q5.Lower.GraphTable
open Greatest.Permutation (pairInj openPair changeFirst)
open Greatest.Permutation.Reverse (pairClosure pairClosureOf)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
open GraphKit.Table (hasF specF specF_depth)
open Measure.Pinned
local notation "op" => VonNeumannArithmetic.ordered
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {φ : HF.Formula 5} {E : Site n}
  {C D L X Y p x y u w : Fin n}

open Q5Bounds.DoughertyJech.Embeddings
open GraphKit.Orders (edgeF)
open Prepared.Bearing.HeadSite (expanded)
variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W M S H U V b Z : Fin n}

abbrev roomHeight := 11*T+30+(122+2*2^16)+747
theorem withRooms (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : Payment Ω) (a : Domain Γ α W M L S) (desc : Pf Γ (Order.describes edgeF D (α 9)) 0)
    (u : Signed.Scope Γ (α 5) H U V (10*T))
    (all : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ X, Pf Δ (Relations.subF (f L) X) 96 → Pf Δ (.mem X (f U)) (10*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ X Y Z W,
      Signed.Room Δ ((sourceSite α D S).map f) (f U) X Y roomHeight →
      Signed.Room Δ ((targetSite α).map f) (f V) Z W roomHeight →
      Pf Δ (.mem (f (α 3)) (f U)) (11*T) → Pf Δ (.mem (f D) (f U)) (11*T) →
      Pf Δ (.mem (f S) (f U)) (11*T) → Pf Δ (.mem X (f U)) (11*T) → Pf Δ (.mem Y (f U)) (11*T) →
      Pf Δ (entry (f (α 5)) (f (α 3)) (f ((targetSite α).carrier))) (11*T) →
      Pf Δ (entry (f (α 5)) (f D) (f ((targetSite α).order))) (11*T) →
      Pf Δ (entry (f (α 5)) (f S) (f ((targetSite α).names))) (11*T) →
      Pf Δ (entry (f (α 5)) X Z) (11*T) → Pf Δ (entry (f (α 5)) Y W) (11*T) →
      Pf Δ .bot d) : Pf Γ .bot (max d (11*T) + T) := by
  have h := AtomicTable.bounds e a desc
  have c := AtomicTable.inBox all h.carrier
  have r := AtomicTable.inBox all h.order
  have s := AtomicTable.inBox all h.names
  have cc := carrierImage e
  have dd := orderImage e (x:=D) (pad desc (by decide))
  have ss := namesImage e (x:=S) (pad a.namesAt (by decide))
  refine AtomicTable.withTables (paidAt e paid) (α 3) D u all ?_
  intro m Δ f i X Y Z Q eqRow memRow lx ly xz yq
  have v := (u.map i).grow (d:=11*T) (by decide)
  have b := h.map i
  have ex : Pf Δ (Signed.spec atomic.equal ((sourceSite α D S).map f) X) (11*T) :=
    pad (eqRow.spec b) (by decide)
  have my : Pf Δ (Signed.spec atomic.member ((sourceSite α D S).map f) Y) (11*T) :=
    pad (memRow.spec b) (by decide)
  have l : T+635 ≤ 11*T := by decide
  obtain ⟨left,right⟩ := v.tags.rooms (E:=(sourceSite α D S).map f) (F:=(targetSite α).map f)
    (X:=X) (Y:=Y) (Z:=Z) (W:=Q) (by decide) v.small v.linked
    (pad (carry i cc) l) (pad (carry i dd) l) (pad (carry i ss) l)
    xz yq v.left.ok (carry i c) (carry i r) (carry i s) lx ly ex my
  exact go i X Y Z Q left right (carry i c) (carry i r) (carry i s) lx ly
    (pad (carry i cc) l) (pad (carry i dd) l) (pad (carry i ss) l) xz yq

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end

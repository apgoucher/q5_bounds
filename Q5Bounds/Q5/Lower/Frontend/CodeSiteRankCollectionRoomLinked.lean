import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomTable
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedAt

/-! # Both separation tables and their two images in a common extension -/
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

namespace AtomicTable

theorem inBox
    (all : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ X, Pf Δ (Relations.subF (f L) X) 96 → Pf Δ (.mem X (f U)) (10*T))
    (h : Pf Γ (sub X L) (2^234)) : Pf Γ (.mem X U) (11*T) := by
  have k := all (Force.addContext Γ (sub X L)) X (get List.mem_cons_self)
  exact pad (k.inlineProof h) (by decide)

private theorem withTarget (s : Signed.Scope Γ b H U V (10*T))
    (x : Pf Γ (.mem X U) (10*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ Z, Pf Δ (entry (f b) (f X) Z) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (10*T)+64) := by
  have t := Signed.belowImage s.tags.down s.linked x
  have r := go (Order.added (entry b.succ X.succ 0) Γ) 0 (get List.mem_cons_self)
  exact pad (t.exE (q:=.bot) r (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem withTables (ready : GroundRules.Ready Γ rules) (C D : Fin n)
    (s : Signed.Scope Γ b H U V (10*T))
    (all : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ X, Pf Δ (Relations.subF (f L) X) 96 → Pf Δ (.mem X (f U)) (10*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ X Y Z W, Rows Δ atomic.equal (f C) (f D) (f L) X →
      Rows Δ atomic.member (f C) (f D) (f L) Y →
      Pf Δ (.mem X (f U)) (11*T) → Pf Δ (.mem Y (f U)) (11*T) →
      Pf Δ (entry (f b) X Z) (11*T) → Pf Δ (entry (f b) Y W) (11*T) →
      Pf Δ .bot d) : Pf Γ .bot (max d (11*T) + T) := by
  have eqs : depth atomic.equal ≤ 86 := by
    have t := GraphKit.Table.equal_depth
    rw [specF_depth] at t
    omega
  have mem : depth atomic.member ≤ 86 := by
    have t := GraphKit.Table.member_depth
    rw [specF_depth] at t
    omega
  have er : Paid.equality ∈ rules := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have mr : Paid.membership ∈ rules := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  refine pad (withRows (d:=max d (10*T)+288) ready C D L eqs
    (sz:=(testSize (n:=3) eqs 1 2 0).trans (by decide)) er ?_) (by unfold T; omega)
  intro m Δ f i X ex
  refine withRows (d:=max d (10*T)+128) (ready.map i) (f C) (f D) (f L) mem
    (sz:=(testSize (n:=3) mem 1 2 0).trans (by decide)) mr ?_
  intro l Θ g j Y my
  have k := comp i j
  have lx := all k (g X) (ex.map j).subset
  have ly := all k Y my.subset
  refine pad (withTarget (d:=max d (10*T)+64) (s.map k) lx ?_) (by omega)
  intro o Ξ p r Z xz
  refine withTarget (d:=d) (s.map (comp k r)) (X:=p Y) (carry r ly) ?_
  intro a Φ q t W yw
  have z := comp r t
  exact go (comp k z) (q (p (g X))) (q (p Y)) (q Z) W (ex.map (comp j z)) (my.map z)
    (pad (carry z lx) (by decide)) (pad (carry z ly) (by decide))
    (pad (carry t xz) (by decide)) (pad yw (by decide))

end AtomicTable
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end

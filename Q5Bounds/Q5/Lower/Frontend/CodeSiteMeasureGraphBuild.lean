import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphFn
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphRows
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphEntry
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphBounds
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphTableUse
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphMatch
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasurePairName

/-! # The trace of the ground embedding on the fifth power

Choose one regular level containing all relevant names and images.
Separate its tagged pair rows. Opening an entry of this fixed name
recovers a literal row. Every active child supplies such a row, and
the equality transfer then handles arbitrary old names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K tr named get pad comp carry edge)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z : Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt memAt eqAt

open Force (carryValid carryEdge carryTr)
open Atoms.EqLogic (carryEq)

variable {ps : List (HF.Formula 5)} {k δ V : Fin n}

private abbrev Table (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (U V G : Fin n) :=
  BoundedName.Table Γ GraphTable.edge (three U (α 5) (α 16)) V G

private theorem moveTable (tab : Table Γ α U V G) (i : Force.extend f Γ Δ) :
    Table Δ (f ∘ α) (f U) (f V) (f G) := by
  have moved := BoundedName.Table.map tab i
  rw [SetArithmetic.three_map] at moved
  exact moved

private theorem supply (a : Head ps Γ α W M L H t B k)
    (dom : Collection.Domain Γ α W M L S)
    (bounds : Bounds Γ α S (t 5) δ V) (tab : Table Γ α (t 5) V G) :
    OnActive Γ α S (t 5) G := by
  intro m Δ f d i p x vp act go
  have h := a.map i
  obtain ⟨_,sel,_⟩ := h.chain.link 4
  have E := (bounds.map i).frame.ground.equality
  have obs := childOfActive sel E act
  have house := (h.chain.inside 5).child (dom.map i).data act
  have inL : Inside Δ (targetSite (f ∘ α)) (f L) x T :=
    ⟨pad house.low (by decide),pad house.live (by decide)⟩
  let P := Child (f (t 5)) x
  have l := Force.addContext Δ P
  have out : Pf (P::Δ) .bot (max d (20*T) + 2^180 + 8*T) := by
    have fresh := comp i l
    refine (dom.map fresh).withImage (d:=max d (20*T)+2^180) (comp a.origin fresh)
      (inL.map l) ?_
    intro r Ξ g j y sx xy ny
    have b := comp fresh j
    have child := carry j (get (u:=P) (d:=512) List.mem_cons_self)
    unfold P at child
    rw [renChild] at child
    obtain ⟨_,xV,ys⟩ := bounds.children b (g x) child
    have yV := ys y (pad xy (by decide))
    have head := a.map b
    refine PairName.withName (d:=d) head.origin head.un (bounds.map b).frame
      (bounds.map b).rise xV yV ?_
    intro r' Θ u o z zV pr
    have c := comp b o
    have link := comp l (comp j o)
    have vp' := carryValid link vp
    have head' := a.map c
    have child' := carry o child
    have xy' := carry o xy
    rw [renChild] at child'
    rw [Decide.Graph.entryEq] at xy'
    have active := GraphTable.insert head'.origin (bounds.map c) (moveTable tab c)
      (u (g p)) child' (pad xy' (by decide)) zV (pad pr (by decide))
    have live := carry o xV.live
    have image := pad (carry o ny) (show 0 ≤ T by decide)
    have ord := PairName.force head'.origin head'.un (pad vp' (by decide))
      live image zV.live (pad pr (by decide))
    have entry' := entryOfActive (Listing.basis head'.origin) vp' zV.live active ord
    exact go link (u y) (pad (carry o sx) (by decide)) (pad xy' (by decide))
      live image entry'
  exact pad (out.inlineProof obs) (by unfold T; omega)

private theorem resolve (a : Head ps Γ α W M L H t B k)
    (bounds : Bounds Γ α S (t 5) δ V) (tab : Table Γ α (t 5) V G) :
    Resolve Γ α S (t 5) G := by
  intro m Δ f d i p x y vp nx ny entry' go
  have D := Listing.basis (comp a.origin i)
  refine pad (openActiveEntry (d:=max d T+3000) D vp entry' ?_) (by unfold T; omega)
  intro l Ξ g j r v z vr rp nv left act vz
  have ij := comp i j
  refine GraphTable.read (d:=d) (bounds.map ij) (moveTable tab ij) act ?_
  intro r' Θ u o first second child link pr nz
  have io := comp ij o
  have jo := comp j o
  have head := a.map io
  obtain ⟨old,lx,ys⟩ := bounds.children io first child
  have ly := ys second link
  have C := Listing.basis head.origin
  have v' := carryValid o vr
  have right := PairName.force head.origin head.un (pad v' (by decide))
    lx.live ly.live (pad nz (by decide)) (pad pr (by decide))
  have same := carryEq o vz
  have left' := carryTr o left
  rw [SetArithmetic.three_map] at left'
  have pair := matchPair C v' (carry jo nx) (carry jo ny) lx.live ly.live
    (pad (carry o nv) (by decide)) (pad nz (by decide)) left' right (pad same (by decide))
  have membership := Decide.childMember C v' (activeOfChild child _ _)
  exact go jo (u r) first second v' (carryEdge o rp) old (pad link (by decide))
    lx.live ly.live (pad membership (by decide)) (pad pair.1 (by decide)) (pad pair.2 (by decide))

theorem withGraph (a : Head ps Γ α W M L H t B k)
    (dom : Collection.Domain Γ α W M L S) (jump : Atomic Γ α S)
    (paid : closedAtInput GraphTable.edge.rule.sentence ∈ Funded.inputs ps)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ G, GraphOn Δ (f ∘ α) (f S) (f (t 5)) G → Pf Δ .bot d) :
    Pf Γ .bot (max d (100*T) + 2^215) := by
  refine pad (withBounds (d:=max d T+256) a dom ?_) (by unfold T; omega)
  intro m Δ f i δ V bounds
  have h := a.map i
  refine GraphTable.withEdge (d:=d) h.origin paid h.un bounds ?_
  intro l Ξ g j G live tab
  have ij := comp i j
  have head := a.map ij
  have nG := pad live (show 0 ≤ 512 by decide)
  have fn := Resolve.singleValued (resolve head (bounds.map j) tab) head.origin (jump.map ij)
  refine go ij G ⟨nG,fn,?_,resolve head (bounds.map j) tab⟩
  exact OnActive.rows (supply head (dom.map ij) (bounds.map j) tab)
    head.origin (jump.map ij) nG

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end

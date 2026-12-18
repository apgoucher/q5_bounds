import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraph
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLogic

/-! # Equality and membership on literal trace rows

For the forward implication first move the two old names to the cut.
Use the positive signed computation there and return to the final order
on their graph images. For reflection use the signed computation of
the negation and then move the old names up from the cut. No image is
assigned to a name obtained only by forced equality. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site named get ap pad carry comp carryValid carryEdge carryTr tr edge)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite sourceSite linked atImages)
open Prepared.Bearing.HeadSite (expanded)
open GraphKit.Orders (edgeF)
open Order.Compose.Joint.Ordinals
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private twoMore from Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinTests

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U W M L D p q x y a b : Fin n}
  {σ τ : Fin 3 → Fin n} {P : HF.Formula 3}
attribute [local irreducible] Force.tr memAt eqAt

namespace Collection.Cross

open private obtainRead from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesRead
open private runAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross

theorem Run.readAt (run : Run) (rooms : ReadyRooms Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S)
    (desc : Pf Γ (Order.describes edgeF D (α 9)) 0) (sa : depth P ≤ 100)
    (live : Names Γ S σ) (link : ∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T) :
    Pf (linked Γ (sourceSite α D S) (α 5))
      (atImages (sourceSite α D S) (targetSite α) (α 5) σ τ P) (220*T) := by
  let Ξ := linked Γ (sourceSite α D S) (α 5)
  have i : Force.extend twoMore Γ Ξ := by
    intro v hv
    rw [twoMore,← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hv)))
  have j := comp e i
  have dy : Pf Ξ (entry (twoMore (α 5)) 1 0) (T+635) := get List.mem_cons_self
  have vd : Pf Ξ (.mem 1 (twoMore (α 3))) (T+635) := get (.tail _ List.mem_cons_self)
  have vy := ((Measure.Pinned.registryAt _).map j).member dy (Measure.Pinned.carrierImage j) vd
  have dt := carry i desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at dt
  exact obtainRead (p:=1) (q:=0) (σ:=twoMore ∘ σ) (τ:=twoMore ∘ τ) run rooms j
    (g.map i) dt sa (pad vd (by decide)) vy (pad dy (by decide))
    (fun k => carry i (live k))
    (fun k => carry i (Measure.Pinned.namedAt e (pad g.namesAt (by decide)) (link k) (live k)))
    (fun k => carry i (link k))

theorem Run.send (run : Run) (rooms : ReadyRooms Ω) (paid : Payment Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S)
    (v : Pf Γ (Force.valid (targetSite α) p) T)
    (l : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (live : Names Γ S σ) (link : ∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T)
    (sa : depth P ≤ 99) (down : Down P d) (cost : d ≤ 240*T)
    (yes : Pf Γ (tr (targetSite α) p σ P) (80*T)) :
    Pf Γ (tr (targetSite α) p τ P) (270*T) := by
  let Q := Force.valid (targetSite α) p
  have j := Force.addContext Γ Q
  refine pad (Deriv.inlineProof (d:=242*T+74+7*T) ?_ v) (by decide)
  have e₀ := comp e j
  refine runAt (p:=p) (d:=242*T+74) e₀ paid (g.map j) (get List.mem_cons_self)
    (Order.extra Q l) (sa.trans (by decide)) ?_
  intro m Δ f i D c desc q pin
  have z := comp j i
  have e' := comp e z
  have g' := g.map z
  have t : Names Δ (f S) (f ∘ σ) := live.map z
  have s : State Δ (f ∘ α) D (f S) :=
    ⟨⟨Ω,f W,f M,f L,paid,e',g'⟩,desc,⟨f (σ 0),t 0⟩⟩
  have old := down.take (sa.trans (by decide)) s q t (carryTr z yes)
  have sets := run.readAt (σ:=f ∘ σ) (τ:=f ∘ τ) rooms e' g' desc (sa.trans (by decide))
    t (fun k => carry z (link k))
  exact forwardOfImages (a:=P) (R:=D) (S:=f S) (x:=f p) (c:=c)
    (σ:=f ∘ σ) (τ:=f ∘ τ) (k:=220*T) (h:=242*T)
    (oldHead e') (paidCollection Ω) (pad desc (by decide))
    q.live pin q.cut sets (sa.trans (by decide)) (by decide) (by decide) (by decide)
    (pad old (by unfold T at cost ⊢;omega))

theorem Run.reflectAt (run : Run) (rooms : ReadyRooms Ω) (paid : Payment Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S)
    (v : Pf Γ (Force.valid (targetSite α) p) T)
    (l : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (live : Names Γ S σ) (link : ∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T)
    (sa : depth P ≤ 99) (up : Up P d) (cost : d ≤ 240*T)
    (yes : Pf Γ (tr (targetSite α) p τ P) (80*T)) :
    Pf Γ (tr (targetSite α) p σ P) (270*T) := by
  let Q := Force.valid (targetSite α) p
  have j := Force.addContext Γ Q
  refine pad (Deriv.inlineProof (d:=243*T+7*T) ?_ v) (by decide)
  have e₀ := comp e j
  refine runAt (p:=p) (d:=243*T) e₀ paid (g.map j) (get List.mem_cons_self)
    (Order.extra Q l) (sa.trans (by decide)) ?_
  intro m Δ f i D c desc q pin
  have z := comp j i
  have e' := comp e z
  have g' := g.map z
  have t : Names Δ (f S) (f ∘ σ) := live.map z
  have s : State Δ (f ∘ α) D (f S) :=
    ⟨⟨Ω,f W,f M,f L,paid,e',g'⟩,desc,⟨f (σ 0),t 0⟩⟩
  have sm : depth (Force.N P) ≤ 100 := by simp only [depth];omega
  have sets := run.readAt (σ:=f ∘ σ) (τ:=f ∘ τ) rooms e' g' desc sm
    t (fun k => carry z (link k))
  have old := backwardOfImages (a:=P) (R:=D) (S:=f S) (x:=f p) (c:=c)
    (σ:=f ∘ σ) (τ:=f ∘ τ) (k:=220*T) (h:=242*T)
    (oldHead e') (paidCollection Ω) (pad desc (by decide))
    q.live pin q.cut sets (sa.trans (by decide)) (by decide) (by decide)
    (pad (carryTr z yes) (by decide))
  exact pad (up.take (sa.trans (by decide)) s q t old) (by unfold T at cost ⊢;omega)

end Collection.Cross

namespace SeedTests

open Collection (Domain Payment)
open Collection.Cross (Run ReadyRooms Names eqTr downMem downEq upMem upEq)
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Collection.Cross.atThree Collection.Cross.atLinks
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross

private theorem assigned (l : Pf Γ (.mem x S) T) (r : Pf Γ (.mem y S) T) :
    Names Γ S (three x y x) :=
  Collection.Cross.atThree (Q:=fun t => Pf Γ (.mem t S) T) (x:=x) (y:=y) (z:=x) l r l

private theorem linkedAt {e : Fin n} (l : Pf Γ (entry e x a) T) (r : Pf Γ (entry e y b) T) :
    ∀ i, Pf Γ (entry e (three x y x i) (three a b a i)) T :=
  Collection.Cross.atLinks (x:=x) (y:=y) (z:=x) (x':=a) (y':=b) (z':=a) l r l

theorem atomic (run : Run) (rooms : ReadyRooms Ω) (paid : Payment Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S) :
    Atomic Γ α S := by
  constructor
  · intro m Δ f i p x y a b v l nx ny ex ey yes
    have arg : Pf Δ (tr (targetSite (f ∘ α)) p (three x y x) (.eq 0 1)) (80*T) := by
      rw [eqTr]
      exact yes
    have out := run.send (σ:=three x y x) (τ:=three a b a) rooms paid
      (comp e i) (g.map i) v l (assigned nx ny) (linkedAt ex ey)
      (by decide) (downEq 0 1) (by decide) arg
    rw [eqTr] at out
    exact out
  · intro m Δ f i p x y a b v l nx ny ex ey yes
    have arg : Pf Δ (tr (targetSite (f ∘ α)) p (three a b a) (.eq 0 1)) (80*T) := by
      rw [eqTr]
      exact yes
    have out := run.reflectAt (σ:=three x y x) (τ:=three a b a) rooms paid
      (comp e i) (g.map i) v l (assigned nx ny) (linkedAt ex ey)
      (by decide) (upEq 0 1) (by decide) arg
    rw [eqTr] at out
    exact out
  · intro m Δ f i p x y a b v l nx ny ex ey yes
    have arg : Pf Δ (tr (targetSite (f ∘ α)) p (three x y x) (.mem 0 1)) (80*T) := by
      rw [Listing.atomicAt]
      exact yes
    have out := run.send (σ:=three x y x) (τ:=three a b a) rooms paid
      (comp e i) (g.map i) v l (assigned nx ny) (linkedAt ex ey)
      (by decide) (downMem 0 1) (by decide) arg
    rw [Listing.atomicAt] at out
    exact out
  · intro m Δ f i p x y a b v l nx ny ex ey yes
    have arg : Pf Δ (tr (targetSite (f ∘ α)) p (three a b a) (.mem 0 1)) (80*T) := by
      rw [Listing.atomicAt]
      exact yes
    have out := run.reflectAt (σ:=three x y x) (τ:=three a b a) rooms paid
      (comp e i) (g.map i) v l (assigned nx ny) (linkedAt ex ey)
      (by decide) (upMem 0 1) (by decide) arg
    rw [Listing.atomicAt] at out
    exact out

end SeedTests

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end

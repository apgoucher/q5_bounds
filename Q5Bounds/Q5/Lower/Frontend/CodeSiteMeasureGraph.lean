import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestZero
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionHead

/-! # Trace rows at a common pin

The old name domain S, the input name U and the trace name G remain
fixed throughout. A forced entry may use arbitrary names. Opening it
provides an actual old name and its actual image at a refinement.
-/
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

def TransferAtom (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S : Fin n)
    (A : {m : Nat} → Force.Site m → Fin m → Fin m → Fin m → HF.Formula m)
    (back : Bool) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y a b, Pf Δ (Force.valid (targetSite (f ∘ α)) p) T →
      Pf Δ (edge (targetSite (f ∘ α)) p (f (α 13))) (4*T) →
      Pf Δ (.mem x (f S)) T → Pf Δ (.mem y (f S)) T →
      Pf Δ (entry (f (α 5)) x a) T → Pf Δ (entry (f (α 5)) y b) T →
      Pf Δ (A (targetSite (f ∘ α)) p (if back then a else x) (if back then b else y)) (80*T) →
      Pf Δ (A (targetSite (f ∘ α)) p (if back then x else a) (if back then y else b)) (270*T)

structure Atomic (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S : Fin n) : Prop where
  eq : TransferAtom Γ α S eqAt false
  eqBack : TransferAtom Γ α S eqAt true
  mem : TransferAtom Γ α S memAt false
  memBack : TransferAtom Γ α S memAt true

theorem Atomic.map (a : Atomic Γ α S) (i : Force.extend f Γ Δ) :
    Atomic Δ (f ∘ α) (f S) :=
  ⟨fun j => a.eq (comp i j),fun j => a.eqBack (comp i j),
    fun j => a.mem (comp i j),fun j => a.memBack (comp i j)⟩

def TraceRows (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S U G : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y, Pf Δ (Force.valid (targetSite (f ∘ α)) p) T →
      Pf Δ (edge (targetSite (f ∘ α)) p (f (α 13))) (4*T) →
      Pf Δ (.mem x (f S)) T → Pf Δ (named (targetSite (f ∘ α)) x) T →
      Pf Δ (named (targetSite (f ∘ α)) y) T → Pf Δ (entry (f (α 5)) x y) T →
      Pf Δ (memAt (targetSite (f ∘ α)) p x (f U)) (280*T) →
      Pf Δ (tr (targetSite (f ∘ α)) p (three (f G) x y) (entry 0 1 2)) (300*T)

def Resolve (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S U G : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {d}, Force.extend f Γ Δ →
    ∀ p x y, Pf Δ (Force.valid (targetSite (f ∘ α)) p) 512 →
      Pf Δ (named (targetSite (f ∘ α)) x) T → Pf Δ (named (targetSite (f ∘ α)) y) T →
      Pf Δ (tr (targetSite (f ∘ α)) p (three (f G) x y) (entry 0 1 2)) (60*T) →
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ r a b, Pf Ξ (Force.valid (targetSite (g ∘ f ∘ α)) r) 512 →
        Pf Ξ (edge (targetSite (g ∘ f ∘ α)) r (g p)) (2*T) →
        Pf Ξ (.mem a (g (f S))) T → Pf Ξ (entry (g (f (α 5))) a b) T →
        Pf Ξ (named (targetSite (g ∘ f ∘ α)) a) T →
        Pf Ξ (named (targetSite (g ∘ f ∘ α)) b) T →
        Pf Ξ (memAt (targetSite (g ∘ f ∘ α)) r a (g (f U))) (10*T) →
        Pf Ξ (eqAt (targetSite (g ∘ f ∘ α)) r (g x) a) (50*T) →
        Pf Ξ (eqAt (targetSite (g ∘ f ∘ α)) r (g y) b) (50*T) → Pf Ξ .bot d) →
      Pf Δ .bot (max d (100*T) + 2^160)

structure GraphOn (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S U G : Fin n) : Prop where
  live : Pf Γ (named (targetSite α) G) 512
  fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => G) (functional (0 : Fin 1))) (310*T)
  row : TraceRows Γ α S U G
  resolve : Resolve Γ α S U G

theorem GraphOn.map (a : GraphOn Γ α S U G) (i : Force.extend f Γ Δ) :
    GraphOn Δ (f ∘ α) (f S) (f U) (f G) :=
  ⟨carry i a.live,Force.carryTr i a.fn,fun j => a.row (comp i j),
    fun j => a.resolve (comp i j)⟩

/-- The actual input restriction suffices at the empty name. -/
theorem ZeroRows.ofFifth {ps : List (HF.Formula 5)} {k : Fin n}
    (a : Head ps Γ α W M L H t B k) (dom : Collection.Domain Γ α W M L S)
    (rows : TraceRows Γ α S (t 5) G) : ZeroRows Γ α G := by
  intro m Δ f i z low fixed zero
  have h := a.map i
  have v := validAt h.origin
  have r := Force.self (Listing.basis h.origin).order v
  have n := pad low.live (show 57 + 2^120 ≤ T by decide)
  exact pad (rows i (f (α 13)) z z v (pad r (by decide))
    ((dom.map i).small h.un low) n n fixed
    (pad (inFifth h.origin h.chain n zero) (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end

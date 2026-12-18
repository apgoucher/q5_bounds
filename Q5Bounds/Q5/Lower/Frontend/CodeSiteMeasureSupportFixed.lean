import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportBounds

/-! # Literal representatives fixed below the checked critical point -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt

theorem TraceFrame.withFixed (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (Force.edge (targetSite α) q (α 13)) (T+5))
    (na : Pf Γ (named (targetSite α) a) 512)
    (mem : Pf Γ (memAt (targetSite α) q a (ρ 1)) (60*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r x, Pf Δ (Force.valid (targetSite (f ∘ α)) r) 512 →
      Pf Δ (edge (targetSite (f ∘ α)) r (f q)) 512 →
      Pf Δ (named (targetSite (f ∘ α)) x) T →
      Pf Δ (.mem x (f S)) T → Pf Δ (entry (f (α 5)) x x) T →
      Pf Δ (eqAt (targetSite (f ∘ α)) r (f a) x) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max d (70*T) + 600) := by
  have h := c.frame.head
  have A := Listing.basis h.origin
  have low := Checked.low (ρ:=ρ) h.origin Funded.checkLowPaid h.un
    (pad h.ck (by decide)) (pad h.left.live (by decide))
  have r := Force.allE (u:=HF.Formula.imp (.mem 0 2) (.mem 0 (1 : Fin 8)))
    (by decide) low na
  have m : Pf Γ (tr (targetSite α) q (Fin.cases a ρ) (.mem 0 2)) (60*T) := by
    rw [Listing.atomicAt]
    exact mem
  have old := Force.mp (a:=.mem 0 2) (b:=.mem 0 1) (by decide) r (pad vq (by decide))
    (pad qp (by decide)) m
  rw [Listing.atomicAt] at old
  have self := Force.self A.order (pad vq (by decide))
  refine pad (Foundation.witness (x:=a) (y:=ρ 0) (k:=d) old (pad vq (by decide)) self ?_)
    (by unfold T;omega)
  intro m Δ f e r x vr rq act eq
  have now := c.map e
  have inside := now.frame.head.un.read (p:=r) (y:=x) act
  have name := pad inside.live (show _ ≤ T by decide)
  exact go e r x vr rq name (now.dom.small now.frame.head.un inside)
    (Collection.fixed now.frame.head.origin inside) eq

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end

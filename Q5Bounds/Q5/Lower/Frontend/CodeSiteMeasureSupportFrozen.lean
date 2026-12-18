import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeed
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedFrame

/-! # Selecting a subset after opening all trace arguments -/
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

open private Image.filterReceipt from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeed

theorem TraceFrame.withFrozen (c : TraceFrame ps Γ α W M L H t ρ j S u)
    {P : HF.Formula 5} (paid : P ∈ ps) (sm : depth P ≤ 210) (τ : Fin 5 → Fin n)
    (names : ∀ i, Pf Γ (named (targetSite α) (τ i)) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ x, Pf Δ (named (targetSite (f ∘ α)) x) 512 →
       Pf Δ (Select.frozen (targetSite (f ∘ α)) x (f ∘ τ) P) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max (55*T+10) d+48) := by
  have r : Orders (Joint.augment (baseList (site (Funded.inputs ps)))) :=
    seedOrders [] (endowed (Funded.inputs ps))
  exact r.withFrozenAtHead (P:=P) (u:=.bot) (d:=d)
    sm (Image.filterReceipt paid) c.frame.head.origin τ names (of_decide_eq_true rfl)
    (fun i => go i)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end

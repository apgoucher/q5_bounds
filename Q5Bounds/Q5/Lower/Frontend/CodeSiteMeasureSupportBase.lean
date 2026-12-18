import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportFrozen

/-! # The image laws for a short intersection -/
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
namespace SupportedIndex
open Q5Bounds.Frontend.SetProof.Order (closed)

def test : HF.Formula 5 := inAll 0 1 2

theorem small : depth test ≤ 210 := by decide +kernel

def every (x g : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry g.succ.succ 1 0) (.mem x.succ.succ 0)))

def accept (C D g : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 D.succ) (.imp (every 0 g.succ) (.mem 0 C.succ)))

def value (J G i a : Fin n) :=
  ex (andF (entry J.succ a.succ 0) (entry G.succ i.succ 0))

def bridge (g G J : Fin n) :=
  HF.Formula.all (.all (.imp (entry g.succ.succ 1 0) (value J.succ.succ G.succ.succ 1 0)))

-- Slots J, s, δ, g, C, D, C′, D′, G.
def receipt : List (HF.Formula 9) :=
  [closed 9 Order.eqRefl,closed 9 Order.eqSymm,closed 9 Order.eqTrans,closed 9 Order.eqMem,
    functional 0, functional 8, entry 0 4 6, entry 0 5 7, indexed 8 2, bridge 3 8 0,
    accept 6 7 8, sliced 4 5 2 3]

theorem receiptSize : ∀ q ∈ receipt, depth q ≤ 2^220 := by
  simp only [receipt,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

def goal (D δ g J s : Fin n) :=
  ex (traced 0 D.succ δ.succ g.succ J.succ s.succ)

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end

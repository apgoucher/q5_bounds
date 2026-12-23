import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionFrame

/-! # The seed of the restricted graph

First select the range on ℓ inside its image. Then select the rows
in the graph from ℓ to this very seed.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i z W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

def total (J l u : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 l.succ)
    (ex (andF (.mem 0 u.succ.succ) (entry J.succ.succ 1 0))))

def injective (J : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (entry J.succ.succ.succ 2 0)
    (.imp (entry J.succ.succ.succ 1 0) (.eq 2 1)))))

def fromIndex (J l y : Fin n) :=
  ex (andF (.mem 0 l.succ) (entry J.succ 0 y.succ))

def row (l s z : Fin n) :=
  ex (ex (andF (.mem 1 l.succ.succ) (andF (.mem 0 s.succ.succ)
    (VonNeumannArithmetic.ordered 1 0 z.succ.succ))))

def imageQ : HF.Formula 5 := fromIndex 2 1 0
def restrictionQ : HF.Formula 5 := row 1 2 0
def filters := [imageQ, restrictionQ]

theorem small : ∀ q ∈ filters, depth q ≤ 210 := by
  simp only [filters,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

def imageLaw (s J l u : Fin n) : HF.Formula n :=
  .all (both (.mem 0 s.succ) (andF (.mem 0 u.succ) (fromIndex J.succ l.succ 0)))

def restrictionLaw (j J l s : Fin n) : HF.Formula n :=
  .all (both (.mem 0 j.succ) (andF (.mem 0 J.succ) (row l.succ s.succ 0)))

/-- A trace row ending at τ, on a member x of τ, gives the pointed
order type of the seed at x. The fresh x never has to be retained globally. -/
def Points (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (J l u s : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x, Pf Δ (named (targetSite (f ∘ α)) x) T →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (two x (f l)) (.mem 0 1)) (319*T) →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (two (f l) (f u)) (.mem 0 1)) (319*T) →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (three (f J) x (f l)) (entry 0 1 2)) (319*T) →
    Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (two (f s) x) (Two.orderType 0 1)) (320*T)

structure Witness (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (J l u s j : Fin n) : Prop where
  points : Points Γ α J l u s
  seed : Pf Γ (named (targetSite α) s) 512
  restriction : Pf Γ (named (targetSite α) j) 512
  bij : Pf Γ (tr (targetSite α) (α 13) (three j l s) (bijective 0 1 2)) (320*T)
  sub : Pf Γ (tr (targetSite α) (α 13) (two j J) (subset 0 1)) (320*T)
  ord : Pf Γ (tr (targetSite α) (α 13) (fun _ => j) (preserves (0 : Fin 1))) (320*T)
  bound : Pf Γ (tr (targetSite α) (α 13) (two s u) (subset 0 1)) (320*T)

attribute [local irreducible] tr

theorem Witness.map (a : Witness Γ α J l u s j) (i : Force.extend f Γ Δ) :
    Witness Δ (f ∘ α) (f J) (f l) (f u) (f s) (f j) := by
  have bij := Force.carryTr i a.bij
  have sub := Force.carryTr i a.sub
  have bound := Force.carryTr i a.bound
  rw [SetArithmetic.three_map] at bij
  rw [SetArithmetic.two_map] at sub bound
  exact ⟨fun k => a.points (comp i k),carry i a.seed,carry i a.restriction,bij,sub,Force.carryTr i a.ord,bound⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
end

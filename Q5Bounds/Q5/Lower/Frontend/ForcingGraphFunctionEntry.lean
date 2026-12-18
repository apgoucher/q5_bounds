import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunctionCompare

/-! # Applying the guarded entry law in a fresh raw scope -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

open private grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

def lawAtSource (g : C F) (a b x : Idx F) : Form F :=
  ((guard top).imp ((J (up b) (up x) .here).iff
    (stored (up g) (up a) (up x) .here))).forallFreeTop Kind.raw

theorem rankSource (g : C F) (a b x : Idx F) : formulaRank (lawAtSource g a b x) ≤ 180 := by
  have t := rankStored (up g) (up a) (up x) .here
  have m := rankJ (up b) (up x) .here
  simp only [lawAtSource,formulaRank_all,formulaRank,guardRank]; omega

theorem rLawAtSource (ρ : VariableRenaming F G) (g : C F) (a b x : Idx F) :
    (lawAtSource g a b x).renameFree ρ = lawAtSource (ρ g) (ρ a) (ρ b) (ρ x) := by
  rw [lawAtSource,rename_forall,rImp,rIff,rJ,rStored]; rfl

theorem rLaw (ρ : VariableRenaming F G) (g : C F) (a b : Idx F) :
    (law g a b).renameFree ρ = law (ρ g) (ρ a) (ρ b) := by
  change (((guard top).imp (lawAtSource (up g) (up a) (up b) .here)).forallFreeTop Kind.raw).renameFree ρ = _
  rw [rename_forall,rImp,rLawAtSource]; rfl

theorem liftLaw (h : D Γ (law g a b) d) :
    D (liftHyps .raw Γ) (law (up g) (up a) (up b)) (d+1) := by
  have t := h.lift .raw
  rw [Compose.weaken,rLaw] at t
  exact t

theorem specialise (h : D Γ (law g a b) d) (hx : H Γ x d) (hy : H Γ y d) :
    D Γ ((J b x y).iff (stored g a x y)) (d+4) := by
  have k : D Γ (lawAtSource g a b x) (d+2) := by
    change D Γ (((guard top).imp (lawAtSource (up g) (up a) (up b) .here)).forallFreeTop Kind.raw) d at h
    have p := h.allE (nm x)
    rw [atRaw,rImp,rLawAtSource] at p
    apply (p.mp hx).enlarge _ (by omega)
    have t := rankSource (up g) (up a) (up b) .here
    simp only [formulaRank,guardRank,K]; omega
  unfold lawAtSource at k
  have v := k.allE (nm y)
  rw [atRaw,rImp,rIff,rJ,rStored] at v
  apply (v.mp hy).enlarge _ (by omega)
  have t := rankStored (up g) (up a) (up x) .here
  have m := rankJ (up b) (up x) .here
  simp only [formulaRank,guardRank,K]; omega

theorem toStored (h : D Γ (law g a b) 50030)
    (hx : H Γ x 100) (hy : H Γ y 100) (m : D Γ (J b x y) 100) :
    D Γ (stored g a x y) 50050 := by
  apply ((fwd (specialise (x:=x) (y:=y) h (grow hx) (grow hy))).mp m).enlarge _ (by decide)
  have j := rankJ b x y
  have t := rankStored g a x y
  simp only [formulaRank,K]; omega

def uniqueAt (b x y z : Idx F) := (J b x y).imp ((J b x z).imp (ep y z))

theorem uniqueRank (b x y z : Idx F) : formulaRank (uniqueAt b x y z) ≤ 160 := by
  have l := rankJ b x y
  have r := rankJ b x z
  have q := epRank y z
  simp only [uniqueAt,formulaRank]; omega

theorem uniqueEntries (h : Moves Γ g a d) (hd : d ≤ 90)
    (c : D Γ (law g a b) 50020)
    (hx : H Γ x 0) (hy : H Γ y 0) (hz : H Γ z 0) :
    D Γ (uniqueAt b x y z) 50118 := by
  let Δ := J b x z :: J b x y :: Γ
  have m := (h.weaken (J b x y)).weaken (J b x z)
  have l : D Δ (law g a b) 50030 := grow ((c.weaken _).weaken _)
  have i : H Δ x 100 := grow ((hx.weaken _).weaken _)
  have j : H Δ y 100 := grow ((hy.weaken _).weaken _)
  have k : H Δ z 100 := grow ((hz.weaken _).weaken _)
  have p := toStored l i j ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
  have q := toStored l i k ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have t := storedFunctional m (by omega) (grow i) (grow j) (grow k) p q
  apply t.intro.intro.enlarge _ le_rfl
  have r := rankJ b x y
  have s := rankJ b x z
  have e := epRank y z
  simp only [formulaRank,K]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end

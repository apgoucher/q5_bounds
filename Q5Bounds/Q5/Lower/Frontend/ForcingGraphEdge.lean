import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBase

/-! # Actual outgoing edges agree in the hereditary quotient -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (C up)
open Compose (atRaw rEp rIff rImp)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open GraphKit (Two standard moves)
open Uniform (inputScope)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {x y u v : Idx F} {g : C F}

open Force (K)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

def fork (g : C F) (x y z : Idx F) : Form F :=
  (ScopeCalculus.edge (.fvar g) (nm x) (nm y)).imp
    ((ScopeCalculus.edge (.fvar g) (nm x) (nm z)).imp (ep y z))

def tailAt (g : C F) (x y : Idx F) : Form F :=
  (fork (up g) (up x) (up y) .here).forallFreeTop Kind.raw

def lineAt (g : C F) (x : Idx F) : Form F :=
  (tailAt (up g) (up x) .here).forallFreeTop Kind.raw

def functionalAt (g : C F) : Form F :=
  (lineAt (up g) .here).forallFreeTop Kind.raw

theorem rFork (ρ : VariableRenaming F G) (g : C F) (x y z : Idx F) :
    (fork g x y z).renameFree ρ = fork (ρ g) (ρ x) (ρ y) (ρ z) :=
  congrArg₂ Formula.imp rfl (congrArg₂ Formula.imp rfl (rEp ρ y z))

theorem rTailAt (ρ : VariableRenaming F G) (g : C F) (x y : Idx F) :
    (tailAt g x y).renameFree ρ = tailAt (ρ g) (ρ x) (ρ y) := by
  rw [tailAt,rename_forall,rFork]; rfl

theorem rLineAt (ρ : VariableRenaming F G) (g : C F) (x : Idx F) :
    (lineAt g x).renameFree ρ = lineAt (ρ g) (ρ x) := by
  rw [lineAt,rename_forall,rTailAt]; rfl

theorem rFunctional (ρ : VariableRenaming F G) (g : C F) :
    (functionalAt g).renameFree ρ = functionalAt (ρ g) := by
  rw [functionalAt,rename_forall,rLineAt]; rfl

theorem forkRank (g : C F) (x y z : Idx F) : formulaRank (fork g x y z) ≤ 24 := by
  have a := epRank y z
  have e (u : Idx F) : formulaRank (ScopeCalculus.edge (.fvar g) (nm x) (nm u)) = 0 := rfl
  simp only [fork,formulaRank,e]
  omega

theorem functionalRank (g : C F) : formulaRank (functionalAt g) ≤ 30 := by
  simp only [functionalAt,lineAt,tailAt,formulaRank_all]
  exact Nat.add_le_add_right (forkRank ..) 6

theorem atSource (h : Deduction Γ (functionalAt g) K d) (x y z : Idx F) :
    Deduction Γ ((ScopeCalculus.edge (.fvar g) (nm x) (nm y)).imp
      ((ScopeCalculus.edge (.fvar g) (nm x) (nm z)).imp (ep y z))) K (d+10) := by
  have a : Deduction Γ (lineAt g x) K (d+1) := by
    unfold functionalAt at h
    have i := h.allE (nm x)
    rw [atRaw,rLineAt] at i
    apply i.enlarge _ le_rfl
    simp only [lineAt,tailAt,formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (forkRank ..) 7).trans (by decide))
  have b : Deduction Γ (tailAt g x y) K (d+2) := by
    unfold lineAt at a
    have i := a.allE (nm y)
    rw [atRaw,rTailAt] at i
    apply i.enlarge _ le_rfl
    simp only [tailAt,formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (forkRank ..) 5).trans (by decide))
  unfold tailAt at b
  have i := b.allE (nm z)
  rw [atRaw,rFork] at i
  apply i.enlarge _ (by omega)
  exact max_le le_rfl ((Nat.add_le_add_right (forkRank ..) 3).trans (by decide))

private theorem forkAt (h : Deduction Γ (Edge.scheme g) 5961 115)
    (f : F.length ≤ 100) (s : Γ.length ≤ 100) (p : Merge.pairs Γ 149)
    (x y z : Idx F) : Deduction Γ (fork g x y z) 16000 14010 := by
  let a := ScopeCalculus.edge (.fvar g) (nm x) (nm y)
  let b := ScopeCalculus.edge (.fvar g) (nm x) (nm z)
  let Δ := b :: a :: Γ
  have m : Deduction Δ a 0 0 := .hyp (.there .here)
  have n : Deduction Δ b 0 0 := .hyp .here
  have e := ((((Edge.atEdges h x y x z).weaken a).weaken b).mp m).mp n
  have r := ((Diagonal.reflexive x f s p).weaken a).weaken b
  have t := (fwd e).mp r
  apply t.intro.intro.enlarge _ (by decide)
  have u := epRank x x
  have v := epRank y z
  have l : formulaRank a = 0 := rfl
  have q : formulaRank b = 0 := rfl
  simp only [formulaRank,l,q,max_le_iff]
  repeat' apply And.intro
  all_goals omega

theorem edgeOpened : Deduction opened (Edge.scheme (up classKey)) 5961 112 :=
  (Edge.lift ((Edge.lift Edge.start .raw).weaken Local.GraphDomain.packet) .raw).weaken _

private theorem universal (h : Deduction Γ (Edge.scheme g) 5961 112)
    (f : F.length ≤ 97) (s : Γ.length ≤ 100) (p : Merge.pairs Γ 146) :
    Deduction Γ (functionalAt g) K 20000 := by
  have v := Edge.lift (Edge.lift (Edge.lift h .raw) .raw) .raw
  have w := Merge.liftPairs .raw (Merge.liftPairs .raw (Merge.liftPairs .raw p))
  have t := forkAt v (by simp only [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_map]; exact s) w (up (up .here)) (up .here) .here
  apply t.allI.allI.allI.enlarge _ (by decide)
  simp only [formulaRank_all]
  refine max_le (max_le (max_le (by decide) ?_) ?_) ?_
  · exact (Nat.add_le_add_right (forkRank ..) 2).trans (by decide)
  · exact (Nat.add_le_add_right (forkRank ..) 4).trans (by decide)
  · exact (Nat.add_le_add_right (forkRank ..) 6).trans (by decide)

theorem functionalOpened : Deduction opened (functionalAt (up classKey)) K 20000 :=
  universal edgeOpened (by decide +kernel) (by decide +kernel)
    ((setupInputs.push .raw (roster classKey .here)).pairs.enlarge le_rfl (by decide))

end Q5Bounds.Frontend.SetProof.GraphCollect
end

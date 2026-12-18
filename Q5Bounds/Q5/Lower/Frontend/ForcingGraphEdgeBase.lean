import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectOpen
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralMoveChoice

/-! # Specializing equality on actual graph edges

The fifth essential test has four interleaved raw arguments.
The class parameter remains the original key through every scope change. -/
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

namespace Edge
def row (g : C F) (x u y v : Idx F) : Form F :=
  (ScopeCalculus.edge (.fvar g) (nm x) (nm u)).imp
    ((ScopeCalculus.edge (.fvar g) (nm y) (nm v)).imp
      ((ep x y).iff (ep u v)))

def one (g : C F) (u y v : Idx F) : Form F :=
  (row (up g) .here (up u) (up y) (up v)).forallFreeTop Kind.raw

def two (g : C F) (y v : Idx F) : Form F :=
  (one (up g) .here (up y) (up v)).forallFreeTop Kind.raw

def three (g : C F) (v : Idx F) : Form F :=
  (two (up g) .here (up v)).forallFreeTop Kind.raw

def scheme (g : C F) : Form F :=
  (three (up g) .here).forallFreeTop Kind.raw

theorem rRow (ρ : VariableRenaming F G) (g : C F) (x u y v : Idx F) :
    (row g x u y v).renameFree ρ = row (ρ g) (ρ x) (ρ u) (ρ y) (ρ v) :=
  congrArg₂ Formula.imp rfl (congrArg₂ Formula.imp rfl
    (congrArg₂ Formula.iff (rEp ρ x y) (rEp ρ u v)))

theorem rOne (ρ : VariableRenaming F G) (g : C F) (u y v : Idx F) :
    (one g u y v).renameFree ρ = one (ρ g) (ρ u) (ρ y) (ρ v) := by
  rw [one,rename_forall,rRow]; rfl

theorem rTwo (ρ : VariableRenaming F G) (g : C F) (y v : Idx F) :
    (two g y v).renameFree ρ = two (ρ g) (ρ y) (ρ v) := by
  rw [two,rename_forall,rOne]; rfl

theorem rThree (ρ : VariableRenaming F G) (g : C F) (v : Idx F) :
    (three g v).renameFree ρ = three (ρ g) (ρ v) := by
  rw [three,rename_forall,rTwo]; rfl

theorem rScheme (ρ : VariableRenaming F G) (g : C F) :
    (scheme g).renameFree ρ = scheme (ρ g) := by
  rw [scheme,rename_forall,rThree]; rfl

theorem rowRank (g : C F) (x u y v : Idx F) :
    formulaRank (row g x u y v) ≤ 24 := by
  have a := epRank x y
  have b := epRank u v
  have e (x y : Idx F) : formulaRank (ScopeCalculus.edge (.fvar g) (nm x) (nm y)) = 0 := rfl
  simp only [row,formulaRank,e]
  omega

open GraphSetup (names)
private abbrev eqPattern : Form Two := nameEquality (.fvar .here) (.fvar (.there .here))
private abbrev g₀ : C names := .here
abbrev original : C inputScope := .there .here

private theorem sourceEq :
    inst eqPattern (GraphKit.source Two) =
      ep (F:=.raw :: .raw :: .raw :: .raw :: names) .here (.there (.there .here)) := by
  rw [eqPattern,subst_nameEquality]
  exact Move.eqAt ..

private theorem targetEq :
    inst eqPattern (GraphKit.target Two) =
      ep (F:=.raw :: .raw :: .raw :: .raw :: names) (.there .here)
        (.there (.there (.there .here))) := by
  rw [eqPattern,subst_nameEquality]
  exact Move.eqAt ..

private theorem shape : (moves eqPattern).statement = scheme g₀ := by
  unfold scheme three two one row
  rw [← sourceEq,← targetEq]
  rfl

theorem start : Deduction context (scheme original) 5961 108 := by
  have t : moves eqPattern ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have h := Source.Forcing.Realize.Critical.test t
  rw [shape,Compose.weaken,rScheme] at h
  exact h

theorem lift (h : Deduction Γ (scheme g) 5961 d) (s : Kind) :
    Deduction (liftHyps s Γ) (scheme (.there g)) 5961 (d+1) := by
  have j := h.lift s
  rw [Compose.weaken,rScheme] at j
  exact j

theorem atEdges (h : Deduction Γ (scheme g) 5961 d) (x u y v : Idx F) :
    Deduction Γ (row g x u y v) 5961 (d+4) := by
  have a : Deduction Γ (three g v) 5961 (d+1) := by
    unfold scheme at h
    have i := h.allE (nm v)
    rw [atRaw,rThree] at i
    apply i.enlarge _ le_rfl
    simp only [three,two,one,formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (rowRank ..) 9).trans (by decide))
  have b : Deduction Γ (two g y v) 5961 (d+2) := by
    unfold three at a
    have i := a.allE (nm y)
    rw [atRaw,rTwo] at i
    apply i.enlarge _ le_rfl
    simp only [two,one,formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (rowRank ..) 7).trans (by decide))
  have c : Deduction Γ (one g u y v) 5961 (d+3) := by
    unfold two at b
    have i := b.allE (nm u)
    rw [atRaw,rOne] at i
    apply i.enlarge _ le_rfl
    simp only [one,formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (rowRank ..) 5).trans (by decide))
  unfold one at c
  have i := c.allE (nm x)
  rw [atRaw,rRow] at i
  apply i.enlarge _ le_rfl
  exact max_le le_rfl ((Nat.add_le_add_right (rowRank ..) 3).trans (by decide))

end Edge
end Q5Bounds.Frontend.SetProof.GraphCollect
end

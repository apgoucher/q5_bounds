import Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
import Q5Bounds.Q5.Lower.Frontend.CodeQuotient
import Q5Bounds.Q5.Lower.Frontend.ClassCost

/-! # Bisimulation certificates for classes of ordered pair codes -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

namespace Graph

abbrev C (F : Ctx) := Variable F Kind.cls
abbrev up {s : Kind} (x : Variable F s) : Variable (.raw :: F) s := .there x

def coded (c : C F) (x y : R F) : Form (.raw :: F) :=
  (coord (nm (up x)) (nm (up y)) top).conj (belongs top (.fvar (up c)))

def edge (c : C F) (x y : R F) : Form F := (coded c x y).existsFreeTop Kind.raw

def rightMatch (c : C F) (u y : R F) : Form F :=
  ((lit .here (up y)).conj (edge (up c) (up u) .here)).existsFreeTop Kind.raw

def leftMatch (c : C F) (x u : R F) : Form F :=
  ((lit .here (up x)).conj (edge (up c) .here (up u))).existsFreeTop Kind.raw

def forth (c : C F) (x y : R F) : Form F :=
  ((lit .here (up x)).imp (rightMatch (up c) .here (up y))).forallFreeTop Kind.raw

def back (c : C F) (x y : R F) : Form F :=
  ((lit .here (up y)).imp (leftMatch (up c) (up x) .here)).forallFreeTop Kind.raw

def step (c : C F) (x y : R F) : Form F :=
  (edge c x y).imp ((forth c x y).conj (back c x y))

def sound (c : C F) : Form F :=
  ((step (up (up c)) (up .here) .here).forallFreeTop Kind.raw).forallFreeTop Kind.raw

def packet (c : C F) (x y : R F) := (sound c).conj (edge c x y)

theorem litRank (x y : R F) : formulaRank (lit x y) = 0 := rfl

theorem codedRank (c : C F) (x y : R F) : formulaRank (coded c x y) = 8 := by
  rw [coded,formulaRank,rank_coord,rank_belongs]
  rfl

theorem edgeRank (c : C F) (x y : R F) : formulaRank (edge c x y) = 8 := by
  rw [edge,formulaRank_ex,codedRank]
  rfl

theorem forthRank (c : C F) (x y : R F) : formulaRank (forth c x y) = 12 := by
  simp only [forth,rightMatch,formulaRank_all,formulaRank_ex,formulaRank,edgeRank,litRank]
  rfl

theorem backRank (c : C F) (x y : R F) : formulaRank (back c x y) = 12 := by
  simp only [back,leftMatch,formulaRank_all,formulaRank_ex,formulaRank,edgeRank,litRank]
  rfl

theorem stepRank (c : C F) (x y : R F) : formulaRank (step c x y) = 14 := by
  simp only [step,formulaRank,edgeRank,forthRank,backRank]
  rfl

theorem soundRank (c : C F) : formulaRank (sound c) = 18 := by
  simp only [sound,formulaRank_all,stepRank]

theorem packetRank (c : C F) (x y : R F) : formulaRank (packet c x y) = 18 := by
  simp only [packet,formulaRank,soundRank,edgeRank]
  rfl

open private LaverWA0.RawBisimulation.soundCode LaverWA0.RawBisimulation.forward
  LaverWA0.RawBisimulation.backward LaverWA0.RawBisimulation.rawMem
  LaverWA0.RawRelationCodes.place from Q5Bounds.Compiler.Bisimulation

private theorem coordMapEq {B : Ctx}
    {ρ τ : VariableSubstitution language [.raw,.raw,.raw] B F}
    {σ κ : VariableSubstitution language [] B F}
    (hx : ρ .here = τ .here) (hy : ρ (.there .here) = τ (.there .here))
    (hz : ρ (.there (.there .here)) = τ (.there (.there .here))) :
    RawRelationCodes.coordinates.substituteMapped ρ σ =
      RawRelationCodes.coordinates.substituteMapped τ κ := by
  congr 1
  · funext s i
    cases i with
    | here => exact hx
    | there j =>
      cases j with
      | here => exact hy
      | there k => cases k with | here => exact hz | there l => cases l
  · funext s i
    cases i

set_option maxHeartbeats 650000 in
theorem epOpen (x y : R F) : ep x y =
    (packet .here (.there x) (.there y)).existsFreeTop Kind.cls := by
  simp only [ep, RawBisimulation.equalityPattern, LaverWA0.RawBisimulation.soundCode,
    LaverWA0.RawBisimulation.forward,LaverWA0.RawBisimulation.backward,
    LaverWA0.RawBisimulation.rawMem,
    RawBisimulation.incidence,RawEventualHeredity.relation,RawRelationCodes.classPairs,
    LaverWA0.RawRelationCodes.place,packet,sound,step,forth,back,leftMatch,rightMatch,lit,member,edge,
    coded,coord,belongs,Formula.existsFreeTop,Formula.forallFreeTop,Formula.abstractFreeTop,
    Formula.substitute,Substitution.abstractFreeTop,Formula.substituteMapped,
    Formula.substituteMapped_comp]
  repeat' first
    | apply coordMapEq <;> rfl
    | apply congrArg₂ Formula.conj
    | apply congrArg₂ Formula.imp
    | apply congrArg (Formula.existsE (σ:=language) Kind.raw)
    | apply congrArg (Formula.existsE (σ:=language) Kind.cls)
    | apply congrArg (Formula.forallE (σ:=language) Kind.raw)
    | rfl

/-- Use a class of codes as a certificate for the equality pattern. -/
theorem byClass {x y : R F} (P : Form (.raw :: F))
    (small : F.length ≤ 100) (short : Γ.length ≤ 100) (cheap : formulaRank P ≤ 1000)
    (h : Deduction (classLaw P :: liftHyps .cls Γ)
      (packet .here (.there x) (.there y)) 16000 d) :
    Deduction Γ (ep x y) 16000 (max 300 (d+4) + 1) := by
  obtain ⟨a,r,t⟩ := h
  have u : Deduction (classLaw P :: liftHyps .cls Γ) ((ep x y).weakenFree Kind.cls)
      16000 (d+1) := by
    rw [epOpen]
    refine ⟨a.exIHere,?_,?_⟩
    · rw [rank_exIHere,packetRank]
      exact max_le r (by decide)
    · rw [height_exIHere]
      exact Nat.succ_le_succ t
  obtain ⟨b,br,bt⟩ := u
  refine ⟨classCase P b,?_,?_⟩
  · refine (rank_classCase b).trans ?_
    have := epRank x y
    omega
  · rw [height_classCase]
    omega

end Graph
end Q5Bounds.Frontend.CodeInduction.Quot
end

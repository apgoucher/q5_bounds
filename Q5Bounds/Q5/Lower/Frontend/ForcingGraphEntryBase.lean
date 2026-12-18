import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntrySet

/-! # Entry and its two raw representatives -/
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

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open RawCollect (guardRank)
open private ForcedFinish.Link.Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic

def J (b x y : Idx F) : Form F := ambient (entry 0 1 2) (three (nm b) (nm x) (nm y))
def cell (b x y p : Idx F) : Form F := both (orderedAt x y p) (mem p b)
def raw (g : C F) (a x y u v : Idx F) : Form F :=
  (lit u a).conj ((ScopeCalculus.edge (.fvar g) (nm u) (nm v)).conj
    ((guard (nm v)).conj ((ep x u).conj (ep y v))))
def target (g : C F) (a x y u : Idx F) : Form F :=
  (raw (up g) (up a) (up x) (up y) (up u) .here).existsFreeTop Kind.raw
def stored (g : C F) (a x y : Idx F) : Form F :=
  (target (up g) (up a) (up x) (up y) .here).existsFreeTop Kind.raw

theorem readJ (b x y : Idx F) :
    J b x y = quantified (cell (up b) (up x) (up y) .here) := by
  let ρ := three (nm b) (nm x) (nm y)
  let τ : Fin 4 → Raw (.raw :: F) := Fin.cases top (fun i => (ρ i).weakenFree Kind.raw)
  have e : ordered (2 : Fin 4) 3 0 = SetArithmetic.rename (three 2 3 0) (ordered 0 1 2) :=
    (Order.renameOrdered (three (2 : Fin 4) 3 0) 0 1 2).symm
  change quantified (both (ambient (ordered 2 3 0) τ) (mem .here (up b))) = _
  rw [e,Local.ambientRename]
  apply congrArg quantified
  refine congrArg₂ both ?_ rfl
  exact congrArg (ambient (ordered 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem rJ (ρ : VariableRenaming F G) (b x y : Idx F) :
    (J b x y).renameFree ρ = J (ρ b) (ρ x) (ρ y) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (J b x y)).symm ?_
  change inst (ambient (entry 0 1 2) (three (nm b) (nm x) (nm y)))
    (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient (entry 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem rRaw (ρ : VariableRenaming F G) (g : C F) (a x y u v : Idx F) :
    (raw g a x y u v).renameFree ρ = raw (ρ g) (ρ a) (ρ x) (ρ y) (ρ u) (ρ v) :=
  congrArg₂ Formula.conj rfl (congrArg₂ Formula.conj rfl (congrArg₂ Formula.conj rfl
    (congrArg₂ Formula.conj (rEp ρ x u) (rEp ρ y v))))

theorem rTarget (ρ : VariableRenaming F G) (g : C F) (a x y u : Idx F) :
    (target g a x y u).renameFree ρ = target (ρ g) (ρ a) (ρ x) (ρ y) (ρ u) := by
  rw [target,Q5Bounds.Frontend.Sets.rename_exists,rRaw]; rfl

theorem rStored (ρ : VariableRenaming F G) (g : C F) (a x y : Idx F) :
    (stored g a x y).renameFree ρ = stored (ρ g) (ρ a) (ρ x) (ρ y) := by
  rw [stored,Q5Bounds.Frontend.Sets.rename_exists,rTarget]; rfl

theorem rankJ (b x y : Idx F) : formulaRank (J b x y) ≤ 150 :=
  (ambientCost _ _).trans (by decide)
theorem rankCell (b x y p : Idx F) : formulaRank (cell b x y p) ≤ 160 := by
  have i := orderedRank x y p
  have j := memRank p b
  simp only [cell,both,formulaRank]; omega

theorem rankRaw (g : C F) (a x y u v : Idx F) : formulaRank (raw g a x y u v) ≤ 18 := by
  have i := epRank x u
  have j := epRank y v
  have h : formulaRank (ScopeCalculus.edge (.fvar g) (nm u) (nm v)) = 0 := rfl
  simp only [raw,formulaRank,h,litRank,guardRank]; omega
theorem rankTarget (g : C F) (a x y u : Idx F) : formulaRank (target g a x y u) ≤ 18 := by
  rw [target,formulaRank_ex]; exact max_le (by decide) (rankRaw ..)
theorem rankStored (g : C F) (a x y : Idx F) : formulaRank (stored g a x y) ≤ 18 := by
  rw [stored,formulaRank_ex]; exact max_le (by decide) (rankTarget ..)

theorem choose (P : Form (.raw :: F)) (t : Idx F) (rp : formulaRank P ≤ 256)
    (m : D Γ (P.instantiateFreeTop (nm t)) d) : D Γ (P.existsFreeTop Kind.raw) (d+1) := by
  obtain ⟨z,zr,zh⟩ := m
  refine ⟨.exI P (nm t) z,?_,?_⟩
  · erw [rank_exI]
    exact max_le zr ((Nat.add_le_add_right (max_le (by decide) rp) 2).trans (by decide))
  · erw [height_exI]; omega

theorem pack (h : D Γ (raw g a x y u v) d) : D Γ (stored g a x y) (d+2) := by
  refine choose (target (up g) (up a) (up x) (up y) .here) u ((rankTarget ..).trans (by decide)) ?_
  rw [atRaw,rTarget]
  change D Γ (target g a x y u) (d+1)
  refine choose (raw (up g) (up a) (up x) (up y) (up u) .here) v ((rankRaw ..).trans (by decide)) ?_
  rw [atRaw,rRaw]
  exact h

theorem extract (h : D Γ (cell b x y p) d) :
    D Γ (orderedAt x y p) (d+8) ∧ D Γ (mem p b) (d+8) :=
  ForcedFinish.Link.Convert.get ((Nat.add_le_add_right (rankCell b x y p) _).trans (by decide)) h

theorem reverseEq (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hx : H Γ x d) (hy : H Γ y d) (h : D Γ (ep x y) d) : D Γ (ep y x) (d+5) := by
  have i := giveEq (sixSupply l ed hx hy hx hx hx hx) 0 1 h
  have s := (((env 6).push (.eq 0 1)).symm (Force.get (d:=0) (.head _))).transport le_rfl i
  rw [readEq] at s
  exact s

theorem chainEq (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hx : H Γ x d) (hy : H Γ y d) (hz : H Γ z d)
    (h : D Γ (ep x y) d) (i : D Γ (ep y z) d) : D Γ (ep x z) (d+8) := by
  have j := giveEq (giveEq (sixSupply l ed hx hy hz hx hx hx) 0 1 h) 1 2 i
  have a := ((env 6).push (.eq 0 1)).push (.eq 1 2)
  have s := (a.trans (Force.get (d:=0) (.tail _ (.head _))) (Force.get (d:=0) (.head _))).transport le_rfl j
  rw [readEq] at s
  exact s

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end

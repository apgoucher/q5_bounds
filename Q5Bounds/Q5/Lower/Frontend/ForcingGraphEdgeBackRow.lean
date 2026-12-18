import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntryBase
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdge

/-! # Inserting a collected ordered pair into the ambient graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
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
open RawAccessibleNames (guard)
open Force (K)
open ForcedFinish.Link (quantified both)
open Graph (litRank)
open RawCollect (guardRank)
open GraphKit (Two standard moves)
open Uniform (inputScope)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {e : Nat} {x y z t a b u v w p : Idx F} {g : C F}

private theorem literalSelf (m : D Γ (lit p b) d) (r : D Γ (ep p p) d) :
    D Γ (mem p b) (d+3) := by
  rw [memOpen]
  refine choose _ p ((pickRank ..).trans (by decide)) ?_
  rw [atRaw,Compose.rConj,rEp]
  apply (m.andI r).enlarge _ (by omega)
  have a := epRank p p
  simp only [formulaRank,litRank,K]
  omega

private theorem mapCell (ρ : VariableRenaming F G) (b x y p : Idx F) :
    (cell b x y p).renameFree ρ = cell (ρ b) (ρ x) (ρ y) (ρ p) := by
  have h : (mem p b).renameFree ρ = mem (ρ p) (ρ b) := by
    refine Eq.trans (Formula.substituteMapped_of_renaming ρ (mem p b)).symm ?_
    exact subst_quotientMember (nm p) (nm b) (VariableSubstitution.of_renaming ρ)
  exact congrArg₂ both (rOrderedAt ρ x y p) h

theorem insertCell (hp : H Γ p d) (m : D Γ (cell b x y p) d) :
    D Γ (J b x y) (d+6) := by
  rw [readJ]
  let body := cell (up b) (up x) (up y) .here
  let no : Form F := ((guard top).imp (body.imp .falsum)).forallFreeTop Kind.raw
  have u : D (no :: Γ) no 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have v : D (no :: Γ) ((guard (nm p)).imp ((cell b x y p).imp .falsum)) 1 := by
    unfold no at u
    have h := u.allE (nm p)
    rw [atRaw,rImp,rImp,mapCell] at h
    apply h.enlarge _ le_rfl
    have i := rankCell (up b) (up x) (up y) .here
    simp only [body,formulaRank,guardRank,K]
    omega
  apply ((v.mp (hp.weaken no)).mp (m.weaken no)).intro.enlarge _ (by omega)
  have h := rankCell (up b) (up x) (up y) .here
  simp only [no,body,formulaRank_all,formulaRank,guardRank,K]
  omega

theorem fromLiteral (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hp : H Γ p d) (m : D Γ (lit p b) d) (o : D Γ (orderedAt x y p) d) :
    D Γ (J b x y) (d+16) := by
  have i := literalSelf (m.enlarge le_rfl (show d ≤ d+2 by omega)) (reflexive l ed hp)
  have j := RawSeparate.bothI ((orderedRank ..).trans (by decide))
    ((memRank ..).trans (by decide)) (o.enlarge le_rfl (show d ≤ d+2+3 by omega)) i
  exact (insertCell (hp.enlarge le_rfl (by omega)) j).enlarge le_rfl (by omega)

theorem splitBoth {P Q : Form F} (h : D Γ (P.conj Q) d)
    (r : formulaRank (P.conj Q) ≤ 256) :
    D Γ P (d+1) ∧ D Γ Q (d+1) := by
  rw [formulaRank] at r
  constructor
  · apply h.left.enlarge _ le_rfl
    simp only [formulaRank,K]; omega
  · apply h.right.enlarge _ le_rfl
    simp only [formulaRank,K]; omega

private theorem rowParts (h : D Γ (rowAt g u w p) 30000) :
    D Γ (ScopeCalculus.edge (.fvar g) (nm u) (nm w)) 30100 ∧ H Γ w 30100 ∧
    H Γ p 30100 ∧ D Γ (orderedAt u w p) 30100 := by
  have i := orderedRank u w p
  obtain ⟨r,t⟩ := splitBoth h ((rowRank ..).trans (by decide))
  obtain ⟨s,v⟩ := splitBoth t (by simp only [formulaRank,guardRank]; omega)
  obtain ⟨a,b⟩ := splitBoth v (by simp only [formulaRank,guardRank]; omega)
  exact ⟨r.enlarge le_rfl (by decide),s.enlarge le_rfl (by decide),
    a.enlarge le_rfl (by decide),b.enlarge le_rfl (by decide)⟩

private theorem rawParts (h : D Γ (raw g a x y u v) 30000) :
    D Γ (ScopeCalculus.edge (.fvar g) (nm u) (nm v)) 30100 ∧ H Γ v 30100 ∧
    D Γ (ep x u) 30100 ∧ D Γ (ep y v) 30100 := by
  have i := epRank x u
  have j := epRank y v
  have k : formulaRank (ScopeCalculus.edge (.fvar g) (nm u) (nm v)) = 0 := rfl
  have t := (splitBoth h ((rankRaw ..).trans (by decide))).2
  obtain ⟨r,s⟩ := splitBoth t (by simp only [formulaRank,k,guardRank]; omega)
  obtain ⟨d,z⟩ := splitBoth s (by simp only [formulaRank,guardRank]; omega)
  obtain ⟨e,f⟩ := splitBoth z (by simp only [formulaRank]; omega)
  exact ⟨r.enlarge le_rfl (by decide),d.enlarge le_rfl (by decide),
    e.enlarge le_rfl (by decide),f.enlarge le_rfl (by decide)⟩

private theorem grow {P : Form F} (i : D Γ P d) (h : d ≤ k := by decide) :
    D Γ P k := i.enlarge le_rfl h

theorem backRow (l : RawSeparate.Laws Γ e) (ed : e ≤ 30000)
    (f : D Γ (functionalAt g) 30000)
    (hx : H Γ x 30000) (hy : H Γ y 30000) (hu : H Γ u 30000)
    (h : D Γ (raw g a x y u v) 30000) (m : D Γ (lit p b) 30000)
    (r : D Γ (rowAt g u w p) 30000) : D Γ (J b x y) 32000 := by
  obtain ⟨j,hv,exu,eyv⟩ := rawParts h
  obtain ⟨i,hw,hp,o⟩ := rowParts r
  have evw := ((atSource f u v w).mp j).mp i
  have eyw := chainEq (d:=30200) l (by omega) (grow hy) (grow hv) (grow hw)
    (grow eyv) (grow evw)
  have eux := reverseEq (d:=30300) l (by omega) (grow hx) (grow hu) (grow exu)
  have ewy := reverseEq (d:=30300) l (by omega) (grow hy) (grow hw) (grow eyw)
  have epp := reflexive (d:=30300) l (by omega) (grow hp)
  have ord := replaceOrd (d:=30400) l (by omega) (grow hu) (grow hw) (grow hp)
    (grow hx) (grow hy) (grow hp) (grow eux) (grow ewy) (grow epp) (grow o)
  exact grow (fromLiteral (d:=31000) l (by omega) (grow hp) (grow m) (grow ord))

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end

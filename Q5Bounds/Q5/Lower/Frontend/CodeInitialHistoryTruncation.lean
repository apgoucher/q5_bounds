import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryUnique

/-! # Truncation at arbitrary forced coordinates

An observed link in a proposed history is transported to a checked
index. Apply the checked row law under that link as a hypothesis,
then substitute the original index back into the resulting link. -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Foundation (carryMem)
open Order.Compose (Hit Goal done small)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

namespace Coordinates

open private Short.rawLinkSlots from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private reindexLink from Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryAgreement

def RowCover (Γ : List (HF.Formula n)) (w : Site n) (p a s T : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r b j x, Pf Δ (Force.valid (w.map f) r) 512 →
      Pf Δ (edge (w.map f) r (f p)) (2^240) →
      Pf Δ (.mem b (f a)) 24 → Pf Δ (checkAt j b) 24 →
      Pf Δ (Link (w.map f) r (f s) j x) 0 →
      Pf Δ (Link (w.map f) r (f T) j x) (2^249)

theorem RowCover.map (cover : RowCover Γ w p a s T) (k : Force.extend f Γ Δ) :
    RowCover Δ (w.map f) (f p) (f a) (f s) (f T) := fun l => cover (comp k l)

private theorem asMember {ρ : Fin 4 → Fin n}
    (h : Pf Γ (tr q w.carrier w.order ρ (.mem 0 3)) 0) :
    Pf Γ (memAt w q (ρ 0) (ρ 3)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem atIndex (cover : RowCover Γ w p a s T)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^240))
    (ba : Pf Γ (.mem b a) 24) (cj : Pf Γ (checkAt j b) 24)
    (hit : Pf Γ (Link w r s j x) (2^248)) :
    Pf Γ (Link w r T j x) (2^249+4) := by
  let P := Link w r s j x
  have k := Force.addContext Γ P
  have h : Pf (P :: Γ) (Link w r T j x) (2^249) :=
    cover k r b j x (Order.extra P vr) (Order.extra P rp) (Order.extra P ba)
      (Order.extra P cj) (get List.mem_cons_self)
  apply (hit.cut h).enlarge _ (by decide)
  have a := linkSize w r s j x
  have t := linkSize w r T j x
  simp only [price,depth,Force.K]
  omega

private theorem transport (C : Short.Rules Γ w) (vr : Pf Γ (Force.valid w r) 512)
    (same : Pf Γ (eqAt w r y j) 512) (hit : Pf Γ (Link w r T j x) (2^249+4)) :
    Pf Γ (Link w r T y x) (2^249+10) := by
  have self (a : Fin n) : Pf Γ (eqAt w r a a) (2^245) :=
    pad (ap (C.A.here.refl r a) vr) (by decide)
  have h : EqualAt Γ w r (three T j x) (three T y x) (2^245) :=
    ⟨Fin.cases (self T) (Fin.cases (pad (C.A.symmetry vr same) (by decide)) (fun _ => self x)),
     Fin.cases (self T) (Fin.cases (pad same (by decide)) (fun _ => self x))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (h.transfer C.A vr (by decide) sm) hit) (by omega)

private def row : HF.Formula 4 := andF (ordered 2 3 0) (.mem 0 1)

private theorem atMember (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt i a) 512) (cover : RowCover Γ w p a s T)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^238+6))
    (mem : Pf Γ (memAt w q y i) (2^245)) (hit : Pf Γ (Link w q s y x) 0) :
    Pf Γ (Link w q T y x) (2^249+500) := by
  refine pad (regularEx (P:=row) (σ:=three T y x) (d:=2^249+10) (e:=2^249+400)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f k u vu uq take
  have D := C.map k
  have vq' := carryValid k vq
  have old := lower D.A vq' vu uq (carryMem k mem)
  refine pad (Normal.readMember (e:=2^249+40) D.E D.O vu (carryCheck k ci) old ?_) (by decide)
  intro m₁ Ξ g l r b j vr ru ba cj same
  have all := comp k l
  have E := C.map all
  have vq₁ := carryValid all vq
  have vu₁ := carryValid l vu
  have uq' := carryEdge l uq
  have rq := chainJoin E.O vq₁ vu₁ vr ru uq'
  have rp := chainJoin E.O (carryValid all vp) vq₁ vr rq (carryEdge all qp)
  have first := reindexLink E vq₁ vr (pad rq (by decide))
    (pad (Short.carryLink all hit) (by decide)) same
  have checked := atIndex (cover.map all) vr (pad rp (by decide)) ba cj first
  have final := transport E vr same checked
  refine pad (take l r vr (pad ru (by decide)) ?_) (by decide)
  rw [SetArithmetic.three_map]
  exact final

theorem agreesAt (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt i a) 512) (cover : RowCover Γ w p a s T) :
    Pf Γ (tr p w.carrier w.order (three T s i) agrees) (2^249+2^245) := by
  refine pad (d:=2^249+500+10+4+10+4) ?_ (by decide)
  unfold agrees
  apply introEvery (by decide +kernel)
  intro n₁ Γ₁ f₁ k₁ y
  apply introAt _ (by decide +kernel)
  intro n₂ Γ₂ f₂ k₂ u vu up mem
  apply introEvery (by decide +kernel)
  intro n₃ Γ₃ f₃ k₃ x
  apply introAt _ (by decide +kernel)
  intro n₄ Γ₄ f₄ k₄ q vq qu hit
  have k := comp k₁ k₂
  have l := comp k₃ k₄
  have all := comp k l
  have D := C.map all
  have vu₁ : Pf Γ₄ (Force.valid (w.map ((f₄ ∘ f₃) ∘ f₂ ∘ f₁)) ((f₄ ∘ f₃) u)) 512 :=
    pad (carry l vu) (by decide)
  have vq₁ : Pf Γ₄ (Force.valid (w.map ((f₄ ∘ f₃) ∘ f₂ ∘ f₁)) q) 512 := pad vq (by decide)
  have vp₁ := carryValid all vp
  have qp := chainJoin D.O vp₁ vu₁ vq₁ qu (carry l up)
  let ρ : Fin 4 → Fin n₁ := Fin.cases y (f₁ ∘ three T s i)
  have old := asMember (w:=w.map (f₂ ∘ f₁)) (q:=u) (ρ:=f₂ ∘ ρ) mem
  have old' := carryMem l old
  have now := lower D.A vu₁ vq₁ qu old'
  rw [Short.rawLinkSlots] at hit ⊢
  exact atMember (y:=f₄ (f₃ (f₂ y))) (x:=f₄ x) D vp₁ (carryCheck all ci)
    (cover.map all) vq₁ qp (pad now (by decide)) hit

end Coordinates
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryExtensional

/-! # Transfer of coordinate agreement to arbitrary names

A name forced into the checked domain can be identified, after
refining the condition, with a check. The index in both entries
can then be replaced using substitution. -/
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
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

/-- At a checked index a comparison can use the corresponding ground ordinal. -/
def AtChecks (Γ : List (HF.Formula n)) (w : Site n) (p a s t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ b i r x y, Pf Δ (.mem b (f a)) 24 → Pf Δ (checkAt i b) 24 →
      Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^243) →
      Pf Δ (Link (w.map f) r (f s) i x) (2^248) →
      Pf Δ (Link (w.map f) r (f t) i y) (2^248) →
      Pf Δ (eqAt (w.map f) r x y) (2^248+2^246+2^237)

theorem AtChecks.map (h : AtChecks Γ w p a s t) (k : Force.extend f Γ Δ) :
    AtChecks Δ (w.map f) (f p) (f a) (f s) (f t) := fun j => h (comp k j)

theorem before (ih : Pf Γ (prior w p a s t b) 0)
    (o : Pf Γ (ordinalFormula a) 1024) (ba : Pf Γ (.mem b a) 0) :
    AtChecks Γ w p b s t := by
  intro m Δ f k c i r x y cb ci vr rp sx ty
  have h := carry k ih
  rw [priorMap] at h
  have l := (Hit.mk h (small (priorSize ..))).atSlot c
  rw [rename,statementMap] at l
  have z := l.ap cb
  have o' := carry k o
  rw [Order.Compose.renOrd] at o'
  have ca := Order.Compose.trans o' (carry k ba) cb
  exact pad (read z (pad ca (by decide)) (pad ci (by decide)) vr rp sx ty) (by decide)

theorem after (all : Hit Γ (.all (test w p a s t)) (2^248+2^246+2^236)) :
    AtChecks Γ w p a s t := by
  intro m Δ f k b i r x y ba ci vr rp sx ty
  have h := all.map k
  rw [universalMap] at h
  have g := h.atSlot b
  rw [test,statementMap] at g
  exact pad (read g (pad ba (by decide)) (pad ci (by decide)) vr rp sx ty) (by decide)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem reindexLink (C : Short.Rules Γ w) (vr : Pf Γ (Force.valid w r) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qr : Pf Γ (edge w q r) (2^239))
    (link : Pf Γ (Link w r s i x) (2^247)) (eq : Pf Γ (eqAt w q i j) 512) :
    Pf Γ (Link w q s j x) (2^248) := by
  have self (a : Fin n) : Pf Γ (eqAt w q a a) (2^245) :=
    pad (ap (C.A.here.refl q a) vq) (by decide)
  have h : EqualAt Γ w q (three s i x) (three s j x) (2^245) :=
    ⟨Fin.cases (self s) (Fin.cases (pad eq (by decide)) (fun _ => self x)),
      Fin.cases (self s) (Fin.cases (pad (C.A.symmetry vq eq) (by decide)) (fun _ => self x))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have up := Short.belowLink C.O vr vq qr link
  exact pad (ap (h.transfer C.A vq (by decide) sm) up) (by omega)

theorem atName (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^242+16))
    (ck : Pf Γ (checkAt j a) 512) (g : AtChecks Γ w p a s t)
    (mem : Pf Γ (memAt w r i j) (2^246))
    (left : Pf Γ (Link w r s i x) (2^247)) (right : Pf Γ (Link w r t i y) (2^247)) :
    Pf Γ (eqAt w r x y) (2^248+2^246+2^238) := by
  let d := 2^248+2^246+2^237
  refine pad (Decide.regular (σ:=two x y) (d:=d+230) C.A vr (.eq 0 1)
    (by decide) ?_) (by decide)
  intro m₁ Θ α e z vz zr no
  rw [SetArithmetic.two_map] at no
  have D := C.map e
  have vr' := carryValid e vr
  have mem' := carryMem e mem
  have low := lower D.A vr' vz zr mem'
  have check := carryCheck e ck
  refine pad (Normal.readMember (e:=d+10) D.E D.O vz check low ?_) (by unfold d; decide)
  intro m₂ Ξ β b w' c i' vw wz ca ci same
  have back := comp e b
  have R := C.map back
  have vr₁ := carryValid back vr
  have vz₁ := carryValid b vz
  have zr' := carryEdge b zr
  have wr := chainJoin R.O vr₁ vz₁ vw wz zr'
  have wp := chainJoin R.O (carryValid back vp) vr₁ vw wr (carryEdge back rp)
  have left' := Short.carryLink back left
  have right' := Short.carryLink back right
  have sw := reindexLink (i:=β (α i)) (j:=i') (x:=β (α x)) R vr₁ vw (pad wr (by decide)) left' same
  have tw := reindexLink (i:=β (α i)) (j:=i') (x:=β (α y)) R vr₁ vw (pad wr (by decide)) right' same
  have xy := g back c i' w' (β (α x)) (β (α y)) ca ci vw (pad wp (by decide)) sw tw
  have no' := Decide.carryNotEq (w:=w.map α) (p:=z) (x:=α x) (y:=α y) b no
  exact pad (Decide.denyEq (w:=w.map (β ∘ α)) (p:=β z) (x:=β (α x)) (y:=β (α y)) vw wz no' xy) (by unfold d; decide)

end Coordinates
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

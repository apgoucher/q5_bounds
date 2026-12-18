import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortIndex

/-! # A transition that is below every earlier value

The caller supplies one comparison on demand. Quantifying the
comparisons in forcing uses the two actual refinements from the index
and graph-entry implications. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short

private theorem rawLinkSlots {k : Nat} {σ : Fin k → Fin n} {C D : Fin n} (r x y : Fin k) :
    tr p C D σ (entry r x y) = tr p C D (three (σ r) (σ x) (σ y)) (entry 0 1 2) := by
  rw [show entry r x y = rename (three r x y) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]

theorem linkSlots {k : Nat} {σ : Fin k → Fin n} (r x y : Fin k) :
    tr p w.carrier w.order σ (entry r x y) = Link w p (σ r) (σ x) (σ y) := rawLinkSlots r x y

theorem carryLink (j : Force.extend f Γ Δ) (l : Pf Γ (Link w p R s y) d) :
    Pf Δ (Link (w.map f) (f p) (f R) (f s) (f y)) d := by
  have g := carryAt j l
  rw [SetArithmetic.three_map] at g
  exact g

theorem belowLink (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^239))
    (l : Pf Γ (Link w p R s y) d) :
    Pf Γ (Link w q R s y) (max d (2^239) + 1500) := by
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (descend (a:=entry (0:Fin 3) 1 2) O .arrow sm vp vq qp l) (by omega)

/-- At any refinement, a single actual earlier entry receives a comparison. -/
def Earlier (Γ : List (HF.Formula n)) (w : Site n) (p i s B y : Fin n) (d : Nat)
    (edgeCost : Nat := 2^238+6) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q j z, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (edge (w.map f) q (f p)) edgeCost →
      Pf Δ (memAt (w.map f) q j (f i)) (2^245) →
      Pf Δ (Link (w.map f) q (f s) j z) 0 →
      Pf Δ (Link (w.map f) q (f B) (f y) z) d

private def earlierF : HF.Formula 7 :=
  .all (.imp (.mem 0 2) (.all (.imp (entry 4 1 0) (entry 6 2 0))))

private theorem earlier {σ : Fin 7 → Fin n} (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (u : Earlier Γ w p (σ 1) (σ 2) (σ 4) (σ 0) d) :
    Pf Γ (tr p w.carrier w.order σ earlierF) (d+10+4+10+4) := by
  apply introEvery (by decide +kernel)
  intro m Δ f a j
  apply introAt _ (by decide +kernel)
  intro l Ξ g b r vr rp hit
  have h : Pf Ξ (memAt (w.map (g ∘ f)) r (g j) (g (f (σ 1)))) 0 := hit
  apply introEvery (by decide +kernel)
  intro o Θ α c z
  apply introAt _ (by decide +kernel)
  intro t Λ β v q vq qr got
  have ab := comp a b
  have cv := comp c v
  have all := comp ab cv
  have hp := carryValid all vp
  have hr := pad (carry cv vr) (by decide : 0 ≤ 512)
  have hq := pad vq (by decide : 0 ≤ 512)
  have qp := chainJoin (O.map all) hp hr hq qr (carry cv rp)
  have find := carryMem cv h
  have small := lower (A.map all) hr hq qr find
  rw [rawLinkSlots] at got ⊢
  exact u all q (β (α (g j))) (β z) hq (pad qp (by decide)) (pad small (by decide)) got

theorem issue (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (active : Pf Γ (memAt w p y U) d)
    (start : Pf Γ (Link w p B y t) d) (meet : Pf Γ (Link w p T i y) d)
    (past : Earlier Γ w p i s B y d) :
    Pf Γ (StepAt w p i s y U B T t) (max d (2^244)+4900) := by
  let σ : Fin 7 → Fin n := Fin.cases y (prefixArgs i s U B T t)
  have last : Pf Γ (tr p w.carrier w.order σ earlierF) (d+10+4+10+4) :=
    earlier (σ:=σ) A O vp past
  have r : Pf Γ (tr p w.carrier w.order σ (entry 5 1 0)) d := by
    rw [linkSlots (w:=w)]; exact meet
  have e : Pf Γ (tr p w.carrier w.order σ (entry 4 0 6)) d := by
    rw [linkSlots (w:=w)]; exact start
  have h : Pf Γ (tr p w.carrier w.order σ (.mem 0 3)) d := active
  have x := forceBoth (P:=entry 5 1 0) (S:=earlierF) A O vp
    (.inl .arrow) (.every .arrow) (by decide +kernel) r last
  have y := forceBoth (P:=entry 4 0 6) (S:=andF (entry 5 1 0) earlierF)
    A O vp (.inl .arrow) .arrow (by decide +kernel) e x
  exact pad (forceBoth (P:=.mem 0 3) (S:=andF (entry 4 0 6) (andF (entry 5 1 0) earlierF))
    A O vp (.inr ⟨0,3,rfl⟩) .arrow (by decide +kernel) h y) (by omega)

end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end


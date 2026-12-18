import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsSubset
import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionTransport

/-! # Finding a live representative of an allowed value

A proposed move carries its own proof that the output is in the value
set. Read that conjunct, then choose a live child and transfer the
whole move to it in the same refinement. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryEq carryActive)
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

private def conditions : HF.Formula 10 :=
  let g := good (0:Fin 10) 1 6 7 8 9
  andF (g.imp (next 0 1 2 6 7 8 9)) ((g.imp .bot).imp (.eq 2 9))

private theorem contradictValue {σ : Fin 10 → Fin n}
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (no : Pf Γ (Decide.notMem w p (σ 2) (σ 5)) 512)
    (law : Pf Γ (tr p w.carrier w.order σ allowed) d) :
    Pf Γ .bot (max d (2^245)+50) := by
  refine pad (Normal.takeRight (σ:=σ) (a:=seqFormula (1:Fin 10) 0 5)
    (b:=andF (.mem 2 5) conditions) (e:=2^245+25)
    O vp (by decide +kernel) law ?_) (by omega)
  intro m Δ f u r vr rp rest
  have v := pad vr (by decide : 0 ≤ 512)
  refine pad (Normal.takeMember (σ:=f ∘ σ) (j:=2) (u:=5) (b:=conditions) (e:=2^245)
    (A.map u) (O.map u) v (by decide +kernel) rest ?_) (by decide)
  intro k Ξ g l q vq qr hit _
  have j := comp u l
  have vq' := pad vq (by decide : 0 ≤ 512)
  have vr' := carryValid l v
  have rp' := carry l rp
  have qp := chainJoin (p:=g (f p)) (q:=g r) (u:=q) (O.map j) (carryValid j vp) vr' vq' qr rp'
  have lifted := Decide.carryNotMem j no
  exact pad (Decide.denyMem vq' qp lifted hit) (by decide)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem decNo {x : Fin n} (σ : Fin 10 → Fin n) (e₁ : σ 2 = x) (e₂ : σ 5 = X)
    (no : Pf Γ (Decide.notMem w p x X) 512) : Pf Γ (Decide.notMem w p (σ 2) (σ 5)) 512 := by
  rw [e₁,e₂]; exact no

theorem moveMember (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (law : Pf Γ (moveAt w p i s y b κ X U B T t) d) :
    Pf Γ (memAt w p y X) (max d (2^245)+2000) := by
  have small : depth allowed ≤ 140 := by decide +kernel
  unfold memAt
  refine pad (Decide.regular (d:=max d (2^245)+1600) (σ:=two y X)
    A vp (.mem 0 1) (by decide) ?_) (by unfold Force.T; omega)
  intro m Δ f j q vq qp no
  rw [SetArithmetic.two_map] at no
  change Pf Δ (Decide.notMem (w.map f) q (f y) (f X)) 512 at no
  have r := descend (σ:=Fin.cases (f i) (arguments (f s) (f y) (f b) (f κ) (f X) (f U) (f B) (f T) (f t))) (a:=allowed) (O.map j) .arrow small (carryValid j vp) vq
    (pad qp (by decide)) (carryMove j law)
  have smallR : max d (2^239) + 10 * depth allowed + 28 ≤ max d (2^245)+1500 := by omega
  have z := decNo (x:=f y) (X:=f X) (Fin.cases (f i) (arguments (f s) (f y) (f b) (f κ) (f X) (f U) (f B) (f T) (f t))) rfl rfl no
  have u := contradictValue (A.map j) (O.map j) vq z (pad r smallR)
  exact pad u (by omega)

private theorem changed (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p y z) 512) (law : Pf Γ (moveAt w p i s y b κ X U B T t) d) :
    Pf Γ (moveAt w p i s z b κ X U B T t) (max d (2^245)+1) := by
  have refl (x : Fin n) : Pf Γ (eqAt w p x x) (Force.T+1) :=
    pad (ap (A.here.refl p x) vp) (by unfold Force.T; omega)
  have a : EqualAt Γ w p (arguments s y b κ X U B T t) (arguments s z b κ X U B T t)
      (Force.T+1) :=
    ⟨Fin.cases (refl s) (Fin.cases (pad same (by decide))
        (fun j => refl (arguments s y b κ X U B T t j.succ.succ))),
      Fin.cases (refl s) (Fin.cases (pad (A.symmetry vp same) (by decide))
        (fun j => refl (arguments s y b κ X U B T t j.succ.succ)))⟩
  have small : depth allowed ≤ 140 := by decide +kernel
  exact pad (ap ((a.fresh A vp i le_rfl).transfer A vp le_rfl small) law)
    (by unfold Force.T; omega)

/-- Only the proposed move and validity of the current condition are required.
The active child supplied to the callback is the very output of its legal move. -/
theorem withActive (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (law : Pf Γ (moveAt w p i s y b κ X U B T t) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q z, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
        Pf Δ (Atoms.EqLogic.active (w.map f) q z (f X)) 512 →
        Pf Δ (moveAt (w.map f) q (f i) (f s) z (f b) (f κ) (f X)
          (f U) (f B) (f T) (f t)) (max d (2^245)+1500) →
        Pf Δ .bot e) : Pf Γ .bot (max (max d (2^245)+2000) e + 160) := by
  have pp : Pf Γ (edge w p p) (2^239) := pad (ap (O.refl p) vp) (by decide)
  refine pad (Foundation.witness (k:=e) (e:=2^239) (moveMember A O vp law) (pad vp (by decide)) pp ?_)
    (by omega)
  intro m Δ f j q z vq qp act eq
  have small : depth allowed ≤ 140 := by decide +kernel
  have r := descend (σ:=Fin.cases (f i) (arguments (f s) (f y) (f b) (f κ) (f X) (f U) (f B) (f T) (f t))) (a:=allowed) (O.map j) .arrow small (carryValid j vp) vq
    (pad qp (by decide)) (carryMove j law)
  have smallR : max d (2^239) + 10 * depth allowed + 28 ≤ max d (2^245)+1490 := by omega
  have u := changed (i:=f i) (s:=f s) (b:=f b) (κ:=f κ) (X:=f X) (U:=f U) (B:=f B) (T:=f T) (t:=f t) (A.map j) vq eq (pad r smallR)
  exact go j q z vq qp act (pad u (by omega))

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end


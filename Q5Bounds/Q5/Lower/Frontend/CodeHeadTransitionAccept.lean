import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionLink

/-! # A concrete legal move supplies the tagged transition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open BoundedName (Table)
open Hierarchy.FirstHead (renameAtomic)
namespace Dependent.Transition
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {κ X U B T t R H p q b c r a y : Fin n}
  {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

open Atoms.EqLogic (memAt)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {h k l : Nat} {σ : Fin k → Fin n} {P S : HF.Formula k} {i : Fin n}

/-- Introduce a forced conjunction when the first input is guarded or a
membership test and the second is guarded. Both are used below the same edge. -/
theorem forceBoth (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Guarded P ∨ ∃ x y, P = .mem x y) (right : Guarded S)
    (sz : depth (andF P S) ≤ 140)
    (u : Pf Γ (tr p w.carrier w.order σ P) d)
    (v : Pf Γ (tr p w.carrier w.order σ S) e) :
    Pf Γ (tr p w.carrier w.order σ (andF P S)) (max (max d e) (2^244)+1600) := by
  have l : depth P ≤ 140 := by rw [depth_and] at sz; omega
  have r : depth S ≤ 140 := by rw [depth_and] at sz; omega
  change depth (.imp (.imp P (.imp S .bot)) .bot) ≤ 140 at sz
  refine pad (d:=max (max d e) (2^244)+1500+10) ?_ (by omega)
  apply introAt _ sz
  intro m Δ f j q vq qp no
  have vq' := pad vq (by decide : 0 ≤ 512)
  have vp' := carryValid j vp
  have o := O.map j
  have a : Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) P)
      (max d (2^244)+1428) := by
    rcases left with hp|⟨x,y,rfl⟩
    · exact pad (descend o hp l vp' vq' (pad qp (by decide)) (carryAt j u)) (by omega)
    · have m : Pf Γ (memAt w p (σ x) (σ y)) d := u
      exact pad (lower (A.map j) vp' vq' qp (Foundation.carryMem j m))
        (by unfold Force.T; omega)
  have b := descend o right r vp' vq' (pad qp (by decide)) (carryAt j v)
  have qq := ap (o.refl _) vq
  have x := applyAt (a:=P) (b:=.imp S .bot) (by simp only [depth] at sz ⊢; omega) no vq qq a
  exact pad (applyAt (a:=S) (b:=.bot) (by simp only [depth] at sz ⊢; omega) x vq qq b) (by omega)

theorem forceEx {φ : HF.Formula (k+1)} (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (g : Guarded φ) (sz : depth (ex φ) ≤ 140)
    (u : Pf Γ (tr p w.carrier w.order (Fin.cases i σ) φ) d) :
    Pf Γ (tr p w.carrier w.order σ (ex φ)) (max d (2^239)+1500) := by
  have sm : depth φ ≤ 137 := by rw [depth_ex] at sz; omega
  change depth (.imp (.all (.imp φ .bot)) .bot) ≤ 140 at sz
  refine pad (d:=max d (2^239)+1480+10) ?_ (by omega)
  apply introAt _ sz
  intro m Δ f j q vq qp no
  have o := O.map j
  have a := descend o g (sm.trans (by decide)) (carryValid j vp)
    (pad vq (by decide)) (pad qp (by decide)) (carryAt j u)
  have m₁ : f ∘ (Fin.cases i σ) = Fin.cases (f i) (f ∘ σ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [m₁] at a
  have b := everyAt (φ:=.imp φ .bot) (by simp only [depth] at sz ⊢; omega) no (f i)
  exact pad (applyAt (a:=φ) (b:=.bot) (by simp only [depth] at sz ⊢; omega) b vq (ap (o.refl _) vq) a)
    (by omega)

abbrev moveAt (w : Site n) (p i a y b κ X U B T t : Fin n) :=
  tr p w.carrier w.order (Fin.cases i (arguments a y b κ X U B T t)) allowed

theorem accept (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (idx : Pf Γ (memAt w p i κ) d)
    (pair : Pf Γ (pairAt w p a y b) e) (law : Pf Γ (moveAt w p i a y b κ X U B T t) h) :
    Pf Γ (forces w p a y b κ X U B T t) (max (max (max d e) h) (2^244)+4700) := by
  let vec : Fin 10 → Fin n := Fin.cases i (arguments a y b κ X U B T t)
  have o : Pf Γ (tr p w.carrier w.order vec (op 1 2 3)) e := by
    rw [indexPair (w:=w)]
    exact pair
  have x : Pf Γ (tr p w.carrier w.order vec (.mem 0 4)) d := idx
  have tail := forceBoth (P:=op (1:Fin 10) 2 3) (S:=allowed) A O vp
    (.inl .arrow) .arrow (by decide +kernel) o law
  have z := forceBoth (P:=.mem (0:Fin 10) 4) (S:=andF (op 1 2 3) allowed)
    A O vp (.inr ⟨0,4,rfl⟩)
    .arrow (by decide +kernel) x tail
  have r := forceEx (φ:=andF (.mem 0 4) (andF (op 1 2 3) allowed))
    (σ:=arguments a y b κ X U B T t) (i:=i)
    O vp .arrow (acceptSize.le.trans (by decide)) z
  exact pad r (by omega)

/-- The caller supplies the in-range index and the legal move at that index.
The same witnessed pair certifies the filter and the relation entry. -/
theorem insert (table : Table Γ test (params w κ X U B T t) H R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (vp : Pf Γ (Force.valid w p) 512) (idx : Pf Γ (memAt w p i κ) d)
    (o : Pf Γ (pairAt w p a y b) e) (law : Pf Γ (moveAt w p i a y b κ X U B T t) h)
    (room : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c r, Pf Δ (doubleton (f p) (f p) c) 0 → Pf Δ (op (f b) c r) 0 →
        Pf Δ (.mem r (f H)) l) :
    Pf Γ (Link w p R a y) (max (max (max d e) (max h l)) (2^244)+5800) :=
  pad (writeLink table A O pair vp o (accept A O vp idx o law) room) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstDense
import Q5Bounds.Q5.Lower.Frontend.CodeForceMember

/-! # Congruence of unrestricted forcing

The two assignments agree in the forcing sense. Bound names are arbitrary
ground sets. A universal introduces a common fresh name in both lists.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Q5Bounds.Choice (dcFormula)
open Force (Site T valid)
open Atoms.EqLogic (eqAt memAt carryEq)
variable {w : Site n} {τ : Fin r → Fin n} {f : Fin n → Fin m}
    {h : Nat} {x y z t : Fin n}

structure EqualAt (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ τ : Fin r → Fin n) (h : Nat) : Prop where
  go (i : Fin r) : Pf Γ (Atoms.EqLogic.eqAt w p (σ i) (τ i)) h
  back (i : Fin r) : Pf Γ (Atoms.EqLogic.eqAt w p (τ i) (σ i)) h

theorem EqualAt.flip (a : EqualAt Γ w p σ τ h) : EqualAt Γ w p τ σ h :=
  ⟨a.back,a.go⟩

theorem EqualAt.map (a : EqualAt Γ w p σ τ h) (i : Force.extend f Γ Δ) :
    EqualAt Δ (w.map f) (f p) (f ∘ σ) (f ∘ τ) h :=
  ⟨fun j => carryEq i (a.go j),fun j => carryEq i (a.back j)⟩

theorem EqualAt.descend (a : EqualAt Γ w p σ τ h) (l : Foundation.Data Γ w)
    (hp : Pf Γ (.mem p w.carrier) 512) (hq : Pf Γ (.mem q w.carrier) 512)
    (e : Pf Γ (entry w.order q p) 0) (large : T+1 ≤ h) :
    EqualAt Γ w q σ τ (h+4) :=
  ⟨fun j => pad (l.lowerEq hp hq e (a.go j)) (by omega),
    fun j => pad (l.lowerEq hp hq e (a.back j)) (by omega)⟩

theorem EqualAt.fresh (a : EqualAt Γ w p σ τ h) (l : Foundation.Data Γ w)
    (hp : Pf Γ (.mem p w.carrier) 512) (x : Fin n) (large : T+1 ≤ h) :
    EqualAt Γ w p (Fin.cases x σ) (Fin.cases x τ) h := by
  have e := pad (ap (l.here.refl p x) hp) (show max T 512 + 1 ≤ h by unfold T at *; omega)
  exact ⟨fun j => Fin.cases e a.go j, fun j => Fin.cases e a.back j⟩

private theorem member (l : Foundation.Data Γ w) (hp : Pf Γ (.mem p w.carrier) 512)
    (x y z t : Fin n) :
    Pf Γ ((Atoms.EqLogic.eqAt w p x y).imp ((Atoms.EqLogic.eqAt w p z t).imp
      ((Atoms.EqLogic.memAt w p x z).imp (Atoms.EqLogic.memAt w p y t)))) (T+640) := by
  let Ξ := Atoms.EqLogic.memAt w p x z :: Atoms.EqLogic.eqAt w p z t ::
    Atoms.EqLogic.eqAt w p x y :: Γ
  have i : Force.extend id Γ Ξ := Atoms.EqLogic.keep fun _ j => .tail _ (.tail _ (.tail _ j))
  have m := (l.map i).member (x:=x) (y:=y) (z:=z) (t:=t) (carry i hp)
    (get (.tail _ (.tail _ (.head _)))) (get (.tail _ (.head _))) (get (.head _))
  change Pf Ξ (Atoms.EqLogic.memAt w p y t) (T+630) at m
  apply m.impI.impI.impI.enlarge _ (by omega)
  have a := Atoms.EqLogic.eqDepth w p x y
  have b := Atoms.EqLogic.eqDepth w p z t
  have c : depth (Atoms.EqLogic.memAt w p x z) ≤ 86 := Atoms.Mem.memDepth ..
  have d : depth (Atoms.EqLogic.memAt w p y t) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [price,depth,K]; omega

private theorem link (small : depth a ≤ 140)
    (h : Pf (tr p C D σ a :: Γ) (tr p C D τ a) d) :
    Pf Γ ((tr p C D σ a).imp (tr p C D τ a)) (d+2) := by
  have l := Critical.forceDepth a p C D σ
  have r := Critical.forceDepth a p C D τ
  apply h.impI.enlarge _ le_rfl
  rw [price,depth]
  unfold tr K
  omega

theorem EqualAt.transfer (u : EqualAt Γ w p σ τ h) (l : Foundation.Data Γ w)
    (v : Pf Γ (.mem p w.carrier) 512) (large : T+1 ≤ h) (small : depth a ≤ 140) :
    Pf Γ ((tr p w.carrier w.order σ a).imp (tr p w.carrier w.order τ a))
      (h+700+32*depth a) := by
  induction a generalizing n h with
  | bot =>
    exact pad (link (p:=p) (C:=w.carrier) (D:=w.order) (σ:=σ) (τ:=τ) (Γ:=Γ) (d:=0)
      small (get (.head _))) (by omega)
  | eq i j =>
    let E := Atoms.EqLogic.eqAt w p (σ i) (σ j)
    have m := ap (l.here.trans p (σ i) (σ j) (τ j)) v
    have n := ap (l.here.trans p (τ i) (σ i) (τ j)) v
    have e : Pf (E :: Γ) E 0 := get (.head _)
    have t := ap (ap (Order.extra E m) e) (Order.extra E (u.go j))
    have z := ap (Order.extra E (ap n (u.back i))) t
    exact pad (link (p:=p) (C:=w.carrier) (D:=w.order) (σ:=σ) (τ:=τ) small z)
      (by unfold T at *; omega)
  | mem i j =>
    have m := member l v (σ i) (τ i) (σ j) (τ j)
    exact pad (ap (ap m (u.go i)) (u.go j)) (by omega)
  | imp b c ih jh =>
    let E := tr p w.carrier w.order σ (.imp b c)
    have i := Force.addContext Γ E
    have a₁ : Pf (E :: Γ) E 0 := get (.head _)
    have step : Pf (E :: Γ) (tr p w.carrier w.order τ (.imp b c))
        (h+720+32*max (depth b) (depth c)+10) := by
      apply introAt _ small
      intro m Δ f j q vq qp b₁
      have k := comp i j
      have valid := pad vq (show 0 ≤ 512 by decide)
      have g := (u.map k).descend (l.map k) (carry k v) valid qp large
      have left := ih g.flip (l.map k) valid (by omega) (by rw [depth] at small; omega)
      have right := jh g (l.map k) valid (by omega) (by rw [depth] at small; omega)
      have use := applyAt small (carryAt j a₁) vq qp (ap left b₁)
      exact pad (ap right use) (by omega)
    exact pad (link small step) (by rw [depth]; omega)
  | all b ih =>
    let E := tr p w.carrier w.order σ (.all b)
    have i := Force.addContext Γ E
    have a₁ : Pf (E :: Γ) E 0 := get (.head _)
    have step : Pf (E :: Γ) (tr p w.carrier w.order τ (.all b)) (h+701+32*depth b+4) := by
      apply introEvery small
      intro m Δ f j x
      have k := comp i j
      have g := (u.map k).fresh (l.map k) (carry k v) x large
      have z := ih g (l.map k) (carry k v) large (by rw [depth] at small; omega)
      exact pad (ap z (everyAt small (carryAt j a₁) x)) (by omega)
    exact pad (link small step) (by rw [depth]; omega)

theorem invariant (a : Foundation.Data Γ w) : Invariant Γ w := by
  intro m Δ f i p x y v eq dc
  have s := a.map i
  have e : EqualAt Δ (w.map f) p (fun _ : Fin 1 => y) (fun _ => x) (T+1) :=
    ⟨fun _ => pad (s.symmetry v eq) (by decide), fun _ => pad eq (by decide)⟩
  have sm : depth dcFormula ≤ 140 := by decide +kernel
  exact pad (ap (e.transfer s v le_rfl sm) dc) (by unfold margin T; omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end


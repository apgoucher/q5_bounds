import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstChild
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationWitness

/-! # Evaluating DC below a checked name by density

The members of a check name are given by an existential over refinements.
The last witness is allowed to depend on the failure of the solution.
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
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open Atoms.EqLogic (eqAt)
open Force (Site)
variable {Ω : List (HF.Formula 0)} {w : Site n}
    {x y z : Fin n} {f : Fin n → Fin m}

theorem chainJoin {a b : Nat} (o : Force.Preorder Γ w)
    (hp : Pf Γ (.mem p w.carrier) 512) (hq : Pf Γ (.mem q w.carrier) 512)
    (hu : Pf Γ (.mem u w.carrier) 512)
    (uq : Pf Γ (entry w.order u q) a) (qp : Pf Γ (entry w.order q p) b) :
    Pf Γ (entry w.order u p) (max (max a b) (2^238) + 6) :=
  pad (ap (ap (ap (ap (ap (o.trans p q u) hp) hq) hu) uq) qp) (by omega)

/-- Version of persistence with explicit costs for the proof of the final
edge and validity. Both arise by splitting the two membership witnesses. -/
theorem descend (o : Force.Preorder Γ w) (g : Guarded a) (small : depth a ≤ 140)
    (hp : Pf Γ (.mem p w.carrier) 512) (hq : Pf Γ (.mem q w.carrier) 512)
    (e : Pf Γ (entry w.order q p) (2^239)) (h : Pf Γ (tr p w.carrier w.order σ a) d) :
    Pf Γ (tr q w.carrier w.order σ a) (max d (2^239) + 10 * depth a + 28) := by
  induction g generalizing n d with
  | @arrow r a b =>
    have step : Pf Γ (tr q w.carrier w.order σ (.imp a b)) (max d (2^239)+15+10) := by
      apply introAt _ small
      intro m Δ f i u hu uq a₁
      have t := chainJoin (o.map i) (carry i hp) (carry i hq) (pad hu (by decide)) uq
        (Force.carryEdge (w:=w) i e)
      exact pad (applyAt small (carryAt i h) hu t a₁) (by omega)
    exact pad step (by omega)
  | @every r a ga ih =>
    have step : Pf Γ (tr q w.carrier w.order σ (.all a))
        (max (d+2) (2^239) + 10 * depth a + 28 + 4) := by
      apply introEvery small
      intro m Δ f i x
      exact ih (o.map i) (by rw [depth] at small; omega) (carry i hp) (carry i hq)
        (Force.carryEdge (w:=w) i e) (everyAt small (carryAt i h) x)
    exact pad step (by rw [depth]; omega)

abbrev margin : Nat := 2^244+2^241

/-- The congruence input is about arbitrary *names*, not just members of
some set of names. An equation on a restricted site would not suffice. -/
def Invariant (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y, Pf Δ (.mem p (f w.carrier)) 512 →
      Pf Δ (Atoms.EqLogic.eqAt (w.map f) p x y) 512 →
        Pf Δ (dcAt (f w.carrier) (f w.order) p y) 1600 →
          Pf Δ (dcAt (f w.carrier) (f w.order) p x) (margin)

theorem reject (o : Force.Preorder Γ w)
    (hp : Pf Γ (.mem p w.carrier) 512) (hq : Pf Γ (.mem q w.carrier) 512)
    (qp : Pf Γ (entry w.order q p) 512)
    (hx : Pf Γ (tr p w.carrier w.order (three z y x) nonemptyF) (2^240))
    (hr : Pf Γ (tr p w.carrier w.order (three z y x) Q5Bounds.Choice.total) (2^240))
    (hf : Pf Γ (tr p w.carrier w.order (three z y x) denial) 0)
    (dc : Pf Γ (dcAt w.carrier w.order q x) (margin)) :
    Pf Γ .bot (margin+100) := by
  have t := everyAt (by decide +kernel) (show Pf Γ (tr q w.carrier w.order
    (fun _ => x) dcFormula) (margin) from dc) y
  have left : Pf Γ (tr q w.carrier w.order (three z y x) instanceF) (margin+4) := by
    have e : Fin.cases z (Fin.cases y (fun _ : Fin 1 => x)) = three z y x :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
    have t' := everyAt (by decide +kernel) t z
    rw [e] at t'
    exact t'
  have u := pad qp (show 512 ≤ 2^239 by decide)
  have ax := descend o .arrow (by decide +kernel) hp hq u hx
  have ar := descend o (.every .arrow) (by decide +kernel) hp hq u hr
  have af := descend o (.every .arrow) (by decide +kernel) hp hq u hf
  have qq := ap (o.refl q) hq
  unfold instanceF at left
  have l := applyAt (by decide +kernel) left hq qq ax
  have r := applyAt (by decide +kernel) l hq qq ar
  change Pf Γ (tr q w.carrier w.order (three z y x) (.imp denial .bot)) _ at r
  exact pad (applyAt (by decide +kernel) r hq qq af) (by decide +kernel)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end


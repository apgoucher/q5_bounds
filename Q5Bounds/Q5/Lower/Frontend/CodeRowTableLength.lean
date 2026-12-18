import Q5Bounds.Q5.Lower.Frontend.CodeRowTableStrict
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableLiteral
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingLength

/-! # Every requested address fits below the prechosen table length

The table length is J(31, J(R, J(R,R))). Three applications of strict
growth, starting at the innermost pair, place every comparison with
arguments below R and tag below 31 inside this one interval.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MP.Witness.Reach (Base)
open GraphKit (depth)
open Strong (Pf pad ap extra get)
open Alignment (Address)
variable {n d e j : Nat} {Γ : List (HF.Formula n)} {x y a b z w i l h r R : Fin n}

theorem insidePair (A : Base Γ) (p : Pf Γ (pairF x y z) 24)
    (q : AddSeed.Pf Γ (pairF a b w) 0)
    (l₁ : Pf Γ (.mem x a) d) (l₂ : Pf Γ (.mem y b) e) :
    Pf Γ (.mem z w) (max (max d e) (2^224)+40) := by
  let P := pairF x y z
  let S := HF.Formula.mem x a
  let T := HF.Formula.mem y b
  have B := A.map (Force.comp (Force.addContext Γ P)
    (Force.comp (Force.addContext (P::Γ) S) (Force.addContext (S::P::Γ) T)))
  have k := MP.Tag.Shell.pairStrict (x:=x) (y:=y) (z:=z)
    ⟨B.facts,MP.Witness.Reach.Grow.laws B⟩
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.extra T (AddSeed.extra S (AddSeed.extra P q)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have u := Recognize.close (p:=T) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  have v := Recognize.close (p:=S) (of_decide_eq_true rfl) (of_decide_eq_true rfl) u
  exact pad (ap (ap (v.inlineProof p) l₁) l₂) (by omega)

theorem Length.bound (a₀ : Length Γ R l) (A : Base Γ)
    (q : Address Γ j i z a b h r w) (hj : j < 31)
    (lz : Pf Γ (.mem z R) d) (la : Pf Γ (.mem a R) d) (lb : Pf Γ (.mem b R) d) :
    Pf Γ (.mem i l) (max d (2^225)+500) := by
  obtain ⟨p,v,t,_,lit,_,_,e₁,e₂,e₃⟩ := a₀
  let P := numeralF h j
  have B := A.map (Force.addContext Γ P)
  have y := literalLess (x:=h) B hj (by decide)
    (AddSeed.get List.mem_cons_self) (AddSeed.extra P (AddSeed.pad lit (by decide)))
  have ht := (y.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof q.label
  have k := insidePair A q.inner e₁ la lb
  have u := insidePair A q.middle e₂ lz k
  exact pad (insidePair A q.outer e₃ ht u) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

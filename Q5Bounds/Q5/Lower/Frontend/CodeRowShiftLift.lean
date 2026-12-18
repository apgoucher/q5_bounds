import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftUnder

/-! # Lifting agreement to universal and existential quantifiers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Lift
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get carry extra)
open MP (sat satMap satDepth)
open Propositional (law lawSize)
open HistoryAgreement.Graph (Ground within)
open Row.Rejection (onStacks onStacksSize onStacksMap liveStack vary)
open Rejection.Gate (atSomeStack atSomeStackSize atSomeStackMap)
open Rejection.Trail (Fits done)
open DecoderLookup (orderedDepth)
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open private Row.Rejection.chooseStack from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {T N z x y U D a b s t h v w u : Fin n}

private theorem stepHeight {a b i K : Nat} (le : a ≤ b) (se : b ≤ 20050)
    (fk : 30000 ≤ K) :
    max (2^232+2048+24) (max (i+a+2) (max (2^232+2048+24) 0 + 1) + 1) + 1 ≤
      max i (2^232) + K := by omega

private theorem endHeight (i w k : Nat) (h : w + 26 ≤ k) :
    max (i+w+2) (i+w+2) + 24 ≤ i+k := by omega

private theorem across {p q r l : HF.Formula n} (sp : depth p ≤ 500) (sq : depth q ≤ 500)
    (sr : depth r ≤ 500) (sl : depth l ≤ 500)
    (left : Pf Γ (law p r) (2^232+2048))
    (right : Pf Γ (law q l) (2^232+2048))
    (forward : Pf (r :: Γ) l (d+e))
    (backward : Pf (l :: Γ) r (d+48+e)) (se : e ≤ 20000) :
    Pf Γ (law p q) (max d (2^232)+100000) := by
  have ini := fit ((lawSize (p:=p) (q:=r) (by omega) (by omega)).trans (by decide))
  have fin := fit ((lawSize (p:=q) (q:=l) (by omega) (by omega)).trans (by decide))
  have size : depth (law p q) ≤ 814 := lawSize (by omega) (by omega)
  have z : depth (r.imp l) ≤ 1000 := by rw [depth]; omega
  have w : depth (l.imp r) ≤ 1000 := by rw [depth]; omega
  have fr := (done forward).imp (z.trans (by decide))
  have bk := (done backward).imp (w.trans (by decide))
  have a := ap (extra p (left.left ini)) (get (d:=0) List.mem_cons_self)
  have b := ap (extra q (right.left fin)) (get (d:=0) List.mem_cons_self)
  have first : Pf (p :: Γ) q (max d (2^232)+30000) :=
    pad (ap (extra p (right.right fin)) (ap (extra p fr) a)) (stepHeight (b:=e) le_rfl (by omega) (by decide))
  have second : Pf (q :: Γ) p (max d (2^232)+30000) :=
    pad (ap (extra q (left.right ini)) (ap (extra q bk) b)) (by
      rw [Nat.add_assoc d 48 e]
      exact stepHeight (b:=48+e) le_rfl (by omega) (by decide))
  exact pad ((done first).imp.and (done second).imp (size.trans (by decide))) (endHeight _ _ _ (by decide))

theorem allLaw (A : Base Γ) (G : Ground Γ U)
    (ls : Pf Γ (.mem s U) 8192) (lt : Pf Γ (.mem t U) 8192)
    (na : Pf Γ (number a) 512) (nv : Pf Γ (number v) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF v 9) 0) (outer : Pf Γ (pairF v x a) 0)
    (nb : Pf Γ (number b) 512) (nw : Pf Γ (number w) 512) (ny : Pf Γ (number y) 512)
    (label : Pf Γ (numeralF w 9) 0) (other : Pf Γ (pairF w y b) 0)
    (step : Under Γ U D s t x y d) :
    Pf Γ (law (sat U D a s) (sat U D b t)) (max d (2^232)+100000) := by
  have l := Rejection.Gate.universalShort (D:=D) A G ls na nv nx tag outer
  have r := Rejection.Gate.universalShort (D:=D) A G lt nb nw ny label other
  let X := onStacks U D x s
  let Y := onStacks U D y t
  have f := Force.addContext Γ X
  have g := Force.addContext Γ Y
  exact across (d:=d) (e:=18000) (by rw [satDepth]; decide) (by rw [satDepth]; decide)
    (onStacksSize ..) (onStacksSize ..) l r
    (allForward (G.map f) (extra X ls) (extra X lt) (step.map f) (get List.mem_cons_self))
    (allForward (G.map g) (extra Y lt) (extra Y ls) (Under.symm (step.map g)) (get List.mem_cons_self))
    (by decide)

theorem someLaw (A : Base Γ) (G : Ground Γ U)
    (ls : Pf Γ (.mem s U) 8192) (lt : Pf Γ (.mem t U) 8192)
    (na : Pf Γ (number a) 512) (nv : Pf Γ (number v) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF v 10) 0) (outer : Pf Γ (pairF v x a) 0)
    (nb : Pf Γ (number b) 512) (nw : Pf Γ (number w) 512) (ny : Pf Γ (number y) 512)
    (label : Pf Γ (numeralF w 10) 0) (other : Pf Γ (pairF w y b) 0)
    (step : Under Γ U D s t x y d) :
    Pf Γ (law (sat U D a s) (sat U D b t)) (max d (2^232)+100000) := by
  have l := Rejection.Gate.existentialShort (D:=D) A G ls na nv nx tag outer
  have r := Rejection.Gate.existentialShort (D:=D) A G lt nb nw ny label other
  let X := atSomeStack U D x s
  let Y := atSomeStack U D y t
  have f := Force.addContext Γ X
  have g := Force.addContext Γ Y
  exact across (d:=d) (e:=18300) (by rw [satDepth]; decide) (by rw [satDepth]; decide)
    (atSomeStackSize ..) (atSomeStackSize ..) l r
    (someForward (G.map f) (extra X ls) (extra X lt) (step.map f) (get List.mem_cons_self))
    (someForward (G.map g) (extra Y lt) (extra Y ls) (Under.symm (step.map g)) (get List.mem_cons_self))
    (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Lift
end

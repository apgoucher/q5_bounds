import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinaryTable

/-! # Signed child readings determine the bit law of the parent

Each signed reading relates the semantic formula to equality of its
recorded bit with one. Congruence for the four connectives suffices.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.MP (sat satDepth)
open Row.MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open GraphKit (depth_and)
open private signBit explode from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstant
variable {U D p q σ : Fin n} {P Q : HF.Formula n}
local notation "sg" => Row.Propositional.signed

private theorem agreeSigned (v : Bool) (sp : depth P ≤ 500) (sq : depth Q ≤ 500)
    (h : Pf Γ (sg v P) d) (t : Pf Γ (sg v Q) e) :
    Bi Γ P Q K (max d e + 20) := by
  apply Bi.ofProofs
  · have s : depth (P.imp Q) ≤ 2^245 := by rw [depth]; omega
    cases v with
    | true => exact pad ((done (extra P (show Pf Γ Q e from t))).imp s) (by omega)
    | false =>
      have bad := ap (extra P (show Pf Γ (P.imp .bot) d from h))
        (get (p:=P) (d:=0) List.mem_cons_self)
      exact pad ((explode (P:=Q) bad).imp s) (by omega)
  · have s : depth (Q.imp P) ≤ 2^245 := by rw [depth]; omega
    cases v with
    | true => exact pad ((done (extra Q (show Pf Γ P d from h))).imp s) (by omega)
    | false =>
      have bad := ap (extra Q (show Pf Γ (Q.imp .bot) e from t))
        (get (p:=Q) (d:=0) List.mem_cons_self)
      exact pad ((explode (P:=P) bad).imp s) (by omega)

private theorem relAgree (gate : GateKind) (l : Bi Γ P (.eq u i) K 130020)
    (r : Bi Γ Q (.eq w i) K 130020) :
    Bi Γ (gate.rel P Q) (gate.rel (.eq u i) (.eq w i)) K 130050 := by
  cases gate with
  | both => exact (l.and r).pad (by decide)
  | either => exact (l.or r).pad (by decide)
  | arrow => exact (l.imp r).pad (by decide)
  | iff => exact (l.iff r).pad (by decide)

theorem binaryBit (A : Base Γ) (G : Ground Γ U) (gate : GateKind) (v a b : Bool)
    (gateS : Pf Γ (sg v (gate.rel (sat U D p σ) (sat U D q σ))) d)
    (l : Pf Γ (sg a (sat U D p σ)) 0) (r : Pf Γ (sg b (sat U D q σ)) 0)
    (one : Pf Γ (numeralF i 1) 0) (y : Pf Γ (numeralF o (truthTag v)) 0)
    (ly : Pf Γ (numeralF u (truthTag a)) 0) (ry : Pf Γ (numeralF w (truthTag b)) 0) :
    Pf Γ (gate.bit o u w i) (d+2^235) := by
  have l' := agreeSigned a (Q:=.eq u i) (by rw [satDepth];decide) (of_decide_eq_true rfl)
    l (signBit A G a ly one)
  have r' := agreeSigned b (Q:=.eq w i) (by rw [satDepth];decide) (of_decide_eq_true rfl)
    r (signBit A G b ry one)
  have e := relAgree gate l' r'
  let X := gate.rel (sat U D p σ) (sat U D q σ)
  let Y := gate.rel (HF.Formula.eq u i) (.eq w i)
  have sx : depth X ≤ 500 := by
    cases gate with
    | either =>
      change depth (((sat U D p σ).imp .bot).imp (sat U D q σ)) ≤ 500
      rw [depth,depth,satDepth,satDepth,depth]; decide
    | _ => simp only [X, GateKind.rel, Row.Propositional.law, depth_and, depth, satDepth]; decide
  have sy : depth Y ≤ 500 := by cases gate <;> exact of_decide_eq_true rfl
  have e' : Bi Γ (sg v X) (sg v Y) K 130056 := by
    cases v
    · exact e.not
    · exact e.pad (by decide)
  have z := e'.use gateS (Strong.fit (by
    cases v <;> simp only [Row.Propositional.signed,Bool.false_eq_true,↓reduceIte,depth] <;> omega))
  have h := agreeSigned v (P:=.eq o i) (of_decide_eq_true rfl) sy (signBit A G v y one) z
  have x : Pf Γ ((HF.Formula.eq o i).imp Y) (d+200000) :=
    h.forward.enlarge (max_le le_rfl (Strong.fit (by rw [depth,depth]; omega))) (by omega)
  have y' : Pf Γ (Y.imp (.eq o i)) (d+200000) :=
    h.backward.enlarge (max_le le_rfl (Strong.fit (by rw [depth,depth]; omega))) (by omega)
  exact pad ((done x).and (done y') ((gate.bitSmall ..).trans (by decide))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

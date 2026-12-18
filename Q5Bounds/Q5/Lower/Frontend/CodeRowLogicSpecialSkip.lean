import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialRead

/-! # Extending the table at an unset address -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

theorem Mark.forward (sj : Pf Γ (successor r j) 0) (m : Pf Γ (Mark H i r) d) :
    Pf Γ (Mark H i j) (max 282 (d+37)+25) := by
  have a := m.left (of_decide_eq_true rfl)
  have b := m.right (of_decide_eq_true rfl)
  have t : Pf Γ (orF (.mem i r) (.eq i r)) (d+37) :=
    Unpair.left a (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have h := ap (AddAdvance.successorTest (pad sj (by decide)) i).2 t
  exact pad (h.andI b (of_decide_eq_true rfl)) (by omega)

theorem Mark.reverse (sj : Pf Γ (successor r j) 0)
    (bad : Pf Γ ((HF.Formula.eq i r).imp ((HF.Formula.mem i H).imp .bot)) 100)
    (m : Pf Γ (Mark H i j) d) : Pf Γ (Mark H i r) (max 282 (d+24)+100) := by
  have a := m.left (of_decide_eq_true rfl)
  have b := m.right (of_decide_eq_true rfl)
  have t := ap (AddAdvance.successorTest (pad sj (by decide)) i).1 a
  let N := (HF.Formula.mem i r).imp .bot
  have eq := ap (extra N t) (get (d:=0) List.mem_cons_self)
  have h := ap (ap (extra N bad) eq) (extra N b)
  have k := h.impI.classical.enlarge (show _ ≤ AddSeed.K from of_decide_eq_true rfl) le_rfl
  exact pad (k.andI b (of_decide_eq_true rfl)) (by omega)

theorem Bit.read (h : Pf Γ (Bit D H i r v) d) (p : Pf Γ (Div D v) e) :
    Pf Γ (Mark H i r) (max (d+24) e + 1) :=
  ap (h.left (fit ((Bit.size ..).trans (by decide)))) p

theorem Bit.write (h : Pf Γ (Bit D H i r v) d) (p : Pf Γ (Mark H i r) e) :
    Pf Γ (Div D v) (max (d+24) e + 1) :=
  ap (h.right (fit ((Bit.size ..).trans (by decide)))) p

private theorem advance (A : Base Γ) (sj : Pf Γ (successor r j) 0)
    (il : Pf Γ (.mem i l) 0) (skip : Pf Γ ((Mark H r l).imp .bot) 0)
    (a : Pf Γ (Bit D H i r v) 1000) : Pf Γ (Bit D H i j v) 2000 := by
  let E := HF.Formula.eq i r
  let X := HF.Formula.mem i H
  have bad : Pf Γ (E.imp (X.imp .bot)) 100 := by
    have g := (A.facts.data.basis.env.push E).push X
    have eq : Pf (X::E::Γ) E 0 := get (.tail _ List.mem_cons_self)
    have t := ap (g.mem eq (g.refl H)) (get (d:=0) List.mem_cons_self)
    have u := ap (g.mem eq (g.refl l)) (extra X (extra E il))
    have x := ap (extra X (extra E skip)) (u.andI t (of_decide_eq_true rfl))
    exact x.impI.impI.enlarge (of_decide_eq_true rfl) (by decide)
  let P := Div D v
  let Q := Mark H i j
  have lhs := Mark.forward (extra P sj) (Bit.read (extra P a) (get (d:=0) List.mem_cons_self))
  have rhs := Bit.write (extra Q a)
    (Mark.reverse (extra Q sj) (extra Q bad) (get (d:=0) List.mem_cons_self))
  have x : Pf Γ (P.imp Q) 1400 :=
    lhs.impI.enlarge (max_le le_rfl (fit (by
      have := divSizeSmall D v
      simp only [P,depth,Mark,depth_and]; omega))) (by decide)
  have y : Pf Γ (Q.imp P) 1400 :=
    rhs.impI.enlarge (max_le le_rfl (fit (by
      have := divSizeSmall D v
      simp only [Q,depth,Mark,depth_and]; omega))) (by decide)
  exact pad (x.andI y (fit ((Bit.size ..).trans (by decide)))) (by decide)

theorem Stage.skip (A : Base Γ) (sj : Pf Γ (successor r j) 0)
    (h : Pf Γ (Stage l M H r v) 0) (no : Pf Γ ((Mark H r l).imp .bot) 0) :
    Pf Γ (Stage l M H j v) 2032 := by
  refine Stage.intro (d:=2000) l M H j v ?_
  intro m Δ f e i s z D mod il
  have t := carry e h
  rw [Stage.map] at t
  have b := carry e no
  rw [rename,Mark.map] at b
  exact advance (A.map e) (Values.succMap e sj) il b (Stage.hit t mod il)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end

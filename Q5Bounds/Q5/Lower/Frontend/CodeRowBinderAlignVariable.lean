import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressCong
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagProduct
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRelation

/-! # Functionality of free variable tags and transport of an entry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open AddSeed (Env)

private theorem oneSame (E : Env Γ) (a : AddSeed.Pf Γ (numeralF x 1) 24)
    (b : AddSeed.Pf Γ (numeralF y 1) 24) : AddSeed.Pf Γ (.eq x y) 1800 := by
  let P := andF (empty (0 : Fin (n+1))) (successor 0 x.succ)
  let Q := andF (empty (0 : Fin (n+2))) (successor 0 y.succ.succ)
  let H := P :: Γ.map (rename Fin.succ)
  let Θ := Q :: H.map (rename Fin.succ)
  have u : AddSeed.Pf H P 0 := AddSeed.get List.mem_cons_self
  have r : AddSeed.Pf Θ (andF (empty 1) (successor 1 x.succ.succ)) 0 := AddSeed.raise Q u
  have s : AddSeed.Pf Θ Q 0 := AddSeed.get List.mem_cons_self
  have E' := (E.next P).next Q
  have e := E'.emptyEq (r.left (of_decide_eq_true rfl)) (s.left (of_decide_eq_true rfl))
  have t := DecoderArithmetic.Unpair.shiftSucc E' (AddSeed.pad e (by decide))
    (r.right (of_decide_eq_true rfl))
  let S := successor (0 : Fin (n+2)) x.succ.succ
  have v := AddAdvance.sameSucc (E'.push S) (x:=0) (a:=x.succ.succ) (AddSeed.get List.mem_cons_self)
    (AddSeed.extra S (s.right (of_decide_eq_true rfl)))
  rw [numeralF,numeralF] at a b
  have g : AddSeed.Pf H (ex Q) 24 := AddSeed.raise P b
  have f := g.exE (q:=.eq x.succ y.succ) (v.inlineProof t)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact AddSeed.pad (a.exE (q:=.eq x y) f
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem freeCodeNumber (h : Pf Γ (tagged 1 c i) 0) : Pf Γ (number c) 2200 := by
  refine pad (MP.Tag.openTag (p:=number c) (e:=2100) (by decide) h
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g j t _ q
  have k := MP.Witness.Reach.Grow.outputGuard (Γ:=pairF t (g i) (g c) :: Δ)
    (x:=t) (y:=g i) (z:=g c) (AddSeed.get List.mem_cons_self)
  exact pad ((k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof q) (by decide)

private theorem variablePair (A : Base Γ) (r : Pf Γ (numeralF x 1) 24)
    (s : Pf Γ (numeralF y 1) 24) (p : Pf Γ (pairF x i a) 24)
    (q : Pf Γ (pairF y j b) 24) (e : Pf Γ (.eq i j) 672) : Pf Γ (.eq a b) 500000 := by
  let P := numeralF x 1
  let Q := numeralF y 1
  let R := pairF x i a
  let S := pairF y j b
  let Z := HF.Formula.eq i j
  have z := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have w := Force.comp (Force.addContext (Q::P::Γ) R) (Force.addContext (R::Q::P::Γ) S)
  have k := Force.comp z (Force.comp w (Force.addContext (S::R::Q::P::Γ) Z))
  have B := A.map k
  have o := oneSame (x:=x) (y:=y) B.facts.data.basis.env
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have h := MP.Witness.Reach.Pure.pairFunctional (z:=a) (w:=b) (y:=i) (j:=j)
    B o (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self))
  have t := (h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra S (extra R (extra Q (extra P e))))
  have t' := (t.inlineProof (extra R (extra Q (extra P q)))).inlineProof
    (extra Q (extra P p))
  exact pad ((t'.inlineProof (extra P s)).inlineProof r) (by decide)

theorem freeCodeSame (A : Base Γ) (p : Pf Γ (tagged 1 a i) 0)
    (q : Pf Γ (tagged 1 b j) 0) (e : Pf Γ (.eq i j) 672) : Pf Γ (.eq a b) 510000 := by
  refine pad (MP.Tag.openTag (p:=.eq a b) (e:=501000) (by decide) p
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f k x lit pair
  refine pad (MP.Tag.openTag (p:=.eq (f a) (f b)) (e:=500000) (by decide)
    (MP.Tag.mapTag k q) (of_decide_eq_true rfl) ?_) (by decide)
  intro l Θ g j' y lit' pair'
  exact variablePair (A.map (Force.comp k j')) (MP.Tag.mapLit j' lit) lit'
    (MP.Tag.mapPair j' pair) pair' (carry (Force.comp k j') e)

theorem moveCode (A : Base Γ) (p : Pf Γ (tripleF T a t x) 0)
    (e : Pf Γ (.eq a b) 510000) : Pf Γ (tripleF T b t x) 520000 := by
  let f : Fin 4 → Fin n := Fin.cases T (three a t x)
  let g : Fin 4 → Fin n := Fin.cases T (three b t x)
  have refl (z : Fin n) : Pf Γ (.eq z z) 510005 :=
    pad (Order.AtRank.refl (by decide) A.eq z) (by decide)
  have h : Order.AtRank.Agree Strong.K Γ f g 510005 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨refl T,refl T⟩
    · exact ⟨pad e (by decide),Order.AtRank.symm (by decide) A.eq e⟩
    · exact ⟨refl t,refl t⟩
    · exact ⟨refl x,refl x⟩
  have z := Order.AtRank.congr A.eq (tripleF 0 1 2 3)
    (of_decide_eq_true rfl) _ _ h (by decide)
  exact pad (ap z p) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment

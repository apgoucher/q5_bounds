import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGrowth

/-! If x = D u, z = D r and x + y = z for positive D then u ≤ r.
Use just the row's arithmetic laws. In the excluded case r < u, the
product at r+1 lies strictly above z and weakly below x. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf ap get extra pad)
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename two three)
open Unpair (plusMap before plusNumber splitAt)
open GraphKit (depth)
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {x y z D o u r k t a b p j : Fin n}

private theorem crossing (A : Base Γ) (nz : Pf Γ (successor o D) 0)
    (s : Pf Γ (plus x y z) 0) (l : Pf Γ (prodF D u x) 0)
    (h : Pf Γ (prodF D r z) 0) (sj : Pf Γ (successor r j) 24)
    (mid : Pf Γ (prodF D j p) 24) (bound : Pf Γ (before j u) 2748) :
    Pf Γ .bot (2^221) := by
  let P := prodF D j p
  have c := Force.addContext Γ P
  have m := Ring.previous (x:=D) (p:=p) (A.facts.map c) (extra P sj)
    (extra P (pad h (by decide))) (get List.mem_cons_self)
  let Q := plus z D p
  have nz' := AddAdvance.selfMember A.facts.data.basis.env (pad nz (by decide))
  have v := Strict.positive (x:=D) (y:=z) (z:=p) (A.facts.map (Force.addContext Γ Q))
    (extra Q nz') (get List.mem_cons_self)
  have zp := v.inlineProof (m.inlineProof mid)
  let R := before j u
  have B := A.map (Force.addContext Γ R)
  have w := DecoderArithmetic.Monotone.mul (x:=D) (j:=j) (i:=u) B.facts
    (Grow.laws B _ (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra R (pad mid (by decide))) (extra R (pad l (by decide)))
  have nx := Commutative.mulNumber (pad l (by decide))
  have zn := Commutative.mulNumber (pad h (by decide))
  have zx := Strict.strictWeak A.facts (Commutative.mulNumber mid) nx zp (w.inlineProof bound)
  have zz := Strict.strictWeak A.facts nx zn zx (Grow.first A (pad s (by decide)))
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  exact ((((no.allE z).allE z).mp zz).mp zz).enlarge (of_decide_eq_true rfl) (by decide)

private theorem blocked (A : Base Γ) (nz : Pf Γ (successor o D) 0)
    (s : Pf Γ (plus x y z) 0) (nu : Pf Γ (number u) 0) (nr : Pf Γ (number r) 0)
    (l : Pf Γ (prodF D u x) 0) (h : Pf Γ (prodF D r z) 0)
    (lt : Pf Γ (.mem r u) 24) : Pf Γ .bot (2^222) := by
  refine pad (Values.pickSucc (p:=.bot) (e:=2^221+300) A.facts.data (pad nr (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i j nj sj
  have B := A.map i
  have bound := Unpair.successorBelow B.facts.data (Grow.comparisons B) sj
    (Values.num i (pad nu (by decide))) (Values.carry i lt)
  refine pad (Values.pick (p:=.bot) (e:=2^221) Values.mulSize
    (B.facts.data.mulAt (Values.num i (Ring.input h)) (pad nj (by decide)))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Θ g v p _ mid
  have a := Force.comp i v
  have mul : Pf Θ (prodF (g (f D)) (g j) p) 24 := mid
  have q : Pf Θ (before (g j) (g (f u))) 2748 := Values.carry v bound
  have sj' := Values.succMap v sj
  exact crossing (j:=g j) (p:=p) (A.map a) (Values.succMap a nz) (plusMap a s) (Unpair.prodMap a l) (Unpair.prodMap a h)
    sj' mul q

theorem quotientOrder (A : Base Γ) (nz : Pf Γ (successor o D) 0)
    (s : Pf Γ (plus x y z) 0) (nu : Pf Γ (number u) 0) (nr : Pf Γ (number r) 0)
    (l : Pf Γ (prodF D u x) 0) (h : Pf Γ (prodF D r z) 0) :
    Pf Γ (orF (.eq r u) (.mem u r)) (2^223) := by
  let P := HF.Formula.mem r u
  have bad := blocked (A.map (Force.addContext Γ P)) (extra P nz) (extra P s)
    (extra P nu) (extra P nr) (extra P l) (extra P h) (get List.mem_cons_self)
  have no : Pf Γ (.imp P .bot) (2^222+2) :=
    bad.impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (Grow.trichotomy A (pad nr (by decide)) (pad nu (by decide))) no) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end

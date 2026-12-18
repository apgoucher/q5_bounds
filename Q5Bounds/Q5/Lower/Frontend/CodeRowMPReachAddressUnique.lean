import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressCong

/-! The nested pair graphs in the address determine a unique output,
including when independently opened through the upper bound test. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf ap get extra pad)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename two three)
open Values (carry room fit)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o : Fin n}

theorem litUnique (A : Base Γ) (g : Pf Γ (Grow.litPair z) 48)
    (h : Pf Γ (Grow.litPair w) 48) : Pf Γ (.eq z w) 500000 := by
  have s := litSize z
  rw [litEq] at g s
  refine pad (openTwo (T:=.eq z w) (e:=410000) g s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i a b c
  have v := carry i h
  rw [litMap] at v
  have t := litSize (Prepared.shiftSlots n 2 w)
  rw [litEq] at v t
  refine pad (openTwo (T:=.eq z.succ.succ w.succ.succ) (e:=400200) v t
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j u v r
  have B := A.map (Force.comp i j)
  have a' := carry j a
  have b' := carry j b
  have c' := carry j c
  rw [Line.rename_num] at a' b'
  rw [Line.rename_pair] at c'
  have e := zeroUnique B (pad a' (by decide)) (pad u (by decide))
  have e' := zeroUnique B b' v
  exact pairFunctional (z:=z.succ.succ.succ.succ) (w:=w.succ.succ.succ.succ) B e e' c' r

theorem midUnique (A : Base Γ) (g : Pf Γ (Grow.mid x z) 48)
    (h : Pf Γ (Grow.mid x w) 48) : Pf Γ (.eq z w) 1000000 := by
  have s := midSize x z
  rw [Grow.midEq] at g s
  refine pad (openTwo (T:=.eq z w) (e:=910000) g s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i a b c
  have v := carry i h
  rw [midMap] at v
  have t := midSize (Prepared.shiftSlots n 2 x) (Prepared.shiftSlots n 2 w)
  rw [Grow.midEq] at v t
  refine pad (openTwo (T:=.eq z.succ.succ w.succ.succ) (e:=900000) v t
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j u v r
  have B := A.map (Force.comp i j)
  have E := B.facts.data.basis.env
  have a' : Pf Θ (.eq 3 x.succ.succ.succ.succ) 24 := carry j a
  have b' := carry j b
  have c' := carry j c
  rw [litMap] at b'
  rw [Line.rename_pair] at c'
  have e := E.trans a' (E.symm u)
  have e' := litUnique B b' v
  exact pairFunctional (z:=z.succ.succ.succ.succ) (w:=w.succ.succ.succ.succ)
    B (pad e (by decide)) e' c' r

theorem addrUnique (A : Base Γ) (g : Pf Γ (address x z) 48)
    (h : Pf Γ (address x w) 48) : Pf Γ (.eq z w) 2000000 := by
  have s := addrSize x z
  rw [addressEq] at g s
  refine pad (openTwo (T:=.eq z w) (e:=1410000) g s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i a b c
  have v := carry i h
  rw [addressMap] at v
  have t := addrSize (Prepared.shiftSlots n 2 x) (Prepared.shiftSlots n 2 w)
  rw [addressEq] at v t
  refine pad (openTwo (T:=.eq z.succ.succ w.succ.succ) (e:=1400000) v t
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j u v r
  have B := A.map (Force.comp i j)
  have a' := carry j a
  have b' := carry j b
  have c' := carry j c
  rw [Line.rename_num] at a'
  rw [midMap] at b'
  rw [Line.rename_pair] at c'
  have e := zeroUnique B (pad a' (by decide)) (pad u (by decide))
  have e' := midUnique (x:=x.succ.succ.succ.succ) B b' v
  exact pairFunctional (z:=z.succ.succ.succ.succ) (w:=w.succ.succ.succ.succ)
    B (pad e (by decide)) e' c' r

theorem addrBound (A : Base Γ) (a₁ : Pf Γ (address a i) 0)
    (lt : Pf Γ (DecoderArithmetic.Path.bound a l) 0) : Pf Γ (.mem i l) (2^227) := by
  have s := Grow.small a l
  rw [Grow.boundEq] at lt s
  refine pad (openTwo (T:=.mem i l) (e:=2000100) lt s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ b v eq t
  have B := A.map b
  have E := B.facts.data.basis.env
  have g := carry b a₁
  rw [addressMap] at g
  have e := addrUnique (x:=a.succ.succ) (z:=1) (w:=i.succ.succ) B
    (pad v (by decide)) (pad g (by decide))
  exact pad (ap (E.mem e eq) t) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end

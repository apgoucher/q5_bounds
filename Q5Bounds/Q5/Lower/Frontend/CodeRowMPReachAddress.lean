import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressUnique

/-! Distinct source lines have distinct addresses. Recover the second
coordinate of the outer pair and then the first coordinate of the
inner pair. Both recoveries use the checked pair projections. -/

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

theorem midInj (A : Base Γ) (g : Pf Γ (Grow.mid x z) 48)
    (h : Pf Γ (Grow.mid y w) 48) (eq : Pf Γ (.eq z w) (2^225)) :
    Pf Γ (.eq x y) (2^226) := by
  have s := midSize x z
  rw [Grow.midEq] at g s
  refine pad (openTwo (T:=.eq x y) (e:=2^225+2^224+11000)
    g s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i a _ c
  have v := carry i h
  rw [midMap] at v
  have t := midSize (Prepared.shiftSlots n 2 y) (Prepared.shiftSlots n 2 w)
  rw [Grow.midEq] at v t
  refine pad (openTwo (T:=.eq x.succ.succ y.succ.succ) (e:=2^225+2^224+10500)
    v t (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j u _ r
  have f := Force.comp i j
  have B := A.map f
  have E := B.facts.data.basis.env
  have a' : Pf Θ (.eq 3 x.succ.succ.succ.succ) 24 := carry j a
  have c' := carry j c
  rw [Line.rename_pair] at c'
  have e := pairProject (x:=3) (y:=2) (i:=1) (j:=0)
    (z:=z.succ.succ.succ.succ) (w:=w.succ.succ.succ.succ)
    B (carry f eq) c' r 3 1 (.inl ⟨rfl,rfl⟩)
  exact pad (E.trans (E.symm a') (E.trans e u)) (by decide)

theorem addrInj (A : Base Γ) (g : Pf Γ (address x z) 0)
    (h : Pf Γ (address y w) 0) (eq : Pf Γ (.eq z w) 0) :
    Pf Γ (.eq x y) (2^226+200) := by
  have s := addrSize x z
  rw [addressEq] at g s
  refine pad (openTwo (T:=.eq x y) (e:=2^226+100)
    g s (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i _ a c
  have v := carry i h
  rw [addressMap] at v
  have t := addrSize (Prepared.shiftSlots n 2 y) (Prepared.shiftSlots n 2 w)
  rw [addressEq] at v t
  refine pad (openTwo (T:=.eq x.succ.succ y.succ.succ) (e:=2^226)
    v t (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j _ u r
  have f := Force.comp i j
  have B := A.map f
  have a' := carry j a
  have c' := carry j c
  rw [midMap] at a'
  rw [Line.rename_pair] at c'
  have e := pairProject (x:=3) (y:=2) (i:=1) (j:=0)
    (z:=z.succ.succ.succ.succ) (w:=w.succ.succ.succ.succ)
    B (carry f eq) c' r 2 0 (.inr ⟨rfl,rfl⟩)
  exact midInj (x:=x.succ.succ.succ.succ) (y:=y.succ.succ.succ.succ)
    (z:=2) (w:=0) B a' u (pad e (by decide))

theorem addrNe (A : Base Γ) (a₁ : Pf Γ (address a i) 0)
    (y₁ : Pf Γ (address y j) 0) (ne : Pf Γ ((HF.Formula.eq a y).imp .bot) 0) :
    Pf Γ ((HF.Formula.eq i j).imp .bot) (2^227) := by
  let P := HF.Formula.eq i j
  have B := A.map (Force.addContext Γ P)
  have e := addrInj B (extra P a₁) (extra P y₁) (get List.mem_cons_self)
  exact (ap (extra P ne) e).impI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end

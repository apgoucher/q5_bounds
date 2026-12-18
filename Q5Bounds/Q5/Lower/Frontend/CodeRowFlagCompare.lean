import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagStage
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSetup

/-! # Arithmetic for reporting a marked address

The two comparisons have no global search quantifier left. The
quotient comparison is requested at the stage where the witness
has already been supplied in register 11. The unused registers
need no hypotheses on their values.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P)
open MatrixEval.RejectPath (flag)
open MP.Witness.Reach (Base)
open Trail (Stage Small Setup)
open Item1SchemaChallenge (sig)
open Strong (Pf pad)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {a l D M w L Z X r r' b i h j v x y : Fin n}
    {B : SortContext sig} {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat}

def Register (t : Stage B m) (ρ : Fin m → Fin n) (k : Nat) (x : Fin n) : Prop :=
  ∃ i, t.reg k = .bvar i ∧ ρ (t.slots.bound i) = x

theorem Register.map {p : Nat} (f : Fin n → Fin p)
    (c : Register t ρ k x) : Register t (f ∘ ρ) k (f x) := by
  obtain ⟨i,h,rfl⟩ := c
  exact ⟨i,h,rfl⟩

theorem Register.push {u : Nat} (c : Register t ρ k x) (y : Fin n) (neq : k ≠ u) :
    Register (t.push u) (Fin.cases y ρ) k x := by
  obtain ⟨i,h,rfl⟩ := c
  refine ⟨.there i,?_,rfl⟩
  change MatrixEval.Limited.assign t.reg u k = _
  rw [MatrixEval.Limited.assign,if_neg neq,h]
  rfl

structure Registers (t : Stage B m) (ρ : Fin m → Fin n) (k : Nat) (a l D M : Fin n) : Prop where
  len : Register t ρ 2 l
  dividend : Register t ρ 3 D
  factor : Register t ρ 4 M
  index : Register t ρ k a
  keep : k ≠ 11

def extend (ρ : Fin m → Fin n) : Fin (m+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ ρ)

theorem Registers.push (c : Registers t ρ k a l D M) :
    Registers (t.push 11) (extend ρ) k a.succ l.succ D.succ M.succ :=
  ⟨(c.len.map Fin.succ).push 0 (by decide), (c.dividend.map Fin.succ).push 0 (by decide),
    (c.factor.map Fin.succ).push 0 (by decide), (c.index.map Fin.succ).push 0 c.keep,c.keep⟩

structure Values (Γ : List (HF.Formula n)) (a l w D M : Fin n) : Prop where
  na : Pf Γ (number a) 512
  nl : Pf Γ (number l) 512
  nw : Pf Γ (number w) 512
  nd : Pf Γ (number D) 512
  nm : Pf Γ (number M) 512
  step : Pf Γ (successor w D) 48

theorem Values.map {p : Nat} {Δ : List (HF.Formula p)} {f : Fin n → Fin p}
    (s : Values Γ a l w D M) (g : Force.extend f Γ Δ) : Values Δ (f a) (f l) (f w) (f D) (f M) :=
  ⟨MP.Witness.Reach.num g s.na, MP.Witness.Reach.num g s.nl, MP.Witness.Reach.num g s.nw,
    MP.Witness.Reach.num g s.nd, MP.Witness.Reach.num g s.nm, Strong.carry g s.step⟩

structure Comparison (Γ : List (HF.Formula n)) (p q : HF.Formula n) : Prop where
  write : Pf Γ p 536 → Pf Γ q (2^233)
  read : Pf Γ q 48 → Pf Γ p (2^233)

/-- These are the two remaining tests on arithmetic expressions. Neither
mentions a path, an existential quotient nor a compound report. -/
structure Arithmetic : Prop where
  index {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
      {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat} {a l : Fin n} :
    Base Γ → Trail.Prepared t → Register t ρ k a → Register t ρ 2 l →
    Pf Γ (number a) 512 → Pf Γ (number l) 512 →
    Comparison Γ (DecoderArithmetic.Path.bound a l) (t.view ρ (low k))
  product {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
      {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat} {a l w D M q : Fin n} :
    Base Γ → Trail.Prepared t → Registers t ρ k a l D M → Register t ρ 11 q →
    Values Γ a l w D M → Pf Γ (number q) 48 →
    Comparison Γ (result a M w q) (t.view ρ (equality k))

private theorem entered (t : Stage B m) (ρ : Fin m → Fin n) :
    Register (t.push 11) (extend ρ) 11 0 := ⟨.here,rfl,rfl⟩

theorem report (ar : Arithmetic) (A : Base Γ)
    (reg : Registers t ρ k a l D M) (c : Trail.Prepared t) (lim : t.Limit ρ L)
    (s : Values Γ a l w D M) (b : Limit Γ w D L)
    (p : Pf Γ (DecoderArithmetic.Path.point a l M w) (2^55)) :
    Pf Γ (t.view ρ (flag k)) (2^234) := by
  let z := DecoderArithmetic.Path.point a l M w
  have g := Force.addContext Γ z
  have i := ar.index (A.map g) c reg.index reg.len (Strong.extra z s.na) (Strong.extra z s.nl)
  have o : Pf (z :: Γ) (t.view ρ (flag k)) (max (2^233) (2^224) + 400) := by
    refine forward (a:=a) (l:=l) (M:=M) (A.map g) (b.map g) c lim
      (Strong.get List.mem_cons_self) i.write ?_
    intro Δ f y h
    have j := Force.comp g f
    have e := ar.product (A.map j) (c.push 11) reg.push (entered t ρ) (s.map j) y.num
    exact e.write (pad h (by decide))
  exact pad (o.inlineProof p) (by decide)

theorem read (ar : Arithmetic) (A : Base Γ)
    (reg : Registers t ρ k a l D M) (c : Trail.Prepared t) (lim : t.Limit ρ L)
    (s : Values Γ a l w D M) (p : Pf Γ (t.view ρ (flag k)) 0) :
    Pf Γ (DecoderArithmetic.Path.point a l M w) (2^234) := by
  have i := ar.index A c reg.index reg.len s.na s.nl
  refine pad (backward (d:=2^233) A c lim p (fun test => i.read (pad test (by decide))) ?_)
    (by decide)
  intro Δ f y h
  exact (ar.product (A.map f) (c.push 11) reg.push (entered t ρ) (s.map f) y.num).read h

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end

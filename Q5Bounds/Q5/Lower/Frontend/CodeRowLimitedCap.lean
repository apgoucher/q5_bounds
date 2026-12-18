import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGrowth

/-! # Bounding the pairing operation in the limited search

For x < X and y < Y, let k be the index of the pairing row. Then
k is one of x and y, and the pair code is below (k+1)². In particular
it is bounded by X² + Y². This leaves the second summand in the
polynomial defining Limited.cap completely unrestricted. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf pad get ap extra)
open Values (carry num succMap)
open Unpair (plusMap prodMap before plusNumber)
open MP.Witness.Reach (Base)
open MP.Tag.Shell (RowAt)
namespace Cap
open MP.Witness.Reach.Grow
variable {n : Nat} {Γ : List (HF.Formula n)}
  {x y z k p q i j u v a b : Fin n}

private theorem cross (A : Base Γ) (R : RowAt Γ k p q z x y)
    (m : Pf Γ (prodF i i j) 0) (lt : Pf Γ (.mem k i) 24)
    (su : Pf Γ (successor k a) 24) (na : Pf Γ (number a) 24)
    (t : Pf Γ (plus q a b) 48) (nb : Pf Γ (number b) 24) :
    Pf Γ (before z j) (2^223) := by
  have F : MP.Tag.Numeric Γ := ⟨A.facts,laws A⟩
  have g := R.upper F su t
  have h := R.next F su t
  have ni := MP.Ring.input m
  have le := Unpair.successorBelow A.facts.data (comparisons A) su ni lt
  let P := prodF a a b
  let Q := before a i
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q))
  have e := squares (a:=a) (b:=i) (p:=b) (q:=j) B (extra _ (extra _ (pad na (by decide))))
    (extra _ (extra _ ni)) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (extra _ (extra _ (pad m (by decide))))
  have w := (e.inlineProof (extra P le)).inlineProof h
  have v := MP.Strict.strictWeak A.facts (pad nb (by decide)) (Commutative.mulNumber (pad m (by decide))) g w
  exact pad (Unpair.left v (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem bound (A : Base Γ) (R : RowAt Γ k p q z x y)
    (m : Pf Γ (prodF i i j) 0) (lt : Pf Γ (.mem k i) 24) :
    Pf Γ (before z j) (2^223+100) := by
  refine pad (Values.pickSucc (p:=before z j) (e:=2^223+50) A.facts.data R.index
    (of_decide_eq_true rfl) ?_) (by decide)
  intro n' Δ f h a na su
  have nq : Pf Γ (number q) 512 := pad (plusNumber R.middle) (by decide)
  refine pad (Values.pick (p:=before (f z) (f j)) (e:=2^223) Values.addSize
    ((A.facts.data.map h).sum (num h nq) (pad na (by decide))) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g h' b nb t
  have J := Force.comp h h'
  have su' := succMap h' su
  have na' := num h' na
  have t' : Pf Δ' (plus (g (f q)) (g a) b) 48 := pad t (by decide)
  have m₁ := prodMap J m
  have l₁ : Pf Δ' (.mem (g (f k)) (g (f i))) 24 := carry J lt
  exact cross (a:=g a) (b:=b) (A.map J) (R.map J) m₁ l₁ su' na' t' nb

private theorem endpoint (R : RowAt Γ k p q z x y) : k = x ∨ k = y := by
  cases R.part with
  | low => exact .inr rfl
  | high => exact .inl rfl

theorem boundPair {X Y xx yy : Fin n} (A : Base Γ) (a : Pf Γ (pairF x y z) 0)
    (lx : Pf Γ (.mem x X) 0) (ly : Pf Γ (.mem y Y) 0)
    (u : Pf Γ (prodF X X xx) 0) (v : Pf Γ (prodF Y Y yy) 0)
    (s : Pf Γ (plus xx yy p) 0) : Pf Γ (before z p) (2^225) := by
  refine pad (expose (x:=x) (y:=y) (z:=z) (d:=2^224) A a ?_) (by decide)
  intro m Δ f h i j l R
  have B := A.map h
  have F := B.facts
  have s' : Pf Δ (plus (f xx) (f yy) (f p)) 48 := pad (plusMap h s) (by decide)
  have np : Pf Δ (number (f p)) 512 := pad (plusNumber s') (by decide)
  rcases endpoint R with rfl | rfl
  · have w := bound B R (prodMap h u) (pad (carry h lx) (by decide))
    exact pad (chain B (Difference.guards s').1 np w (first B s')) (by decide)
  · have w := bound B R (prodMap h v) (pad (carry h ly) (by decide))
    have g := Commutative.secondSum F.data F.compare F.left F.addInd F.ind F.difference s'
    exact pad (chain B (Difference.guards s').2 np w g) (by decide)

end Cap

variable {n : Nat} {Γ : List (HF.Formula n)}
  {x y z X Y xx yy p q r c : Fin n}

theorem capPair (A : Base Γ) (a : Pf Γ (pairF x y z) 0)
    (lx : Pf Γ (.mem x X) 0) (ly : Pf Γ (.mem y Y) 0)
    (u : Pf Γ (prodF X X xx) 0) (v : Pf Γ (prodF Y Y yy) 0)
    (s : Pf Γ (plus xx yy p) 0) (t : Pf Γ (plus p q r) 0) (h : Pf Γ (successor r c) 0) :
    Pf Γ (.mem z c) (2^227) := by
  have zp := Cap.boundPair A a lx ly u v s
  have zr := MP.Witness.Reach.Grow.chain A (pad (plusNumber s) (by decide))
    (pad (plusNumber t) (by decide)) zp (MP.Witness.Reach.Grow.first A (pad t (by decide)))
  exact pad (ap (AddAdvance.successorTest (pad h (by decide)) z).2 zr) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end

import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit

/-! # Arithmetic sufficient for a path with one marked point

Use c(i)=J(0,J(i,J(0,0))) and write b(i)=1+M(c(i)+1). The four
arithmetic inputs concern bounds on c, common multiples, products
b(r) times one and cancellation of divisors of such a product.
None refers to paths or inference steps.

Choose l>c(r), a positive common multiple M for the interval up to l,
and the product d=b(r) times one. Then r is marked. If i is marked,
b(i) divides d and therefore i=r by cancellation. The last clause
of reach asks for a step only given a proof of the compiled strict
comparison 0<0 in this case. Open the two numeral witnesses and use
emptiness of the upper witness to rule out that comparison.

The proof first works at slots d,M,l,r with i added at the front in
the last clause. Both occurrences of r in the original two-slot
definition of reach use the same slot here. The four numerical
inputs still require arithmetic deductions in the caller's context.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Path
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula addr mult marked follows reach pairAt)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}

def bound (r l : Fin n) : HF.Formula n :=
  (Formula.lt (addr 0) (.var 1)).compile (two r l)

def multiple (l M : Fin n) : HF.Formula n := (mult 0 1).compile (two l M)

def product (q r M d : Fin n) : HF.Formula n :=
  (Formula.eq (.mul (.succ (.mul (.var 2) (.succ (addr 1)))) (.var 0))
    (.var 3)).compile (Decoder.four q r M d)

def factor (r M d : Fin (n+1)) : HF.Formula (n+1) :=
  andF (number 0) (product 0 r M d)

def divides (r M d : Fin n) : HF.Formula n :=
  ex (factor r.succ M.succ d.succ)

def output (r M d : Fin n) : HF.Formula n :=
  ex (andF (numeralF 0 1) (factor r.succ M.succ d.succ))

def limit : HF.Formula 0 :=
  .all (.imp (number 0) (ex (andF (number 0) (bound 1 0))))

def common : HF.Formula 0 :=
  .all (.imp (number 0) (ex (andF (number 0) (multiple 1 0))))

def unit : HF.Formula 0 :=
  .all (.all (.imp (number 1) (.imp (number 0)
    (ex (andF (number 0) (output 2 1 0))))))

def unique : HF.Formula 4 :=
  .all (.imp (number 0) (.imp (bound 0 3) (.imp (divides 0 2 1) (.eq 0 4))))

def cancelAt : HF.Formula 4 :=
  .imp (number 3) (.imp (number 2) (.imp (number 1) (.imp (number 0)
    (.imp (bound 3 2) (.imp (multiple 2 1) (.imp (output 3 1 0) unique))))))

def cancel : HF.Formula 0 := .all (.all (.all (.all cancelAt)))

def arithmetic : List (HF.Formula 0) := [limit,common,unit,cancel]

def point (r l M d : Fin n) := andF (bound r l) (divides r M d)

def zeroLt : HF.Formula 5 := (Formula.lt (.lit 0) (.lit 0)).compile id
def same : HF.Formula 5 := (Formula.eq (.var 0) (.var 4)).compile id
def onward : HF.Formula 5 :=
  (Formula.some (.and (follows 1 0) (marked 4 3 2 0))).compile id

def step : HF.Formula 4 :=
  .all (.imp (number 0) (.imp (point 0 3 2 1) (.imp (same.imp zeroLt) onward)))

def row : HF.Formula 4 :=
  andF (multiple 2 1) (andF (point 3 2 1 0) (andF (point 3 2 1 0) step))

def guard (p : HF.Formula (n+1)) : HF.Formula n := ex (andF (number 0) p)

theorem exactReach : reflexive = HF.Formula.all (.imp (number 0) (guard (guard (guard row)))) :=
  rfl

theorem ax (h : p ∈ Γ) : D Γ p 0 :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) le_rfl

theorem pad (a : D Γ p d) (h : d ≤ e) : D Γ p e := a.enlarge le_rfl h

theorem ap (a : D Γ (.imp p q) d) (b : D Γ p e) : D Γ q (max d e + 1) :=
  (a.mp b).enlarge (max_le le_rfl le_rfl) le_rfl

theorem push (q : HF.Formula n) (a : D Γ p d) : D (q :: Γ) p d :=
  a.weaken fun _ i => .tail _ i

theorem next (q : HF.Formula (n+1)) (a : D Γ p d) :
    D (q :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d :=
  push _ (a.subst Fin.succ)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Path
end

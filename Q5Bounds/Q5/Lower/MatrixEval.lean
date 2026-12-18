import Q5Bounds.Q5.Lower.MatrixEvalRows

/-! A fixed arithmetic formula for reading a certified answer.
The number parameters of the relation are the proposed answer and
the matrix code. The table and all its intermediate values are local
to the formula. Neither the table nor its bound is a clock input. -/

namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0 CutoffCompactness ScopeCalculus
open Coding

/-- Below a finite length, a row is present if the indicated residue
is 1. Soundness does not require every choice of residues to occur. -/
def rows (l d m k : Nat) : Rows := fun p a b =>
  let r := pair k (pair p (pair a b))
  r < l ∧ ∃ q, d = q * (m * (r+1) + 1) + 1

namespace Table
def x : E := .var 5
def y : E := .var 6
def a : E := .var 7
def b : E := .var 8
def u : E := .var 9
def v : E := .var 10
def plus (i j : E) := E.bin .add i j
def times (i j : E) := E.bin .mul i j
def one : E := .lit 1
def z : E := .lit 0
def yes (i : E) := P.eq i one

def row (k : Nat) (p s w : E) : P :=
  let r := pair (E.lit k) (pair p (pair s w))
  let modulus := plus (times (.var 4) (plus r one)) one
  .both (.lt r (.var 2)) (.ex 11 (.eq (.var 3) (plus (times (.var 11) modulus) one)))

def t := row 0
def f := row 1

def under (p : P) : P := .all 7 (.all 8 p)
def unary (p : P) : P := .all 5 (under p)
def two (p : P) : P := .all 5 (.all 6 (under p))
def out (p : P) : P := .ex 9 p
def both (p : P) : P := out (.ex 10 p)

def tm (tag : Nat) (value : E) : P :=
  two (.imp (t (binary tag x y) a b)
    (both (.both (t x a u) (.both (t y a v) (.eq b value)))))

def testTerms : P :=
  .both (unary (.imp (t (bvar z) (pair x a) b) (.eq b x))) <|
  .both (two (.imp (t (bvar (plus x one)) (pair y a) b) (t (bvar x) a b))) <|
  .both (under (.imp (t (zero E) a b) (.eq b z))) <|
  .both (unary (.imp (t (succ x) a b) (out (.both (t x a u) (.eq b (plus u one)))))) <|
  .both (tm 2 (plus u v)) (tm 3 (times u v))

def atom (code s : E) (value : P) : P :=
  two (.imp (f code a b)
    (both (.both (t x s u) (.both (t y s v) (.iff (yes b) value)))))

def connective (k : Nat) (value : P) : P :=
  two (.imp (f (op k x y) a b)
    (both (.both (f x a u) (.both (f y a v) (.iff (yes b) value)))))

def someChild (w : E) : P := .ex 10 (.both (.lt v u) (f y (pair v a) w))
def allChildren (w : E) : P := .all 10 (.imp (.lt v u) (f y (pair v a) w))

def binder (code : E) (good bad : P) : P :=
  two (.imp (f code a b) (out (.both (t x (pair z (pair z a)) u)
    (.both (.imp (yes b) good) (.imp (.neg (yes b)) bad)))))

def testFormulas : P :=
  .both (under (.imp (f (pair one z) a b) (yes b))) <|
  .both (under (.imp (f (pair z z) a b) (.neg (yes b)))) <|
  .both (atom (equal x y) a (.eq u v)) <|
  .both (atom (ltCode x y) (pair z a) (.lt u v)) <|
  .both (unary (.imp (f (pair (.lit 4) x) a b)
    (out (.both (f x a u) (.iff (yes b) (.neg (yes u))))))) <|
  .both (connective 5 (.both (yes u) (yes v))) <|
  .both (connective 6 (.either (yes u) (yes v))) <|
  .both (connective 7 (.imp (yes u) (yes v))) <|
  .both (connective 8 (.iff (yes u) (yes v))) <|
  .both (binder (exCode x y) (someChild one) (allChildren z))
        (binder (allCode x y) (allChildren one) (someChild z))

def accept : P :=
  .ex 2 <| .ex 3 <| .ex 4 <| .both testTerms <|
    .both testFormulas (f (.var 1) (pair (.var 0) z) one)

def context (ρ : Nat → Nat) (l d m : Nat) := extend (extend (extend ρ 2 l) 3 d) 4 m

theorem row_eval (ρ : Nat → Nat) (k : Nat) (p s w : E) :
    (row k p s w).eval ρ ↔
    pair k (pair (p.eval ρ) (pair (s.eval ρ) (w.eval ρ))) < ρ 2 ∧
      ∃ q, ρ 3 = q * (ρ 4 * (pair k (pair (p.eval (extend ρ 11 q))
        (pair (s.eval (extend ρ 11 q)) (w.eval (extend ρ 11 q)))) + 1) + 1) + 1 := by rfl

theorem pair_eval (ρ : Nat → Nat) (i j : E) :
    (pair i j).eval ρ = pair (i.eval ρ) (j.eval ρ) := rfl

theorem num_eval (ρ : Nat → Nat) (i : Nat) :
    (num (α := E) i).eval ρ = (num (α := Nat) i) := rfl

set_option maxHeartbeats 1400000 in
theorem valid {ρ : Nat → Nat} {l d m : Nat}
    (tOK : testTerms.eval (context ρ l d m))
    (fOK : testFormulas.eval (context ρ l d m)) : Valid (rows l d m 0) (rows l d m 1) := by
  simp (config := { decide := true }) only [testTerms,testFormulas,t,f,tm,atom,connective,
    allChildren,someChild,binder,context,unary,two,under,out,both,x,y,a,b,u,v,yes,z,
    row_eval,plus,times,one,op,binary,exCode,allCode,ltCode,bvar,succ,zero,app,equal,quant,
    P.eval,E.eval,Op.eval,pair_eval,num_eval,extend,if_true,if_false] at tOK fOK
  obtain ⟨t₀,t₁,t₂,t₃,t₄,t₅⟩ := tOK
  obtain ⟨f₀,f₁,f₂,f₃,f₄,f₅,f₆,f₇,f₈,f₉,f₁₀⟩ := fOK
  exact ⟨t₀,t₁,t₂,t₃,t₄,t₅,f₀,f₁,f₂,f₃,f₄,f₅,f₆,f₇,f₈,f₉,f₁₀⟩

theorem accepted {ρ : Nat → Nat} (yes : accept.eval ρ) :
    ∃ T A, Valid T A ∧ A (ρ 1) (pair (ρ 0) 0) 1 := by
  obtain ⟨l,d,m,ts,fs,hit⟩ := yes
  exact ⟨_,_,valid (ρ := ρ) (l := l) (d := d) (m := m) ts fs,hit⟩

end Table

end Q5Bounds.Q5.Lower.MatrixEval

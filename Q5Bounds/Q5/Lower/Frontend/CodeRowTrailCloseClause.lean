import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseBind

/-! # Shared clauses of the instantiation and unary tests

The two tests agree at bound variables and at every constructor
above variables. Only their variable and substitution rules differ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Stage
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P E)
open MatrixEval.RejectPath
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Strong (Pf K get pad)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n} {L : Fin n}
  {p q : P}

namespace Clause
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)

def check (i : Nat) (x y : E) := row i (.var 15) x y
def hit (i : Nat) (x y : E) :=
  P.imp (.lt (plus (plus (.var 15) x) y) (.var 14)) (check i x y)

def bnd (x : E) := pair (.lit 0) x
def free (x : E) := pair (.lit 1) x
def app (x : E) := pair (.lit 2) (pair x (.lit 0))
def rel (x y : E) := pair (.lit 2) (pair x (pair y (.lit 0)))
def eq (x y : E) := pair (.lit 3) (pair x y)

def term1 (p : P) := P.imp (check 0 (.var 16) (.var 18)) p
def term2 (p : P) := term1 (.imp (check 0 (.var 17) (.var 19)) p)
def form1 (p : P) := P.imp (check 1 (.var 16) (.var 18)) p
def form2 (p : P) := form1 (.imp (check 1 (.var 17) (.var 19)) p)
def range (lo hi : Nat) (p : P) :=
  P.imp (.lt (.lit lo) (.var 20)) (.imp (.lt (.var 20) (.lit hi)) p)

def bound := P.imp (.lt (.var 16) (.var 15)) (hit 0 (bnd (.var 16)) (bnd (.var 16)))
def application := term1 (hit 0 (app (.var 16)) (app (.var 18)))
def bottom := hit 1 (bnd (.lit 0)) (bnd (.lit 0))
def top := hit 1 (free (.lit 0)) (free (.lit 0))
def relation := term2 (hit 1 (rel (.var 16) (.var 17)) (rel (.var 18) (.var 19)))
def equality := term2 (hit 1 (eq (.var 16) (.var 17)) (eq (.var 18) (.var 19)))
def negation := form1 (hit 1 (pair (.lit 4) (.var 16)) (pair (.lit 4) (.var 18)))
def binary := range 4 9 (form2 (hit 1 (pair (.var 20) (pair (.var 16) (.var 17)))
    (pair (.var 20) (pair (.var 18) (.var 19)))))
def binder := range 8 11 (.imp (row 1 (plus (.var 15) (.lit 1)) (.var 16) (.var 18))
    (hit 1 (pair (.var 20) (.var 16)) (pair (.var 20) (.var 18))))

def insert := P.imp (.neg (.eq (.var 12) (.lit 0))) (hit 0 (bnd (.var 15)) (.var 12))
def fixed := P.imp (.lt (.var 16) (.var 9)) (hit 0 (free (.var 16)) (free (.var 16)))

def atTag (k : Nat) (x : E) (p : P) :=
  P.imp (.eq (.var 7) (.lit k)) (.imp (.lt x (.var 10)) p)
def head := atTag 29 (.lit 0) (hit 0 (free (.lit 0)) (bnd (.var 15)))
def skip := atTag 29 (plus (.var 16) (.lit 1))
    (hit 0 (free (plus (.var 16) (.lit 1))) (free (.var 16)))
def shift := atTag 30 (.var 16) (hit 0 (free (.var 16)) (free (plus (.var 16) (.lit 1))))
def replace := atTag 31 (.var 16) (.imp (row 2 (.var 12) (.var 16) (.var 19))
    (hit 0 (free (.var 16)) (.var 19)))

def all (p q : P) := P.both bound <| .both p <| .both q <|
  .both application <| .both bottom <| .both top <| .both relation <| .both equality <|
  .both negation <| .both binary binder
theorem inst : Inst.closeCheck = loop6 (all insert fixed) := rfl
theorem unary : Unary.closeCheck = loop6 (all (.both head skip) (.both shift replace)) := rfl
end Clause

def Test (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n) (L : Fin n)
    (p : P) (d : Nat) : Prop :=
  ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
    Force.extend g Γ Δ → ∀ h a b x y k,
    Small Δ (g L) h 0 → Small Δ (g L) a 0 → Small Δ (g L) b 0 →
    Small Δ (g L) x 0 → Small Δ (g L) y 0 → Small Δ (g L) k 0 →
      Fits Δ (t.six.view (args6 (g ∘ f) h a b x y k) p) d

theorem Test.both (u : Test Γ t f L p d) (v : Test Γ t f L q e) :
    Test Γ t f L (.both p q) (max d e + 24) := by
  intro _ _ _ i h a b x y k hh ha hb hx hy hk
  exact Stage.both (u i h a b x y k hh ha hb hx hy hk) (v i h a b x y k hh ha hb hx hy hk)

structure Shared (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n) (L : Fin n)
    (d : Nat) : Prop where
  bound : Test Γ t f L Clause.bound d
  application : Test Γ t f L Clause.application d
  bottom : Test Γ t f L Clause.bottom d
  top : Test Γ t f L Clause.top d
  relation : Test Γ t f L Clause.relation d
  equality : Test Γ t f L Clause.equality d
  negation : Test Γ t f L Clause.negation d
  binary : Test Γ t f L Clause.binary d
  binder : Test Γ t f L Clause.binder d

theorem Shared.close (w : Shared Γ t f L d) (lim : t.Limit f L)
    (u : Test Γ t f L p e) (v : Test Γ t f L q e) :
    Fits Γ (t.view f (loop6 (Clause.all p q))) (max d e+288) := by
  exact (sixChecks lim (Test.both w.bound (Test.both u (Test.both v (Test.both w.application (Test.both w.bottom
    (Test.both w.top (Test.both w.relation (Test.both w.equality (Test.both w.negation (Test.both w.binary w.binder))))))))))).pad (by omega)

theorem Shared.inst (w : Shared Γ t f L d) (lim : t.Limit f L)
    (u : Test Γ t f L Clause.insert d) (v : Test Γ t f L Clause.fixed d) :
    Fits Γ (t.view f Inst.closeCheck) (d+288) := by
  rw [Clause.inst]
  exact (w.close lim u v).pad (by omega)

theorem Shared.unary (w : Shared Γ t f L d) (lim : t.Limit f L)
    (hd : Test Γ t f L Clause.head d) (sk : Test Γ t f L Clause.skip d)
    (sh : Test Γ t f L Clause.shift d) (r : Test Γ t f L Clause.replace d) :
    Fits Γ (t.view f Unary.closeCheck) (d+312) := by
  rw [Clause.unary]
  exact (w.close lim (Test.both hd sk) (Test.both sh r)).pad (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Stage
end

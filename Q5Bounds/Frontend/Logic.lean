import Q5Bounds.Frontend.Core

/-! Natural deduction in the intermediate calculus. The arguments to
`cut`, `byCases` and `orE` can be open proofs in the extended context.
An introduction discharges exactly the newest assumption. -/
namespace Q5Bounds.Frontend.Proof
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus

variable {F : Ctx} {Γ : Assumptions F} {p q r : Form F}

def useLemma (d : Proof [] p) {Δ : Assumptions F} : Proof Δ p := by
  induction Δ with
  | nil => exact d
  | cons a _ ih => exact ih.weaken a

def cut (d : Proof Γ p) (body : Proof (p :: Γ) q) : Proof Γ q :=
  (intro body).mp d

def identity (p : Form F) : Proof Γ (p.imp p) :=
  .intro (.hyp .here)

def compose (f : Proof Γ (p.imp q)) (g : Proof Γ (q.imp r)) : Proof Γ (p.imp r) :=
  .intro ((g.weaken p).mp ((f.weaken p).mp (.hyp .here)))

def trivial : Proof Γ .truth := .logical .truth_intro

def andI (a : Proof Γ p) (b : Proof Γ q) : Proof Γ (p.conj q) :=
  ((logical (.conjunction_intro p q)).mp a).mp b

def left (d : Proof Γ (p.conj q)) : Proof Γ p :=
  (logical (.conjunction_elim_left p q)).mp d

def right (d : Proof Γ (p.conj q)) : Proof Γ q :=
  (logical (.conjunction_elim_right p q)).mp d

def iffI (f : Proof Γ (p.imp q)) (g : Proof Γ (q.imp p)) : Proof Γ (p.iff q) :=
  ((logical (.biconditional_intro p q)).mp f).mp g

def forward (d : Proof Γ (p.iff q)) : Proof Γ (p.imp q) :=
  (logical (.biconditional_elim_left p q)).mp d

def backward (d : Proof Γ (p.iff q)) : Proof Γ (q.imp p) :=
  (logical (.biconditional_elim_right p q)).mp d

def iffTrans (a : Proof Γ (p.iff q)) (b : Proof Γ (q.iff r)) : Proof Γ (p.iff r) :=
  iffI (a.forward.compose b.forward) (b.backward.compose a.backward)

def orL (a : Proof Γ p) : Proof Γ (p.disj q) :=
  (logical (.disjunction_intro_left p q)).mp a

def orR (b : Proof Γ q) : Proof Γ (p.disj q) :=
  (logical (.disjunction_intro_right p q)).mp b

def orE (d : Proof Γ (p.disj q)) (l : Proof (p :: Γ) r) (u : Proof (q :: Γ) r) :
    Proof Γ r :=
  (((logical (.disjunction_elimination p q r)).mp (.intro l)).mp (.intro u)).mp d

def byCases (p : Form F) (l : Proof (p :: Γ) q) (r : Proof (p.neg :: Γ) q) :
    Proof Γ q :=
  ((logical (.case_analysis p q)).mp (.intro l)).mp (.intro r)

def falseE (d : Proof Γ .falsum) : Proof Γ q :=
  (logical (.falsum_elimination q)).mp d

def notI (d : Proof (p :: Γ) .falsum) : Proof Γ p.neg :=
  (logical (.negation_intro p)).mp (.intro d)

def contradiction (a : Proof Γ p) (b : Proof Γ p.neg) : Proof Γ .falsum :=
  ((logical (.negation_elimination p)).mp a).mp b

def byContradiction (d : Proof (p.neg :: Γ) .falsum) : Proof Γ p :=
  (logical (.classical p)).mp (.intro d.falseE)

end Q5Bounds.Frontend.Proof

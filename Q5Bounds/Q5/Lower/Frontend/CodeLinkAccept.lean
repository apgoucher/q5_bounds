import Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
import Q5Bounds.Q5.Lower.Frontend.CodeLinkInputs

/-! # Ground arithmetic at the input of the verifier

The rejection test quantifies over the proposed answer and its limit.
Open both as guarded names, retaining their number assertions alongside
the matrix. The original input remains in the third numerical slot. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Line (read)
open Line.Ground (old)
open VonNeumannArithmetic (andF ex)
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

namespace Accept
variable {F : Ctx} {Γ : Assumptions F} {d k n : Nat}

def push (v : Fin n → Raw F) : Fin (n+1) → Raw (.raw :: F) :=
  Fin.cases top (old ∘ v)

def bind (Γ : Assumptions F) (a : Form (.raw :: F)) :=
  a :: guard top :: liftHyps .raw Γ

def pick (a b : Form (.raw :: F)) := quantified (both a b)

private theorem guardCost : formulaRank (guard (F:=.raw :: F) top) = 11 := rfl

private theorem openPair {a b : Form (.raw :: F)} (room : formulaRank (pick a b) ≤ k)
    (h : Deduction (b :: bind Γ a) .falsum k d) :
    Deduction (pick a b :: Γ) .falsum k (d+10) := by
  let Δ := guard top :: liftHyps .raw Γ
  have u : Deduction Δ (a.imp (b.imp .falsum)) _ _ := h.intro.intro
  have x : Deduction (both a b :: Δ) .falsum _ _ :=
    (Deduction.hyp .here).mp (u.weaken _)
  have y := Deduction.allI (s:=Kind.raw) (Γ:=Γ) x.intro.intro
  apply (Deduction.mp (p:=((guard top).imp ((both a b).imp .falsum)).forallFreeTop Kind.raw)
    (Deduction.hyp .here) (y.weaken _)).enlarge
  · simp only [pick,quantified,both,Proof.formulaRank_all,formulaRank,guardCost] at room ⊢
    omega
  · omega

private theorem shape (a b : HF.Formula (n+1)) (v : Fin n → Raw F) :
    read (ex (andF a b)) v = pick (read a (push v)) (read b (push v)) := by
  change (read (.all (.imp (andF a b) .bot)) v).imp .falsum = _
  rw [Line.Ground.readAll]
  rfl

def step (Γ : Assumptions F) (v : Fin n → Raw F) :=
  bind Γ (read (VonNeumannArithmetic.number 0) (push v))

def two (Γ : Assumptions F) (v : Fin n → Raw F) (b : HF.Formula (n+2)) :=
  read b (push (push v)) :: step (step Γ v) (push v)

private theorem inner {a b : Form (.raw :: F)} (room : formulaRank (pick a b) ≤ k) :
    formulaRank b ≤ k := by
  simp only [pick,quantified,both,Proof.formulaRank_all,formulaRank,guardCost] at room
  omega

private theorem eliminate (v : Fin n → Raw F) (b : HF.Formula (n+2))
    (room : formulaRank (read (Line.Ground.numExists (Line.Ground.numExists b)) v) ≤ k)
    (h : Deduction (two Γ v b) .falsum k d) :
    Deduction (read (Line.Ground.numExists (Line.Ground.numExists b)) v :: Γ)
      .falsum k (d+20) := by
  simp only [Line.Ground.numExists,shape] at room ⊢
  apply openPair room
  exact openPair (inner room) h

private theorem pair {p q : Form F}
    (rank : formulaRank (both p (q.imp .falsum)) ≤ k)
    (input : Deduction Γ p k d)
    (no : Deduction (q :: Γ) .falsum k (d+20)) :
    Deduction Γ (both p (q.imp .falsum)) k (d+30) := by
  let x := p.imp ((q.imp .falsum).imp .falsum)
  have hit : Deduction (x :: Γ) x 0 0 := .hyp .here
  apply (((hit.mp (input.weaken _)).mp (no.intro.weaken _)).intro).enlarge
  · simp only [x,both,formulaRank] at rank ⊢
    omega
  · omega

def input : Variable base Kind.num := .there (.there .here)
def v : Fin 1 → Raw base := fun _ => name input

def matrix : HF.Formula 3 :=
  SetArithmetic.formula ArithmeticPath.canonical LaverWA0.SetArithmetic.noSlots.bind.bind.bind
    (MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers MatrixEval.reject)

def branch := two start v matrix
def natural := read (VonNeumannArithmetic.number 0) v

private theorem partRank {p q : Form F}
    (rank : formulaRank (both p (q.imp .falsum)) ≤ k) : formulaRank q ≤ k := by
  simp only [both,formulaRank] at rank
  omega

private theorem screen (a : HF.Formula 1) (b : HF.Formula 3)
    (w : Fin 1 → Raw F)
    (rank : formulaRank (read (andF a (.imp (Line.Ground.numExists
        (Line.Ground.numExists b)) .bot)) w) ≤ k)
    (num : Deduction Γ (read a w) k d) (reject : Deduction (two Γ w b) .falsum k d) :
    Deduction Γ (read (andF a (.imp (Line.Ground.numExists
      (Line.Ground.numExists b)) .bot)) w) k (d+30) := by
  let q := read (Line.Ground.numExists (Line.Ground.numExists b)) w
  change formulaRank (both (read a w) (q.imp .falsum)) ≤ k at rank
  apply pair rank num
  apply eliminate _ _ _ reject
  exact partRank rank

theorem rank : formulaRank (read Line.acceptable v) ≤ 2^254 :=
  (Line.read_rank _ _).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 4
    Line.acceptable_depth) 18).trans (by decide))

theorem acceptable (num : Deduction start natural (2^254) (2^254))
    (reject : Deduction branch .falsum (2^254) (2^254)) :
    Deduction start (read Line.acceptable v) (2^254) (2^254+30) :=
  screen (VonNeumannArithmetic.number 0) matrix v rank num reject

end Accept
end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end

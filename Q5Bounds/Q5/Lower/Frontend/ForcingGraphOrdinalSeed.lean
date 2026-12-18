import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalStep
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalLimit

/-! # A regular ordinal supplies the initial inductive set

Use the ordinal itself as the witness. Empty sets and successors of
members lie below it by comparison, since regularity excludes equality.
No assumption of Infinity is used to supply the seed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get ap pad N carry comp)
open SetArithmetic (rename)
open Q5Bounds.Theory (ordinalFormula)
open GraphKit.Orders (regularF)
open Decide.NumberCases (baseAt nextAt closedAt induct)
variable {n : Nat} {Γ : List (HF.Formula n)} {i j a : Fin n}

private theorem initialMember (e : Inputs Γ) (r : Pf Γ (regularF a) 0)
    (s : Pf Γ (empty j) 0) : Pf Γ (.mem j a) (2^113) := by
  let O := ordinalFormula a
  let P := N (HF.Formula.eq j a)
  have ext := comp (Force.addContext Γ O) (Force.addContext (O::Γ) P)
  have q := base (a:=a) (j:=j) (e.map ext) (get (.tail _ List.mem_cons_self))
    (extra P (extra O s)) (get List.mem_cons_self)
  have d := denyEmpty e r s
  exact pad ((q.inlineProof (extra O d)).inlineProof (ordOfReg (pad r (by decide)))) (by decide)

private theorem successorMember (e : Inputs Γ) (r : Pf Γ (regularF a) 0)
    (x : Pf Γ (.mem i a) 0) (s : Pf Γ (successor i j) 0) :
    Pf Γ (.mem j a) (2^113) := by
  let O := ordinalFormula a
  let P := N (HF.Formula.eq j a)
  have ext := comp (Force.addContext Γ O) (Force.addContext (O::Γ) P)
  have q := step (a:=a) (j:=j) (e.map ext) (get (.tail _ List.mem_cons_self))
    (extra P (extra O x)) (extra P (extra O s)) (get List.mem_cons_self)
  have d := denySucc e r s x
  exact pad ((q.inlineProof (extra O d)).inlineProof (ordOfReg (pad r (by decide)))) (by decide)

private theorem startAt (e : Inputs Γ) (r : Pf Γ (regularF a) 0)
    (h : Pf Γ (ex (empty 0)) 0) : Pf Γ (baseAt a) (2^114) := by
  let P := empty (0 : Fin (n+1))
  have k := added P Γ
  have w : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m := carry k r
  rw [renReg] at m
  have v := initialMember (j:=0) (e.map k) m w
  have u := w.andI v (of_decide_eq_true rfl)
  exact pad (h.exE (q:=baseAt a) (u.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem next (e : Inputs Γ) (r : Pf Γ (regularF a) 0)
    (x : Pf Γ (.mem i a) 0) (h : Pf Γ (ex (successor i.succ 0)) 1024) :
    Pf Γ (nextAt a i) (2^114) := by
  let P := successor i.succ 0
  have k := added P Γ
  have w : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m := carry k r
  rw [renReg] at m
  have v := successorMember (j:=0) (i:=i.succ) (e.map k) m (carry k x) w
  have u := w.andI v (of_decide_eq_true rfl)
  exact pad (h.exE (q:=nextAt a i) (u.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem seed (e : Inputs Γ) (empty : Pf Γ (ex (empty 0)) 0)
    (succ : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ x : Fin m, Pf Δ (ex (successor x.succ 0)) 1024)
    (r : Pf Γ (regularF a) 0) : Pf Γ Decide.NumberCases.seed (2^115) := by
  let P := HF.Formula.mem 0 a.succ
  have k := added P Γ
  have m := carry k r
  rw [renReg] at m
  have v := next (i:=0) (e.map k) m (get List.mem_cons_self) (succ k 0)
  have h : Goal Γ (closedAt a) (2^114+6) := (done v).imp.all
  have good : Goal Γ (induct a) (2^114+30) := (done (startAt e r empty)).leftRight h
  exact pad (Deriv.exI (p:=induct 0) a (good (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end

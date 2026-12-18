import Q5Bounds.Q5.Lower.Frontend.BinderCost
import Q5Bounds.Q5.Lower.Frontend.LogicCost
import Q5Bounds.Q5.Lower.GraphSetup

/-! Eliminate the existential closure of a whole tuple of parameters in
one scope. Its length determines the overhead, independently of the
proof performed using the tuple. -/
namespace Q5Bounds.Frontend
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphSetup (close)

def raise (q : Sentence language) : (F : Ctx) → Form F
  | [] => q
  | i :: F => (raise q F).weakenFree i

def extend (Γ : Assumptions []) : (F : Ctx) → Assumptions F
  | [] => Γ
  | i :: F => liftHyps i (extend Γ F)

namespace Proof
variable {Γ : Assumptions []} {q : Sentence language} {F : Ctx} {p : Form F}

/-- Bring an already proved sentence into a scope with fresh parameters. -/
def overParameters (d : Proof [] q) (F : Ctx) : Proof [] (raise q F) := by
  induction F with
  | nil => exact d
  | cons s F ih => exact ih.lift s

@[simp] theorem height_overParameters (d : Proof [] q) (F : Ctx) :
    (d.overParameters F).height = d.height + F.length := by
  induction F with
  | nil => rfl
  | cons s F ih =>
    change ((d.overParameters F).lift s).height = _
    rw [height_lift, ih, List.length_cons, Nat.add_assoc]

@[simp] theorem rank_overParameters (d : Proof [] q) (F : Ctx) :
    (d.overParameters F).rank = d.rank := by
  induction F with
  | nil => rfl
  | cons s F ih =>
    change ((d.overParameters F).lift s).rank = _
    rw [rank_lift, ih]

/-- The consequent and every old assumption were lifted over the entire
tuple. This enforces all eigenvariable restrictions simultaneously. -/
def eliminateTuple {F : Ctx} {p : Form F}
    (body : Proof (extend Γ F) (p.imp (raise q F))) :
    Proof Γ ((close p).imp q) := by
  induction F with
  | nil => exact body
  | cons s F ih =>
    exact ih (p := p.existsFreeTop s)
      (.mp (.logical (.exists_elimination s p (raise q F))) (.allI body))

def withTuple (body : Proof (p :: extend Γ F) (raise q F)) :
    Proof Γ ((close p).imp q) :=
  eliminateTuple (intro body)

@[simp] theorem formulaRank_raise (q : Sentence language) (F : Ctx) :
    formulaRank (raise q F) = formulaRank q := by
  induction F with
  | nil => rfl
  | cons i F ih => rw [raise,formulaRank_weaken,ih]

private theorem height_eliminateTuple (body : Proof (extend Γ F) (p.imp (raise q F))) :
    (eliminateTuple body).height = body.height + 2 * F.length := by
  induction F with
  | nil => rfl
  | cons s F ih =>
    let b : Proof (extend Γ F) ((p.existsFreeTop s).imp (raise q F)) :=
      .mp (.logical (.exists_elimination s p (raise q F))) (.allI body)
    change (eliminateTuple b).height = _
    rw [ih,List.length_cons]
    have step : b.height = body.height + 2 := by
      simp only [b,height,Nat.max_zero]
      rfl
    rw [step]
    omega

private theorem rank_step {s : Kind} {a : Form (s::F)} {z : Form F}
    {Δ : Assumptions F} (body : Proof (liftHyps s Δ) (a.imp (z.weakenFree s))) :
    (mp (.logical (.exists_elimination s a z)) (.allI body)).rank ≤
      max body.rank (max (formulaRank a) (formulaRank z + 1) + 4) := by
  have h : sortRank s ≤ 1 := by cases s <;> decide
  simp only [rank,formulaRank_all,formulaRank_ex,formulaRank,formulaRank_weaken]
  omega

private theorem rank_eliminateTuple (body : Proof (extend Γ F) (p.imp (raise q F))) :
    (eliminateTuple body).rank ≤
      max body.rank (max (formulaRank p) (formulaRank q + 1) + 4) := by
  induction F with
  | nil => exact Nat.le_max_left _ _
  | cons s F ih =>
    let b : Proof (extend Γ F) ((p.existsFreeTop s).imp (raise q F)) :=
      .mp (.logical (.exists_elimination s p (raise q F))) (.allI body)
    change (eliminateTuple b).rank ≤ _
    refine (ih b).trans ?_
    have h : sortRank s ≤ 1 := by cases s <;> decide
    have step : b.rank ≤ max body.rank (max (formulaRank p) (formulaRank (raise q F) + 1) + 4) :=
      rank_step (a := p) (z := raise q F) (Δ := extend Γ F) body
    rw [formulaRank_raise] at step
    rw [formulaRank_ex]
    omega

theorem height_withTuple (body : Proof (p :: extend Γ F) (raise q F)) :
    (withTuple body).height = body.height + 1 + 2 * F.length := by
  rw [withTuple,height_eliminateTuple,height]

theorem rank_withTuple (body : Proof (p :: extend Γ F) (raise q F)) :
    (withTuple body).rank ≤
      max body.rank (max (formulaRank p) (formulaRank q + 1) + 4) := by
  refine (rank_eliminateTuple (intro body)).trans ?_
  rw [rank,formulaRank,formulaRank_raise]
  omega

end Proof
end Q5Bounds.Frontend

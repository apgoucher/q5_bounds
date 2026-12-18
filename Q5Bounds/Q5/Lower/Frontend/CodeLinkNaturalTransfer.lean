import Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptBase

/-! # Applying extensionality to a member of the inductive set -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Line (read read_rank read_ambient)
open Line.Ground (old)
open VonNeumannArithmetic (andF ex empty successor)
open GraphKit (ambient depth)
open RawMemberRepresentative (quotientMember)
open private Line.Ground.specialiseAt from Q5Bounds.Q5.Lower.Frontend.CodeForceMP
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {F : Ctx} {Γ : Assumptions F} {d k n : Nat}

def transferF : HF.Formula 0 :=
  .all (.all (.all (.imp (.mem 0 2) (.imp (.all (andF
    (.imp (.mem 0 1) (.mem 0 2)) (.imp (.mem 0 2) (.mem 0 1)))) (.mem 1 2)))))

def transfer (F : Ctx) : Form F := ambient transferF Fin.elim0

namespace Natural

def iffAt (p q : Form F) := both (p.imp q) (q.imp p)

def every (p : Form (.raw :: F)) : Form F := ((guard top).imp p).forallFreeTop Kind.raw

def contains (x : Raw F) := quotientMember top (old x)

def same (x y : Raw F) := every (iffAt (contains x) (contains y))

theorem ambientCost (a : HF.Formula n) (w : Fin n → Raw F) :
    formulaRank (ambient a w) ≤ 18 + 4*depth a := by
  rw [← read_ambient]
  exact read_rank _ _

theorem specialise (a : HF.Formula (n+1)) (w : Fin n → Raw F) (x : Raw F)
    (small : depth (.all a) ≤ 256)
    (u : Deduction Γ (ambient (.all a) w) 32768 d)
    (v : Deduction Γ (guard x) 32768 d) :
    Deduction Γ (ambient a (Fin.cases x w)) 32768 (d+2) := by
  rw [← read_ambient] at u ⊢
  apply (Line.Ground.specialiseAt a w x u v).enlarge _ le_rfl
  have r := read_rank (.all a) w
  omega

theorem shift (s : Kind) (a : HF.Formula n) (w : Fin n → Raw F) :
    (ambient a w).weakenFree s = ambient a (fun i => (w i).weakenFree s) := by
  rw [Line.Gen.wk,Source.Forcing.Realize.Critical.Local.substAmbient]
  exact congrArg (ambient a) (funext fun i => Line.Gen.wkTerm s (w i))

theorem shiftTransfer (s : Kind) : (transfer F).weakenFree s = transfer (s :: F) := by
  rw [transfer,shift]
  exact congrArg (ambient transferF) (funext fun i => i.elim0)

theorem move {a x y : Raw F}
    (u : Deduction Γ (transfer F) 32768 d)
    (ga : Deduction Γ (guard a) 32768 d)
    (gx : Deduction Γ (guard x) 32768 d)
    (gy : Deduction Γ (guard y) 32768 d)
    (mem : Deduction Γ (quotientMember x a) 32768 d)
    (eq : Deduction Γ (same x y) 32768 d) :
    Deduction Γ (quotientMember y a) 32768 (d+8) := by
  unfold transfer transferF at u
  have p := specialise _ _ a (by decide) u ga
  have q := specialise _ _ y (by decide) p (gy.enlarge le_rfl (by omega))
  have r := specialise _ _ x (by decide) q (gx.enlarge le_rfl (by omega))
  change Deduction Γ ((quotientMember x a).imp ((same x y).imp
    (quotientMember y a))) _ _ at r
  exact ((r.mp mem).mp eq).enlarge (by decide) (by omega)

theorem memPrice (x y : Raw F) : formulaRank (quotientMember x y) ≤ 18 :=
  ambientCost (n:=2) (.mem 0 1) (SetArithmetic.two x y)

end Natural

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end

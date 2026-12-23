import Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionBase

/-! # A strict upper bound for two ranks below a regular level

Ordinal comparison chooses one of the two ranks as a weak upper
bound. The limit clause of regularity raises it once inside the level.
The continuation receives all three membership facts together.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open Q5Bounds.Theory (ordinalFormula)
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF)
open Force (Pf get ap pad carry)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose
open Order.Compose.Joint.Ordinals (Rise chooseBound)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {α β θ j z : Fin n} {Q : HF.Formula n}

private theorem aboveBump (e : EqEnv Γ) (r : Rise Γ α j) (o : Pf Γ (ordinalFormula z) 152)
    (m : Pf Γ (.mem j z) 24) : Pf Γ (.mem α z) 182 := by
  cases r with
  | same => exact pad m (by decide)
  | strict t => exact trans o m t
  | equal h => exact pad (ap (e.mem (e.symm h) (e.refl z)) m) (by decide)

private theorem higher (reg : Pf Γ (regularF θ) 24) (m : Pf Γ (.mem j θ) 24) :
    Hit Γ (ex (andF (.mem j.succ 0) (.mem 0 θ.succ))) 99 := by
  have h := Hit.mk reg (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and,Line.rename_and,Line.rename_and] at h
  have u : Hit Γ (.all (.imp (.mem 0 θ.succ)
    (ex (andF (.mem 1 0) (.mem 0 θ.succ.succ))))) 96 := h.right.right.left
  exact (u.atSlot j).ap m

private def joint (α β θ z : Fin n) :=
  andF (.mem z θ) (andF (.mem α z) (.mem β z))

private theorem pairBound (e : EqEnv Γ) (reg : Pf Γ (regularF θ) 24)
    (l : Rise Γ α j) (r : Rise Γ β j) (m : Pf Γ (.mem j θ) 24) :
    Pf Γ (ex (joint α.succ β.succ θ.succ 0)) (2^101) := by
  let P := andF (.mem j.succ 0) (.mem 0 θ.succ)
  have i := added P Γ
  have a := higher reg m
  have h := carry i (ordOfReg reg)
  rw [renOrd] at h
  have o := ordinalDown h (t:=0) a.opened.right.pf
  have left := aboveBump (e.map i) (l.map i) o a.opened.left.pf
  have right := aboveBump (e.map i) (r.map i) o a.opened.left.pf
  refine pad (a.elim (p:=ex (joint α.succ β.succ θ.succ 0)) (e:=242) ?_
    (of_decide_eq_true rfl)) (by decide)
  exact Goal.witness 0 ((done a.opened.right.pf).leftRight ((done left).leftRight (done right)))

theorem bump (laws : Order.Compose.Joint.Ordinals.Inputs Γ) (reg : Pf Γ (regularF θ) 24)
    (init : Pf Γ (.mem α θ) 24) (lt : Pf Γ (.mem β θ) 24) (q : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (.mem z (f θ)) 24 → Pf Δ (.mem (f α) z) 24 →
        Pf Δ (.mem (f β) z) 24 → Pf Δ (rename f Q) d) : Pf Γ Q (d+2^219) := by
  let P := joint α.succ β.succ θ.succ 0
  let A := HF.Formula.mem α.succ 0
  let B := HF.Formula.mem β.succ 0
  let Ξ := P :: Γ.map (rename Fin.succ)
  have h : Hit Γ (ex P) (2^110+74) := by
    refine ⟨chooseBound laws (ordOfReg reg) init lt (of_decide_eq_true rfl) ?_,
      of_decide_eq_true rfl⟩
    intro Δ e j l r m _
    exact pairBound (laws.ground.equality.weaken e) (reg.weaken e) l r m
  have a : Hit Ξ (andF (.mem 0 θ.succ) (andF A B)) 0 := h.opened
  have i := Force.comp (added P Γ) (Force.comp (Joint.push Ξ A) (Joint.push (A :: Ξ) B))
  have u := body i 0 (extra B (extra A a.left.pf))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have b := (u.inlineProof (extra A a.right.right.pf)).inlineProof a.right.left.pf
  exact pad (h.elim (p:=Q) (done b) q) (by omega)
end Q5Bounds.Frontend.SetProof.CollectBounds
end

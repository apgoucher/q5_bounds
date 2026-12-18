import Q5Bounds.Q5.Lower.Frontend.CodeSetEqApply

/-! # A stronger condition preserves mutual inclusion -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction Force
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private extension from Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

namespace EqLogic

variable {u : Fin n}

theorem transAt (o : Force.Preorder Γ w)
    (hp : Pf Γ (valid w p) 512) (hq : Pf Γ (valid w q) 512)
    (hu : Pf Γ (valid w u) 512) (uq : Pf Γ (edge w u q) 512)
    (qp : Pf Γ (edge w q p) 512) : Pf Γ (edge w u p) (2^239) :=
  pad (ap (ap (ap (ap (ap (o.trans p q u) hp) hq) hu) uq) qp) (by decide)

theorem downIncl (o : Force.Preorder Γ w)
    (hp : Pf Γ (valid w p) 512) (hq : Pf Γ (valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (h : Pf Γ (included w p x y) H) :
    Pf Γ (included w q x y) (2^241) := by
  have i := liftLower Γ w q
  have u : Pf (lower Γ w q) (valid (w.map Fin.succ) 0) 512 :=
    get (.tail _ List.mem_cons_self)
  have v : Pf (lower Γ w q) (edge (w.map Fin.succ) 0 q.succ) 512 :=
    get List.mem_cons_self
  have k := transAt (o.map i) (carryValid i hp) (carryValid i hq) u v (carryEdge i qp)
  exact pad (introLower (atLower (carryIncl i h) u k)) (by decide)

def four (Γ : List (HF.Formula n)) (w : Site n) (p q x y : Fin n) :=
  eqAt w p x y :: edge w q p :: valid w q :: valid w p :: Γ

theorem persist (o : Force.Preorder Γ w) (law : Expansion Γ w)
    (p q x y : Fin n) : Pf Γ ((valid w p).imp ((valid w q).imp ((edge w q p).imp
      ((eqAt w p x y).imp (eqAt w q x y))))) (2^242) := by
  let Δ := four Γ w p q x y
  have i : Force.extend id Γ Δ := keep fun _ hu => .tail _ (.tail _ (.tail _ (.tail _ hu)))
  have o' : Force.Preorder Δ w := o.map i
  have law' : Expansion Δ w := law.map i
  have hp : Pf Δ (valid w p) 512 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have hq : Pf Δ (valid w q) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have qp : Pf Δ (edge w q p) 512 := get (.tail _ List.mem_cons_self)
  have h : Pf Δ (eqAt w p x y) 512 := get List.mem_cons_self
  obtain ⟨a,b⟩ := split law' hp h
  have g := merge law' hq (downIncl o' hp hq qp a) (downIncl o' hp hq qp b)
  apply g.impI.impI.impI.impI.enlarge _ (by decide)
  have h₁ := eqDepth w p x y
  have h₂ := eqDepth w q x y
  simp only [price,depth,edgeDepth,valid,K]
  omega

end EqLogic

theorem eqDown {Ω : List (HF.Formula 1)}
    (o : Force.Preorder (context Ω) site) (h : EqLaw Ω) :
    Pf (context Ω) (descent (.eq 0 1)) (2^242) :=
  EqLogic.persist o h.expand 0 1 2 3

end Q5Bounds.Frontend.SetProof.Atoms
end

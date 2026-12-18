import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDeny

/-! # From ground rows to the quantifier over arbitrary names

To deny a row at an arbitrary index is to deny it below every stronger
condition. Decode the index once under this denial and transport the
denial to the checked representative. A row for that representative
now suffices at any further refinement.
-/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open CodeInduction.ForcedFinish
open SetArithmetic (three)
open GraphKit (depth)
open Force (Pf Site pad ap comp carry checkAt edge carryValid carryEdge)
open DC.First
open Q5Bounds.Choice (solution)
open HeadForcing.Dependent (History atIndex nextLaw)
open Atoms.EqLogic (eqAt memAt)
open Decide (carryCheck)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p q t η R X u i a : Fin n}

private theorem asMem {σ : Fin 5 → Fin n}
    (h : Pf Γ (tr q w.carrier w.order σ (.mem 0 4)) 0) : Pf Γ (memAt w q (σ 0) (σ 4)) 0 := h

private theorem asBot {σ : Fin 5 → Fin n} {d} (h : Pf Γ .bot d) :
    Pf Γ (tr q w.carrier w.order σ .bot) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Dense.map {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (rows : Dense Γ w p η R X u) (j : Force.extend f Γ Δ) :
    Dense Δ (w.map f) (f p) (f η) (f R) (f X) (f u) := by
  intro k Ξ g l
  exact rows (comp j l)

private theorem strongChallenge (rows : Dense Γ w p η R X u) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ct : Pf Γ (checkAt t η) 512)
    (vq : Pf Γ (Force.valid w q) 0) (qp : Pf Γ (edge w q p) 0)
    (mem : Pf Γ (memAt w q i t) 0) :
    Pf Γ (tr q w.carrier w.order (Fin.cases i (tail R X t u)) (ex (ex atIndex)))
      (2^249+2^247+208+10) := by
  refine introAt (d:=2^249+2^247+208) (a:=denial) (b:=.bot) _
    (by decide +kernel) ?_
  intro b Θ h r z hz zq no
  rw [rowMap] at no ⊢
  have oq := pad vq (by decide : 0 ≤ 512)
  have vq' := carryValid r oq
  have vz : Pf Θ (Force.valid (w.map h) z) 512 := pad hz (by decide)
  have zp := chainJoin (O.map r) (carryValid r vp) vq' vz zq (carryEdge r qp)
  have now := lower (A.map r) vq' vz zq (Foundation.carryMem r mem)
  refine asBot (w:=w.map h) (q:=z) ?_
  exact challenge (R:=h R) (X:=h X) (u:=h u) (i:=h i)
    (A.map r) (O.map r) (E.map r) (carryValid r vp) vz zp
    (carryCheck r ct) (pad now (by decide)) no (Dense.map rows r)

private theorem givenRow (rows : Dense Γ w p η R X u) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ct : Pf Γ (checkAt t η) 512)
    (vq : Pf Γ (Force.valid w q) 0) (qp : Pf Γ (edge w q p) 0)
    (mem : Pf Γ (tr q w.carrier w.order (Fin.cases i (tail R X t u)) (.mem 0 4)) 0) :
    Pf Γ (tr q w.carrier w.order (Fin.cases i (tail R X t u)) (ex (ex atIndex)))
      (2^249+2^247+208+10) := by
  have old := asMem (w:=w) (σ:=Fin.cases i (tail R X t u)) mem
  change Pf Γ (memAt w q i t) 0 at old
  exact strongChallenge rows A O E vp ct vq qp old

private theorem one (rows : Dense Γ w p η R X u) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ct : Pf Γ (checkAt t η) 512) (i : Fin n) :
    Pf Γ (tr p w.carrier w.order (Fin.cases i (tail R X t u))
      (.imp (.mem 0 4) (ex (ex atIndex)))) (2^249+2^247+208+10+10) := by
  refine introAt (σ:=Fin.cases i (tail R X t u)) (C:=w.carrier) (D:=w.order)
    (d:=2^249+2^247+208+10) (a:=.mem (0:Fin 5) 4) (b:=ex (ex atIndex))
    p (by decide +kernel) ?_
  intro k Ξ g l q hq qp mem
  have atNew := givenRow (i:=g i) (q:=q) (Dense.map rows l) (A.map l) (O.map l)
    (E.map l) (carryValid l vp) (carryCheck l ct) hq qp
  rw [← rowMap] at atNew
  exact atNew mem

theorem Dense.rows (rows : Dense Γ w p η R X u) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ct : Pf Γ (checkAt t η) 512) :
    Pf Γ (tr p w.carrier w.order (Fin.cases u (three R X t)) nextLaw) (2^249+2^248) := by
  refine pad (introEvery (φ:=.imp (.mem 0 4) (ex (ex atIndex)))
    (d:=2^249+2^247+208+10+10) (by decide +kernel) ?_) (by decide)
  intro m Δ f j i
  have arg : f ∘ Fin.cases u (three R X t) = tail (f R) (f X) (f t) (f u) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun k => k.elim0))))
  rw [arg]
  exact one (Dense.map rows j) (A.map j) (O.map j) (E.map j)
    (carryValid j vp) (carryCheck j ct) i

theorem Dense.solution (rows : Dense Γ w p η R X u) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ct : Pf Γ (checkAt t η) 512)
    (hist : Pf Γ (History w p t X u) (2^249)) :
    Pf Γ (tr p w.carrier w.order (three R X t) solution) (2^250) :=
  emitSolution A O vp hist (Dense.rows rows A O E vp ct)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end

import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionRow
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsRead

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

def Dense (Γ : List (HF.Formula n)) (w : Site n) (q η R X u : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v d a, Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f q)) (2^239) →
      Pf Δ (.mem d (f η)) 24 → Pf Δ (checkAt a d) 24 →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ z s y, Pf Ξ (Force.valid (w.map (g ∘ f)) z) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) z (g v)) (2^239) →
          RowAt Ξ (w.map (g ∘ f)) z (g (f R)) (g (f X)) (g (f u)) (g a) s y →
          Pf Ξ .bot (2^249+2^245)) →
      Pf Δ .bot (2^249+2^247)

private theorem forcedBot {k} {σ : Fin 5 → Fin n} (h : Pf Γ (tr q w.carrier w.order σ .bot) k) : Pf Γ .bot k := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

def denial : HF.Formula 5 := .all (.imp (ex atIndex) .bot)

theorem denyChecked {σ : Fin 4 → Fin n}
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (e : Pf Γ (eqAt w q i a) 512)
    (no : Pf Γ (tr p w.carrier w.order (Fin.cases i σ) denial) 0) :
    Pf Γ (tr q w.carrier w.order (Fin.cases a σ) denial) (2^246) := by
  have self (x : Fin n) : Pf Γ (eqAt w q x x) (2^245) :=
    pad (ap (A.here.refl q x) vq) (by decide)
  have same : EqualAt Γ w q (Fin.cases i σ) (Fin.cases a σ) (2^245) :=
    ⟨Fin.cases (pad e (by decide)) (fun j => self (σ j)),
     Fin.cases (pad (A.symmetry vq e) (by decide)) (fun j => self (σ j))⟩
  have sm : depth denial ≤ 140 := by decide +kernel
  have z := descend (a:=denial) O (.every .arrow) sm vp vq (pad qp (by decide)) no
  exact pad (ap (same.transfer A vq (by decide) sm) z) (by omega)

theorem conclude {s y : Fin n}
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (no : Pf Γ (tr p w.carrier w.order (Fin.cases i (Fin.cases u (three R X t))) denial) (2^246))
    (yes : RowAt Γ w q R X u i s y) : Pf Γ .bot (2^249+2^245) := by
  have sm : depth denial ≤ 140 := by decide +kernel
  have z := descend (a:=denial) O (.every .arrow) sm vp vq qp no
  have r := yes.emit A O vq t
  exact pad (forcedBot (w:=w) (applyAt (a:=denial) (b:=.bot) (by decide +kernel)
    r vq (ap (O.refl q) vq) z)) (by omega)

def tail (R X t u : Fin n) : Fin 4 → Fin n := Fin.cases u (three R X t)

theorem rowMap {m} (f : Fin n → Fin m) (i R X t u : Fin n) :
    f ∘ Fin.cases i (tail R X t u) = Fin.cases (f i) (tail (f R) (f X) (f t) (f u)) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl fun j => j.elim0)))))

theorem challenge (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (E : Order.EqEnv Γ) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^238+6))
    (ct : Pf Γ (checkAt t η) 512) (mem : Pf Γ (memAt w q i t) (2^245))
    (no : Pf Γ (tr q w.carrier w.order (Fin.cases i (tail R X t u)) denial) 0)
    (rows : Dense Γ w p η R X u) : Pf Γ .bot (2^249+2^247+208) := by
  refine HeadForcing.Normal.readMember (e:=2^249+2^247) E O vq ct mem ?_
  intro m Δ f j v d a hv vq' hd ca eq
  have seq := chainJoin (O.map j) (carryValid j vp) (carryValid j vq) hv vq' (carryEdge j qp)
  have h := carryAt j no
  rw [rowMap] at h
  have n' := denyChecked (A.map j) (O.map j) (carryValid j vq) hv vq' eq h
  refine rows j v d a hv (pad seq (by decide)) hd ca ?_
  intro k Ξ g l z s y vz zv yes
  have h' := carryAt l n'
  rw [rowMap] at h'
  exact conclude (t:=g (f t)) (i:=g a) (p:=g v) (q:=z) (R:=g (f R)) (X:=g (f X)) (u:=g (f u))
    ((A.map j).map l) ((O.map j).map l) (carryValid l hv) vz zv h' yes

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end

import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterLink

/-! # Downward closure on retained entries -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Decide Q5Bounds.Choice.SetForcing
variable {q x : Fin n}

def both (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (q t : Fin n) := andF (Atoms.EqLogic.active w q t A) (tr w q (Fin.cases t ρ) P)

private theorem renBoth (f : Fin n → Fin m) :
    rename f (both P w A ρ q t) =
      both P (w.map f) (f A) (f ∘ ρ) (f q) (f t) := by
  have e : f ∘ Fin.cases t ρ = Fin.cases (f t) (f ∘ ρ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [both,Line.rename_and,tr,Line.Ground.renameTranslate,e,both,tr]
  unfold Atoms.EqLogic.active
  rfl

private theorem bothPrice (s : depth P ≤ 9000) (w : Site n) (A : Fin n)
    (ρ : Fin 4 → Fin n) (q t : Fin n) : price (both P w A ρ q t) + 64 ≤ K := by
  have l := factsDepth s w A ρ t t q
  simp only [facts,depth_and] at l
  rw [price,both,depth_and]; unfold K; omega

private theorem lower (E : Order.EqEnv Γ) (o : Force.Preorder Γ w) (d : Force.Laws Γ w)
    (s : depth P ≤ 9000) (v : Pf Γ (Force.valid w q) 512)
    (a : Pf Γ (mark w q z) 24) (u : Pf Γ (facts P w A ρ t z r) 0) :
    Pf Γ (both P w A ρ q t) (2*T) := by
  obtain ⟨c,b,h,k⟩ := split s u
  have e := link E a c
  have l := Force.down d (s.trans (by decide)) (pad b (by decide)) (pad v (by decide))
    (pad e (by decide)) k
  have f : Pf Γ (Atoms.EqLogic.active w q t A) (2^240) := by
    unfold Atoms.EqLogic.active at h ⊢
    exact active_down o b v (pad e (by decide)) h
  have p := bothPrice s w A ρ q t
  exact pad (f.andI l (show price (both P w A ρ q t) ≤ K by omega)) (by unfold T; omega)

private theorem underLabel (E : Order.EqEnv Γ) (o : Force.Preorder Γ w) (d : Force.Laws Γ w)
    (s : depth P ≤ 9000) (v : Pf Γ (Force.valid w q) 512)
    (a : Pf Γ (mark w q z) 24) (u : Pf Γ (label P w A ρ t z) 470024) :
    Pf Γ (both P w A ρ q t) (2*T+48) := by
  let B := facts P (w.map Fin.succ) A.succ (Fin.succ ∘ ρ) t.succ z.succ 0
  have i := Order.added B Γ
  have e : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have b := lower (E.map i) (o.map i) (d.map i) s (carryValid i v) (z:=z.succ) (carry i a) e
  change Pf Γ (ex B) 470024 at u
  apply pad (u.exE (e:=2*T) (q:=both P w A ρ q t) ?_ ?_ (bothPrice s ..)) (by decide)
  · rw [renBoth]; exact b
  · have := labelDepth s w A ρ t z
    change price (label P w A ρ t z) + 64 ≤ K
    unfold price K; omega

theorem extract (E : Order.EqEnv Γ) (o : Force.Preorder Γ w) (d : Force.Laws Γ w)
    (s : depth P ≤ 9000) (g : Pf Γ (spec P w L A ρ h) 0)
    (v : Pf Γ (Force.valid w q) 512)
    (u : Pf Γ (Atoms.EqLogic.active w q t h) 512) :
    Pf Γ (Atoms.EqLogic.active w q t A) (12*T) ∧
    Pf Γ (Select.At w q t ρ P) (12*T) := by
  let B := andF (entry h.succ t.succ 0) (mark (w.map Fin.succ) q.succ 0)
  let X := entry h.succ t.succ 0
  have i := Order.added B Γ
  have b : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have c := carry i g
  rw [renSpec] at c
  have e := entryRows (((E.map i).push X)) s (Order.extra X c)
    (t:=t.succ) (z:=0) (get List.mem_cons_self)
  have a := e.inlineProof (b.left (of_decide_eq_true rfl))
  have l := underLabel (E.map i) (o.map i) (d.map i) s (carryValid i v)
    (b.right (of_decide_eq_true rfl)) a
  have p := bothPrice s w A ρ q t
  have r : price (both P w A ρ q t) ≤ K := by omega
  have k : Pf Γ (both P w A ρ q t) (2*T+96) := by
    unfold Atoms.EqLogic.active at u
    change Pf Γ (ex B) 512 at u
    apply pad (u.exE (e:=2*T+48) (q:=both P w A ρ q t) ?_ (of_decide_eq_true rfl) p) (by decide)
    rw [renBoth]; exact l
  exact ⟨pad (k.left r) (by unfold T; omega),pad (k.right r) (by unfold T; omega)⟩

theorem filtered (E : Order.EqEnv Γ) (o : Force.Preorder Γ w) (d : Force.Laws Γ w)
    (s : depth P ≤ 9000) (g : Pf Γ (spec P w L A ρ h) 0)
    (l : Low Γ w L A ρ P) : Select.Filtered Γ w A h ρ P := by
  refine ⟨?_,fun i => accept s g l i⟩
  intro m Δ f i q t v u
  have a := carry i g
  rw [renSpec] at a
  exact extract (E.map i) (o.map i) (d.map i) s a v u

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end

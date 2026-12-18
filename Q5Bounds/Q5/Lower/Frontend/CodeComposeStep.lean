import Q5Bounds.Q5.Lower.Frontend.CodeComposeCore

/-! # Step projections and pointwise consistency -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

def clause (g s x y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 s.succ) (.imp (coordinateF 0) (.all
    (.imp (test g.succ.succ x.succ.succ 1 0)
      (consistentF g.succ.succ x.succ.succ y.succ.succ 1 0)))))

theorem unpack (k : Pf Γ (stepF g s x y) d) :
    Hit Γ (andF (inLevelF x s)
      (andF (inLevelF y s) (andF (raw x) (clause g s x y)))) d :=
  ⟨k,small (dep_step g s x y)⟩

theorem evalAt (k : Pf Γ (stepF g s x y) d)
    (i : Pf Γ (.mem t s) 0) (c : Pf Γ (coordinateF t) 0) (b : Pf Γ (test g x t r) e) :
    Pf Γ (consistentF g x y t r) (max d e + 80) := by
  have a := (unpack k).right.right.right.atSlot t
  simp only [rename,renCoord,renTest,renCons] at a
  have h := ((a.ap i).ap c).atSlot r
  rw [rename,renTest,renCons] at h
  exact pad (h.ap b).pf (by omega)

theorem build (ix : Pf Γ (inLevelF x s) d) (iy : Pf Γ (inLevelF y s) d)
    (r : Pf Γ (raw x) d)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}, Force.extend σ Γ Δ →
      ∀ t u, Pf Δ (.mem t (σ s)) 0 → Pf Δ (coordinateF t) 0 →
      Pf Δ (test (σ g) (σ x) t u) 0 → Pf Δ (consistentF (σ g) (σ x) (σ y) t u) d) :
    Pf Γ (stepF g s x y) (d+86) := by
  let p := HF.Formula.mem 0 s.succ
  let q := coordinateF (0 : Fin (n+1))
  let Ω := q :: p :: Γ.map (rename Fin.succ)
  let z := test g.succ.succ x.succ.succ 1 0
  let Ξ := z :: Ω.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Ω := fun _ i => .tail _ (added p Γ _ i)
  have a : Pf Ξ (.mem 1 s.succ.succ) 0 :=
    Force.carry (added z Ω) (get (u:=p) (.tail _ List.mem_cons_self))
  have b : Pf Ξ (coordinateF 1) 0 := by
    have h := Force.carry (added z Ω) (get (d:=0) (u:=q) List.mem_cons_self)
    unfold q at h
    rw [renCoord] at h
    exact h
  have t := body (Force.comp j (added z Ω)) 1 0 a b (get List.mem_cons_self)
  have h : Goal Γ (clause g s x y) (d+14) :=
    (done t).imp.all.imp.imp.all
  have m := (done ix).leftRight ((done iy).leftRight ((done r).leftRight h))
  exact pad (m (small (dep_step g s x y))) (by omega)

private theorem identity (_ : Pf Γ (q.imp p) d) : Goal Γ (p.imp p) 2 :=
  (done (get (d:=0) (Γ:=p :: Γ) List.mem_cons_self)).imp

private theorem comp {a b c : HF.Formula n} (r : Pf Γ (b.imp a) d) (s : Pf Γ (c.imp b) d) :
    Goal Γ (c.imp a) (d+4) := by
  have i : Pf (c :: Γ) c 0 := get List.mem_cons_self
  exact (done (ap (extra _ r) (ap (extra _ s) i))).imp.raise (by omega)

theorem consSelf (k : Pf Γ (consistentF g x y t r) d) :
    Pf Γ (consistentF g x x t r) (d+64) := by
  have a := (Hit.mk k (small (dep_con ..))).fresh.fresh
  have h := ((done a.left.pf).leftRight (identity a.right.pf)).all.all
  exact pad (h (small (dep_con ..))) (by omega)

theorem consChain (k : Pf Γ (consistentF g x y t r) d)
    (l : Pf Γ (consistentF g y z t r) d) :
    Pf Γ (consistentF g x z t r) (d+64) := by
  have a := (Hit.mk k (small (dep_con ..))).fresh.fresh
  have b := (Hit.mk l (small (dep_con ..))).fresh.fresh
  have h := ((done a.left.pf).leftRight (comp a.right.pf b.right.pf)).all.all
  exact pad (h (small (dep_con ..))) (by omega)

theorem stepCarry (j : Force.extend σ Γ Δ) (k : Pf Γ (stepF g s x y) d) :
    Pf Δ (stepF (σ g) (σ s) (σ x) (σ y)) d := by
  have a := Force.carry j k
  rw [renameStep] at a
  exact a

theorem stepSelf (h : Pf Γ (stepF g s x y) d) : Pf Γ (stepF g s x x) (d+230) := by
  have a := (unpack h).left.pf
  have b := (unpack h).right.right.left.pf
  refine build (d:=d+144) (pad a (by omega)) (pad a (by omega)) (pad b (by omega)) ?_
  intro m Δ σ j t r i c b
  exact pad (consSelf (evalAt (stepCarry j h) i c b)) (by omega)

end Q5Bounds.Frontend.SetProof.Order.Compose
end

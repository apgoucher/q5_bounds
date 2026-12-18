import Q5Bounds.Q5.Lower.Frontend.ForcingBearingPin

/-! # The fixed part of the graph pins every proposed first head -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (cutF dep_cut)
open Force (Pf K get ap pad carry)
open Order.Compose (Hit Goal done)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {A B C D S W e c q p t y : Fin n}

open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.pf Given.left Given.right Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing

variable {a : Fin 8 → Fin n}

/-- The level set at slot 7 is fixed by the common functional graph. -/
theorem fixed (h : Pf Γ (rename a anchor) d) :
    Pf Γ (.all (.imp (.mem 0 (a 7).succ) (entry (a 0).succ 0 0))) (d+168) ∧
    Pf Γ (functional (a 0)) (d+168) := by
  have b := Given.mk h
    ((depth_rename a anchor).le.trans (anchorDepth.trans (by decide)))
  have g := Given.left (Given.split b)
  have t := Given.right (Given.split g)
  have u := Given.right (Given.split t)
  have v := Given.right (Given.split u)
  have z := Given.right (Given.split (Given.left (Given.split v)))
  have w := Given.right (Given.split (Given.right (Given.split v)))
  exact ⟨pad (Given.pf z) (by omega), Given.pf (Given.left (Given.split w))⟩

private theorem acts (v : Pf Γ (.all (.imp (.mem 0 A.succ) (entry e.succ 0 0))) d)
    (h : Pf Γ (functional e) d) (hp : Pf Γ (.mem p A) 0) (u : Pf Γ (entry e p y) 0) :
    Pf Γ (.eq p y) (d+8) := by
  have f := Hit.mk h (show depth (functional e) ≤ 430 from of_decide_eq_true rfl)
  have a := Hit.mk v (show depth (.all (.imp (.mem 0 A.succ) (entry e.succ 0 0))) ≤ 430
    from of_decide_eq_true rfl)
  have b : Hit Γ ((HF.Formula.mem p A).imp (entry e p p)) (d+2) := a.atSlot p
  have c : Hit Γ ((entry e p p).imp ((entry e p y).imp (.eq p y))) (d+6) :=
    ((f.atSlot p).atSlot p).atSlot y
  exact pad ((c.ap (b.ap hp).pf).ap u).pf (by omega)

private theorem subst (eq : EqEnv Γ) (h : Pf Γ (.eq p y) (d+176))
    (t₀ : Pf Γ (entry W t p) 0) : Pf Γ (entry W t y) (d+534) := by
  let P : HF.Formula 3 := entry 0 1 2
  have a : depth P = 24 := rfl
  have b : Pf Γ ((entry W t p).imp (entry W t y)) (d+176+69+12*depth P) := by
    apply eq.substitute P (a.le.trans (by decide)) (three W t p) (three W t y)
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun _ => ?_) i)
    · exact pad (eq.refl W) (by omega)
    · exact pad (eq.refl t) (by omega)
    · exact h
  exact pad (ap b t₀) (by rw [a]; omega)

/-- It suffices to use the whole fixed level for the initial source.
No validity proof for the initial head is required for this pin. -/
theorem start (eq : EqEnv Γ) (h : Pf Γ (rename a anchor) d) (C S c : Fin n) :
    Pf Γ (test (a 7) C S (a 0) c) (d+556) := by
  apply close (d := d+534)
  intro m Δ f i p t y hp _ _ tp py
  have b := carry i h
  rw [Line.rename_comp] at b
  obtain ⟨v,l⟩ := fixed b
  have same := acts v l (get hp) (get py)
  exact subst (eq.map i) same (get tp)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
end

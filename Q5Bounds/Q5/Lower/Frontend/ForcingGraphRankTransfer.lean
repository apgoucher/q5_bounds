import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapNext
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryUnique
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDouble

/-! # Functions whose graphs are among the registered tests

For a functional binary relation, the input and its image determine
the edge between the outputs. The two outputs may have been chosen
independently. Only the hypotheses about this *one* relation are used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open Source.Forcing.Realize (dcStage)
open Source.Forcing.Realize.Critical (stageDepth)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R L : Fin n}
  {P : HF.Formula 2} {p q : HF.Formula n}

open Premise (atIndex)

open Measure.Pinned (Equality)
open SetArithmetic (three)

def univalent (P : HF.Formula 2) : HF.Formula 0 :=
  .all (.all (.all ((binary P 1 2).imp ((binary P 0 2).imp (.eq 1 0)))))

structure FunctionAt (Γ : List (HF.Formula n)) (E : Fin n) (P : HF.Formula 2) : Prop where
  eq : Order.EqEnv Γ
  sm : depth P ≤ 574
  unique : Pf Γ (rename Fin.elim0 (univalent P)) 0
  send : Pf Γ (registered E (.move P)) 0
  receive : Pf Γ (registered E (.reflect P)) 0

theorem FunctionAt.map (s : FunctionAt Γ E P) (i : Force.extend f Γ Δ) :
    FunctionAt Δ (f E) P := by
  have u := carry i s.unique
  rw [Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
    funext fun a => a.elim0] at u
  exact ⟨s.eq.map i,s.sm,u,renLaw _ i s.send,renLaw _ i s.receive⟩

theorem FunctionAt.eqOf (s : FunctionAt Γ E P)
    (ux : Pf Γ (binary P u x) d) (vx : Pf Γ (binary P v x) h) :
    Pf Γ (.eq u v) (max d h + 8) := by
  have z : depth (univalent P) ≤ 600 := by
    have r := s.sm
    simp only [univalent,depth,binary,depth_rename]; omega
  have t := s.unique
  unfold univalent at t z
  have a := t.specialise x (capGap (z.trans (by decide)))
  have b := a.specialise u (capGap (by simp only [depth] at z ⊢; omega))
  have c := b.specialise v (capGap (by simp only [depth] at z ⊢; omega))
  simp only [rename,renBinary] at c
  have law : Pf Γ ((binary P u x).imp ((binary P v x).imp (.eq u v))) 6 := c
  exact pad (ap (ap law ux) vx) (by omega)

/-- A reflected witness for the defining formula gives access to the
actual output by uniqueness. -/
theorem FunctionAt.close (s : FunctionAt Γ E P)
    (dom : Pf Γ (image E x) d) (ux : Pf Γ (binary P u x) h) :
    Pf Γ (image E u) (max d h + 600) := by
  have r := pullOne (s.sm.trans (by decide)) s.receive dom ux
  let A := Measure.Pinned.ready P E.succ 0 x.succ
  let Θ := A :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ Θ := fun _ i => .tail _ (List.mem_map_of_mem i)
  have i : Pf Θ A 0 := get List.mem_cons_self
  have sa : depth A ≤ 600 := by
    have := s.sm
    simp only [A,Measure.Pinned.ready,binary,depth_and,depth_rename]
    have : depth (image E.succ 0) = 27 := rfl
    omega
  have m := i.left (capGap (sa.trans (by decide)))
  have w := i.right (capGap (sa.trans (by decide)))
  have uu := carry e ux
  rw [renBinary] at uu
  have v := (s.map e).eqOf w uu
  let Q : HF.Formula 2 := image 0 1
  have sub := (s.eq.map e).substitute Q (of_decide_eq_true rfl)
    (d:=max 24 h+8) (two E.succ 0) (two E.succ u.succ)
    (Fin.cases (pad ((s.eq.map e).refl _) (by omega)) (fun _ => v))
  have a : Pf Θ (rename Fin.succ (image E u)) (max 24 h+8+69+12*27+1) :=
    pad (ap sub m) (by have : depth Q = 27 := rfl; omega)
  exact pad (r.exE a (fitsGap (by rw [depth_ex]; change depth A + 3 ≤ _; omega))
    (of_decide_eq_true rfl)) (by omega)

theorem FunctionAt.arrow (s : FunctionAt Γ E P) (xy : Pf Γ (entry E x y) 0)
    (ux : Pf Γ (binary P u x) 0) (vy : Pf Γ (binary P v y) 0) :
    Pf Γ (entry E u v) 1200 := by
  have dom : Pf Γ (image E x) 12 :=
    Deriv.exI (p:=entry E.succ x.succ 0) y xy (of_decide_eq_true rfl)
  refine pad (openImage (s.close dom ux) (p:=entry E u v) (h:=700)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e t ut
  have q := s.map e
  have send := applyTwo (s.sm.trans (by decide)) q.send ut
    (show Pf Δ (entry (f E) (f x) (f y)) 0 from carry e xy)
  have first := send.left (capGap (by
    have := s.sm
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have a := carry e ux
  have b := carry e vy
  rw [renBinary] at a b
  have eq := q.eqOf (ap first a) b
  let Q : HF.Formula 3 := entry 0 1 2
  have j := q.eq.substitute Q (of_decide_eq_true rfl)
    (d:=133) (three (f E) (f u) t) (three (f E) (f u) (f v))
    (Fin.cases (pad (q.eq.refl _) (by decide)) (Fin.cases (pad (q.eq.refl _) (by decide))
      (fun _ => eq)))
  exact pad (ap j ut) (by have : depth Q = 24 := rfl; omega)

/-- The image of the second rank belongs to the domain.  Moving
membership backwards along W → R recovers the original rank in W. -/
theorem FunctionAt.ranks (s : FunctionAt Γ E P)
    (totalAt : Pf Γ (total E R) 0) (back : Pf Γ (covered E R) 0)
    (memLaw : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (wr : Pf Γ (entry E W R) 0) (xy : Pf Γ (entry E x y) 0)
    (yr : Pf Γ (.mem y R) 0)
    (ux : Pf Γ (binary P u x) 0) (vy : Pf Γ (binary P v y) 0) :
    Pf Γ (entry E u v) 1200 ∧ Pf Γ (.mem u W) 1500 ∧ Pf Γ (.mem v R) 800 := by
  have j := s.arrow xy ux vy
  have source : Pf Γ (image E y) 3 :=
    ap (u:=.mem y R) (v:=image E y)
      ((totalAt.allE y).enlarge (of_decide_eq_true rfl) le_rfl) yr
  have dest := s.close source vy
  have vr : Pf Γ (.mem v R) 800 := pad (ap (u:=image E v) (v:=.mem v R)
    ((back.allE v).enlarge (of_decide_eq_true rfl) le_rfl) dest) (by decide)
  have t := applyTwo (P:=.mem 0 1) (by decide) memLaw j (pad wr (by decide))
  have impl : Pf Γ ((HF.Formula.mem v R).imp (.mem u W)) 1324 :=
    t.right (of_decide_eq_true rfl)
  exact ⟨j,pad (ap impl vr) (by decide),vr⟩

theorem FunctionAt.arrowShort (s : FunctionAt Γ E P) (xy : Pf Γ (entry E x y) 0)
    (ux : Pf Γ (binary P u x) 0) (vy : Pf Γ (binary P v y) 0) :
    Pf Γ (entry E u v) 750 := by
  have dom : Pf Γ (image E x) 12 :=
    Deriv.exI (p:=entry E.succ x.succ 0) y xy (of_decide_eq_true rfl)
  refine pad (openImage (s.close dom ux) (p:=entry E u v) (h:=700)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e t ut
  have q := s.map e
  have send := applyTwo (s.sm.trans (by decide)) q.send ut
    (show Pf Δ (entry (f E) (f x) (f y)) 0 from carry e xy)
  have first := send.left (capGap (by
    have := s.sm
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have a := carry e ux
  have b := carry e vy
  rw [renBinary] at a b
  have eq := q.eqOf (ap first a) b
  let Q : HF.Formula 3 := entry 0 1 2
  have j := q.eq.substitute Q (of_decide_eq_true rfl)
    (d:=133) (three (f E) (f u) t) (three (f E) (f u) (f v))
    (Fin.cases (pad (q.eq.refl _) (by decide)) (Fin.cases (pad (q.eq.refl _) (by decide))
      (fun _ => eq)))
  exact pad (ap j ut) (by have : depth Q = 24 := rfl; omega)

/-- Name the intermediate point and its functional value together.
Both first and second edges have height zero for the continuation. -/
theorem FunctionAt.openMiddle (s : FunctionAt Γ E P) (xy : Pf Γ (twoStep E x y) 0)
    (ux : Pf Γ (binary P u x) 0) (vy : Pf Γ (binary P v y) 0)
    (sz : depth p ≤ 750)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z w, Pf Δ (entry (f E) (f x) z) 0 → Pf Δ (entry (f E) z (f y)) 0 →
        Pf Δ (binary P w z) 0 → Pf Δ (entry (f E) (f u) w) 0 →
          Pf Δ (entry (f E) w (f v)) 0 → Pf Δ (rename f p) h) :
    Pf Γ p (h+1020) := by
  apply pad (openStep (p:=p) xy (h:=h+924) sz ?_) (by omega)
  intro m Δ f e z xz zy
  have dom : Pf Δ (image (f E) (f x)) 12 :=
    Deriv.exI (p:=entry (f E).succ (f x).succ 0) z xz (of_decide_eq_true rfl)
  have ux₁ := carry e ux
  rw [renBinary] at ux₁
  apply pad (openImage ((s.map e).close dom ux₁) (h:=h+876) (p:=rename f p)
    (by rw [depth_rename]; exact sz) ?_) (by omega)
  intro r Ω g i w uw
  let j := Force.comp e i
  have a : Pf Ω (entry (g (f E)) (g (f x)) (g z)) 0 := carry i xz
  have b : Pf Ω (entry (g (f E)) (g z) (g (f y))) 0 := carry i zy
  have q := s.map j
  have send := applyTwo (s.sm.trans (by decide)) q.send uw a
  have first := send.left (capGap (by
    have := s.sm
    simp only [depth_and,depth,binary,depth_rename]; omega))
  have ux₂ := carry i ux₁
  have vy₂ := carry j vy
  rw [renBinary] at ux₂ vy₂
  let A := binary P w (g z)
  let B := entry (g (f E)) w (g (f v))
  have pa : Pf Ω A 125 := ap first ux₂
  let e' := Force.addContext Ω A
  have pb : Pf (A :: Ω) B 750 := (q.map e').arrowShort (Order.extra A b)
    (get (.head _)) (Order.extra A vy₂)
  let j' := Force.comp j (Force.comp e' (Force.addContext (A :: Ω) B))
  have r := body j' (g z) w (Order.extra B (Order.extra A a))
    (Order.extra B (Order.extra A b)) (get (.tail _ (.head _)))
    (Order.extra B (Order.extra A uw)) (get (.head _))
  rw [Line.rename_comp]
  exact pad ((r.inlineProof pb).inlineProof pa) (by omega)

theorem FunctionAt.doubleRanks (s : FunctionAt Γ E P)
    (totalAt : Pf Γ (total E R) 0) (back : Pf Γ (covered E R) 0)
    (memLaw : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (wr : Pf Γ (entry E W R) 0) (xy : Pf Γ (twoStep E x y) 0)
    (yr : Pf Γ (.mem y R) 0)
    (ux : Pf Γ (binary P u x) 0) (vy : Pf Γ (binary P v y) 0) :
    Pf Γ (twoStep E u v) 1200 ∧ Pf Γ (.mem u W) 1500 ∧ Pf Γ (.mem v R) 800 := by
  have j : Pf Γ (twoStep E u v) 1200 := by
    apply pad (s.openMiddle xy ux vy (h:=36) (p:=twoStep E u v) (of_decide_eq_true rfl) ?_)
      (by decide)
    intro m Δ f i z w xz zy wz uw wv
    exact introStep uw wv
  have source : Pf Γ (image E y) 3 :=
    ap (u:=.mem y R) (v:=image E y)
      ((totalAt.allE y).enlarge (of_decide_eq_true rfl) le_rfl) yr
  have dest := s.close source vy
  have vr : Pf Γ (.mem v R) 800 := pad (ap (u:=image E v) (v:=.mem v R)
    ((back.allE v).enlarge (of_decide_eq_true rfl) le_rfl) dest) (by decide)
  have inside : Pf (twoStep E u v :: Γ) (.mem u W) 240 :=
    stepInW (E:=E) (R:=R) (y:=v) (Order.extra _ memLaw) (get (.head _))
      (Order.extra _ wr) (Order.extra _ back)
  exact ⟨j,pad (inside.inlineProof j) (by decide),vr⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end

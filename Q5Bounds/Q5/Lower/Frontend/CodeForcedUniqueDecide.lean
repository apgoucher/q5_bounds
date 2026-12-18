import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueInduction

/-! # Deciding an arbitrary index under two fixed iteration clauses

Below a condition forcing that x is numerical, a further condition
identifies x with a live check. Transfer the checked comparison along
that one equality. Keep the endpoint and both graph names fixed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open Force Decide
open Decide.Numericity (Cases)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
attribute [local irreducible] Force.tr checkAt

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b x y : Fin n} {σ : Fin 3 → Fin n}
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Atoms.EqLogic (eqAt)
variable {q t : Fin n}

structure Facts (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  data : Foundation.Data Γ w
  cases : Cases Γ w
  decide : Decisions Γ w
  law : Order.closed n ax ∈ Γ

theorem Facts.map (s : Facts Γ w) (i : Force.extend f Γ Δ) : Facts Δ (w.map f) := by
  have h := i _ s.law
  rw [Order.closed,Line.rename_comp,
    show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun i => i.elim0] at h
  exact ⟨s.data.map i,Numericity.Cases.map s.cases i,Decisions.map s.decide i,h⟩

structure Rows (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ : Fin 3 → Fin n) (d : Nat) : Prop where
  valid : Pf Γ (Force.valid w p) T
  live (i : Fin 3) : Pf Γ (named w (σ i)) T
  first : Pf Γ (tr w p σ base) (T+d)
  step : Pf Γ (tr w p σ advance) (T+d)

theorem Rows.map (r : Rows Γ w p σ d) (i : Force.extend f Γ Δ) :
    Rows Δ (w.map f) (f p) (f ∘ σ) d :=
  ⟨carryValid i r.valid,fun j => carry i (r.live j),carryTr i r.first,carryTr i r.step⟩

theorem Rows.lower (r : Rows Γ w p σ d) (L : Laws Γ w)
    (v : Pf Γ (Force.valid w q) T) (l : Pf Γ (edge w q p) T) : Rows Γ w q σ (d+600) := by
  have e := pad l (Nat.le_add_right T 5)
  refine ⟨v,r.live,?_,?_⟩
  · exact pad (Force.down L (depthBase.trans (by decide)) r.valid v e r.first)
      (by have := depthBase; omega)
  · exact pad (Force.down L (depthAdvance.trans (by decide)) r.valid v e r.step)
      (by have := depthAdvance; omega)

private theorem fits {a b c : HF.Formula n}
    (ha : depth a ≤ 2^248) (hb : depth b ≤ 2^248) (hc : depth c ≤ 202)
    (w : Site n) (p : Fin n) :
    max (max (max K (price (a.imp c))) (price (b.imp (a.imp c))))
      (price ((Force.valid w p).imp (b.imp (a.imp c)))) ≤ K := by
  have e : depth (a.imp c) ≤ 2^248+1 :=
    Nat.add_le_add_right (max_le ha (hc.trans (by decide))) _
  have u : depth (b.imp (a.imp c)) ≤ 2^248+2 :=
    Nat.add_le_add_right (max_le (hb.trans (Nat.le_succ _)) e) _
  have v : depth ((Force.valid w p).imp (b.imp (a.imp c))) ≤ 2^248+3 :=
    Nat.add_le_add_right (max_le (by exact of_decide_eq_true rfl) u) _
  refine max_le (max_le (max_le le_rfl ?_) ?_) ?_ <;> unfold price K <;> omega

theorem checked (s : Facts Γ w) (r : Rows Γ w p σ d) (small : d ≤ T)
    (na : Pf Γ (number a) T) (ck : Pf Γ (checkAt x a) T) (lx : Pf Γ (named w x) T) :
    Pf Γ (target w p σ x) (2^250+33) := by
  let V := Force.valid w p
  let I := tr w p σ base
  let S := tr w p σ advance
  let D := S :: I :: V :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ h))
  have u : Facts D w := s.map i
  have k : Rules D w p σ := ⟨u.data,u.cases,get (.tail _ (.tail _ List.mem_cons_self)),
    get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  have m := atIndex k u.law (Order.extra S (Order.extra I (Order.extra V na)))
    (Order.extra S (Order.extra I (Order.extra V ck))) (Order.extra S (Order.extra I (Order.extra V lx)))
  apply (((m.impI.impI.impI.mp r.valid).mp r.first).mp r.step).enlarge
  · have z := targetDepth w p σ x
    have h := lowTr (a:=base) w p σ (depthBase.trans (by decide))
    have b := lowTr (a:=advance) w p σ (depthAdvance.trans (by decide))
    exact max_le (max_le (max_le (fits b h z w p) le_rfl) le_rfl) le_rfl
  · unfold T at *
    omega

theorem replaceIndex (s : Facts Γ w) (r : Rows Γ w p σ d)
    (lx : Pf Γ (named w x) T) (ly : Pf Γ (named w y) T) (e : Pf Γ (eqAt w p x y) T)
    (old : Pf Γ (target w p σ y) (2^250+33)) :
    Pf Γ (tr w p (Fin.cases x σ) test) (2^250+34) := by
  have h := pad r.valid (Nat.le_add_right T 64)
  have eqs : Congruence Γ w := s.data.congruence
  have left : ∀ i, Pf Γ (named w (Fin.cases x σ i)) (T+64) :=
    Fin.cases (pad lx (by decide)) (fun i => pad (r.live i) (by decide))
  have right : ∀ i, Pf Γ (named w (Fin.cases y σ i)) (T+64) :=
    Fin.cases (pad ly (by decide)) (fun i => pad (r.live i) (by decide))
  have same : ∀ i, Pf Γ (eqAt w p (Fin.cases x σ i) (Fin.cases y σ i)) (2^248) :=
    Fin.cases (pad e (by decide))
      (fun i => Congruence.refl eqs h (pad (r.live i) (by decide)))
  have a := Congruence.relate eqs h left right same
  have t := a.flip.transfer s.data.order eqs le_rfl h (depthTest.le.trans (by decide))
  rw [depthTest] at t
  exact pad (ap t old) (by decide)

theorem refute (s : Facts Γ w) (r : Rows Γ w q σ d) (small : d ≤ 5000)
    (lx : Pf Γ (named w x) T) (num : Pf Γ (tr w q (Fin.cases x σ) (number 0)) (2^248))
    (no : Pf Γ (tr w q (Fin.cases x σ) (N test)) 512) :
    Pf Γ .bot (2^250+183) := by
  have u := num
  rw [Reflection.numeric] at u
  have pick := ap (ap (ap (s.decide (sameContext Γ) q x) r.valid) lx) u
  refine pad (openDecision (goal:=.bot) (d:=2^250+39) (of_decide_eq_true rfl) pick ?_) (by decide)
  intro m Δ f i a y t v l na ck ly eq
  have S := s.map i
  have R := (r.map i).lower S.data.order v l
  have z := checked S R (by unfold T; omega) na ck ly
  have h := replaceIndex (x:=f x) S R (carry i lx) ly eq z
  have neg := carryTr i no
  rw [show f ∘ Fin.cases x σ = Fin.cases (f x) (f ∘ σ) from funext (Fin.cases rfl fun _ => rfl)]
    at neg
  have sm : depth (N test) ≤ B+4 := by rw [depth,depthTest]; decide
  have b := Force.mp sm neg (pad v (by decide)) (pad l (by decide)) h
  unfold tr at b
  exact b

theorem atName (s : Facts Γ w) (r : Rows Γ w p σ d) (small : d ≤ 4400)
    (lx : Pf Γ (named w x) T) (num : Pf Γ (tr w p (Fin.cases x σ) (number 0)) 512) :
    Pf Γ (tr w p (Fin.cases x σ) test) (2^250+196) := by
  have sm : depth (N (N test)) ≤ B+4 := by simp only [depth,depthTest]; decide
  have nn : Pf Γ (tr w p (Fin.cases x σ) (N (N test))) (2^250+193) := by
    refine belowI (a:=N test) (b:=.bot) (d:=2^250+183) sm ?_
    intro m Δ f i q v l no
    have h := s.map i
    have u := r.map i
    have t := u.lower h.data.order (pad v (by decide)) (pad l (by decide))
    have z := decisionDown h.data.order (u:=number (0 : Fin 4)) (of_decide_eq_true rfl) (pad u.valid (by decide))
      t.valid (pad l (by decide)) (pad (carryTr i num) (by decide))
    rw [show f ∘ Fin.cases x σ = Fin.cases (f x) (f ∘ σ) from funext (Fin.cases rfl fun _ => rfl)]
      at no z
    have b := refute h t (by omega) (carry i lx) z no
    unfold tr
    exact b
  have z := feed (a:=test) (σ:=Fin.cases x σ) (d:=T+80*depth test+80) s.data.order r.valid
    sm (depthTest.le.trans (by decide)) nn
    (fun l v t => stable l v (depthTest.le.trans (by decide)) t)
  rw [depthTest] at z
  exact pad z (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
end

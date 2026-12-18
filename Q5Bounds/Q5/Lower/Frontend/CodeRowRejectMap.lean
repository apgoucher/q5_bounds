import Q5Bounds.Q5.Lower.Frontend.CodeRowExchange

/-! # Monotone subformula replacements in the ordinary row calculus

Use the final depth bound to pay for all intermediate formulas, even
when the local matrix sits under several bounded quantifiers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Children (D cap)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q r : HF.Formula n}

structure Lift (p q : HF.Formula n) (d : Nat) : Prop where
  mono : depth p ≤ depth q
  run (Γ : List (HF.Formula n)) : depth q ≤ 2^245 → D (p :: Γ) q d

namespace Lift

private theorem ax (i : p ∈ Γ) : D Γ p 0 := (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl

private theorem ap (u : D Γ (p.imp q) d) (v : D Γ p e) : D Γ q (max d e+1) :=
  (u.mp v).enlarge (max_le le_rfl le_rfl) le_rfl

private theorem room (h : depth p ≤ 2^245) : price p ≤ cap := by
  unfold price cap
  omega

theorem use (a : Lift p q d) (u : D Γ p e) (hq : depth q ≤ 2^245) :
    D Γ q (e+d) := (a.run Γ hq).inlineProof u

theorem chain (a : Lift p q d) (b : Lift q r e) : Lift p r (d+e) :=
  ⟨a.mono.trans b.mono,fun Γ h => b.use (a.run Γ (b.mono.trans h)) h⟩

theorem reindex (a : Lift p q d) (f : Fin n → Fin m) :
    Lift (rename f p) (rename f q) d := by
  refine ⟨by rw [depth_rename,depth_rename]; exact a.mono,?_⟩
  intro Γ h
  rw [depth_rename] at h
  apply ((a.run [] h).subst f).weaken
  intro v hv
  obtain rfl := List.mem_singleton.mp hv
  exact List.mem_cons_self

private theorem depthOr (p q : HF.Formula n) :
    depth (orF p q) = max (depth p + 1) (depth q) + 1 := by
  change depth (.imp (.imp p .bot) q) = _
  simp only [depth,Nat.max_zero]

theorem left (p q : HF.Formula n) : Lift p (orF p q) 13 := by
  refine ⟨by rw [depthOr]; omega,?_⟩
  intro Γ h
  rw [depthOr] at h
  let no := p.imp .bot
  have l : D (no :: p :: Γ) no 0 := ax List.mem_cons_self
  have v : D (no :: p :: Γ) p 0 := ax (.tail _ List.mem_cons_self)
  have t : D (q.imp .bot :: no :: p :: Γ) .bot 1 :=
    (ap l v).weaken fun _ i => .tail _ i
  apply t.impI.classical.impI.enlarge _ le_rfl
  simp only [no,price,depth,cap]
  omega

theorem right (p q : HF.Formula n) : Lift q (orF p q) 2 := by
  refine ⟨by rw [depthOr]; omega,?_⟩
  intro Γ h
  have v : D (p.imp .bot :: q :: Γ) q 0 := ax (.tail _ List.mem_cons_self)
  exact v.impI.enlarge (max_le le_rfl (room h)) le_rfl

theorem arrow (a : Lift p q d) (r : HF.Formula n) :
    Lift (r.imp p) (r.imp q) (d+3) := by
  have b := a.mono
  refine ⟨by simp only [depth]; omega,?_⟩
  intro Γ h
  have f : D (r :: r.imp p :: Γ) (r.imp p) 0 := ax (.tail _ List.mem_cons_self)
  have t := a.use (ap f (ax List.mem_cons_self)) (by rw [depth] at h; omega)
  exact t.impI.enlarge (max_le le_rfl (room h)) (by omega)

theorem andL (a : Lift p q d) (r : HF.Formula n) :
    Lift (andF p r) (andF q r) (d+48) := by
  have b := a.mono
  refine ⟨by simp only [depth_and]; omega,?_⟩
  intro Γ h
  have f : D (andF p r :: Γ) (andF p r) 0 := ax List.mem_cons_self
  have c : price (andF p r) ≤ cap := room (by rw [depth_and] at h ⊢; omega)
  have t := a.use (f.left c) (by rw [depth_and] at h; omega)
  exact (t.andI (f.right c) (room h)).enlarge le_rfl (by omega)

theorem andR (a : Lift p q d) (r : HF.Formula n) :
    Lift (andF r p) (andF r q) (d+48) := by
  have b := a.mono
  refine ⟨by simp only [depth_and]; omega,?_⟩
  intro Γ h
  have f : D (andF r p :: Γ) (andF r p) 0 := ax List.mem_cons_self
  have c : price (andF r p) ≤ cap := room (by rw [depth_and] at h ⊢; omega)
  have t := a.use (f.right c) (by rw [depth_and] at h; omega)
  exact ((f.left c).andI t (room h)).enlarge le_rfl (by omega)

theorem orL (a : Lift p q d) (r : HF.Formula n) :
    Lift (orF p r) (orF q r) (d+6) := by
  have b := a.mono
  refine ⟨by simp only [depthOr]; omega,?_⟩
  intro Γ h
  have h' := h
  rw [depthOr] at h'
  let Δ := q.imp .bot :: orF p r :: Γ
  have f : D Δ ((p.imp .bot).imp r) 0 := ax (.tail _ List.mem_cons_self)
  have t : D (p :: Δ) (q.imp .bot) 0 := ax (.tail _ List.mem_cons_self)
  have u := (ap t (a.run Δ (by omega))).impI
  apply (f.mp u).impI.enlarge _ (by omega)
  simp only [price,depth,cap]
  omega

variable {x y : HF.Formula (n+1)}

theorem universal (a : Lift x y d) : Lift (.all x) (.all y) (d+6) := by
  have b := a.mono
  refine ⟨by simp only [depth]; omega,?_⟩
  intro Γ h
  have f : D (.all x :: Γ) (.all x) 0 := ax List.mem_cons_self
  have c : price (.all x) ≤ cap := room (by rw [depth] at h ⊢; omega)
  have t := a.use (f.fresh.enlarge (max_le le_rfl c) le_rfl) (by rw [depth] at h; omega)
  exact t.allI.enlarge (max_le le_rfl (room h)) (by omega)

theorem exist (a : Lift x y d) : Lift (ex x) (ex y) (d+60) := by
  have b := a.mono
  refine ⟨by simp only [depth_ex]; omega,?_⟩
  intro Γ h
  have f : D (ex x :: Γ) (ex x) 0 := ax List.mem_cons_self
  have t := a.run ((ex x :: Γ).map (rename Fin.succ)) (by rw [depth_ex] at h; omega)
  apply (f.exE (t.exFresh (room h)) ?_ ?_).enlarge le_rfl (by omega)
  all_goals simp only [price,depth_ex,cap] at h ⊢; omega

end Lift
end Q5Bounds.Frontend.SetProof.Row.Rejection
end

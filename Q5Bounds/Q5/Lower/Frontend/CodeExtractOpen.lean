import Q5Bounds.Q5.Lower.Frontend.CodeSetSearch
import Q5Bounds.Q5.Lower.Frontend.CodeSetBase

/-! # Opening a forced existential in a set deduction

The fresh name and stronger condition stay inside the scope of a refutation.
The witness step only uses the order laws on valid conditions.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)

variable {n m r d e : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula m)} {w : Site n} {p q t : Fin n}
  {σ : Fin r → Fin n} {u : HF.Formula (r+1)}

theorem refineEdge (o : Preorder Γ w)
    (hp : Pf Γ (valid w p) T) (hq : Pf Γ (valid w q) T) (ht : Pf Γ (valid w t) T)
    (tq : Pf Γ (edge w t q) T) (qp : Pf Γ (edge w q p) (T+5)) :
    Pf Γ (edge w t p) (T+6) :=
  pad (ap (ap (ap (ap (ap (o.trans p q t) hp) hq) ht) tq) qp) (by unfold T; omega)

private theorem applyReflexive {a : HF.Formula r} (o : Preorder Γ w)
    (hp : Pf Γ (valid w p) T) (bound : depth (N a) ≤ B+4)
    (h : Pf Γ (tr w p σ (N a)) e) (pos : Pf Γ (tr w p σ a) d) :
    Pf Γ .bot (max (max e d) T + 6) := by
  have link : Pf Γ (edge w p p) (T+1) := pad (ap (o.refl p) hp) (by unfold T; omega)
  have clash := mp (a:=a) (b:=.bot) bound h
    (pad hp (by omega : T ≤ max d (T+1))) (pad link (by omega)) (pad pos (by omega))
  exact pad clash (by omega)

/-- Open the two binders of the forcing test for an existential. -/
theorem refuteEx (o : Preorder Γ w) (v : Pf Γ (valid w p) T)
    (small : depth (ex u) ≤ B+4)
    (h : Pf Γ (tr w p σ (ex u)) e)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      extend f Γ Δ → ∀ x q, Pf Δ (named (w.map f) x) T →
      Pf Δ (valid (w.map f) q) T → Pf Δ (edge (w.map f) q (f p)) T →
      Pf Δ (tr (w.map f) q (Fin.cases x (f ∘ σ)) u) T → Pf Δ .bot d) :
    Pf Γ .bot (max (max e d) T + 22) := by
  let w' := w.map Fin.succ
  let Γ' := binder Γ w
  let τ : Fin (r+1) → Fin (n+1) := Fin.cases (0 : Fin (n+1)) (Fin.succ ∘ σ)
  have i := intoBinder Γ w
  have j := intoBelow Γ' w' p.succ τ u
  have live := carry j (topName Γ w)
  have step := topForced Γ' w' p.succ τ u
  have shift : Fin.succ ∘ τ =
      Fin.cases (Fin.succ 0) ((Fin.succ ∘ Fin.succ) ∘ σ) :=
    funext (Fin.cases rfl (fun _ => rfl))
  rw [shift] at step
  have bad := body (comp i j) _ _ live (topValid Γ' w' p.succ τ u)
    (topEdge Γ' w' p.succ τ u) step
  change depth (N (.all (N u))) ≤ B+4 at small
  have room : depth (N u) ≤ B+4 := by simp only [depth] at small ⊢; omega
  have no := impI (Γ:=Γ') (w:=w') (p:=p.succ) (σ:=τ) (a:=u) (b:=.bot) room bad
  have all := allI (Γ:=Γ) (w:=w) (p:=p) (σ:=σ) (u:=N u)
    (by simp only [depth] at small ⊢; omega) no
  exact pad (applyReflexive (a:=.all (N u)) o v small h all) (by omega)

/-- Universal formulas with an implication body persist by transitivity alone. -/
theorem descendUniversal {a b : HF.Formula (r+1)} (o : Preorder Γ w)
    (hp : Pf Γ (valid w p) T) (hq : Pf Γ (valid w q) T) (qp : Pf Γ (edge w q p) T)
    (small : depth (.all (.imp a b)) ≤ B+4)
    (h : Pf Γ (tr w p σ (.all (.imp a b))) T) :
    Pf Γ (tr w q σ (.all (.imp a b))) (T+32) := by
  let Γ' := binder Γ w
  let w' := w.map Fin.succ
  let τ : Fin (r+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ σ)
  have i := intoBinder Γ w
  have j := intoBelow Γ' w' q.succ τ a
  have step := allE small (carryTr i h) (topName Γ w)
  have v := topValid Γ' w' q.succ τ a
  have link := refineEdge (o.map (comp i j))
    (carryValid (comp i j) hp) (carryValid (comp i j) hq) v
    (topEdge Γ' w' q.succ τ a) (pad (carryEdge (comp i j) qp) (by omega))
  have room : depth (.imp a b) ≤ B+4 := by rw [depth] at small; omega
  have hit := mp room (carryTr j step) (pad v (Nat.le_add_right T 6)) link
    (pad (topForced Γ' w' q.succ τ a) (by omega))
  have arrow := impI (Γ:=Γ') (w:=w') (p:=q.succ) (σ:=τ) room hit
  exact pad (allI small arrow) (by omega)

variable {a b : HF.Formula r}

/-- Split a forced conjunction with the two forcing tests in adjacent conditions. -/
theorem refutePair (o : Preorder Γ w) (v : Pf Γ (valid w p) T)
    (small : depth (andF a b) ≤ B+4)
    (h : Pf Γ (tr w p σ (andF a b)) T)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      extend f Γ Δ → ∀ q t, Pf Δ (valid (w.map f) q) T →
      Pf Δ (valid (w.map f) t) T → Pf Δ (edge (w.map f) q (f p)) T →
      Pf Δ (edge (w.map f) t q) T →
      Pf Δ (tr (w.map f) q (f ∘ σ) a) T →
      Pf Δ (tr (w.map f) t (f ∘ σ) b) T → Pf Δ .bot d) :
    Pf Γ .bot (max d T + 26) := by
  let Γ' := below Γ w p σ a
  let w' := w.map Fin.succ
  let τ := Fin.succ ∘ σ
  have i := intoBelow Γ w p σ a
  have j := intoBelow Γ' w' 0 τ b
  have older := carryValid j (topValid Γ w p σ a)
  have before := carryEdge j (topEdge Γ w p σ a)
  have first := carryTr j (topForced Γ w p σ a)
  have bad := body (comp i j) (Fin.succ 0) 0 older
    (topValid Γ' w' 0 τ b) before (topEdge Γ' w' 0 τ b) first (topForced Γ' w' 0 τ b)
  change depth (N (.imp a (N b))) ≤ B+4 at small
  have room : depth (.imp a (N b)) ≤ B+4 := by rw [depth] at small; omega
  have no := impI (Γ:=Γ') (w:=w') (p:=0) (σ:=τ) (a:=b) (b:=.bot)
    (by change depth (N b) ≤ B+4; rw [depth] at room; omega) bad
  have arrow := impI (Γ:=Γ) (w:=w) (p:=p) (σ:=σ) room no
  exact pad (applyReflexive (a:=.imp a (N b)) o v small h arrow) (by omega)

end Q5Bounds.Frontend.SetProof.Force
end

/-! # Eliminating one forced numerical existential

The input body can be any formula within the depth cap. Neither atomic
regularity nor a rule for equality of names is needed to reach this point.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

variable {n r d e : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
  {σ : Fin r → Fin n} {u : HF.Formula (r+1)} {goal : HF.Formula n}

private theorem refuteSomeNat (o : Preorder Γ w) (v : Pf Γ (valid w p) T)
    (small : depth (Search.someNat u) ≤ B+4)
    (h : Pf Γ (tr w p σ (Search.someNat u)) e)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      extend f Γ Δ → ∀ x q, Pf Δ (named (w.map f) x) (T+64) →
      Pf Δ (valid (w.map f) q) (T+64) → Pf Δ (edge (w.map f) q (f p)) (T+64) →
      Pf Δ (tr (w.map f) q (Fin.cases x (f ∘ σ)) (number 0)) (T+64) →
      Pf Δ (tr (w.map f) q (Fin.cases x (f ∘ σ)) u) (T+64) → Pf Δ .bot d) :
    Pf Γ .bot (max (max e d) T + 48) := by
  have pair : depth (andF (number 0) u) ≤ B+4 := by
    rw [Search.someNat,depth_ex] at small
    omega
  apply pad (d:=max (max e (max d T + 26)) T + 22) _ (by omega)
  apply refuteEx (u:=andF (number 0) u) (d:=max d T+26) o v small h
  intro m Δ f i x q live hq qp conj
  apply refutePair (d:=d) (o.map i) hq pair conj
  intro l Λ g j y t hy ht yq ty num hit
  have order := o.map (comp i j)
  have old := carryValid j hq
  have older := carryValid (comp i j) v
  have before := carryEdge j qp
  have yp := refineEdge order older old hy yq (pad before (by omega))
  have link := ap (ap (ap (ap (ap (order.trans (g (f p)) y t) older) hy) ht) ty) yp
  have room : depth (number (0 : Fin (r+1))) ≤ B+4 := by
    rw [depth_and] at pair
    omega
  have guard := descendUniversal order hy ht ty room num
  have shift : g ∘ Fin.cases x (f ∘ σ) =
      Fin.cases (g x) ((g ∘ f) ∘ σ) := funext (Fin.cases rfl (fun _ => rfl))
  rw [shift] at guard hit
  have live' := carry j live
  exact body (comp i j) (g x) t (pad live' (by omega)) (pad ht (by omega))
    (pad link (by unfold T; omega)) (pad guard (by omega)) (pad hit (by omega))

/-- It suffices to prove the conclusion with a live witness and a single
stronger valid condition forcing both the numeric guard and the body. -/
theorem openSomeNat (o : Preorder Γ w) (v : Pf Γ (valid w p) T)
    (small : depth (Search.someNat u) ≤ B+4) (room : price goal + 8 ≤ K)
    (h : Pf Γ (tr w p σ (Search.someNat u)) e)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      extend f Γ Δ → ∀ x q, Pf Δ (named (w.map f) x) (T+64) →
      Pf Δ (valid (w.map f) q) (T+64) → Pf Δ (edge (w.map f) q (f p)) (T+64) →
      Pf Δ (tr (w.map f) q (Fin.cases x (f ∘ σ)) (number 0)) (T+64) →
      Pf Δ (tr (w.map f) q (Fin.cases x (f ∘ σ)) u) (T+64) →
      Pf Δ (rename f goal) d) :
    Pf Γ goal (max (max e d) T + 96) := by
  have i : extend id Γ (N goal :: Γ) := by
    intro a ha
    rw [renameId]
    exact .tail _ ha
  have no : Pf (N goal :: Γ) (N goal) 0 := get List.mem_cons_self
  have bad : Pf (N goal :: Γ) .bot (max (max e (d+1)) T + 48) := by
    apply refuteSomeNat (d:=d+1) (o.map i) (carryValid i v) small (carryTr i h)
    intro m Δ f j x q live hq qp num hit
    have yes := body (comp i j) x q live hq qp num hit
    have deny : Pf Δ (N (rename f goal)) 0 := carry j no
    exact pad (ap deny yes) (by omega)
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [price,depth,Nat.max_zero] at room ⊢
  omega

end Q5Bounds.Frontend.SetProof.Force
end

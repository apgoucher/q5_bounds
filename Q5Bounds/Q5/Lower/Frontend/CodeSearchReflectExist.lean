import Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectFinish

/-! # Removing an implicit numerical guard

A graph witness is an unrestricted set variable. On the ground side,
its graph implies the numeral test. On the forcing side, a stronger
condition can decide the witness once the same test has been forced.
This permits the ordinary existential binder in the term graph without
altering the syntax of the compiler. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {σ τ : Fin r → Fin n}
    {x y p q t z : Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}
    {P Q : HF.Formula n}
attribute [local irreducible] Force.tr

open Atoms.EqLogic (eqAt)
private theorem moveHead (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (v : Pf Γ (Force.valid w t) T)
    (nx : Pf Γ (named w x) T) (ny : Pf Γ (named w y) T)
    (e : Pf Γ (eqAt w t x y) T) (small : depth u ≤ 2^244) :
    Pf Γ ((tr w t (Fin.cases x τ) u).imp (tr w t (Fin.cases y τ) u)) (2^251) := by
  have h := pad v (Nat.le_add_right T 64)
  have l₀ : ∀ i, Pf Γ (named w (Fin.cases x τ i)) (T+64) :=
    Fin.cases (pad nx (by decide)) (fun i => pad (j.live i) (by decide))
  have l₁ : ∀ i, Pf Γ (named w (Fin.cases y τ i)) (T+64) :=
    Fin.cases (pad ny (by decide)) (fun i => pad (j.live i) (by decide))
  have e' : ∀ i, Pf Γ (eqAt w t (Fin.cases x τ i) (Fin.cases y τ i)) (2^248) :=
    Fin.cases (pad e (by decide))
      (fun i => Congruence.refl s.eqs h (pad (j.live i) (by decide)))
  have a := Congruence.relate s.eqs h l₀ l₁ e'
  exact pad (a.transfer s.laws s.eqs le_rfl h (small.trans (by decide))) (by omega)

def Out (Γ : List (HF.Formula n)) (w : Site n) (u : HF.Formula (r+1)) : Prop :=
  depth u ≤ T →
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
  ∀ {σ τ : Fin r → Fin m}, Args Δ (w.map f) σ τ →
  (∀ x, Pf Δ (rename (Fin.cases x σ) u) T → Pf Δ (number x) (2^251)) ∧
  (∀ p x, Pf Δ (Force.valid (w.map f) p) T → Pf Δ (named (w.map f) x) T →
    Pf Δ (tr (w.map f) p (Fin.cases x τ) u) T →
    Pf Δ (tr (w.map f) p (Fin.cases x τ) (number 0)) (2^251))

theorem Out.map (h : Out Γ w u) (i : Force.extend f Γ Δ) : Out Δ (w.map f) u := by
  intro z m Δ f j
  exact h z (Force.comp i j)

private theorem decideWitness (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (sm : depth u ≤ T) (ih : Agrees Γ w u) (v : Pf Γ (Force.valid w p) T)
    (nx : Pf Γ (named w x) T)
    (num : Pf Γ (tr w p (Fin.cases x τ) (number 0)) (2^251))
    (h : Pf Γ (tr w p (Fin.cases x τ) u) T) :
    Pf Γ (rename σ (ex u)) (cost u+159) := by
  rw [numeric] at num
  have law := s.decide (sameContext Γ) p x
  have pick := ap (ap (ap law v) nx) num
  have room : price (rename σ (ex u))+64 ≤ K := by
    rw [price,depth_rename,depth_ex]
    unfold K
    unfold T at sm
    omega
  apply pad (d:=max (cost u+15) (2^251+1)+144) _ (by unfold cost; omega)
  apply openDecision (d:=cost u+15) room pick
  intro m Δ f ext z y t vt l a b c eq
  have h' := carryTr ext h
  have e : f ∘ Fin.cases x τ = Fin.cases (f x) (f ∘ τ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [e] at h'
  have k := decisionDown (Laws.map s.laws ext) sm (pad (carryValid ext v) (by decide))
    vt l (pad h' (by decide))
  have r := (j.map ext).bind a c b
  have flip := moveHead (s.map ext) (j.map ext) vt (carry ext nx) c
    (x:=f x) (y:=y) eq sm
  have ans := ap (ih sm ext vt r).down (ap flip k)
  rw [Line.rename_comp,Line.rename_ex]
  apply pad (d:=cost u+2+12) _ (by omega)
  refine Deriv.exI z ?_ (by rw [price,depth_ex,depth_rename]; unfold K; unfold T at sm; omega)
  rw [Line.rename_comp,show atSlot z ∘ Fin.cases 0 (Fin.succ ∘ (f ∘ σ)) = Fin.cases z (f ∘ σ)
    from funext (Fin.cases rfl fun _ => rfl)]
  exact pad ans (by unfold cost; omega)

private theorem forceWitness (s : SiteRules Γ w) (sm : depth (ex u) ≤ T)
    (v : Pf Γ (Force.valid w p) T) (l : Pf Γ (named w y) T)
    (h : Pf Γ (tr w p (Fin.cases y τ) u) (cost u+1)) :
    Pf Γ (tr w p τ (ex u)) (cost u+22) := by
  let A := HF.Formula.all (N u)
  have k : depth A ≤ B+4 := by
    rw [depth_ex] at sm
    simp only [A,depth]
    unfold T at sm
    unfold B
    omega
  have z : depth u ≤ 2^244 := by rw [depth_ex] at sm; unfold T at sm; omega
  have lim : depth (N u) ≤ B+4 := by simp only [depth]; unfold B; omega
  have r : Pf Γ (tr w p τ (ex u)) (max (2^248+15) (cost u+1)+3) := by
    apply feed (a:=ex u) (d:=2^248+15) s.laws v (z.trans (by decide))
      (sm.trans (by decide)) h
    intro D laws v h
    have g := intoBelow D w p τ A
    have q := topValid D w p τ A
    have no := topForced D w p τ A
    have e := topEdge D w p τ A
    have a := Force.allE (x:=y.succ) k no (carry (Force.comp (addContext Γ _) g)
      l)
    have h' := carryTr g h
    have map : Fin.succ ∘ Fin.cases y τ = Fin.cases y.succ (Fin.succ ∘ τ) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [map] at h'
    have j := decisionDown (Laws.map laws g) z (pad (carryValid g v) (by decide)) q e
      (pad h' (by decide))
    have clash := Force.mp lim a (pad q (by decide))
      (pad (Force.self (Laws.map laws g) q) (by decide)) j
    exact Force.impI (a:=A) (b:=.bot) (sm.trans (by decide)) (by unfold tr at clash ⊢; exact clash)
  exact pad r (by unfold cost; omega)

private theorem supplyWitness (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (sm : depth (ex u) ≤ T) (ih : Agrees Γ w u) (v : Pf Γ (Force.valid w p) T)
    (h : Pf Γ (rename (Fin.cases x σ) u) T) (i : Pf Γ (number x) T) :
    Pf Γ (tr w p τ (ex u)) (cost u+70) := by
  let R := representative (w.map Fin.succ) p.succ x.succ 0
  have f := Order.added R Γ
  have k := s.numbers (sameContext Γ) p x v i
  have low : depth u ≤ T := by rw [depth_ex] at sm; omega
  obtain ⟨c,l,_⟩ := splitRep (w:=w.map Fin.succ) (p:=p.succ) (x:=x.succ) (y:=0)
    (get (u:=R) (Γ:=R :: Γ.map (rename Fin.succ)) List.mem_cons_self)
  have a := carry f i
  rw [Line.rename_number] at a
  have m := carry f h
  rw [Line.rename_comp,show Fin.succ ∘ Fin.cases x σ = Fin.cases x.succ (Fin.succ ∘ σ)
    from funext (Fin.cases rfl fun _ => rfl)] at m
  have b := ap (ih low f (carryValid f v) ((j.map f).bind a l c)).up m
  have d := forceWitness (s.map f) sm (carryValid f v) l
    (τ:=Fin.succ ∘ τ) (pad b (by unfold T cost; omega))
  have e : price (cover w p x)+64 ≤ K := by
    have u₀ := repDepth (w.map Fin.succ) p.succ x.succ 0
    rw [price,cover,depth_ex]
    unfold K
    omega
  have r : price (tr w p τ (ex u))+64 ≤ K := by
    have u₀ := lowTr w p τ sm
    unfold price K
    omega
  apply pad (d:=max (2^252) (cost u+22)+48) _ (by unfold cost; omega)
  refine k.exE ?_ e r
  rw [tr,Line.Ground.renameTranslate]
  unfold tr at d
  exact d

private theorem putExists (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (sm : depth (ex u) ≤ T) (ih : Agrees Γ w u) (v : Pf Γ (Force.valid w p) T)
    (t : Out Γ w u) (h : Pf Γ (rename σ (ex u)) 0) :
    Pf Γ (tr w p τ (ex u)) (cost u+121) := by
  let U := rename (Fin.cases 0 (Fin.succ ∘ σ)) u
  let D := U :: Γ.map (rename Fin.succ)
  have f := Order.added U Γ
  have z : depth u ≤ T := by rw [depth_ex] at sm; omega
  have m := (t z f (j.map f)).1 0 (get (u:=U) List.mem_cons_self)
  have g := Force.comp f (addContext D (number 0))
  have x := supplyWitness (s.map g) (j.map g) sm (ih.map g) (carryValid g v)
    (x:=0) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have a : Pf D (rename Fin.succ (tr w p τ (ex u))) (cost u+73) := by
    have b := lowTr (w.map Fin.succ) p.succ (Fin.succ ∘ τ) sm
    have c := introPf x (of_decide_eq_true rfl) b
    rw [tr,Line.Ground.renameTranslate]
    unfold tr at c
    exact pad (ap c m) (by unfold cost; omega)
  have e := lowTr w p τ sm
  rw [Line.rename_ex] at h
  exact pad (h.exE a (by rw [price,depth_ex,depth_rename]; unfold K; unfold T at sm z; omega)
    (by unfold price K; omega)) (by omega)

private theorem readExists (s : SiteRules Γ w) (o : Force.Preorder Γ w) (j : Args Γ w σ τ)
    (sm : depth (ex u) ≤ T) (ih : Agrees Γ w u) (v : Pf Γ (Force.valid w p) T)
    (t : Out Γ w u) (h : Pf Γ (tr w p τ (ex u)) 0) :
    Pf Γ (rename σ (ex u)) (cost u+192) := by
  let G := rename σ (ex u)
  let D := N G :: Γ
  have no : Pf D (N G) 0 := get List.mem_cons_self
  have z : depth u ≤ T := by rw [depth_ex] at sm; omega
  have i := addContext Γ (N G)
  have bad : Pf D .bot (cost u+182) := by
    apply pad (d:=max (max 0 (cost u+160)) T+22) _ (by unfold cost T; omega)
    apply refuteEx (d:=cost u+160) (o.map i) (carryValid i v)
      (sm.trans (by decide)) (carryTr i h)
    intro m Δ f l y q ny vq _ fact
    have e := Force.comp i l
    have num := (t z e (j.map e)).2 q y vq ny fact
    have hit := decideWitness (s.map e) (j.map e) z (ih.map e) vq ny num fact
    have deny := carry l no
    rw [N,rename,show G = rename σ (ex u) from rfl,Line.rename_comp] at deny
    exact pad (ap deny hit) (by omega)
  apply bad.impI.classical.enlarge _ le_rfl
  have a := lowRename σ sm
  simp only [price,depth,K,G]
  omega

theorem Agrees.unrestricted (s : SiteRules Γ w) (o : Force.Preorder Γ w)
    (t : Out Γ w u) (ih : Agrees Γ w u) : Agrees Γ w (ex u) := by
  intro sm m Δ f ext p σ τ v j
  have a := lowRename σ sm
  have b := lowTr (w.map f) p τ sm
  constructor
  · have i := addContext Δ (rename σ (ex u))
    have l := Force.comp ext i
    have z := putExists (p:=p) (s.map l) (j.map i) sm (ih.map l) (Order.extra _ v)
      (t.map l) (get List.mem_cons_self)
    exact pad (introPf z a b) (by simp only [cost,depth_ex]; omega)
  · have i := addContext Δ (tr (w.map f) p τ (ex u))
    have l := Force.comp ext i
    have z := readExists (p:=p) (s.map l) (o.map l) (j.map i) sm (ih.map l)
      (Order.extra _ v) (t.map l) (get List.mem_cons_self)
    exact pad (introPf z b a) (by simp only [cost,depth_ex]; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection
end

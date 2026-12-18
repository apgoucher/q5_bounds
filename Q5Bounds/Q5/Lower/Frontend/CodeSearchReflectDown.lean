import Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectBase

/-! # Implication and the two directions for numerical quantifiers -/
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

open private Search.numDepth from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth

def guarded (u : HF.Formula (r+1)) := (number 0).imp u

def every (u : HF.Formula (r+1)) := HF.Formula.all (guarded u)

theorem repDepth (w : Site n) (p x y : Fin n) :
    depth (representative w p x y) ≤ 2^249 := by
  have g := Search.numDepth (0 : Fin 1)
  have f := lowTr w p (fun _ : Fin 1 => y) (g.trans (by decide : 1000 ≤ 2^244))
  have a := GraphKit.Checks.small
  unfold representative checkAt
  simp only [depth_and,depth_rename,named,depth]
  omega

theorem splitRep (h : Pf Γ (representative w p x y) 0) :
    Pf Γ (checkAt y x) T ∧ Pf Γ (named w y) T ∧
    Pf Γ (tr w p (fun _ : Fin 1 => y) (number 0)) T := by
  have a := repDepth w p x y
  have b : price (representative w p x y) ≤ K := by unfold price K; omega
  unfold representative at a b h
  have i := h.right b
  have c : price (andF (named w y) (tr w p (fun _ : Fin 1 => y) (number 0))) ≤ K := by
    rw [depth_and] at a
    unfold price K
    omega
  exact ⟨pad (h.left b) (by decide),pad (i.left c) (by decide),pad (i.right c) (by decide)⟩

theorem atGround (h : Pf Γ (rename σ (every u)) d) (i : Pf Γ (number x) T)
    (small : depth (every u) ≤ 2^244) :
    Pf Γ (rename (Fin.cases x σ) u) (max (d+2) T+1) := by
  have f := h.specialise x (by unfold every at small; unfold price K; omega)
  rw [guarded,rename,Line.rename_number] at f
  exact ap f i

theorem numeric (w : Site n) (p x : Fin n) (τ : Fin r → Fin n) :
    tr w p (Fin.cases x τ) (number 0) = tr w p (fun _ : Fin 1 => x) (number 0) := by
  have e := Line.Ground.translateRename (number (0 : Fin 1))
    (fun _ => (0 : Fin (r+1))) p w.carrier w.order w.names (Fin.cases x τ)
  rw [Line.rename_number] at e
  unfold tr
  exact e

theorem atForced (s : SiteRules Γ w) (h : Pf Γ (tr w p τ (every u)) T)
    (v : Pf Γ (Force.valid w p) T) (l : Pf Γ (named w y) T)
    (i : Pf Γ (tr w p (fun _ : Fin 1 => y) (number 0)) T)
    (small : depth (every u) ≤ 2^244) :
    Pf Γ (tr w p (Fin.cases y τ) u) (T+8) := by
  have f := Force.allE (small.trans (by decide : 2^244 ≤ B+4)) h l
  rw [← numeric w p y τ] at i
  have b : depth (guarded u) ≤ B+4 := by rw [every,depth] at small; unfold B; omega
  exact Force.mp b f (pad v (by decide)) (self s.laws v) (pad i (by decide))

private theorem useRep (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (v : Pf Γ (Force.valid w p) T) (i : Pf Γ (number x) T)
    (h : Pf Γ (tr w p τ (every u)) T) (a : Pf Γ (representative w p x y) 0) :
    Pf Γ (rename (Fin.cases x σ) u) (cost u+1) := by
  obtain ⟨c,l,b⟩ := splitRep a
  have e := atForced s h v l b small
  have su : depth u ≤ 2^244 := by simp only [every,guarded,depth] at small; omega
  exact pad (ap (ih.use su v (j.bind i l c)).down e) (by unfold T cost; omega)

theorem useNumber (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (v : Pf Γ (Force.valid w p) T) (i : Pf Γ (number x) T)
    (h : Pf Γ (tr w p τ (every u)) T) :
    Pf Γ (rename (Fin.cases x σ) u) (cost u+49) := by
  let R := representative (w.map Fin.succ) p.succ x.succ 0
  have k := s.numbers (sameContext Γ) p x v i
  have f := Order.added R Γ
  have n := carry f i
  rw [Line.rename_number] at n
  have z := useRep (s.map f) (j.map f) small (ih.map f) (carryValid f v)
    n (carryTr f h) (y:=0) (get List.mem_cons_self)
  have e : Fin.succ ∘ Fin.cases x σ = Fin.cases x.succ (Fin.succ ∘ σ) :=
    funext (Fin.cases rfl fun i => rfl)
  have a : Pf (R :: Γ.map (rename Fin.succ)) (rename Fin.succ (rename (Fin.cases x σ) u))
      (cost u+1) := by rw [Line.rename_comp,e]; exact z
  have b : price (cover w p x) + 64 ≤ K := by
    have h := repDepth (w.map Fin.succ) p.succ x.succ 0
    rw [price,cover,depth_ex]
    unfold K
    omega
  have d : price (rename (Fin.cases x σ) u) + 64 ≤ K := by
    simp only [every,guarded,depth] at small
    rw [price,depth_rename]
    unfold K
    omega
  exact pad (k.exE a b d) (by unfold cost; omega)

theorem Agrees.imp (s : SiteRules Γ w) (ha : Agrees Γ w a) (hb : Agrees Γ w b) :
    Agrees Γ w (.imp a b) := by
  intro z m Δ f j p σ τ v i
  have za : depth a ≤ 2^244 := by rw [depth] at z; omega
  have zb : depth b ≤ 2^244 := by rw [depth] at z; omega
  have lim := z.trans (by decide : 2^244 ≤ B+4)
  have lt := lowTr (w.map f) p τ z
  have lg := lowRename σ z
  constructor
  · let P := rename σ (a.imp b)
    let D := P :: Δ
    have l := intoBelow D (w.map f) p τ a
    have h := Force.comp (addContext Δ P) l
    have x := topValid D (w.map f) p τ a
    have ua := (ha.map j) za h x (i.map h)
    have ub := (hb.map j) zb h x (i.map h)
    have a' := ap ua.down (topForced D (w.map f) p τ a)
    have e := carry l (get (Γ:=D) (u:=P) (d:=0) List.mem_cons_self)
    rw [show P = rename σ (a.imp b) from rfl,Line.rename_comp,rename] at e
    have b' := ap ub.up (ap e a')
    have c := Force.impI (w:=w.map f) (σ:=τ) (p:=p) (Γ:=D) lim b'
    exact pad (introPf c lg lt) (by simp only [cost,depth,T]; omega)
  · have ua := ha za j v i
    have ub := hb zb j v i
    let P := tr (w.map f) p τ (.imp a b)
    let Q := rename σ a
    let D := Q :: P :: Δ
    have l := Force.comp (addContext Δ P) (addContext _ Q)
    have t := ap (Order.extra Q (Order.extra P ua.up)) (get (u:=Q) (d:=0) (Γ:=D) List.mem_cons_self)
    have u : Pf D P 0 := get (.tail _ List.mem_cons_self)
    have va := carryValid l v
    have e := Force.self (Laws.map s.laws j) v
    have y := Force.mp lim u (pad va (by unfold cost T; omega)) (pad (carryEdge l e)
      (by unfold cost T; omega)) t
    have r := ap (Order.extra Q (Order.extra P ub.down)) y
    have g := introPf r (lowRename σ za) (lowRename σ zb)
    exact pad (introPf g lt lg) (by simp only [cost,depth]; omega)

theorem downAll (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (v : Pf Γ (Force.valid w p) T) :
    Pf Γ ((tr w p τ (every u)).imp (rename σ (every u))) (cost (every u)) := by
  let H := tr w p τ (every u)
  let D := H :: Γ
  let R := number (0 : Fin (n+1))
  have e := Order.added R D
  have f := Force.comp (addContext Γ H) e
  have h := carryTr e (get (Γ:=D) (u:=H) (d:=T) List.mem_cons_self)
  have a := useNumber (s.map f) (j.map f) small (ih.map f)
    (carryValid f v) (x:=0) (get List.mem_cons_self) h
  have m := lowRename σ small
  have i : Pf D (rename σ (every u)) (cost u+55) := by
    simp only [every,guarded,rename,Line.rename_number] at m ⊢
    apply a.impI.allI.enlarge _ le_rfl
    simp only [R,price,depth,K,depth_rename] at m ⊢
    have hn := Search.numDepth (0 : Fin (n+1))
    omega
  exact pad (introPf i (lowTr w p τ small) m) (by simp only [cost,every,guarded,depth]; omega)

open Atoms.EqLogic (eqAt)
open private Search.numDepth from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth

private theorem flipHead (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (v : Pf Γ (Force.valid w t) T)
    (nx : Pf Γ (named w x) T) (ny : Pf Γ (named w y) T)
    (e : Pf Γ (eqAt w t x y) T) (small : depth u ≤ 2^244) :
    Pf Γ ((tr w t (Fin.cases y τ) u).imp (tr w t (Fin.cases x τ) u)) (2^251) := by
  have h := pad v (Nat.le_add_right T 64)
  have l₀ : ∀ i, Pf Γ (named w (Fin.cases x τ i)) (T+64) :=
    Fin.cases (pad nx (by decide)) (fun i => pad (j.live i) (by decide))
  have l₁ : ∀ i, Pf Γ (named w (Fin.cases y τ i)) (T+64) :=
    Fin.cases (pad ny (by decide)) (fun i => pad (j.live i) (by decide))
  have e' : ∀ i, Pf Γ (eqAt w t (Fin.cases x τ i) (Fin.cases y τ i)) (2^248) :=
    Fin.cases (pad e (by decide))
      (fun i => Congruence.refl s.eqs h (pad (j.live i) (by decide)))
  have a := Congruence.relate s.eqs h l₀ l₁ e'
  exact pad (a.flip.transfer s.laws s.eqs le_rfl h (small.trans (by decide))) (by omega)

private theorem clash (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (h : Pf Γ (rename σ (every u)) T) (no : Pf Γ (tr w q (Fin.cases x τ) (N u)) T)
    (nx : Pf Γ (named w x) T)
    (num : Pf Γ (number z) T) (cy : Pf Γ (checkAt y z) T) (ny : Pf Γ (named w y) T)
    (v : Pf Γ (Force.valid w t) T) (l : Pf Γ (edge w t q) T)
    (e : Pf Γ (tr w t (two x y) (.eq 0 1)) T) :
    Pf Γ .bot (cost u+7) := by
  have su : depth u ≤ 2^244 := by simp only [every,guarded,depth] at small; omega
  have nn : depth (N u) ≤ B+4 := by simp only [depth]; unfold B; omega
  have g := atGround h num small
  have m := (ih.use su v (j.bind num ny cy)).up
  have s₁ := ap m g
  have a := ap (flipHead s j v nx ny e su) s₁
  have k : T ≤ max (2^251) (max (cost u) (max (T+2) T+1)+1)+1 := by unfold T; omega
  have b := Force.mp nn no (pad v k) (pad l k) a
  unfold tr at b
  exact pad b (by unfold cost T; omega)

private theorem picked (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (h : Pf Γ (rename σ (every u)) T) (no : Pf Γ (tr w q (Fin.cases x τ) (N u)) T)
    (nx : Pf Γ (named w x) T)
    (pick : Pf Γ (decision w q x) (2^248+3)) :
    Pf Γ .bot (cost u+151) := by
  have low : 2^248+3 ≤ cost u+7 := by unfold cost; omega
  apply pad (d:=max (cost u+7) (2^248+3)+144) _ (by omega)
  apply openDecision (goal:=.bot) (d:=cost u+7) (of_decide_eq_true rfl) pick
  intro m Δ f ext z y t v l num cy ny e
  have h' := carry ext h
  rw [Line.rename_comp] at h'
  have no' := carryTr ext no
  rw [show f ∘ Fin.cases x τ = Fin.cases (f x) (f ∘ τ)
    from funext (Fin.cases rfl fun _ => rfl)] at no'
  have c := carry ext nx
  have r := clash (s.map ext) (j.map ext) small (ih.map ext) h' no' c num cy ny v l e
  exact r

private theorem chooseAt (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (h : Pf Γ (rename σ (every u)) T) (no : Pf Γ (tr w q (Fin.cases x τ) (N u)) T)
    (nx : Pf Γ (named w x) T)
    (v : Pf Γ (Force.valid w p) T)
    (num : Pf Γ (tr w p (Fin.cases x τ) (number 0)) T)
    (a : Pf Γ (Force.valid w q) T) (l : Pf Γ (edge w q p) T) :
    Pf Γ .bot (cost u+151) := by
  have low := (Search.numDepth (0 : Fin (r+1))).trans (by decide : 1000 ≤ 2^244)
  have b := decisionDown s.laws low (pad v (by decide)) a l (pad num (by decide))
  rw [numeric] at b
  have law := s.decide (sameContext Γ) q x
  have y := ap (ap (ap law a) nx) b
  exact picked s j small ih h no nx y

theorem forceAt (s : SiteRules Γ w) (j : Args Γ w σ τ)
    (small : depth (every u) ≤ 2^244) (ih : Agrees Γ w u)
    (h : Pf Γ (rename σ (every u)) T) (v : Pf Γ (Force.valid w p) T)
    (nx : Pf Γ (named w x) T)
    (num : Pf Γ (tr w p (Fin.cases x τ) (number 0)) T) :
    Pf Γ (tr w p (Fin.cases x τ) u) (cost u+164) := by
  have su : depth u ≤ 2^244 := by simp only [every,guarded,depth] at small; omega
  have vu := su.trans (by decide : 2^244 ≤ B)
  have nn : depth (N (N u)) ≤ B+4 := by simp only [depth]; omega
  have f := intoBelow Γ w p (Fin.cases x τ) (N u)
  have x₀ := topValid Γ w p (Fin.cases x τ) (N u)
  have e := topEdge Γ w p (Fin.cases x τ) (N u)
  have no := topForced Γ w p (Fin.cases x τ) (N u)
  have h' := carry f h
  rw [Line.rename_comp] at h'
  have m := carryTr f num
  have l : Fin.succ ∘ Fin.cases x τ = Fin.cases x.succ (Fin.succ ∘ τ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [l] at m no
  have z := chooseAt (s.map f) (j.map f) small (ih.map f) h' no (carry f nx)
    (carryValid f v) m x₀ e
  have n : Pf Γ (tr w p (Fin.cases x τ) (N (N u))) (cost u+161) := by
    apply Force.impI nn
    unfold tr
    exact z
  have a := feed (a:=u) (σ:=Fin.cases x τ) (d:=T+80*depth u+80)
    s.laws v nn (by omega) n (fun l v t => stable l v vu t)
  exact pad a (by unfold cost T; omega)

theorem upAll (s : SiteRules Γ w) (j : Args Γ w σ τ) (small : depth (every u) ≤ 2^244)
    (ih : Agrees Γ w u) (_v : Pf Γ (Force.valid w p) T) :
    Pf Γ ((rename σ (every u)).imp (tr w p τ (every u))) (cost (every u)) := by
  let H := rename σ (every u)
  let D := H :: Γ
  let τ'  : Fin (r+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ τ)
  let w' := w.map Fin.succ
  let A := binder D w
  have l := intoBinder D w
  have k := intoBelow A w' p.succ τ' (number 0)
  have f := Force.comp l k
  have i := Force.comp (addContext Γ H) f
  have q := topValid A w' p.succ τ' (number 0)
  have a := topForced A w' p.succ τ' (number 0)
  have g := carry f (get (Γ:=D) (u:=H) (d:=T) List.mem_cons_self)
  rw [show H = rename σ (every u) from rfl,Line.rename_comp] at g
  have x := carry k (topName D w)
  have e : Fin.succ ∘ τ' = Fin.cases 1 ((Fin.succ ∘ Fin.succ) ∘ τ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [e] at a
  have b := forceAt (s.map i) (j.map i) small (ih.map i) g q (x:=1) x a
  have t : depth (guarded u) ≤ B+4 := by rw [every,depth] at small; unfold B; omega
  have m := Force.impI (Γ:=A) (w:=w') (p:=p.succ) (σ:=τ') t
    (d:=cost u+164) (by rw [e]; exact b)
  have y := Force.allI (Γ:=D) (w:=w) (p:=p) (σ:=τ)
    (small.trans (by decide : 2^244 ≤ B+4)) m
  exact pad (introPf y (lowRename σ small) (lowTr w p τ small))
    (by simp only [cost,every,guarded,depth]; omega)

theorem Agrees.every (s : SiteRules Γ w) (ih : Agrees Γ w u) :
    Agrees Γ w (Reflection.every u) := by
  intro z m Δ f ext p σ τ v i
  exact ⟨upAll (s.map ext) i z (ih.map ext) v,downAll (s.map ext) i z (ih.map ext) v⟩

private theorem addTwo (s : SiteRules Γ w)
    (v : Pf Γ (Force.valid w p) T) (z : depth a ≤ 2^244)
    (h : Pf Γ (tr w p τ a) (T+3)) :
    Pf Γ (tr w p τ (N (N a))) (2^249) := by
  have nn : depth (N (N a)) ≤ B+4 := by simp only [depth]; unfold B; omega
  have f := intoBelow Γ w p τ (N a)
  have u := topValid Γ w p τ (N a)
  have e := topEdge Γ w p τ (N a)
  have m := topForced Γ w p τ (N a)
  have k : Laws (Force.below Γ w p τ (N a)) (w.map Fin.succ) := Laws.map s.laws f
  have q := Force.down k (z.trans (by decide : 2^244 ≤ B+3))
    (carryValid f v) u (pad e (by decide)) (carryTr f h)
  have y := Force.self k u
  have bound : depth (N a) ≤ B+4 := by simp only [depth]; unfold B; omega
  have x := Force.mp bound m (pad u (by omega)) (pad y (by omega)) q
  exact pad (Force.impI nn x) (by unfold T; omega)

private theorem removeTwo (s : SiteRules Γ w)
    (v : Pf Γ (Force.valid w p) T) (z : depth a ≤ 2^244)
    (h : Pf Γ (tr w p τ (N (N a))) (T+3)) :
    Pf Γ (tr w p τ a) (2^252) := by
  have n : depth (N (N a)) ≤ B+4 := by simp only [depth]; unfold B; omega
  have y := feed (a:=a) (σ:=τ) (d:=T+80*depth a+80) s.laws v n
    (z.trans (by decide)) h (fun l v t => stable l v (z.trans (by decide)) t)
  exact pad y (by unfold T; omega)

private theorem trDouble (s : SiteRules Γ w) (v : Pf Γ (Force.valid w p) T)
    (z : depth u ≤ 2^244) (τ : Fin r → Fin n) :
    Pf Γ ((tr w p τ (.all u)).imp (tr w p τ (.all (N (N u))))) (2^252+8) ∧
    Pf Γ ((tr w p τ (.all (N (N u)))).imp (tr w p τ (.all u))) (2^252+8) := by
  have b : depth (.all u) ≤ B+4 := by rw [depth]; unfold B; omega
  have c : depth (.all (N (N u))) ≤ B+4 := by simp only [depth]; unfold B; omega
  have i : depth (.all (N (N u))) ≤ 2^244 + 3 := by simp only [depth]; omega
  have l : depth (tr w p τ (.all u)) ≤ 2^248 := by
    have d : depth (tr w p τ (.all u)) ≤ 86+4*depth (.all u) := by
      unfold tr
      exact Line.Ground.depth_bound ..
    rw [depth] at d
    omega
  have k : depth (tr w p τ (.all (N (N u)))) ≤ 2^248 := by
    have d : depth (tr w p τ (.all (N (N u)))) ≤ 86+4*depth (.all (N (N u))) := by
      unfold tr
      exact Line.Ground.depth_bound ..
    omega
  constructor
  · let a := tr w p τ (.all u)
    let D := a :: Γ
    have j := intoBinder D w
    have f := Force.comp (addContext Γ a) j
    have h := Force.allE b (carryTr j (get (Γ:=D) (d:=T) (u:=a) List.mem_cons_self))
      (topName D w)
    have e := addTwo (s.map f) (carryValid f v) z h
    have g := Force.allI (w:=w) (p:=p) (σ:=τ) c e
    exact pad (introPf g l k) (by decide)
  · let a := tr w p τ (.all (N (N u)))
    let D := a :: Γ
    have j := intoBinder D w
    have f := Force.comp (addContext Γ a) j
    have h := Force.allE c (carryTr j (get (Γ:=D) (d:=T) (u:=a) List.mem_cons_self))
      (topName D w)
    have e := removeTwo (s.map f) (carryValid f v) z h
    have g := Force.allI (w:=w) (p:=p) (σ:=τ) b e
    exact introPf g k l

private theorem groundDouble (z : depth u ≤ 2^244) (σ : Fin r → Fin n) :
    Pf Γ ((rename σ (.all u)).imp (rename σ (.all (N (N u))))) 20 ∧
    Pf Γ ((rename σ (.all (N (N u)))).imp (rename σ (.all u))) 20 := by
  let U := rename (Fin.cases 0 (Fin.succ ∘ σ)) u
  have k : depth U ≤ 2^244 := (depth_rename _ _).le.trans z
  change Pf Γ ((HF.Formula.all U).imp (.all (N (N U)))) 20 ∧
    Pf Γ ((HF.Formula.all (N (N U))).imp (.all U)) 20
  constructor
  · have a := (get (u:=HF.Formula.all U) (Γ:=HF.Formula.all U :: Γ)
      (d:=0) List.mem_cons_self).fresh
    have b := ap (get (u:=N U) (d:=0) List.mem_cons_self)
      ((a.enlarge (k:=max K (price (.all U))) (show max K (price (.all U)) ≤ K from by
        simp only [price,depth,K]; omega) le_rfl).weaken fun _ i => .tail (N U) i)
    apply b.impI.allI.impI.enlarge _ (by decide)
    simp only [price,depth,K]
    omega
  · have a := (get (u:=HF.Formula.all (N (N U))) (Γ:=HF.Formula.all (N (N U)) :: Γ)
      (d:=0) List.mem_cons_self).fresh
    apply a.classical.allI.impI.enlarge _ (by decide)
    simp only [price,depth,K]
    omega

private theorem chain (h : Pf Γ (P.imp Q) d) {R : HF.Formula n}
    (f : Pf Γ (Q.imp R) e) (l : depth P ≤ 2^248) (k : depth R ≤ 2^248) :
    Pf Γ (P.imp R) (max d e+4) := by
  have x := ap (Order.extra P h) (get (d:=0) List.mem_cons_self)
  exact pad (introPf (ap (Order.extra P f) x) l k) (by omega)

theorem Agrees.double (s : SiteRules Γ w) (h : Agrees Γ w (.all u)) :
    Agrees Γ w (.all (N (N u))) := by
  intro z m Δ f j p σ τ v i
  have k : depth (.all u) ≤ 2^244 := by simp only [depth] at z ⊢; omega
  have t : depth u ≤ 2^244 := by rw [depth] at k; omega
  have b := h k j v i
  obtain ⟨a,c⟩ := trDouble (s.map j) v t τ
  obtain ⟨d,e⟩ := groundDouble (Γ:=Δ) t σ
  have g := lowRename σ z
  have l := lowTr (w.map f) p τ z
  constructor
  · have r := chain e b.up g (lowTr (w.map f) p τ k)
    exact pad (chain r a g l) (by simp only [cost,depth]; omega)
  · have r := chain c b.down l (lowRename σ k)
    exact pad (chain r d l g) (by simp only [cost,depth]; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection
end

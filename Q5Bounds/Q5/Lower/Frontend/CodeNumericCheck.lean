import Q5Bounds.Q5.Lower.Frontend.CodeNumericCompare

/-! # Numericity of check names for zero and successors -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

variable {r : Nat} {σ : Fin r → Fin n} {P : HF.Formula (r+1)}

def Realizes (Γ : List (HF.Formula n)) (w : Site n) (σ : Fin r → Fin n)
    (P : HF.Formula (r+1)) (x : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p, Pf Δ (valid (w.map f) p) 512 →
      Pf Δ (tr (w.map f) p (Fin.cases (f x) (f ∘ σ)) P) Fh

private theorem matched (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (valid w p) 512) (l : Pf Γ (named w x) 512) (a : Pf Γ (named w y) 512)
    (s : depth P ≤ 1000) (D : Determines P) (j : Fin r)
    (h : Pf Γ (tr w p (Fin.cases x σ) P) Fh)
    (g : Pf Γ (tr w p (Fin.cases y σ) (andF P (.mem 0 j.succ))) 512) :
    Pf Γ (memAt w p x (σ j)) (2^247+1000) := by
  have u := firstAt A.order v s (by rw [depth]; decide) g
  have t := secondAt A.order v s (by rw [depth]; decide) g
  have u' := pad u (show max 512 T + 81000 ≤ Fh by decide)
  have eq := equalByMembers A C v a l (D σ A v u' h) (D σ A v h u')
  have e := ap (A.here.refl p (σ j)) v
  have b : Pf Γ (memAt w p y (σ j)) (max 512 T+91000) := t
  exact pad (transport A v eq e b) (by decide)

/-- No existential witness is selected at the original condition. -/
theorem useWitness (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (valid w p) 512) (l : Pf Γ (named w x) 512)
    (s : depth P ≤ 1000) (D : Determines P) (j : Fin r)
    (h : Realizes Γ w σ P x)
    (g : Pf Γ (tr w p σ (ex (andF P (.mem 0 j.succ)))) (2^248)) :
    Pf Γ (memAt w p x (σ j)) (2^248+100) := by
  let u := andF P (.mem 0 j.succ)
  have sz : depth u ≤ 1010 := by simp only [u,depth_and,depth]; omega
  have sz' : depth (N (.all (N u))) ≤ B+4 := by simp only [depth,B]; omega
  apply pad (regular (σ:=two x (σ j)) (d:=2^248+40) A v (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq link no
  have k : Pf Δ (notMem (w.map f) q (f x) (f (σ j))) 512 := no
  have refute : Pf Δ (tr (w.map f) q (f ∘ σ) (.all (N u))) (2^248) := by
    apply pad (forallI (u:=N u) (d:=2^247+1100) (by simp only [depth,B]; omega) ?_) (by decide)
    intro r' Θ g' i' b live
    apply pad (belowI (a:=u) (b:=.bot) (d:=2^247+1050)
      (by simp only [depth,B]; omega) ?_) (by decide)
    intro m' Λ g'' j' t vt le yes
    have ext := comp i (comp i' j')
    let G := g'' ∘ g' ∘ f
    have u' : g'' ∘ Fin.cases b (g' ∘ f ∘ σ) = Fin.cases (g'' b) (G ∘ σ) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [u'] at yes
    have z := matched (σ:=G ∘ σ) (x:=G x) (y:=g'' b) (A.map ext) (C.map ext)
      vt (carry ext l) (carry j' live) s D j (h ext t vt) yes
    have no' := carryNotMem (comp i' j') k
    exact pad (denyMem (p:=g'' (g' q)) (q:=t) (x:=G x) (y:=G (σ j)) vt le no' z)
      (by decide)
  exact pad (Force.mp (a:=.all (N u)) (b:=.bot) sz' (carryTr i g)
    (pad vq (by decide)) (pad link (by decide)) refute) (by decide)

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
private theorem sameInd (w : Site n) (p U t y : Fin n) :
    tr w p (env U t) ind = tr w p (env U y) ind := by
  let h : HF.Formula 1 := LaverWA0.VonNeumannArithmetic.inductiveSet 0
  have eq : ind = rename (fun _ : Fin 1 => 0) h := rfl
  rw [eq,tr,tr,Line.Ground.translateRename,Line.Ground.translateRename]
  rfl

private theorem readMem (w : Site n) (p : Fin n) (σ : Fin r → Fin n) (i j : Fin r) :
    tr w p σ (.mem i j) = memAt w p (σ i) (σ j) := rfl

attribute [local irreducible] Force.tr
theorem emptyRealizes {σ : Fin 2 → Fin n}
    (A : Foundation.Data Γ w) (zero : EmptyAt Γ w x) :
    Realizes Γ w σ (empty 0) x := by
  intro m Δ f i q _
  have e : EmptyAt Δ (w.map f) (f x) := fun j => zero (comp i j)
  exact pad (forceEmpty (Fin.cases (f x) (f ∘ σ)) (A.map i) q e) (by decide)

private theorem succAt (σ : Fin 4 → Fin n) (A : Foundation.Data Γ w)
    (v : Pf Γ (valid w p) 512) (next : Extension Γ w (σ 1) (σ 0)) :
    Pf Γ (tr w p σ (successor 1 0)) Fh := by
  let D := eqAt w p (σ 1) (σ 1) :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep (fun _ h => .tail _ h)
  have e : Pf D (eqAt w p (σ 1) (σ 1)) 512 := get List.mem_cons_self
  have h : Pf D (tr w p σ (successor 1 0)) (H+50000) :=
    successorLaw σ (A.map i) (next.map i) (carryValid i v) e
  have a := ap (A.here.refl p (σ 1)) v
  apply (a.cut h).enlarge _ (by decide)
  have l := Atoms.EqLogic.eqDepth w p (σ 1) (σ 1)
  have r : depth (tr w p σ (successor 1 0)) ≤ 1000 := by
    rw [tr]
    exact Nat.le_trans (Line.Ground.depth_bound (successor (1 : Fin 4) 0) p w.carrier w.order w.names σ)
      (show 86 + 4 * depth (successor (1 : Fin 4) 0) ≤ 1000 by decide +kernel)
  simp only [price,depth,K]; omega

theorem succRealizes {σ : Fin 3 → Fin n}
    (A : Foundation.Data Γ w) (next : Extension Γ w (σ 0) x) :
    Realizes Γ w σ (successor 1 0) x := by
  intro m Δ f i q v
  exact succAt (Fin.cases (f x) (f ∘ σ)) (A.map i) v (next.map i)

theorem emptyMember (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (valid w p) 512) (l : Pf Γ (named w x) 512)
    (zero : EmptyAt Γ w x) (h : Pf Γ (tr w p (env U t) ind) 512) :
    Pf Γ (memAt w p x U) (2^248+100) := by
  have u : Pf Γ (tr w p (env U t) (andF (ex first) clause)) 512 := h
  have a := firstAt A.order v (by decide +kernel) (by decide +kernel) u
  exact useWitness (σ:=env U t) A C v l (by decide +kernel)
    emptyDetermines 0 (emptyRealizes A zero) (pad a (by decide))

theorem successorMember (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (valid w p) 512) (l : Pf Γ (named w x) 512) (a : Pf Γ (named w y) 512)
    (next : Extension Γ w y x) (h : Pf Γ (tr w p (env U t) ind) 512)
    (hy : Pf Γ (numeric w p y) H) (u : Pf Γ (named w U) 512) :
    Pf Γ (memAt w p x U) (2^248+100) := by
  have b : Pf Γ (tr w p (env U t) (andF (ex first) clause)) 512 := h
  have c := secondAt A.order v (by decide +kernel) (by decide +kernel) b
  have atY := Force.allE (u:=.imp (.mem 0 1) (ex pair)) (by decide +kernel) c a
  have e := self A.order (pad v (by decide))
  have atU := Force.allE (u:=ind.imp (.mem 1 0)) (σ:=fun _ : Fin 1 => y)
    (by decide +kernel) hy u
  have hy' := Force.mp (a:=ind) (b:=.mem 1 0) (by decide +kernel)
    atU (e:=T+5) (pad v (by decide)) (pad e (by decide)) (pad (show Pf Γ (tr w p (env U y) ind) 512 from (sameInd w p U t y) ▸ h) (by decide))
  have m : Pf Γ (tr w p (Fin.cases y (env U t)) (.mem 0 1)) (2^247+16) := by
    rw [readMem] at hy' ⊢
    exact pad hy' (by decide)
  have exY := Force.mp (a:=.mem 0 1) (b:=ex pair) (by decide +kernel) atY
    (e:=2^247+16) (pad v (by decide)) (pad e (by decide)) m
  exact useWitness (σ:=Fin.cases y (env U t)) A C v l (by decide +kernel)
    successorDetermines 1 (succRealizes A next) (pad exY (by decide))

/-- To verify a number, work below the current condition with an arbitrary
    live name for a set forced inductive there. -/
theorem introNumber (test : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ q U, Pf Δ (valid (w.map f) q) 512 →
    Pf Δ (edge (w.map f) q (f p)) 512 → Pf Δ (named (w.map f) U) 512 →
    Pf Δ (tr (w.map f) q (env U (f x)) ind) 512 →
    Pf Δ (memAt (w.map f) q (f x) U) (2^248+100)) :
    Pf Γ (numeric w p x) (2^248+116) := by
  apply forallI (σ:=fun _ : Fin 1 => x) (u:=ind.imp (.mem 1 0)) (d:=2^248+110)
    (by decide +kernel)
  intro m Δ f i U live
  apply belowI (a:=ind) (b:=.mem 1 0) (d:=2^248+100) (by decide +kernel)
  intro k Θ g j q v l h
  have a : g ∘ Fin.cases U (f ∘ (fun _ : Fin 1 => x)) = env (g U) (g (f x)) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [a] at h
  rw [readMem]
  exact test (comp i j) q (g U) v l (carry j live) h

theorem numericEmpty (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (p : Fin n) (l : Pf Γ (named w x) 512) (zero : EmptyAt Γ w x) :
    Pf Γ (numeric w p x) (2^248+116) := by
  apply introNumber
  intro m Δ f i q U v _ _ h
  have z : EmptyAt Δ (w.map f) (f x) := fun j => zero (comp i j)
  exact emptyMember (A.map i) (C.map i) v (carry i l) z h

theorem numericSucc (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (valid w p) 512) (l : Pf Γ (named w x) 512) (a : Pf Γ (named w y) 512)
    (next : Extension Γ w y x) (hy : Pf Γ (numeric w p y) 530) :
    Pf Γ (numeric w p x) (2^248+116) := by
  apply introNumber
  intro m Δ f i q U vq link u h
  have y' : Pf Γ (tr w p (fun _ : Fin 1 => y) (number 0)) 530 := hy
  have e := down (A.map i).order (a:=number (0 : Fin 1)) (by decide +kernel)
    (pad (carryValid i v) (by decide)) (pad vq (by decide))
    (pad link (by decide)) (carryTr i y')
  exact successorMember (A.map i) (C.map i) vq (carry i l) (carry i a)
    (next.map i) h (pad e (by decide +kernel)) u

end Q5Bounds.Frontend.SetProof.Decide
end

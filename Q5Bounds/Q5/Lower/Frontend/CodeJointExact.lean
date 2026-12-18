import Q5Bounds.Q5.Lower.Frontend.CodeJointMember

/-! # Forcing the membership law for the selected subset -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open Atoms.EqLogic (memAt eqAt carryActive carryEq active)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q x y z h : Fin n} {f : Fin n → Fin m}

/- Local conjunction rules for the separation predicate. The ordinary
numerical rules use a smaller depth cap. -/
section
variable {r : Nat} {σ : Fin r → Fin n} {P Q a b : HF.Formula r}

private theorem joinAt (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) 512)
    (sa : depth a ≤ 10000) (sb : depth b ≤ 10000)
    (h : Pf Γ (tr w p σ a) d) (g : Pf Γ (tr w p σ b) d) :
    Pf Γ (tr w p σ (andF a b)) (max d T + 91000) := by
  have da : depth (a.imp (N b)) ≤ B+3 := by simp only [depth]; unfold B; omega
  have db : depth (N b) ≤ B+3 := by simp only [depth]; unfold B; omega
  apply pad (belowI (a:=a.imp (N b)) (b:=.bot) (d:=max d T+90080)
    (by rw [depth,depth]; omega) ?_) (by omega)
  intro m Δ f i t vt tp test
  have laws : Force.Laws Δ (w.map f) := Force.Laws.map L i
  have move {c : HF.Formula r} (sc : depth c ≤ 10000) (a : Pf Γ (tr w p σ c) d) :
      Pf Δ (tr (w.map f) t (f ∘ σ) c) (max d T + 90020) := by
    have l := down laws (sc.trans (by decide)) (pad (carryValid i v) (by decide))
      (pad vt (by decide)) (pad tp (by decide)) (carryTr i a)
    exact pad l (by omega)
  have refl := Force.self laws (pad vt (by decide))
  have big : 512 ≤ max d T + 90020 := by unfold T; omega
  have neg := Force.mp (a:=a) (b:=N b) (da.trans (by omega)) test
    (pad vt big) (pad refl (by omega)) (move sa h)
  have bad := Force.mp (a:=b) (b:=.bot) (db.trans (by omega)) neg
    (pad vt big) (pad refl (by omega)) (move sb g)
  exact pad bad (by omega)

private theorem limit (s : depth P ≤ 10000) (t : depth Q ≤ 10000) :
    depth (N (P.imp (N Q))) ≤ B+3 := by simp only [depth,B]; omega

private theorem projectFirst (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) 512)
    (s : depth P ≤ 10000) (t : depth Q ≤ 10000)
    (a : Pf Γ (tr w p σ (andF P Q)) d) :
    Pf Γ (tr w p σ P) (max d T + 1000000) := by
  have h := limit s t
  apply pad (stableAt L v s (d:=max d T + 100) ?_) (by omega)
  apply pad (belowI (a:=N P) (b:=.bot) (d:=max d T+80)
    (by simp only [depth,B]; omega) ?_) (by omega)
  intro m Δ f i q vq l no
  have b : Pf Δ (tr (w.map f) q (f ∘ σ) (P.imp (N Q))) (T+60) := by
    apply pad (belowI (a:=P) (b:=N Q) (d:=T+40)
      (by simp only [depth,B]; omega) ?_) (by omega)
    intro k Θ g j z vz r yes
    have bad := conflictAt s vz r (carryTr j no) yes
    apply pad (belowI (a:=Q) (b:=.bot) (d:=517)
      (by simp only [depth,B]; omega) ?_) (by unfold T; omega)
    intro _ _ _ k' _ _ _ _
    exact carry k' bad
  exact pad (Force.mp (a:=P.imp (N Q)) (b:=.bot) (h.trans (by omega))
    (carryTr i a) (pad vq (by decide)) (pad l (by decide)) b) (by omega)

private theorem projectSecond (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) 512)
    (s : depth P ≤ 10000) (t : depth Q ≤ 10000)
    (a : Pf Γ (tr w p σ (andF P Q)) d) :
    Pf Γ (tr w p σ Q) (max d T + 1000000) := by
  have h := limit s t
  apply pad (stableAt L v t (d:=max d T + 91200) ?_) (by omega)
  apply pad (belowI (a:=N Q) (b:=.bot) (d:=max d T+91180)
    (by simp only [depth,B]; omega) ?_) (by omega)
  intro m Δ f i q vq l no
  have b : Pf Δ (tr (w.map f) q (f ∘ σ) (P.imp (N Q))) (T+91100) := by
    apply pad (belowI (a:=P) (b:=N Q) (d:=T+91000)
      (by simp only [depth,B]; omega) ?_) (by omega)
    intro k Θ g j z vz r _
    have cap : depth (N Q) ≤ B+3 := by simp only [depth,B]; omega
    exact pad (down (Force.Laws.map L (comp i j)) cap
      (pad (carryValid j vq) (by decide)) (pad vz (by decide))
      (pad r (by decide)) (carryTr j no)) (by simp only [depth,T]; omega)
  exact pad (Force.mp (a:=P.imp (N Q)) (b:=.bot) (h.trans (by omega))
    (carryTr i a) (pad vq (by decide)) (pad l (by decide)) b) (by omega)

end

attribute [local irreducible] Force.tr
variable {P : HF.Formula 5}

def criteria (P : HF.Formula 5) : HF.Formula 7 :=
  andF (.mem 0 2) (rename RawSeparate.indices P)

def iffAt (P : HF.Formula 5) := andF ((HF.Formula.mem 0 1).imp (criteria P))
  ((criteria P).imp (.mem 0 1))

def result (P : HF.Formula 5) : HF.Formula 5 := ex (.all (iffAt P))

theorem smallCriteria (s : depth P ≤ d) : depth (criteria P) ≤ d + 10 := by
  rw [criteria,depth_and,depth_rename]; simp only [depth]; omega

theorem smallIff (s : depth P ≤ d) : depth (iffAt P) ≤ d + 20 := by
  have a := smallCriteria s
  rw [iffAt,depth_and]; simp only [depth]; omega

theorem smallResult (s : depth P ≤ d) : depth (result P) ≤ d + 30 := by
  have a := smallIff s
  rw [result,depth_ex]; simp only [depth]; omega

def other (τ : Fin 7 → Fin n) (i : Fin 4) := τ i.succ.succ.succ

theorem predicate (w : Site n) (p : Fin n) (τ : Fin 7 → Fin n) (P : HF.Formula 5) :
    tr w p τ (rename RawSeparate.indices P) = At w p (τ 0) (other τ) P := by
  rw [Force.trRename,show τ ∘ RawSeparate.indices = Fin.cases (τ 0) (other τ)
    from funext (Fin.cases rfl fun _ => rfl)]
  rfl

theorem mem (w : Site n) (p : Fin n) (τ : Fin 7 → Fin n) (j : Fin 7) :
    tr w p τ (.mem 0 j) = memAt w p (τ 0) (τ j) := by
  unfold memAt tr; rfl

theorem exactAt (τ : Fin 7 → Fin n) (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (s : depth P ≤ 9000) (v : Pf Γ (Force.valid w p) 512)
    (a : Filtered Γ w (τ 2) (τ 1) (other τ) P) (l : ∀ i, Pf Γ (named w (τ i)) 512) :
    Pf Γ (tr w p τ (iffAt P)) (47*T) := by
  have b := smallCriteria s
  have l' : Live Γ w (other τ) := fun _ => l _
  have c : depth (rename RawSeparate.indices P) ≤ 10000 := by rw [depth_rename]; omega
  apply pad (joinAt (a:=(HF.Formula.mem 0 1).imp (criteria P)) (b:=(criteria P).imp (.mem 0 1))
    (d:=46*T) A.order v _ _ _ _) (by decide)
  · simp only [depth]; omega
  · simp only [depth]; omega
  · apply pad (belowI (d:=40*T) (by simp only [depth,B]; omega) ?_) (by decide)
    intro m Δ f i q vq _ h
    rw [mem] at h
    have D := A.map i
    have x := Foundation.carryName i (l 0)
    have t := (a.map i).keep D (C.map i) s vq (liveMap l' i) x
      (Foundation.carryName i (l 1)) h
    apply pad (joinAt (a:=.mem 0 2) (d:=39*T) D.order vq (by decide) c _ _) (by decide)
    · rw [mem]
      exact pad ((a.map i).includeAt D vq h) (by decide)
    · rw [predicate]
      exact t
  · apply pad (belowI (d:=45*T) (by simp only [depth,B]; omega) ?_) (by decide)
    intro m Δ f i q vq _ h
    have D := A.map i
    have m := projectFirst (P:=.mem 0 2) D.order vq (by decide) c h
    have t := projectSecond (P:=.mem 0 2) D.order vq (by decide) c h
    rw [mem] at m ⊢
    rw [predicate] at t
    exact (a.map i).receive D (C.map i) s vq (liveMap l' i)
      (Foundation.carryName i (l 0)) (Foundation.carryName i (l 2))
      (pad m (by decide)) (pad t (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
end

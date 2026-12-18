import Q5Bounds.Q5.Lower.Frontend.CodeLogicRowLift

/-! # The two assignment binders and the outer implication clauses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Quantified
open Children (D cap answer lift)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open Children (member more)

def old (p : HF.Formula n) := rename Fin.succ (rename Fin.succ p)

def allE (s : Fin 6 → Fin n) (σ : Fin n) (x : HF.Formula (n+2)) :=
  every (member s) (every (more σ) x)

def someE (s : Fin 6 → Fin n) (σ : Fin n) (x : HF.Formula (n+2)) :=
  existsIn (member s) (existsIn (more σ) x)

theorem oldDepth (hp : depth p ≤ 800) : depth (old p) ≤ 800 := by
  rw [old,depth_rename,depth_rename]
  exact hp

theorem raiseTwice (s : Fin 6 → Fin n) (σ : Fin n) (a : D Γ p d)
    (hp : depth p ≤ 800) : D Γ (allE s σ (old p)) (d+12) := by
  have u : D (member s :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d :=
    push _ (a.subst Fin.succ)
  have t := raise (more σ) (of_decide_eq_true rfl) u (by rw [depth_rename]; exact hp)
  apply t.impI.allI.enlarge _ le_rfl
  have g : depth (member s) ≤ 800 := of_decide_eq_true rfl
  have k : depth (more σ) ≤ 800 := of_decide_eq_true rfl
  simp only [price,cap,every,depth,depth_rename]
  omega

variable {x y z : HF.Formula (n+2)} {σ : Fin n}

theorem Step.all (s : Fin 6 → Fin n) (σ : Fin n) (a : Step x y z 810 d) :
    Step (allE s σ x) (allE s σ y) (allE s σ z) 814 (d+18) :=
  (a.everywhere (g:=more σ) (of_decide_eq_true rfl) (by decide)).everywhere
    (g:=member s) (of_decide_eq_true rfl) (by decide)

theorem Step.some (s : Fin 6 → Fin n) (σ : Fin n) (a : Step x y z 810 d) :
    Step (allE s σ x) (someE s σ y) (someE s σ z) 822 (d+240) :=
  (a.mixed (g:=more σ) (of_decide_eq_true rfl) (by decide)).mixed
    (g:=member s) (of_decide_eq_true rfl) (by decide)

theorem Step.exit (s : Fin 6 → Fin n) (σ : Fin n) (a : Step x y (old p) 810 d) :
    Step (allE s σ x) (someE s σ y) p 822 (d+160) :=
  (a.finish (g:=more σ) (r:=rename Fin.succ p) (of_decide_eq_true rfl) (by decide)).finish
    (g:=member s) (r:=p) (of_decide_eq_true rfl) (by decide)

/-- A matrix which suffices in an arbitrary assignment of its free slots. -/
structure Closes (a v : HF.Formula n) : Prop where
  bound : depth v ≤ 950
  run {Γ : List (HF.Formula n)} : D Γ v 0 → D Γ a 600

theorem Closes.atRow {v : HF.Formula n} {a : Fin n}
    (h : Closes (answer s a σ) v) : Children.Solves s a σ v 950 600 :=
  ⟨h.bound,fun _ i => h.run (ax i)⟩

variable {a l m' b c u v f g : HF.Formula n}

def single (a l r u v : HF.Formula n) :=
  andF ((l.imp r).imp a) (andF u v)

def double (a l r b c u v f g : HF.Formula n) :=
  andF ((l.imp r).imp a) (andF ((b.imp c).imp r)
    (andF u (andF v (andF f g))))

theorem separate {x y : HF.Formula n} (t : D Γ (andF x y) d)
    (low : depth (andF x y) ≤ 950) :
    D Γ x (d+24) ∧ D Γ y (d+24) ∧ depth y ≤ 950 := by
  have b := room (low.trans (by decide))
  exact ⟨t.left b,t.right b,by rw [depth_and] at low; omega⟩

theorem closeSingle (ha : depth a ≤ 800) (hl : depth l ≤ 800) (hr : depth r ≤ 800)
    (hu : depth u ≤ 900) (hv : depth v ≤ 900)
    (work : ∀ {Γ : List (HF.Formula n)}, D Γ u 48 → D Γ v 48 → D Γ l 0 → D Γ r 575) :
    Closes a (single a l r u v) := by
  have dep : depth (single a l r u v) ≤ 950 := by
    simp only [single,depth,depth_and]
    omega
  refine ⟨dep,?_⟩
  intro Γ h
  obtain ⟨root,k,b₁⟩ := separate h dep
  obtain ⟨i,j,_⟩ := separate k b₁
  have t := work (push l i) (push l j) (ax List.mem_cons_self)
  have z := introAt t (hl.trans (by decide)) (hr.trans (by decide))
  exact (ap root z).enlarge le_rfl (by decide)

theorem closeDouble (ha : depth a ≤ 800) (hl : depth l ≤ 800) (hr : depth r ≤ 800)
    (hb : depth b ≤ 800) (hc : depth c ≤ 800)
    (hu : depth u ≤ 900) (hv : depth v ≤ 900) (hf : depth f ≤ 900) (hg : depth g ≤ 900)
    (work : ∀ {Γ : List (HF.Formula n)}, D Γ u 120 → D Γ v 120 → D Γ f 120 → D Γ g 120 →
      D Γ l 0 → D Γ b 0 → D Γ c 575) :
    Closes a (double a l r b c u v f g) := by
  have dep : depth (double a l r b c u v f g) ≤ 950 := by
    simp only [double,depth,depth_and]
    omega
  refine ⟨dep,?_⟩
  intro Γ h
  obtain ⟨root,k,b₁⟩ := separate h dep
  obtain ⟨inner,k,b₂⟩ := separate k b₁
  obtain ⟨i,k,b₃⟩ := separate k b₂
  obtain ⟨j,k,b₄⟩ := separate k b₃
  obtain ⟨e₁,e₂,_⟩ := separate k b₄
  have extend {w : HF.Formula n} {h : Nat} (pr : D Γ w h) (z : h ≤ 120) :
      D (b :: l :: Γ) w 120 := (push b (push l pr)).enlarge le_rfl z
  have t := work (extend i (by decide)) (extend j (by decide))
    (extend e₁ le_rfl) (extend e₂ le_rfl)
    (ax (.tail _ List.mem_cons_self)) (ax List.mem_cons_self)
  have y := ap (push l inner) (introAt t (hb.trans (by decide)) (hc.trans (by decide)))
  have z := introAt y (hl.trans (by decide)) (hr.trans (by decide))
  exact (ap root z).enlarge le_rfl (by decide)

end Row.Quantified
end Q5Bounds.Frontend.SetProof
end

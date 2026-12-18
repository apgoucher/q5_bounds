import Q5Bounds.Q5.Lower.Frontend.CodeDecideZero
import Q5Bounds.Q5.Lower.Frontend.CodeDecideInput

/-! # Building a forced inductive family from two ground child constructions -/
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

/-- Local equations for the children of a successor check. -/
structure Step (Γ : List (HF.Formula n)) (w : Site n) (y z : Fin n) : Prop where
  own (s : Fin n) : Pf Γ (valid w s) 512 → Pf Γ (child w s y z) H
  incl (s b : Fin n) : Pf Γ (valid w s) 512 → Pf Γ (child w s b y) 512 →
    Pf Γ (child w s b z) H
  split (s b : Fin n) : Pf Γ (valid w s) 512 → Pf Γ (child w s b z) 512 →
    Pf Γ (orF (child w s b y) (eqAt w s b y)) H

def Extension (Γ : List (HF.Formula n)) (w : Site n) (y z : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Step Δ (w.map f) (f y) (f z)

theorem Extension.map (h : Extension Γ w y z) (i : Force.extend f Γ Δ) :
    Extension Δ (w.map f) (f y) (f z) :=
  fun j => h (comp i j)

def Next (Γ : List (HF.Formula n)) (w : Site n) (U : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {d : Nat},
    Force.extend f Γ Δ → ∀ t y, Pf Δ (valid (w.map f) t) 512 →
      Pf Δ (child (w.map f) t y (f U)) 512 →
      (∀ {j : Nat} {Λ : List (HF.Formula j)} {g : Fin m → Fin j},
        Force.extend g Δ Λ → ∀ z, Pf Λ (named ((w.map f).map g) z) 512 →
          Pf Λ (child ((w.map f).map g) (g t) z (g (f U))) 512 →
          Extension Λ ((w.map f).map g) (g y) z → Pf Λ .bot d) →
      Pf Δ .bot (max d H+200)

def SuccLaw : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {t y : Fin n}
    (σ : Fin 4 → Fin n), Foundation.Data Γ w → Extension Γ w y (σ 0) →
      Pf Γ (valid w t) 512 → Pf Γ (eqAt w t (σ 1) y) 512 →
      Pf Γ (tr w t σ (successor 1 0)) (H+50000)

def pair : HF.Formula 4 := andF (successor 1 0) (.mem 0 2)

def clause : HF.Formula 2 := .all (.imp (.mem 0 1) (ex pair))

private theorem atChild (S : SuccLaw) (A : Foundation.Data Γ w)
    (h : Next Γ w U) (x : Fin n)
    (m : Pf Γ (memAt w p a U) 512) (vp : Pf Γ (valid w q) 512)
    (l : Pf Γ (edge w q p) 512)
    (no : Pf Γ (tr w q (Fin.cases a (env U x)) (.all (N pair))) 512) :
    Pf Γ .bot (H+61000) := by
  apply pad (Foundation.witness (k:=H+60500) m vp l ?_) (by unfold H; omega)
  intro r Δ f i t y vt tq act eq
  apply pad (h (d:=H+60000) i t y vt act ?_) (by omega)
  intro k Λ g j z live zu ext
  have D := (A.map i).map j
  have u := carryValid j vt
  let σ : Fin 4 → Fin k := Fin.cases z (g ∘ f ∘ Fin.cases a (env U x))
  have s := S σ D ext u (carryEq j eq)
  have b : Pf Λ (tr ((w.map f).map g) (g t) σ (.mem 0 2)) (H+50000) :=
    pad (childMember D u zu) (by decide)
  have c := both D.order u (by decide +kernel) (by decide +kernel) s b
  exact pad (forbid (u:=pair) (by decide +kernel) (carryTr (comp i j) no)
    live u (carryEdge j tq) c) (by decide)

theorem closure (S : SuccLaw) (A : Foundation.Data Γ w)
    (h : Next Γ w U) (p x : Fin n) :
    Pf Γ (tr w p (env U x) clause) (H+62000) := by
  apply pad (forallI (u:=.imp (.mem 0 1) (ex pair)) (d:=H+61500)
    (by decide +kernel) ?_) (by omega)
  intro m Δ f i a _
  apply pad (belowI (a:=.mem 0 1) (b:=ex pair) (d:=H+61200)
    (by decide +kernel) ?_) (by omega)
  intro k Λ g j t _ _ mem
  apply pad (belowI (a:=.all (N pair)) (b:=.bot) (d:=H+61000)
    (by decide +kernel) ?_) (by omega)
  intro l Θ k' r q vq qt no
  have old := comp (comp i j) r
  have b : Pf Λ (memAt ((w.map f).map g) t (g a) (g (f U))) 512 := mem
  have u : Next Θ (w.map (k' ∘ g ∘ f)) (k' (g (f U))) := fun j' => h (comp old j')
  have mem' := Foundation.carryMem r b
  have s := atChild S (A.map old) u (k' (g (f x))) mem' vq qt
  apply s
  have e : (k' ∘ g ∘ Fin.cases a (f ∘ env U x) : Fin 3 → Fin l) =
      Fin.cases (k' (g a)) (env (k' (g (f U))) (k' (g (f x)))) := by
    exact funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  rw [← e]
  exact no

theorem forceInd (S : SuccLaw) (A : Foundation.Data Γ w)
    (b : Initial Γ w U) (s : Next Γ w U) : InductiveAt Γ w U := by
  intro m Δ f i p x v
  have a := initial (A.map i) p (U:=f U) (fun j => b (comp i j)) x
  have c := closure S (A.map i) (U:=f U) (fun j => s (comp i j)) p x
  have u := both (A.map i).order v (by decide +kernel) (by decide +kernel)
    (pad a (by omega : H+11000 ≤ H+62000)) c
  exact pad u (by decide)

end Q5Bounds.Frontend.SetProof.Decide
end

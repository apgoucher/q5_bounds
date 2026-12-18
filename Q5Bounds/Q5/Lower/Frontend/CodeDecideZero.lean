import Q5Bounds.Q5.Lower.Frontend.CodeDecideMember

/-! # Forced emptiness and the initial member of the family -/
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

abbrev child := @Atoms.EqLogic.active n

def EmptyAt (Γ : List (HF.Formula n)) (w : Site n) (z : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ t b, Pf Δ (valid (w.map f) t) 512 →
      Pf Δ (child (w.map f) t b (f z)) 512 → Pf Δ .bot H

def Initial (Γ : List (HF.Formula n)) (w : Site n) (U : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {d : Nat},
    Force.extend f Γ Δ → ∀ p, Pf Δ (valid (w.map f) p) 512 →
      (∀ {j : Nat} {Λ : List (HF.Formula j)} {g : Fin m → Fin j},
        Force.extend g Δ Λ → ∀ z, Pf Λ (named ((w.map f).map g) z) 512 →
          Pf Λ (child ((w.map f).map g) (g p) z (g (f U))) 512 →
          EmptyAt Λ ((w.map f).map g) z → Pf Λ .bot d) →
      Pf Δ .bot (max d H+200)

theorem forceEmpty (σ : Fin 3 → Fin n) (A : Foundation.Data Γ w)
    (p : Fin n) (zero : EmptyAt Γ w (σ 0)) :
    Pf Γ (tr w p σ (empty 0)) (H+200) := by
  apply pad (forallI (u:=.imp (.mem 0 (Fin.succ 0)) .bot) (d:=H+180)
    (by decide +kernel) ?_) (by omega)
  intro m Δ f i b _
  apply pad (belowI (a:=.mem 0 (Fin.succ 0)) (b:=.bot) (d:=H+160)
    (by decide +kernel) ?_) (by omega)
  intro l Λ g j t vt _ mem
  have h : Pf Λ (memAt ((w.map f).map g) t (g b) (g (f (σ 0)))) 512 := mem
  have s := self ((A.map i).map j).order (pad vt (by decide))
  apply pad (Foundation.witness (k:=H) h (pad vt (by decide)) s ?_) (by decide)
  intro k Θ l' r a c va _ act _
  exact zero (comp (comp i j) r) a c va act

def first : HF.Formula 3 := andF (empty 0) (.mem 0 1)

theorem initial (A : Foundation.Data Γ w) (p : Fin n)
    (h : Initial Γ w U) (x : Fin n) : Pf Γ (tr w p (env U x) (ex first)) (H+11000) := by
  apply pad (belowI (a:=.all (N first)) (b:=.bot) (d:=H+10500)
    (by decide +kernel) ?_) (by omega)
  intro m Δ f i q vq _ no
  apply pad (h (d:=H+10000) i q vq ?_) (by omega)
  intro l Λ g j z live act zero
  have D := (A.map i).map j
  have u := carryValid j vq
  let σ : Fin 3 → Fin l := Fin.cases z (g ∘ f ∘ env U x)
  have a : Pf Λ (tr ((w.map f).map g) (g q) σ (empty 0)) (H+200) :=
    forceEmpty σ D (g q) zero
  have b : Pf Λ (tr ((w.map f).map g) (g q) σ (.mem 0 1)) (H+200) :=
    pad (childMember D u act) (by decide)
  have c := both D.order u (by decide +kernel) (by decide +kernel) a b
  have l' := self D.order (pad u (by decide))
  exact pad (forbid (u:=first) (by decide +kernel) (carryTr j no) live u l' c) (by decide)

end Q5Bounds.Frontend.SetProof.Decide
end

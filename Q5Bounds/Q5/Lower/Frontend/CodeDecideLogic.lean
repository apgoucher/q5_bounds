import Q5Bounds.Q5.Lower.Frontend.CodeDecideLaw

/-! # Small-height forcing rules for the inductive-set test -/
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

variable {r : Nat} {σ : Fin r → Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}

/-- Use the implication clause with the three new hypotheses at height 512. -/
theorem belowI (bound : depth (.imp a b) ≤ B+4)
    (step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ q, Pf Δ (valid (w.map f) q) 512 →
        Pf Δ (edge (w.map f) q (f p)) 512 → Pf Δ (tr (w.map f) q (f ∘ σ) a) 512 →
        Pf Δ (tr (w.map f) q (f ∘ σ) b) d) :
    Pf Γ (tr w p σ (.imp a b)) (d+10) :=
  Force.impI bound (step (intoBelow Γ w p σ a) 0
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self))

theorem forallI (bound : depth (.all u) ≤ B+4)
    (step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ y, Pf Δ (named (w.map f) y) 512 →
        Pf Δ (tr (w.map f) (f p) (Fin.cases y (f ∘ σ)) u) d) :
    Pf Γ (tr w p σ (.all u)) (d+6) :=
  Force.allI bound (step (intoBinder Γ w) 0 (get List.mem_cons_self))

theorem both (L : Laws Γ w) (v : Pf Γ (valid w p) 512)
    (sa : depth a ≤ 1000) (sb : depth b ≤ 1000)
    (h : Pf Γ (tr w p σ a) d) (g : Pf Γ (tr w p σ b) d) :
    Pf Γ (tr w p σ (andF a b)) (max d T + 9100) := by
  have da : depth (a.imp (N b)) ≤ B+3 := by simp only [depth]; unfold B; omega
  have db : depth (N b) ≤ B+3 := by simp only [depth]; unfold B; omega
  apply pad (belowI (a:=a.imp (N b)) (b:=.bot) (d:=max d T+9080)
    (by rw [depth,depth]; omega) ?_) (by omega)
  intro m Δ f i t vt tp test
  have laws : Laws Δ (w.map f) := Force.Laws.map L i
  have move {c : HF.Formula r} (sc : depth c ≤ 1000) (a : Pf Γ (tr w p σ c) d) :
      Pf Δ (tr (w.map f) t (f ∘ σ) c) (max d T + 9020) := by
    have l := down laws (sc.trans (by decide)) (pad (carryValid i v) (by decide))
      (pad vt (by decide)) (pad tp (by decide)) (carryTr i a)
    exact pad l (by omega)
  have refl := Force.self laws (pad vt (by decide))
  have big : 512 ≤ max d T + 9020 := by unfold T; omega
  have neg := Force.mp (a:=a) (b:=N b) (da.trans (by omega)) test
    (pad vt big) (pad refl (by omega)) (move sa h)
  have bad := Force.mp (a:=b) (b:=.bot) (db.trans (by omega)) neg
    (pad vt big) (pad refl (by omega)) (move sb g)
  exact pad bad (by omega)

theorem forbid (sm : depth u ≤ 1000)
    (h : Pf Γ (tr w p σ (.all (N u))) 512) (live : Pf Γ (named w y) 512)
    (v : Pf Γ (valid w q) 512) (l : Pf Γ (edge w q p) e)
    (g : Pf Γ (tr w q (Fin.cases y σ) u) d) :
    Pf Γ .bot (max (max d e) 512 + 10) := by
  have c : depth (N u) ≤ B+3 := by simp only [depth]; unfold B; omega
  have no := Force.allE (u:=N u) (by rw [depth]; omega) h live
  have bad := Force.mp (a:=u) (b:=.bot) (c.trans (by omega)) no
    (pad v (by omega : 512 ≤ max (max d e) 512)) (pad l (by omega)) (pad g (by omega))
  exact pad bad (by omega)

end Q5Bounds.Frontend.SetProof.Decide
end

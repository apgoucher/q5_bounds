import Q5Bounds.Q5.Lower.Frontend.CodeTransposeAgreeFixed
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMatch
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

/-! # Comparing entries whose segment witnesses were chosen separately -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Table
variable {G H β γ q t u v l : Fin n}

private theorem via (a : Hit Γ (iffF (.mem u β) X) 26)
    (b : Hit Γ (iffF (.mem u γ) X) 26) :
    Pf Γ (.imp (.mem u β) (.mem u γ)) 54 := by
  have h := (a.left.under (.mem u β)).ap (get (d:=0) List.mem_cons_self)
  exact ((b.right.under (.mem u β)).ap h.pf).pf.impI.enlarge
    (of_decide_eq_true rfl) le_rfl

theorem segmentEq (ext : Ext Γ) (a : Hit Γ (segment q t τ β) 24)
    (b : Hit Γ (segment q t τ γ) 24) :
    Pf Γ (.eq β γ) 100 := by
  have x : Hit (GuardRewrite.lift Γ)
      (iffF (.mem 0 β.succ) (side q.succ t.succ τ.succ 0)) 26 := a.fresh
  have y : Hit (GuardRewrite.lift Γ)
      (iffF (.mem 0 γ.succ) (side q.succ t.succ τ.succ 0)) 26 := b.fresh
  have z := (via x y).andI (via y x) (of_decide_eq_true rfl)
  have ax : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
    (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp ext
  exact (((ax.allE β).allE γ).mp (Deriv.allI (Δ:=Γ) z)).enlarge
    (of_decide_eq_true rfl) (by decide)

private theorem moveSegment (E : Order.EqEnv Γ) (a : Pf Γ (.eq γ β) 100)
    (h : Pf Γ (admissible H τ γ) 72) : Pf Γ (admissible H τ β) 1000 := by
  have eq : ∀ i, Pf Γ (.eq (three H τ γ i) (three H τ β i)) 100 :=
    Fin.cases (pad (E.refl H) (by decide)) (Fin.cases (pad (E.refl τ) (by decide))
      (Fin.cases a (fun i => i.elim0)))
  have p := E.substitute (admissible (0 : Fin 3) 1 2)
    ((depGraph ..).le.trans (by decide)) _ _ eq
  rw [depGraph,renAdm,renAdm] at p
  exact pad (ap p h) (by decide)

/-- The entries may be at any common key, including a predecessor
introduced by an application of initiality. -/
theorem compareEntries (E : Order.EqEnv Γ) (ext : Ext Γ) (law : Order.closed n equalAx ∈ Γ)
    (a : Hit Γ (segment q t τ β) 24) (b : Hit Γ (segment q t τ γ) 24)
    (g : Pf Γ (admissible G τ β) 72) (h : Pf Γ (admissible H τ γ) 72)
    (p : Pf Γ (entry G i j) 72) (r : Pf Γ (entry H i k) 72) :
    Pf Γ (.eq j k) 13527 := by
  let U := admissible G τ β
  let V := admissible H τ β
  let P := entry G i j
  let R := entry H i k
  let Δ := R :: P :: V :: U :: Γ
  have l : Ext Δ := .tail _ (.tail _ (.tail _ (.tail _ ext)))
  have z : Order.closed n equalAx ∈ Δ := .tail _ (.tail _ (.tail _ (.tail _ law)))
  have y : Pf Δ (.eq j k) 12527 := fixedAgreement (G:=G) (H:=H) (i:=i) (τ:=τ) (β:=β)
    ((((E.push U).push V).push P).push R) l z
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply y.supplyAll (e:=1000) le_rfl
  intro x w
  rcases List.mem_cons.mp w with rfl | w
  · exact pad r (by decide)
  rcases List.mem_cons.mp w with rfl | w
  · exact pad p (by decide)
  rcases List.mem_cons.mp w with rfl | w
  · exact moveSegment E (segmentEq ext b a) h
  rcases List.mem_cons.mp w with rfl | w
  · exact pad g (by decide)
  exact get w

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end

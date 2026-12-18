import Q5Bounds.Q5.Lower.Frontend.CodeTransposeAgree

/-! # Closing the offset comparison by ordinary induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get ap carry comp)
open SetArithmetic (two rename)
open GraphKit (depth)
open Order.Compose (Hit)
namespace Table
variable {n : Nat} {Γ : List (HF.Formula n)} {G H τ β i j k : Fin n}

open Line.Ground (inductionF progressiveF beforeF)

private theorem depEqual (G H i : Fin n) : depth (equalAt G H i) = 28 := rfl

private theorem depPrior (G H i : Fin n) : depth (prior G H i) = 30 := rfl

private theorem renEqual {m : Nat} (f : Fin n → Fin m) (G H i : Fin n) :
    rename f (equalAt G H i) = equalAt (f G) (f H) (f i) := rfl

private theorem renPrior {m : Nat} (f : Fin n → Fin m) (G H i : Fin n) :
    rename f (prior G H i) = prior (f G) (f H) (f i) := rfl

def equalTest : HF.Formula 3 := equalAt 1 2 0
def equalAx : HF.Formula 0 := Foundation.close (inductionF equalTest)

theorem insertEqual {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput equalAx :: Ω) :=
  h.consClosed (Foundation.ordinary equalTest (by decide)
    (by rw [equalTest,depEqual]; decide)) le_rfl le_rfl

theorem fixedGraph (E : Order.EqEnv Γ) (ext : Ext Γ) (law : Order.closed n equalAx ∈ Γ)
    (g : Pf Γ (admissible G τ β) 0) (h : Pf Γ (admissible H τ β) 0) :
    Pf Γ (.all (equalAt G.succ H.succ 0)) 12519 := by
  let A := prior G.succ H.succ 0
  let D := A :: GuardRewrite.lift Γ
  let B := entry H.succ.succ.succ 2 0
  let C := entry G.succ.succ.succ 2 1
  let Q := B :: C :: GuardRewrite.lift (GuardRewrite.lift D)
  have r := Order.added A Γ
  have l : Force.extend Fin.succ D (GuardRewrite.lift D) := fun _ w => List.mem_map_of_mem w
  have z : Force.extend Fin.succ (GuardRewrite.lift D) Q :=
    fun _ w => .tail _ (.tail _ (List.mem_map_of_mem w))
  have s := comp l z
  have f := comp r s
  have u : Pf Q (prior G.succ.succ.succ H.succ.succ.succ 2) 0 :=
    by
      have a := carry s (get (d:=0) (show A ∈ D from List.mem_cons_self))
      unfold A at a
      rw [renPrior] at a
      exact a
  have g' := carry f g
  have h' := carry f h
  rw [renAdm] at g' h'
  have t : Pf Q (.eq 1 0) 12500 := fixedStep (i:=2) (j:=1) (k:=0) (E.map f) (ext.map f)
    (G:=G.succ.succ.succ) (H:=H.succ.succ.succ) (τ:=τ.succ.succ.succ)
    (β:=β.succ.succ.succ) g' h' u
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have a : Pf D (equalAt G.succ H.succ 0) 12512 := by
    unfold Q B C GuardRewrite.lift at t
    apply t.impI.impI.allI.allI.enlarge _ le_rfl
    simp only [price,depth,depEntry,Force.K]; omega
  have progress : Pf Γ (.all (A.imp (equalAt G.succ H.succ 0))) 12518 := by
    unfold D GuardRewrite.lift at a
    apply a.impI.allI.enlarge _ le_rfl
    simp only [A,price,depth,depEqual,depPrior,Force.K]; omega
  have ax := Foundation.reopenAt (p:=inductionF equalTest) (two G H)
    (by rw [Line.Ground.depth_induction,equalTest,depEqual]; decide) law
  simp only [inductionF,progressiveF,beforeF,equalTest,rename,renEqual] at ax
  exact ap ax progress

theorem fixedAgreement (E : Order.EqEnv Γ) (ext : Ext Γ) (law : Order.closed n equalAx ∈ Γ)
    (g : Pf Γ (admissible G τ β) 0) (h : Pf Γ (admissible H τ β) 0)
    (p : Pf Γ (entry G i j) 0) (q : Pf Γ (entry H i k) 0) :
    Pf Γ (.eq j k) 12527 := by
  have w := Hit.mk (fixedGraph E ext law g h) (by rw [depth,depEqual]; decide)
  have a := w.atSlot i
  rw [renEqual] at a
  exact equalUse (G:=G) (H:=H) (i:=i) a p q

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end

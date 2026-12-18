import Q5Bounds.Q5.Lower.Frontend.CodeSetEqFinish

/-! # Changing the last test of a forcing side with its hypotheses in scope -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

abbrev Step (Γ : List (HF.Formula n)) (p q : HF.Formula n) (d : Nat) :=
  Prepare.MapProof Γ p q K d

def bind (Γ : List (HF.Formula n)) (a : HF.Formula (n+1)) :=
  a :: Γ.map (rename Fin.succ)

theorem liftBind {a : HF.Formula (n+1)} : Force.extend Fin.succ Γ (bind Γ a) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

theorem keepAll {a b c : HF.Formula (n+1)}
    (h : Step (bind Γ a) b c d) : Step Γ (.all (a.imp b)) (.all (a.imp c)) (d+12) := by
  intro hab hac
  have r : price b + 64 ≤ K ∧ price c + 64 ≤ K := by
    simp only [price,depth] at hab hac ⊢; omega
  let src := HF.Formula.all (a.imp b)
  let Θ := a :: (src :: Γ).map (rename Fin.succ)
  have pre : Pf (src :: Γ) src 0 := get List.mem_cons_self
  have u : Pf Θ (a.imp b) 2 :=
    (pre.fresh.weaken fun _ i => .tail _ i).enlarge (by omega) le_rfl
  have body : Pf (b :: Θ) c d := by
    apply (h r.1 r.2).weaken
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact List.mem_cons_self
    rcases List.mem_cons.mp hu with rfl | hu
    · exact .tail _ List.mem_cons_self
    · exact .tail _ (.tail _ (.tail _ hu))
  apply ((ap u (get List.mem_cons_self : Pf Θ a 0)).cut body).impI.allI.enlarge
  · simp only [price,depth] at hab hac ⊢; omega
  · omega

theorem keepAnd {a b c : HF.Formula n}
    (h : Step (a :: Γ) b c d) : Step Γ (andF a b) (andF a c) (d+54) := by
  intro hab hac
  have r : price b + 64 ≤ K ∧ price c + 64 ≤ K := by
    simp only [price,depth_and] at hab hac ⊢; omega
  let Θ := andF a b :: Γ
  have pre : Pf Θ (andF a b) 0 := get List.mem_cons_self
  have s : price (andF a b) ≤ K := by omega
  have t := (h r.1 r.2).impI.impI
  have f := ((t.weaken (Θ:=Θ) fun _ i => .tail _ i).mp (pre.left s)).mp (pre.right s)
  have k : Pf Θ c (d+30) := by
    apply f.enlarge
    · simp only [price,depth] at r ⊢
      simp only [price,depth_and] at hab
      omega
    · omega
  exact ((pre.left s).andI k (by omega)).enlarge le_rfl (by omega)

theorem keepEx {a b c : HF.Formula (n+1)}
    (h : Step (bind Γ a) b c d) : Step Γ (ex (andF a b)) (ex (andF a c)) (d+114) :=
  Prepare.closeOne (keepAnd h)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end

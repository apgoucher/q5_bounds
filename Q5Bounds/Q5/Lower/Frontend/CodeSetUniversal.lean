import Q5Bounds.Q5.Lower.Frontend.CodeSetLookup

/-! # Generalisation in the set verifier

Keep the earlier proof line fixed while opening two fresh variables
for an element of the universe and the extended assignment. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Children
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open CodeInduction
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}

def lift (i : Fin n) : Fin (n+2) := i.succ.succ

def member (s : Fin 6 → Fin n) : HF.Formula (n+1) := .mem 0 (s 2).succ

def more (σ : Fin n) : HF.Formula (n+2) := ordered 1 (lift σ) 0

def under (Γ : List (HF.Formula n)) (s : Fin 6 → Fin n) (σ : Fin n) :=
  more σ :: (member s :: Γ.map (rename Fin.succ)).map (rename Fin.succ)

def allAt (s : Fin 6 → Fin n) (b σ : Fin n) : HF.Formula n :=
  .all (.imp (member s) (.all (.imp (more σ) (answer (lift ∘ s) (lift b) 0))))

private theorem closeGuards {p : HF.Formula (n+1)} {q u : HF.Formula (n+2)}
    (h : D (q :: (p :: Γ.map (rename Fin.succ)).map (rename Fin.succ)) u d)
    (hp : depth p ≤ 800) (hq : depth q ≤ 800) (hu : depth u ≤ 800) :
    D Γ (.all (p.imp (.all (q.imp u)))) (d+12) := by
  apply h.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [price,depth,cap]
  omega

theorem Frame.generalisation (f : Frame Γ s) {l b a σ : Fin n}
    (link : D Γ (.mem l (s 0)) d)
    (test : D (under Γ s σ) (active (lift ∘ s) (lift l) (lift b) 0) d)
    (clause : D Γ ((allAt s b σ).imp (answer s a σ)) d) :
    D Γ (answer s a σ) (d+62) := by
  have inc : Force.extend lift Γ (under Γ s σ) := by
    intro z hz
    rw [show rename lift z = rename Fin.succ (rename Fin.succ z) from (Line.rename_comp ..).symm]
    exact .tail _ (List.mem_map_of_mem (.tail _ (List.mem_map_of_mem hz)))
  have earlier : D (under Γ s σ) (.mem (lift l) (lift (s 0))) d := by
    apply (link.subst lift).weaken
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact inc v hv
  have child := (f.map inc).child (lift l) (lift b) 0 earlier test
  have u : D Γ (allAt s b σ) (d+61) := by
    have small : depth (answer (lift ∘ s) (lift b) 0) ≤ 800 := by
      rw [answer,depth_rename]
      exact Line.satDepth
    exact closeGuards (p:=member s) (q:=more σ) child (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) small
  exact (clause.mp u).enlarge (max_le le_rfl le_rfl) (by omega)

end Q5Bounds.Frontend.SetProof.Children
end

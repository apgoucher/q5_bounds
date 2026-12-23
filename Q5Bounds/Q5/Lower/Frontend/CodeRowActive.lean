import Q5Bounds.Q5.Lower.Frontend.CodeRowSyntax

/-! # Opening and rebuilding an active row at two chosen witnesses -/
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
open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

namespace Children
open Definable (pairAt reach head)
open GraphKit (depth_ex)
variable {e : Nat} {i a σ u v : Fin n}

private theorem prices {x y z : HF.Formula n} (h : depth (andF x (andF y z)) ≤ 800) :
    price (andF x (andF y z)) ≤ cap ∧ price (andF y z) ≤ cap ∧ depth z ≤ 800 := by
  simp only [price,depth_and,cap] at h ⊢
  omega

private theorem small {x : HF.Formula n} (h : depth x ≤ 800) : price x + 64 ≤ cap := by
  unfold price cap
  omega

private theorem enterTwo {p : HF.Formula (n+2)} (u v : Fin n)
    (h : D Γ (rename (Fin.cases v (Fin.cases u id)) p) d)
    (hp : depth (ex (ex p)) ≤ 800) : D Γ (ex (ex p)) (d+24) := by
  let θ : Fin (n+2) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ atSlot u)
  have eq : atSlot v ∘ θ = Fin.cases v (Fin.cases u id) := by
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
  have a : D Γ (rename (atSlot v) (rename θ p)) d := by
    rw [Line.rename_comp,eq]
    exact h
  apply Deriv.exI u _ ((Nat.le_add_right _ 64).trans (small hp))
  rw [Line.rename_ex]
  apply Deriv.exI v a
  simp only [depth_ex,depth_rename,price,cap] at hp ⊢
  omega

def opened (Γ : List (HF.Formula n)) (p : HF.Formula (n+2)) :=
  p :: (ex p :: Γ.map (rename Fin.succ)).map (rename Fin.succ)

theorem intoOpened (Γ : List (HF.Formula n)) (p : HF.Formula (n+2)) :
    Force.extend lift Γ (opened Γ p) := by
  intro z hz
  rw [show rename lift z = rename Fin.succ (rename Fin.succ z) from (Line.rename_comp ..).symm]
  exact .tail _ (List.mem_map_of_mem (.tail _ (List.mem_map_of_mem hz)))

private theorem exitTwo {p : HF.Formula (n+2)} {q : HF.Formula n}
    (h : D Γ (ex (ex p)) d) (b : D (opened Γ p) (rename lift q) e)
    (hp : depth (ex (ex p)) ≤ 800) (hq : depth q ≤ 800) :
    D Γ q (max d e + 96) := by
  have fact : D (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have sub : depth (ex p) ≤ 800 := by rw [depth_ex] at hp; omega
  have sub' : depth (rename Fin.succ q) ≤ 800 := by rw [depth_rename]; exact hq
  rw [show rename lift q = rename Fin.succ (rename Fin.succ q) from (Line.rename_comp ..).symm] at b
  have inner := fact.exE (q:=rename Fin.succ q) b (small sub) (small sub')
  exact (h.exE inner (small hp) (small hq)).enlarge le_rfl (by omega)

/-- All five tests performed with the fixed decoder key and root. -/
structure Details (Γ : List (HF.Formula n)) (s : Fin 6 → Fin n)
    (i a σ u v : Fin n) (d : Nat) : Prop where
  table : D Γ (entry (s 3) u v) d
  key : D Γ ((VonNeumannArithmetic.number u).imp .bot) d
  assigned : D Γ (.mem σ u) d
  path : D Γ (pairAt reach v i) d
  header : D Γ (pairAt head i a) d

private theorem activePiece {s : Nat} {u v : HF.Formula s} {t : HF.Formula (s+2)}
    (a : depth (andF u (andF v (ex (ex t)))) ≤ 800) : depth t ≤ 800 := by
  simp only [depth_and,GraphKit.depth_ex] at a
  omega

private theorem witnessDepth (r u v i a σ : Fin n) :
    depth (witness r u v i a σ) ≤ 800 := by
  let ρ : Fin 6 → Fin n := Fin.cases v (Fin.cases u (Decoder.four r i a σ))
  have h := depth_rename ρ (witness 2 1 0 3 4 5)
  rw [renameWitness] at h
  have k := activeDepth (fun _ => (0 : Fin 4)) 1 2 3
  rw [openActive] at k
  exact h.le.trans (activePiece k)

private theorem fivePrices {p q r t w : HF.Formula n}
    (h : depth (andF p (andF q (andF r (andF t w)))) ≤ 800) :
    price (andF p (andF q (andF r (andF t w)))) ≤ cap ∧
    price (andF q (andF r (andF t w))) ≤ cap ∧
    price (andF r (andF t w)) ≤ cap ∧ price (andF t w) ≤ cap := by
  have a := prices h
  have b := prices a.2.2
  exact ⟨a.1,a.2.1,b.1,b.2.1⟩

theorem detailsAt (h : D Γ (witness (s 3) u v i a σ) d) :
    Details Γ s i a σ u v (d+96) := by
  obtain ⟨c₁,c₂,c₃,c₄⟩ := fivePrices (witnessDepth (s 3) u v i a σ)
  have t := h.right c₁
  have j := t.right c₂
  have k := j.right c₃
  exact ⟨(h.left c₁).enlarge le_rfl (by omega), (t.left c₂).enlarge le_rfl (by omega),
    (j.left c₃).enlarge le_rfl (by omega), k.left c₄, k.right c₄⟩

private theorem Details.collect (h : Details Γ s i a σ u v d) :
    D Γ (witness (s 3) u v i a σ) (d+96) := by
  obtain ⟨c₁,c₂,c₃,c₄⟩ := fivePrices (witnessDepth (s 3) u v i a σ)
  have last := h.path.andI h.header c₄
  have l := h.assigned.andI last c₃
  exact (h.table.andI (h.key.andI l c₂) c₁).enlarge le_rfl (by omega)

theorem Details.activate (h : Details Γ s i a σ u v d)
    (ni : D Γ (VonNeumannArithmetic.number i) d) (na : D Γ (VonNeumannArithmetic.number a) d) :
    D Γ (active s i a σ) (d+168) := by
  have dep := activeDepth s i a σ
  rw [openActive] at dep ⊢
  obtain ⟨left,right,last⟩ := prices dep
  have t : D Γ (rename (Fin.cases v (Fin.cases u id)) (body s i a σ)) (d+96) := by
    rw [body,renameWitness]
    exact h.collect
  have inner := enterTwo u v t last
  exact (ni.andI (na.andI inner right) left).enlarge le_rfl (by omega)

theorem numbers (h : D Γ (active s i a σ) d) :
    D Γ (VonNeumannArithmetic.number i) (d+24) ∧ D Γ (VonNeumannArithmetic.number a) (d+48) := by
  have dep := activeDepth s i a σ
  rw [openActive] at dep h
  obtain ⟨left,right,_⟩ := prices dep
  exact ⟨h.left left,(h.right left).left right⟩

theorem withRow {q : HF.Formula n} (h : D Γ (active s i a σ) d) (hq : depth q ≤ 800)
    (b : D (opened Γ (body s i a σ)) (rename lift q) e) :
    D Γ q (max (d+48) e + 96) := by
  have dep := activeDepth s i a σ
  rw [openActive] at dep h
  obtain ⟨left,right,last⟩ := prices dep
  exact exitTwo ((h.right left).right right) b last hq

theorem openedDetails (Γ : List (HF.Formula n)) (s : Fin 6 → Fin n) (i a σ : Fin n) :
    Details (opened Γ (body s i a σ)) (lift ∘ s) (lift i) (lift a) (lift σ) 1 0 96 := by
  exact detailsAt (d:=0) ((Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl)

/-- The new row reuses the entry and assignment from the parent. -/
theorem Frame.earlierAt (f : Frame Γ s) (h : Details Γ s i a σ u v d) {l b : Fin n}
    (nl : D Γ (VonNeumannArithmetic.number l) d) (nb : D Γ (VonNeumannArithmetic.number b) d)
    (path : D Γ (pairAt reach v l) d) (header : D Γ (pairAt head l b) d)
    (link : D Γ (.mem l (s 0)) d) :
    D Γ (answer s b σ) (d+217) := by
  have k : Details Γ s l b σ u v d := ⟨h.table,h.key,h.assigned,path,header⟩
  exact f.child l b σ (link.enlarge le_rfl (Nat.le_add_right d 168)) (k.activate nl nb)

end Children
end Q5Bounds.Frontend.SetProof
end

import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateFunctional
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveGuardForm

/-! # Removing the region guard in an iteration

A relative existential already supplies a live witness. For the
universal over indices, transitivity supplies the guard from the
ordinary membership premise.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit room)
open GraphKit (depth depth_rename depth_and depth_ex)
open HistoryAgreement.Graph (Ground)
open Q5Bounds.Choice.Relativize (rel)
variable {n d e : Nat} {Γ : List (HF.Formula n)}
    {x y z w U R i j a b : Fin n} {P Q : HF.Formula n} {A : HF.Formula (n+1)}
namespace Reverse

def Read (Γ : List (HF.Formula n)) (U : Fin n) (P : HF.Formula n) (d : Nat) : Prop :=
  depth P ≤ 1000 → Pf Γ ((rel P U id).imp P) d

theorem Read.pad (u : Read Γ U P d) (l : d ≤ e) : Read Γ U P e :=
  fun s => Strong.pad (u s) l

theorem Read.and (p : Read Γ U P d) (q : Read Γ U Q e) :
    Read Γ U (andF P Q) (max d e + 60) := by
  intro s
  let H := andF (rel P U id) (rel Q U id)
  have z : depth H ≤ 2000 := (relSize (andF P Q) U).trans (by omega)
  have u : Pf (H :: Γ) H 0 := get List.mem_cons_self
  have k := fit (z.trans (show 2000 ≤ 4000 by decide))
  have g := fit (s.trans (show 1000 ≤ 4000 by decide))
  have l := ap (extra H (p (by rw [depth_and] at s; omega))) (u.left k)
  have r := ap (extra H (q (by rw [depth_and] at s; omega))) (u.right k)
  exact (l.andI r g).impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) (by omega)

theorem Read.existsIn (h : Read (.mem 0 U.succ :: Γ.map (rename Fin.succ)) U.succ A d) :
    Read Γ U (ex A) (d + 30) := by
  intro s
  rw [relExists]
  let L := HF.Formula.mem 0 U.succ
  let B := rel A U.succ id
  let T := HF.Formula.all (L.imp (B.imp .bot))
  let F := HF.Formula.all (A.imp .bot)
  have sa : depth A ≤ 1000 := by rw [depth_ex] at s; omega
  have sb : depth B ≤ 2000 := (relSize A U.succ).trans (by omega)
  have sf : depth F ≤ 1002 := by simp only [F,depth]; omega
  have st : depth T ≤ 2003 := by simp only [T,L,depth]; omega
  let Δ := F :: (T.imp .bot) :: Γ
  let Θ := B :: L :: Δ.map (rename Fin.succ)
  have forbid : Pf Δ F 0 := get List.mem_cons_self
  have no : Pf (Δ.map (rename Fin.succ)) (A.imp .bot) 2 :=
    forbid.fresh.enlarge (max_le le_rfl (fit (sf.trans (by decide)))) le_rfl
  have f : Pf Θ (B.imp A) d := (h sa).weaken (by
    intro p i
    rcases List.mem_cons.mp i with rfl|i
    · exact .tail _ List.mem_cons_self
    exact .tail _ (.tail _ (.tail _ (.tail _ i))))
  have bad := ap (extra B (extra L no)) (ap f (get (d:=0) List.mem_cons_self))
  have t : Pf Δ T (d + 20) := bad.impI.impI.allI.enlarge
    (by simp only [price,K,L,depth]; omega) (by omega)
  have v : Pf Δ (T.imp .bot) 0 := get (.tail _ List.mem_cons_self)
  exact (ap v t).impI.impI.enlarge (by simp only [price,K,depth]; omega) (by omega)

theorem Read.members (G : Ground Γ U) (ly : Pf Γ (.mem y U) 0)
    (h : Read (.mem 0 U.succ :: Γ.map (rename Fin.succ)) U.succ A d) :
    Read Γ U (.all (.imp (.mem 0 y.succ) A)) (d + 190) := by
  intro s
  rw [relBinder]
  let L := HF.Formula.mem 0 U.succ
  let M := HF.Formula.mem 0 y.succ
  let B := rel A U.succ id
  let T := HF.Formula.all (L.imp (M.imp B))
  let Δ := T :: Γ
  let Θ := M :: Δ.map (rename Fin.succ)
  have sa : depth A ≤ 1000 := by simp only [depth] at s; omega
  have sb : depth B ≤ 2000 := (relSize A U.succ).trans (by omega)
  have st : depth T ≤ 2003 := by simp only [T,L,M,depth]; omega
  have t : Pf Δ T 0 := get List.mem_cons_self
  have u : Pf (Δ.map (rename Fin.succ)) (L.imp (M.imp B)) 2 :=
    t.fresh.enlarge (max_le le_rfl (fit (st.trans (by decide)))) le_rfl
  have i := Force.comp (Force.addContext Γ T) (Strong.bind Δ M)
  have m : Pf Θ M 0 := get List.mem_cons_self
  have l : Pf Θ L 150 := lower (x:=y.succ) (y:=0) (G.map i) (carry i ly) m
  have f : Pf (L :: Θ) (B.imp A) d := (h sa).weaken (by
    intro p j
    rcases List.mem_cons.mp j with rfl|j
    · exact List.mem_cons_self
    exact .tail _ (.tail _ (.tail _ j)))
  have v := ap (f.inlineProof l) (ap (ap (extra M u) l) m)
  exact v.impI.allI.impI.enlarge
    (by simp only [price,K,M,depth]; omega) (by omega)

theorem Read.ofBi (h : GuardRewrite.Bi Γ P (rel P U id) K d) : Read Γ U P d := by
  intro s
  have r := relSize P U
  exact h.backward.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl

theorem graphEntry (G : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (lx : Pf Γ (.mem x U) 0) (ly : Pf Γ (.mem y U) 0) : Read Γ U (entry R x y) 600 :=
  Read.ofBi (entryRead G lR (pad lx (by decide)) (pad ly (by decide)))

end Reverse
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
end

import Q5Bounds.Q5.Lower.Frontend.ForcingSignedLookup

/-! # Choosing a branch at the depth of the operation and table tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open GraphKit (Clause NameTests)
open Source.Forcing.Realize (tests)
open Q5Bounds.DoughertyJech.Embeddings.Relations (resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {e x y z w x' y' z' w' H H' V : Fin n}

open Q5Bounds.Frontend.SetProof.Order (extra)
open Force (N)

private theorem orLeft (s : depth a ≤ 512) (t : depth b ≤ 512) (l : Pf Γ a h) :
    Pf Γ (orF a b) (h+16) := by
  have f : Pf (N a :: Γ) (N a) 0 := get List.mem_cons_self
  have r := extra (N b) (Force.ap f (extra _ l))
  apply r.impI.classical.impI.enlarge _ (by omega)
  simp only [price,K,depth]; omega

private theorem orRight (s : depth a ≤ 512) (t : depth b ≤ 512) (l : Pf Γ b h) :
    Pf Γ (orF a b) (h+16) := by
  apply (extra (N a) l).impI.enlarge _ (by omega)
  simp only [price,K,depth]; omega

private theorem reject (s : depth a ≤ 512) (_t : depth b ≤ 512)
    (x : Pf Γ (orF a b) h) (j : Pf Γ (N b) h) : Pf Γ a (h+12) := by
  have z : Pf (N a :: Γ) (N a) 0 := get List.mem_cons_self
  have p := Force.ap (extra _ j) (Force.ap (extra _ x) z)
  apply p.impI.classical.enlarge _ (by omega)
  simp only [price,K,depth]; omega

def flag (i : Fin n) : Bool → HF.Formula n
  | false => empty i
  | true => N (empty i)

def fork (i : Fin n) (p q : HF.Formula n) :=
  orF (andF (empty i) p) (andF (N (empty i)) q)

theorem flagDepth (i : Fin n) (j : Bool) : depth (flag i j) ≤ 4 := by
  cases j <;> exact of_decide_eq_true rfl

theorem forkDepth (i : Fin n) (s : depth a ≤ 470) (t : depth b ≤ 470) :
    depth (fork i a b) ≤ 490 := by
  have x : depth (empty i) = 2 := rfl
  change depth ((N (andF (empty i) a)).imp (andF (N (empty i)) b)) ≤ 490
  simp only [N,depth_and,depth,x]; omega

theorem putBit (i : Fin n) (s : depth a ≤ 470) (t : depth b ≤ 470) (j : Bool)
    (f : Pf Γ (flag i j) h) (u : Pf Γ (if j then b else a) h) :
    Pf Γ (fork i a b) (h+40) := by
  have r : depth (empty i) = 2 := rfl
  have l : depth (andF (empty i) a) ≤ 512 := by rw [depth_and,r]; omega
  have k : depth (andF (N (empty i)) b) ≤ 512 := by
    simp only [N,depth,depth_and,r]; omega
  cases j with
  | false =>
    have h := (show Pf Γ (empty i) _ from f).andI (show Pf Γ a _ from u)
      (by unfold price K; omega)
    exact Force.pad (orLeft l k h) (by omega)
  | true =>
    have h := (show Pf Γ (N (empty i)) _ from f).andI (show Pf Γ b _ from u)
      (by unfold price K; omega)
    exact Force.pad (orRight l k h) (by omega)

theorem getBit (i : Fin n) (s : depth a ≤ 470) (t : depth b ≤ 470) (j : Bool)
    (f : Pf Γ (flag i j) h) (u : Pf Γ (fork i a b) h) :
    Pf Γ (if j then b else a) (h+64) := by
  let A := andF (empty i) a
  let B := andF (N (empty i)) b
  have r : depth (empty i) = 2 := rfl
  have l : depth A ≤ 512 := by unfold A; rw [depth_and,r]; omega
  have k : depth B ≤ 512 := by simp only [B,N,depth,depth_and,r]; omega
  have la : price A ≤ K := by unfold price K; omega
  have lb : price B ≤ K := by unfold price K; omega
  cases j with
  | false =>
    have z : Pf (B :: Γ) B 0 := get List.mem_cons_self
    have d : Pf Γ (N B) (h+27) := by
      apply (Force.ap (z.left lb) (extra B f)).impI.enlarge _ (by omega)
      simp only [price,K,depth]; omega
    have c := reject l k (Force.pad u (by omega : h ≤ h+27)) d
    exact Force.pad (c.right la) (by omega)
  | true =>
    have z : Pf (A :: Γ) A 0 := get List.mem_cons_self
    have d : Pf Γ (N A) (h+27) := by
      apply (Force.ap (extra A f) (z.left la)).impI.enlarge _ (by omega)
      simp only [price,K,depth]; omega
    have c : Pf Γ B (h+28) := Force.pad (Force.ap u d) (by omega)
    exact Force.pad (c.right lb) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end

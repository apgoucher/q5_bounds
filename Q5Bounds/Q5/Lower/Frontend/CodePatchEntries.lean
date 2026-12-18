import Q5Bounds.Q5.Lower.Frontend.CodePatchFilter

/-! # Inserting the new pair and preserving all other keys -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

def row (i a q g : Fin n) := andF (ordered i a q) (.mem q g)

theorem rowDepth (i a q g : Fin n) : depth (row i a q g) = 21 := rfl

theorem rowParts (u : Pf Γ (row i a q g) 0) :
    Pf Γ (ordered i a q) 24 ∧ Pf Γ (.mem q g) 24 := by
  have z : price (row i a q g) ≤ K := by rw [price,rowDepth]; decide
  exact ⟨u.left z,u.right z⟩

theorem writeEntry (u : Pf Γ (ordered i a q) 24) (m : Pf Γ (.mem q g) d)
    (pos : 24 ≤ d) : Pf Γ (entry g i a) (d+36) := by
  have r : Pf Γ (row i a q g) (d+24) := by
    apply pad (u.andI m (by change price (row i a q g) ≤ K; rw [price,rowDepth]; decide))
    omega
  exact Deriv.exI q r (by change price (entry g i a) ≤ K; rw [price,entryDepth]; decide)

private theorem acceptSelf (e : Env Γ) (g p v : Fin n) : Pf Γ (eligible p p g v) 246 := by
  let bad := neg (.eq p p)
  let a := andF (.mem p g) (neg (key v p))
  have r : Pf (bad :: Γ) bad 0 := get List.mem_cons_self
  have t := ap r ((e.push bad).refl p)
  exact (extra (neg a) t).impI.classical.impI.enlarge (of_decide_eq_true rfl) (by decide)

theorem State.newEntry (k : State Γ g v w p A h) : Pf Γ (entry h v w) 307 :=
  writeEntry k.code (k.write (pad k.point (by decide)) (acceptSelf k.env g p v)) (by decide)

private theorem reverseNe (e : Env Γ) (b : Pf Γ (neg (.eq i v)) 0) :
    Pf Γ (neg (.eq v i)) 8 := by
  have u : Pf (.eq v i :: Γ) (.eq v i) 0 := get List.mem_cons_self
  exact (ap (extra _ b) ((e.push _).symm u)).impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem State.keepRow (k : State Γ g v w p A h) (b : Pf Γ (neg (.eq i v)) 0)
    (u : Pf Γ (row i a q g) 0) : Pf Γ (entry h i a) 307 := by
  obtain ⟨d,m⟩ := rowParts u
  have no := notKeyOf k.env d (reverseNe k.env b)
  have hit := m.andI no (of_decide_eq_true rfl)
  have a : Pf Γ (eligible q p g v) 246 :=
    (extra (neg (.eq q p)) hit).impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact writeEntry d (k.write (k.original m) a) (by decide)

private theorem State.keepEntry (k : State Γ g v w p A h) (b : Pf Γ (neg (.eq i v)) 0)
    (u : Pf Γ (entry g i a) 0) : Pf Γ (entry h i a) 355 := by
  let z := row i.succ a.succ 0 g.succ
  have r : Pf (z :: Γ.map (rename Fin.succ)) z 0 := get List.mem_cons_self
  have d := (k.next z).keepRow (i:=i.succ) (AddSeed.raise z b) r
  exact Deriv.exE (p:=z) (q:=entry h i a) u d
    (by rw [price,depth_ex]; unfold z; rw [rowDepth]; decide)
    (by rw [price,entryDepth]; decide)

theorem State.retained (k : State Γ g v w p A h) : Pf Γ (retain g h v) 367 := by
  let u := neg (HF.Formula.eq 1 v.succ.succ)
  let z := entry g.succ.succ 1 0
  have i := (k.fresh.fresh.push u).push z
  have d := i.keepEntry (i:=1) (a:=0) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply d.impI.impI.allI.allI.enlarge _ le_rfl
  simp only [price,z,u,depth,entryDepth,K,cap]
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Patch
end

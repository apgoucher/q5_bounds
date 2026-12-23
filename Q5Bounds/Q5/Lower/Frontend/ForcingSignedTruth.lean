import Q5Bounds.Q5.Lower.Frontend.ForcingSignedAt

/-! The equality and membership operations read the values of the assignment graphs. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc
open Q5Bounds.Frontend.SetProof.Order (added extra)

private theorem depEntry (g x y : Fin n) : depth (entry g x y) = 24 := rfl

private theorem sameEntry (E : Order.EqEnv Γ) (h : Pf Γ (entry A x y) k)
    (e : Pf Γ (.eq y z) 0) : Pf Γ (entry A x z) (k+360) := by
  let P : HF.Formula 3 := entry 0 1 2
  have sm : depth P = 24 := rfl
  have changeVal : Pf Γ ((entry A x y).imp (entry A x z)) (2+69+12*depth P) := by
    apply E.substitute P (sm.le.trans (by decide)) (three A x y) (three A x z)
    exact Fin.cases (E.refl A) (Fin.cases (E.refl x)
      (Fin.cases (Force.pad e (by decide)) (fun i => i.elim0)))
  exact Force.pad (Force.ap changeVal h) (by rw [sm]; omega)

theorem eqValue (a : Absolute.Box Γ U k) (law : Pf Γ (output .eq U A B R) 0)
    (lo : Pf Γ (.mem x U) k) (r : Reads Γ A x y k) (s : Reads Γ B x z k) :
    Reading Γ (.eq y z) (.mem x R) 128 (k+2^16) := by
  let P := andF (entry A.succ x.succ 0) (entry B.succ x.succ 0)
  have sm : depth P ≤ 64 := by simp only [P,depth_and,depEntry]; decide
  have read : Reading Γ (.eq y z) (ex P) 128 (k+512) := by
    refine ⟨Nat.zero_le _,by rw [depth_ex]; omega,?_,?_⟩
    · let q := HF.Formula.eq y z
      have t := sameEntry (z:=z) (a.eqs.push q) (extra q r.hit) (get List.mem_cons_self)
      have w := (done t).leftRight (done (extra q s.hit))
      have b := Goal.witness (P:=P) z w
      exact Force.pad (b.imp (by simp only [q,depth,depth_ex]; omega)) (by omega)
    · let Θ := ex P :: Γ
      let Δ := P :: Θ.map (rename Fin.succ)
      have j := Force.comp (Force.addContext Γ (ex P)) (added P Θ)
      have h : Hit Δ P 0 := ⟨get List.mem_cons_self,sm.trans (by decide)⟩
      have l := r.unique j 0 (Force.pad h.left.pf (by decide))
      have u := s.unique j 0 (Force.pad h.right.pf (by decide))
      have E := a.eqs.map j
      have t := E.trans (E.symm l) u
      have v : Hit Θ (ex P) 0 := ⟨get List.mem_cons_self,by rw [depth_ex]; omega⟩
      exact Force.pad ((v.elim (p:=.eq y z) (done t)).imp
        (by simp only [depth,depth_ex]; omega)) (by omega)
  exact (chain read (atValue law lo) (by decide) (by decide)).grow (by decide) (by omega)

theorem memValue (a : Absolute.Box Γ U k) (law : Pf Γ (output .mem U A B R) 0)
    (lo : Pf Γ (.mem x U) k) (r : Reads Γ A x y k) (s : Reads Γ B x z k) :
    Reading Γ (.mem y z) (.mem x R) 128 (k+2^16) := by
  let P := andF (entry A.succ.succ x.succ.succ 1)
    (andF (entry B.succ.succ x.succ.succ 0) (.mem 1 0))
  have sm : depth P ≤ 64 := by simp only [P,depth_and,depEntry,depth]; decide
  have read : Reading Γ (.mem y z) (ex (ex P)) 128 (k+512) := by
    refine ⟨Nat.zero_le _,by rw [depth_ex,depth_ex]; omega,?_,?_⟩
    · let q := HF.Formula.mem y z
      have m : Pf (q :: Γ) q 0 := get List.mem_cons_self
      have t := (done (extra q s.hit)).leftRight (done m)
      have w := (done (extra q r.hit)).leftRight t
      let Q := andF (entry A.succ x.succ y.succ)
        (andF (entry B.succ x.succ 0) (.mem y.succ 0))
      have b := Goal.witness (P:=Q) z w
      have c := Goal.witness (P:=ex P) y b
      exact Force.pad (c.imp (by simp only [q,depth,depth_ex]; omega)) (by omega)
    · let Θ := ex (ex P) :: Γ
      let Ξ := ex P :: Θ.map (rename Fin.succ)
      let Δ := P :: Ξ.map (rename Fin.succ)
      have j := Force.comp (Force.addContext Γ (ex (ex P)))
        (Force.comp (added (ex P) Θ) (added P Ξ))
      have h : Hit Δ P 0 := ⟨get List.mem_cons_self,sm.trans (by decide)⟩
      have l := r.unique j 1 (Force.pad h.left.pf (by decide))
      have u := s.unique j 0 (Force.pad h.right.left.pf (by decide))
      have t := Force.ap ((a.eqs.map j).mem l u) h.right.right.pf
      have v : Hit Ξ (ex P) 0 := ⟨get List.mem_cons_self,by rw [depth_ex]; omega⟩
      have w : Hit Θ (ex (ex P)) 0 := ⟨get List.mem_cons_self,by rw [depth_ex,depth_ex]; omega⟩
      have b := v.elim (p:=.mem y.succ z.succ) (done t)
      exact Force.pad ((w.elim (p:=.mem y z) b).imp (by simp only [depth,depth_ex]; omega)) (by omega)
  exact (chain read (atValue law lo) (by decide) (by decide)).grow (by decide) (by omega)

end Calc

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end

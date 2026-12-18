import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateFunctional
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDoubleBase

/-! # Eliminating the two bounded existential witnesses at a binary term -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open MatrixEval (E)
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (two)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.neg MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {α β : E} {P : HF.Formula n} {p' h' : Fin n}
variable {l r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ τ₁ τ₂ : Fin n} {mul : Bool}
open Source.Forcing.Decoder (four four_map)
open GuardRewrite (neg)
open Least (refuteAll)
open Strong (fit)

def marked (P : HF.Formula 4) (U u v y : Fin n) : HF.Formula (n+2) :=
  andF (.eq 1 u.succ.succ) <| andF (.eq 0 v.succ.succ)
    (rename (four 1 0 y.succ.succ U.succ.succ) P)

private theorem markedSize {P : HF.Formula 4} (small : depth P ≤ 500) :
    depth (marked P U u v y) ≤ 510 := by
  simp only [marked,depth_and,depth,depth_rename]
  omega

theorem doubleChoose {P : HF.Formula 4} (E : Order.EqEnv Γ)
    (small : depth P ≤ 500) (lu : Pf Γ (.mem u U) 0) (lv : Pf Γ (.mem v U) 0) :
    Bi Γ (refuteAll U (refuteAll U.succ (marked P U u v y)))
      (rename (four u v y U) P) K 8000 := by
  let M := marked P U u v y
  let R := rename (four u v y U) P
  let L := HF.Formula.mem 0 U.succ
  let L' := HF.Formula.mem 0 U.succ.succ
  let Q := HF.Formula.all (L'.imp (M.imp .bot))
  let V := HF.Formula.all (L.imp ((Q.imp .bot).imp .bot))
  have sm : depth M ≤ 510 := markedSize small
  have sr : depth R ≤ 500 := by unfold R;rw [depth_rename];exact small
  have sq : depth Q ≤ 520 := by simp only [Q,L',depth];omega
  have sv : depth V ≤ 530 := by simp only [V,L,depth];omega
  apply Bi.ofProofs
  · let Δ := (R.imp .bot)::(V.imp .bot)::Γ
    let Ξ := (Q.imp .bot) :: L :: Δ.map (rename Fin.succ)
    let Θ := M :: L' :: Ξ.map (rename Fin.succ)
    have e : Order.EqEnv Θ := (((((E.push _).push _).next _).push _).next _).push _
    have h : Pf Θ M 0 := get List.mem_cons_self
    have x₀ : Pf Θ (.eq 1 u.succ.succ) 24 := h.left (fit (sm.trans (by decide)))
    have h' := h.right (fit (sm.trans (by decide)))
    have s' : depth (andF (.eq 0 v.succ.succ) (rename (four (1 : Fin (n+2)) 0 y.succ.succ U.succ.succ) P)) ≤ 510 := by
      rw [depth_and,depth,depth_rename]; omega
    have x₁ : Pf Θ (.eq 0 v.succ.succ) 48 := h'.left (fit (by omega))
    have x₂ := h'.right (fit (by omega))
    have a : Order.AtRank.Agree K Θ (four 1 0 y.succ.succ U.succ.succ)
        (four u.succ.succ v.succ.succ y.succ.succ U.succ.succ) 64 := by
      have same (a : Fin (n+2)) := pad (Order.AtRank.refl (k:=K) (by decide) e a)
        (show 2 ≤ 64 by decide)
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
      · exact ⟨pad x₀ (by decide),pad (Order.AtRank.symm (by decide) e x₀) (by decide)⟩
      · exact ⟨pad x₁ (by decide),pad (Order.AtRank.symm (by decide) e x₁) (by decide)⟩
      · exact ⟨same y.succ.succ,same y.succ.succ⟩
      · exact ⟨same U.succ.succ,same U.succ.succ⟩
    have m := Order.AtRank.congr e P (by unfold K;omega) _ _ a (by decide)
    have b : Pf Θ (rename Fin.succ (rename Fin.succ R)) 6300 := by
      unfold R
      rw [Line.rename_comp,Line.rename_comp,four_map]
      exact pad (ap m x₂) (by omega)

    have no : Pf Θ ((rename Fin.succ (rename Fin.succ R)).imp .bot) 0 :=
      get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    have q : Pf Ξ Q 6400 :=
      (ap no b).impI.impI.allI.enlarge
        (by simp only [price,K,depth,L'];omega) (by decide)
    have bad := ap (get (Γ:=Ξ) (p:=Q.imp .bot) (d:=0) List.mem_cons_self) q
    have v' : Pf Δ V 6600 :=
      bad.impI.impI.allI.enlarge (by simp only [price,K,depth,L];omega) (by decide)
    have clash := ap (get (Γ:=Δ) (p:=V.imp .bot) (d:=0) (.tail _ List.mem_cons_self)) v'
    exact clash.impI.classical.impI.enlarge (by simp only [price,K,depth];omega) (by decide)
  · let Δ := V::R::Γ
    have same (a : Fin n) := Order.AtRank.refl (k:=K) (by decide) ((E.push R).push V) a
    have yes : Pf Δ (andF (.eq u u) (andF (.eq v v) R)) 50 :=
      (same u).andI ((same v).andI (get (d:=0) (.tail _ List.mem_cons_self))
        (fit (by rw [depth_and,depth];omega))) (fit (by simp only [depth_and,depth];omega))
    have l := (get (Γ:=Δ) (p:=V) (d:=0) List.mem_cons_self).allE u
    have i := ap (l.enlarge (max_le le_rfl (fit (sv.trans (by decide)))) le_rfl) (extra V (extra R lu))
    let A := rename (Fin.cases u id) Q
    have s : depth A ≤ 520 := by unfold A;rw [depth_rename];exact sq
    have t := (get (Γ:=A::Δ) (p:=A) (d:=0) List.mem_cons_self).allE v
    have tt : Pf (A::Δ) ((HF.Formula.mem v U).imp ((andF (.eq u u) (andF (.eq v v) R)).imp .bot)) 2 := by
      have j := t.enlarge (max_le le_rfl (fit (s.trans (by decide)))) le_rfl
      let f : Fin (n+2) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ Fin.cases u id)
      have j' : Pf (A::Δ) (rename (atSlot v) (rename f (L'.imp (M.imp .bot)))) 2 := j
      have e : rename (atSlot v) (rename f (L'.imp (M.imp .bot))) =
          ((HF.Formula.mem v U).imp ((andF (.eq u u) (andF (.eq v v) R)).imp .bot)) := by
        simp only [M,marked,L',Line.rename_and,rename,Line.rename_comp,four_map]
        rfl
      rw [e] at j'
      exact j'
    have k := ap (ap tt (extra A (extra V (extra R lv)))) (extra A yes)
    have a : Pf Δ (A.imp .bot) 100 := k.impI.enlarge (by simp only [price,K,depth];omega) (by decide)
    change Pf Δ ((A.imp .bot).imp .bot) _ at i
    exact (ap i a).impI.impI.enlarge (by simp only [price,K,depth];omega) (by decide)

open Arithmetic (op opSmall opMap)
open private Arithmetic.agree from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateFunctional

theorem resultUnique (A : Base Γ) (step : Pf Γ (op mul u v w) 0) (y : Fin n) :
    Bi Γ (op mul u v y) (.eq y w) K 25000 := by
  have s := opSmall mul u v y
  apply Bi.ofProofs
  · let L := op mul u v y
    have p := Arithmetic.agree (A.map (Force.addContext Γ L))
      (a:=y) (get List.mem_cons_self) (extra L step)
    exact p.impI.enlarge (by simp only [K,price,depth,L];omega) (by decide)
  · let N := HF.Formula.eq y w
    have e := A.eq.push N
    have same (a : Fin n) := pad (Order.AtRank.refl (k:=K) (by decide) e a)
      (show 2 ≤ 6 by decide)
    have q : Pf (N::Γ) (.eq y w) 0 := get List.mem_cons_self
    have a : Order.AtRank.Agree K (N::Γ) (three u v w) (three u v y) 6 := by
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
      · exact ⟨same u,same u⟩
      · exact ⟨same v,same v⟩
      · exact ⟨pad (Order.AtRank.symm (by decide) e q) (by decide),pad q (by decide)⟩
    have t := opSmall mul (0 : Fin 3) 1 2
    have k := Order.AtRank.congr e (op mul 0 1 2) (by unfold K;omega) _ _ a (by decide)
    rw [opMap,opMap] at k
    have out : Pf (N::Γ) (op mul u v y) 3000 := pad (ap k (extra N step)) (by omega)
    exact out.impI.enlarge (by simp only [N,K,price,depth];omega) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessArithmetic

/-! # Composing the two directions of the arithmetic test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Rebase
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Strong (Pf K extra get)
open GraphKit (depth)
open Row.MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
variable {n : Nat} {Γ : List (HF.Formula n)} {U D σ p u v : Fin n}

private theorem discharge {P Q : HF.Formula n} (a : depth P ≤ 220) (b : depth Q ≤ 220)
    (t : Pf (Q.imp .bot :: P :: Γ) .bot (2^238+80000)) :
    Pf Γ (P.imp Q) (2^238+81000) :=
  t.impI.classical.impI.enlarge (by simp only [price,K,depth];omega) (by decide)

theorem quantify (A : Base Γ) (B : Ground Γ U)
    (live : Pf Γ (.mem σ U) 0) (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (h : Checks Γ U D σ p u v) :
    Bi Γ (quantified false U D p σ) (.mem u v) K (2^238+81000) := by
  let P := quantified false U D p σ
  let Q := HF.Formula.mem u v
  have sp : depth P ≤ 220 := quantifiedSize false U D p σ
  have sq : depth Q ≤ 220 := by unfold Q; rw [depth];decide
  refine Bi.ofProofs (discharge sp sq ?_) (discharge sq sp ?_)
  · let a := Force.comp (Force.addContext Γ P) (Force.addContext _ (Q.imp .bot))
    exact forward (D:=D) (p:=p) (σ:=σ) (u:=u) (v:=v) (A.map a) (B.map a)
      (extra _ (extra _ live)) (extra _ (extra _ nu)) (Checks.map h a)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  · let a := Force.comp (Force.addContext Γ Q) (Force.addContext _ (P.imp .bot))
    exact backward (D:=D) (p:=p) (σ:=σ) (u:=u) (v:=v) (A.map a) (B.map a)
      (extra _ (extra _ live)) (extra _ (extra _ nu)) (extra _ (extra _ nv)) (Checks.map h a)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Rebase
end

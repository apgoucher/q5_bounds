import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGatePair

/-! # Empty and successor tests on live objects -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Q5Bounds.Choice.Relativize (rel)
namespace Arithmetic
variable {n : Nat} {Γ : List (HF.Formula n)} {x y w U : Fin n}

open private guarded from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveDomain
open private actual from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateSuccessor

theorem emptyRead (b : Ground Γ U) (mx : Pf Γ (.mem x U) 0) :
    Bi Γ (empty x) (rel (empty x) U id) K 200 := by
  apply Bi.ofProofs
  · have t := guarded (Γ:=empty x :: Γ) (p:=(HF.Formula.mem 0 x.succ).imp .bot)
      U (of_decide_eq_true rfl) (get List.mem_cons_self)
    exact t.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · let R := rel (empty x) U id
    let P := HF.Formula.mem 0 x.succ
    let Δ := (R :: Γ).map (rename Fin.succ)
    have i : Force.extend Fin.succ Γ (P :: Δ) :=
      fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
    have r : Pf (R::Γ) R 0 := get List.mem_cons_self
    have h : Pf Δ ((HF.Formula.mem 0 U.succ).imp (P.imp .bot)) 2 :=
      r.fresh.enlarge (of_decide_eq_true rfl) le_rfl
    have p : Pf (P::Δ) P 0 := get List.mem_cons_self
    have l := lower (x:=x.succ) (y:=0) (b.map i) (carry i mx) p
    exact (ap (ap (extra P h) l) p).impI.allI.impI.enlarge
      (of_decide_eq_true rfl) (by decide)

theorem successorRead (b : Ground Γ U) (mx : Pf Γ (.mem x U) 0)
    (my : Pf Γ (.mem y U) 0) :
    Bi Γ (successor x y) (rel (successor x y) U id) K 250 := by
  apply Bi.ofProofs
  · have t := guarded (Γ:=successor x y :: Γ)
      (p:=Superhuge.both (.mem 0 y.succ) (orF (.mem 0 x.succ) (.eq 0 x.succ)))
      U (of_decide_eq_true rfl) (get List.mem_cons_self)
    exact t.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · let R := rel (successor x y) U id
    have t := actual (b.map (Force.addContext Γ R)) (extra R mx) (extra R my)
      (get List.mem_cons_self)
    exact t.impI.enlarge (of_decide_eq_true rfl) (by decide)

end Arithmetic
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

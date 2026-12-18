import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReverseBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericNaturalBase

/-! # Reading the step witnesses in an arbitrary live graph -/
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

abbrev shift (i : Fin n) := i.succ.succ.succ

theorem Read.triple {T : HF.Formula (n+3)}
    (h : ∀ {Δ : List (HF.Formula (n+3))}, Force.extend shift Γ Δ →
      Pf Δ (.mem 2 (shift U)) 0 → Pf Δ (.mem 1 (shift U)) 0 → Pf Δ (.mem 0 (shift U)) 0 →
      Read Δ (shift U) T d) :
    Read Γ U (ex (ex (ex T))) (d + 90) := by
  let L := HF.Formula.mem 0 U.succ
  let M := HF.Formula.mem 0 U.succ.succ
  let N := HF.Formula.mem 0 (shift U)
  let Δ := L :: Γ.map (rename Fin.succ)
  let Θ := M :: Δ.map (rename Fin.succ)
  have i := Force.comp (Strong.bind Γ L) (Force.comp (Strong.bind Δ M) (Strong.bind Θ N))
  refine Read.existsIn (Read.existsIn (Read.existsIn ?_))
  exact h i (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)

theorem plusSteps (G : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (ly : Pf Γ (.mem y U) 0) : Read Γ U (AddAdvance.steps R y) 1060 := by
  let L := HF.Formula.mem 0 U.succ
  let Δ := L :: Γ.map (rename Fin.succ)
  have i := Strong.bind Γ L
  have k : Pf Δ L 0 := get List.mem_cons_self
  refine Read.members G ly (Read.triple (T:=AddAdvance.node (shift R.succ)
    (shift (0 : Fin (n+1))) 2 1 0) (d:=780) ?_)
  intro Θ e lv lj lw
  have b := G.map (Force.comp i e)
  have g : Pf Θ (.mem (shift R.succ) (shift U.succ)) 0 := carry (Force.comp i e) lR
  have t : Pf Θ (.mem (shift (0 : Fin (n+1))) (shift U.succ)) 0 := carry e k
  exact (graphEntry b g t lv).and ((Read.ofBi (successorRead b t lj)).and
    ((Read.ofBi (successorRead b lv lw)).and (graphEntry b g lj lw)))

/-- Multiplication advances the running value by the fixed first
operand. The addition proof must therefore be available after all
four fresh variables have been introduced. -/
theorem prodSteps (G : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (lx : Pf Γ (.mem x U) 0) (ly : Pf Γ (.mem y U) 0)
    (add : ∀ {m : Nat} {Δ : List (HF.Formula m)} {U x y z : Fin m}, Ground Δ U →
      Pf Δ (.mem x U) 0 → Pf Δ (.mem y U) 0 → Pf Δ (.mem z U) 0 →
      Read Δ U (plus x y z) 66000) :
    Read Γ U (MulAdvance.steps R x y) 66460 := by
  let L := HF.Formula.mem 0 U.succ
  let Δ := L :: Γ.map (rename Fin.succ)
  have i := Strong.bind Γ L
  have k : Pf Δ L 0 := get List.mem_cons_self
  refine Read.members G ly (Read.triple (T:=MulAdvance.node (shift R.succ) (shift x.succ)
    (shift (0 : Fin (n+1))) 2 1 0) (d:=66180) ?_)
  intro Θ e lv lj lw
  have b := G.map (Force.comp i e)
  have g : Pf Θ (.mem (shift R.succ) (shift U.succ)) 0 := carry (Force.comp i e) lR
  have X : Pf Θ (.mem (shift x.succ) (shift U.succ)) 0 := carry (Force.comp i e) lx
  have t : Pf Θ (.mem (shift (0 : Fin (n+1))) (shift U.succ)) 0 := carry e k
  exact (graphEntry b g t lv).and ((Read.ofBi (successorRead b t lj)).and
    ((add b lv X lw).and (graphEntry b g lj lw)))

end Reverse
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
end

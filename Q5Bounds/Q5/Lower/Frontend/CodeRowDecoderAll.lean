import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementView

/-! # Universal generalisation in the decoder equation

The universal branch is the seventh of eight alternatives. Its child
code is fixed before the new argument and stack are quantified. The
live stack guard remains outside the disjunction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf get extra ap pad fit)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Source.Forcing.Arithmetic.Test (decoder)
open HistoryAgreement.Graph (formulaView formulaViewDepth)

variable {n m d : Nat} {Γ : List (HF.Formula n)}
    {p q : HF.Formula n} {U D a x : Fin n}

def allCase (U D a x : Fin n) : HF.Formula n :=
  ex (andF (andF (.mem 0 a.succ) (rename (three D.succ a.succ 0) decoder.all))
    (.all (.imp (.mem 0 U.succ.succ)
      (.all (.imp (VonNeumannArithmetic.ordered 1 x.succ.succ.succ 0)
        (MP.sat U.succ.succ.succ D.succ.succ.succ 2 0))))))

theorem allCaseMap (ρ : Fin n → Fin m) (U D a x : Fin n) :
    rename ρ (allCase U D a x) = allCase (ρ U) (ρ D) (ρ a) (ρ x) := by
  simp only [allCase,Line.rename_ex,Line.rename_and,rename,Line.rename_comp,
    SetArithmetic.three_map,MP.satMap,Order.renameOrdered]
  rfl

theorem allCaseSize (U D a x : Fin n) : depth (allCase U D a x) ≤ 500 := by
  simp only [allCase,depth_and,depth_ex,MP.satDepth,depth_rename,
    DecoderLookup.orderedDepth,depth]
  decide +kernel

private def Branch (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) :=
  depth p ≤ 500 → Pf Γ p d

private theorem skip (b : Branch Γ q d) : Branch Γ (orF p q) (d+16) := by
  intro h
  rw [DecoderLookup.orDepth] at h
  apply (extra (p.imp .bot) (b (by omega))).impI.enlarge
  · simp only [price,depth,Strong.K]
    omega
  · omega

private theorem select (b : Pf Γ p d) : Branch Γ (orF p q) (d+16) := by
  intro h
  rw [DecoderLookup.orDepth] at h
  let neg := p.imp .bot
  have r : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have c := extra (q.imp .bot) (ap r (extra neg b))
  apply c.impI.classical.impI.enlarge
  · simp only [price,neg,depth,Strong.K]
    omega
  · omega

private theorem guarded (live : Pf Γ p 8192) (b : Branch Γ q d)
    (h : depth (andF p q) ≤ 500) : Pf Γ (andF p q) (max 8192 d+24) := by
  refine live.andI (b ?_) (fit (h.trans (by decide)))
  rw [depth_and] at h
  omega

theorem universalView (live : Pf Γ (.mem x U) 8192)
    (witness : Pf Γ (allCase U D a x) d) :
    Pf Γ (formulaView U D a x) (max d 8192 + 2000) := by
  refine pad (guarded (d:=d+112) live ?_ (formulaViewDepth U D a x)) (by omega)
  exact skip (skip (skip (skip (skip (skip (select witness))))))

end Q5Bounds.Frontend.SetProof.Row.Rejection
end

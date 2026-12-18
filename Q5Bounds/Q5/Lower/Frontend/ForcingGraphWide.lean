import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

/-! # Opening a graph row for a larger clause conclusion -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawUnion (Idx)
open CodeInduction.Quot.Graph (C)
open Force (K)

variable {F : Ctx} {Γ : Assumptions F} {d e : Nat}
  {g : C F} {a x y : Idx F}

/-- The two existential eliminations still cost eight levels when
the conclusion is a full ambient graph clause. -/
theorem useRowWide {P : Form F} (h : D Γ (stored g a x y) d)
    (rp : formulaRank P ≤ 4096)
    (body : D (rowScope Γ g a x y) ((P.weakenFree Kind.raw).weakenFree Kind.raw) e) :
    D Γ P (max d e + 8) := by
  let Δ := sourceBody g a x y :: liftHyps .raw Γ
  have m : Deduction Δ (sourceBody g a x y) 0 0 := .hyp .here
  have inner : D Δ (P.weakenFree Kind.raw) (e+4) := by
    apply (m.exE (b:=rowBody g a x y) (q:=P.weakenFree Kind.raw) body).enlarge _ (by omega)
    have r : formulaRank (rowBody g a x y) ≤ 18 := rankRaw ..
    rw [formulaRank_weaken]
    unfold K
    omega
  apply (h.exE (b:=sourceBody g a x y) (q:=P) inner).enlarge _ (by omega)
  have r : formulaRank (sourceBody g a x y) ≤ 18 := rankTarget ..
  unfold K
  omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end

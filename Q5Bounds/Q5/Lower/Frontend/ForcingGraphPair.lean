import Q5Bounds.Q5.Lower.Frontend.ForcingGraphPairBase

/-! # Guarded ordered pairs from bounded graph collection inputs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open SetArithmetic (two three)
variable {F : Ctx} {Γ : Assumptions F} {d : Nat}

theorem pairAmbient (h : RawCollect.Inputs Γ d) (ed : d ≤ 14) (x y : Idx F)
    (gx : Deduction Γ (guard (nm x)) 6000 256)
    (gy : Deduction Γ (guard (nm y)) 6000 256) :
    Deduction Γ (quantified (orderedAt (up x) (up y) .here)) 6000 828 := by
  let ρ := two (nm x) (nm y)
  have s : Supply Γ ρ [Order.pairLaw 2] 6000 600 := by
    constructor
    · exact Fin.cases (gx.enlarge le_rfl (by decide))
        (Fin.cases (gy.enlarge le_rfl (by decide)) (fun i => i.elim0))
    · intro u hu
      obtain rfl := List.mem_singleton.mp hu
      rw [Order.pairLaw,Line.read_rename,Line.read_ambient]
      rw [show ρ ∘ (Fin.elim0 : Fin 0 → Fin 2) = Fin.elim0 from funext fun i => i.elim0]
      exact ambientPairing h ed
  have q := (setPairs 0 1).transport (k:=6000) (by decide) s
  rw [Line.read_ambient] at q
  rw [← readPair]
  exact q

private theorem expose {p : Form (.raw :: F)} (r : formulaRank p ≤ 150)
    (u : Deduction Γ (quantified p) 6000 828) :
    Deduction Γ (((guard top).conj p).existsFreeTop Kind.raw) 6000 830 := by
  have g : formulaRank (guard (top : Raw (.raw :: F))) = 11 := rfl
  have b : Deduction (p :: guard top :: liftHyps .raw Γ) ((guard top).conj p) 6000 2 := by
    apply ((Deduction.hyp (.there .here)).andI (Deduction.hyp .here)).enlarge _ le_rfl
    simp only [formulaRank,g]
    omega
  have rp : formulaRank p + 20 + 8 * 1 ≤ 6000 := by omega
  have rq : formulaRank ((guard top).conj p) + 20 + 8 * 1 ≤ 6000 := by
    rw [formulaRank,g]
    omega
  have v := ForcedFinish.Link.moveBlock (Γ:=Γ) (k:=6000) (d:=2) 1 p ((guard top).conj p) (by decide)
    rp rq b
  change Deduction (quantified p :: Γ) (((guard top).conj p).existsFreeTop Kind.raw)
    6000 (2+24*1) at v
  apply (u.cut v).enlarge _ (by decide)
  simp only [quantified,formulaRank_all,formulaRank_ex,formulaRank,g,sortRank]
  omega

theorem pairWitness (h : RawCollect.Inputs Γ d) (ed : d ≤ 14) (x y : Idx F)
    (gx : Deduction Γ (guard (nm x)) 6000 256)
    (gy : Deduction Γ (guard (nm y)) 6000 256) :
    Deduction Γ (((guard top).conj (orderedAt (up x) (up y) .here)).existsFreeTop Kind.raw)
      (2^64) (2^64) :=
  (expose (orderedRank ..) (pairAmbient h ed x y gx gy)).enlarge (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect
end

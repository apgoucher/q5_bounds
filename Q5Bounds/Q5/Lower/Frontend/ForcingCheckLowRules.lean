import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowAdvance
import Q5Bounds.Q5.Lower.Frontend.CodeMeet

/-! # The closed inputs of the check bound, all paid in Critical.context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Force (Pf K T N checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose Order.Compose.Joint
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b s u v z d j t x y A C R h g k U : Fin n}

open Source.Forcing.Realize.Critical (context)
open GroundRules (Rule Ready Funded)
open GraphKit (ambient)

private def closedRule (p : HF.Formula 0) (s : depth p ≤ 100)
    (h : Source.Deduction context (ambient p Fin.elim0) 32768 15000) : Rule :=
  ⟨0,p,by decide,by omega,32768,15000,h,by decide,by decide⟩

private def equalityRule (p : HF.Formula 0) (s : depth p ≤ 100)
    (h : Source.Deduction context (Line.read p Fin.elim0) 16000 14140) : Rule :=
  closedRule p s (by rw [← Line.read_ambient]; exact h.enlarge (by decide) (by decide))

def algebra : List Rule :=
  [equalityRule Order.eqRefl (by decide) Hierarchy.laws.refl,
   equalityRule Order.eqSymm (by decide) Hierarchy.laws.symm,
   equalityRule Order.eqTrans (by decide) Hierarchy.laws.trans,
   equalityRule Order.eqMem (by decide) Hierarchy.laws.mem,
   equalityRule GroundMatrix.Equality.extF (by decide) Hierarchy.laws.ext,
   closedRule (PureZFCore.sentence .pairing) (by decide)
    (Pairing.ground.enlarge (by decide) (by decide)),
   closedRule powerLaw (by decide) (Hierarchy.Power.ground.enlarge le_rfl (by decide)),
   closedRule intersection (by decide) (RawMeet.ground.enlarge le_rfl (by decide))]

def schemes : List Rule :=
  [Rule.induct Order.Compose.Q (by decide) (Qdepth.trans (by decide)),
   Rule.induct Ordinals.outer (by decide) ((Ordinals.claimDepth 0).trans (by decide)),
   Rule.induct Ordinals.inner (by decide) (by decide),
   Rule.induct CheckUnique.predicate (by decide) ((CheckUnique.claimDepth 0).trans (by decide)),
   Rule.induct leastP (by decide) ((seekDepth 0 1 (2 : Fin 3)).trans (by decide)),
   Rule.induct lowP (by decide) ((claimDepth 0 1 (2 : Fin 3)).trans (by decide)),
   Rule.separate tableP (by decide) ((testDepth 0 1 (2 : Fin 3)).trans (by decide))]

def rules := algebra ++ schemes

theorem basis (r : Ready Γ rules) : Basis Γ := by
  have a : Ready Γ algebra := fun _ h => r _ (List.mem_append_left _ h)
  have b : Ready Γ schemes := fun _ h => r _ (List.mem_append_right _ h)
  have eq : Order.EqEnv Γ :=
    ⟨a _ (.head _),a _ (.tail _ (.head _)),a _ (.tail _ (.tail _ (.head _))),
      a _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ :=
    a _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have g : Ground Γ :=
    ⟨eq,a _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),
      levelsOf (b _ (.head _))⟩
  have o : Ordinals.Inputs Γ :=
    ⟨g,ext,b _ (.tail _ (.head _)),b _ (.tail _ (.tail _ (.head _)))⟩
  have c : CheckUnique.Small Γ := CheckUnique.derive eq ext (b _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact ⟨o,c,a _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    a _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
    b _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
    b _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    b _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩

/-- There are at most two external slots in every registered induction. -/
theorem paidAtInput : Funded context rules (2^253+4640) := by
  intro r i
  apply r.proof.enlarge (r.rankOk.trans (by decide))
  rcases List.mem_append.mp i with i | i
  · simp only [algebra,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · simp only [schemes,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem paid : Funded GraphCollect.opened rules (2^253+4644) :=
  ((paidAtInput.fresh _).fresh _)

/-- At the first ordinal we need only its regularity and the level computed
there. The check receipts themselves can be given after this deduction. -/
theorem lowAt (r : Ready Γ rules) (reg : Pf Γ (regularF κ) 24)
    (lev : Pf Γ (level κ L) 24) : Pf Γ (low κ L) (T+2298) :=
  derive (basis r) ⟨(basis r).ords.ground,reg,lev⟩

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end

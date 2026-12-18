import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureReflection

/-! # Finite requirements on the decoder's rank

Closed axioms are interpreted on the rank itself. For the two schemas
only the underlying relations are coded sets. The code of a relation may
be external to the rank. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.Relativize (rel)
open GraphKit (depth depth_and)

def closedAt (p : HF.Formula 0) : HF.Formula 1 := rel p 0 Fin.succ

def core : List PureZFCore.Axiom :=
  [.extensionality,.pairing,.union,.powerSet,.infinity,.foundation]

def fixedLaws : List (HF.Formula 1) :=
  Measure.inRank :: closedAt WholenessProof.choiceFormula ::
    core.map (fun a => closedAt (PureZFCore.sentence a))

def collectOn {n : Nat} (R x b : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 x.succ) (ex (andF (.mem 0 b.succ.succ) (entry R.succ.succ 1 0))))

/-- Collection for relations on the rank. -/
def collectionF : HF.Formula 1 :=
  .all (.imp (Superhuge.subset 0 1)
    (.all (.imp (.mem 0 2) (.imp (collectOn 1 0 2)
      (ex (andF (.mem 0 3) (collectOn 2 1 0)))))))

def rankF : HF.Formula 1 := fixedLaws.foldr andF collectionF

theorem rankDepth : depth rankF ≤ 1024 := by
  have a : ∀ p ∈ fixedLaws, depth p ≤ 530 := by
    intro p h
    rcases List.mem_cons.mp h with rfl|h
    · exact Measure.rankDepth
    rcases List.mem_cons.mp h with rfl|h
    · decide +kernel
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    cases x <;> decide +kernel
  have b : depth collectionF ≤ 530 := by decide +kernel
  have c : ∀ s : List (HF.Formula 1), (∀ p ∈ s, depth p ≤ 530) →
      depth (s.foldr andF collectionF) ≤ 530 + 8*s.length := by
    intro s
    induction s with
    | nil => exact fun _ => b
    | cons u us ih =>
      intro h
      have e := h u List.mem_cons_self
      have f := ih (fun p i => h p (.tail _ i))
      rw [List.foldr_cons,List.length_cons,depth_and]
      omega
  exact (c _ a).trans (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end

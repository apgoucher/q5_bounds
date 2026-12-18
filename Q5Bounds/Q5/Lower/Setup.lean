import Q5Bounds.Q5.Lower.FiniteRanks
import Q5Bounds.Q5.Lower.FiniteReflection
import Q5Bounds.Q5.Lower.ScopedFinite

namespace Q5Bounds.Q5.Lower.FiniteTest
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive MoveLive.Source
open Replay (localLimit localRoom serviceContext)

variable {a : Sentence language} {L : Nat}

/-- The setup program is compiled before seeing a proof or even a
numerical conclusion. It may invoke the two-step graph service. -/
def Install (a : Sentence language) (L : Nat) : Prop :=
  ∃ (rank child : Nat) (j : Fin (capCost L+1)) (code : Op),
    j.val = rank+2 ∧ child+2 ≤ capCost L ∧
    ∀ m, Build Clock.Only
      (serviceContext m j rank child (cutCost (localLimit L+3) 18))
      [] (atForm m a) (localLimit L-6) code

private def members : ScopedFinite.Proof [] [] numeralLaw :=
  .allI (.allI (.nuMembers _ _))

private theorem membersCost : ScopedFinite.cost members ≤ 40 := by decide

/-- Compile the two applications once for any guarded answer relation. -/
theorem install_reply {R : GuardedInput.Relation} (ready : Install a L)
    (d : HilbertDerivation RawKernel.Core [] (numeralLaw.imp (a.imp (GuardedInput.statement R))))
    (size : RawKernel.cost d ≤ localLimit L-6) : ProgramFor R L := by
  obtain ⟨rank,child,j,code,point,below,start⟩ := ready
  obtain ⟨k,fn,le,run⟩ := RawKernel.compile d
  have limit := localRoom L
  have room := Replay.totalRoom L
  unfold cutCost at room
  have full : formulaRank (numeralLaw.imp (a.imp (GuardedInput.statement R))) + 1 ≤ capCost L := by
    have := RawKernel.rank_le d
    omega
  have fit : formulaRank (a.imp (GuardedInput.statement R)) + 1 ≤ capCost L := by
    rw [formulaRank] at full
    omega
  obtain ⟨lit,litRun⟩ := ScopedFinite.compile members
  refine ⟨rank,child,j,twoCuts 0 (twoCuts 0 fn lit (.call 1 [0,2]))
    code (.call 1 [0,2]),point,below,?_⟩
  intro m s E keep funds services v cont
  let C := serviceContext m j rank child (cutCost (localLimit L+3) 18)
  have localLaw : Build Clock.Only C [] (atForm m (numeralLaw.imp (a.imp (GuardedInput.statement R)))) k fn := by
    have raw := run m (capCost L) (by omega)
    unfold Scoped at raw
    rw [declarations.emptyBook] at raw
    intro x t G vs stable live money _ frame
    exact raw x t G vs stable live money trivial frame
  have numeral : Build Clock.Only C [] (atForm m numeralLaw) 40 lit := by
    have raw := litRun m (capCost L) 40 (membersCost.trans (by omega)) membersCost
    unfold Scoped at raw
    rw [declarations.emptyBook] at raw
    intro x t G vs stable live money _ frame
    exact raw x t G vs stable live money trivial frame
  have lemmaAt := impE (C := C) (S := atForm m numeralLaw)
    (T := atForm m (a.imp (GuardedInput.statement R))) full localLaw numeral
  have result := impE (C := C) (S := atForm m a) (T := atForm m (GuardedInput.statement R))
    fit lemmaAt (start m)
  have depth : cutCost (cutCost k (cutCost 40 0)) (cutCost (localLimit L - 6) 0) ≤ localLimit L := by
    clear * - limit le size
    unfold cutCost; omega
  exact result (empty m) s E [v] keep (fun {_} i => nomatch i)
    (funds.shorten depth) services (.cons cont .nil)

end Q5Bounds.Q5.Lower.FiniteTest

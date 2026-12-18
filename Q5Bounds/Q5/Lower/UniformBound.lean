import Q5Bounds.Q5.Lower.Setup

/-! # One guarded reflection proof for all proof lengths

The proof and the graph tests are independent of the proof code and
the length allowance. The table pays for the proof at invocation. -/

namespace Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

namespace Fixed
open GuardedInput (Relation statement holds)
open Replay (localLimit)
open WholenessProof (lang)

variable {a : Sentence language} {R : Relation} {T : Theory lang} {L : Nat}

/-- No required behavior at malformed codes. -/
def Reads (T : Theory lang) (R : Relation) : Prop :=
  Arithmetic R ∧ ∀ {p : Matrix}, RawEndpoint.Bounded p → ∀ D : Request T p,
    ∀ n, holds R n (ProofCode.input D) → witnessed p n

def assertion (a : Sentence language) (R : Relation) : Sentence language :=
  FiniteTest.numeralLaw.imp (a.imp (statement R))

abbrev Proof (a : Sentence language) (R : Relation) :=
  HilbertDerivation RawKernel.Core [] (assertion a R)

/-- The guarded proof fixes the rank of the entire answer relation. -/
theorem width (D : Proof a R) (small : RawKernel.cost D ≤ localLimit L - 6) :
    formulaRank (statement R) + 12 ≤ capCost L := by
  have r : formulaRank (assertion a R) ≤ localLimit L - 6 := (RawKernel.rank_le D).trans small
  simp only [assertion,formulaRank] at r
  have low := Replay.localRoom L
  have grow : localLimit L + 12 ≤ capCost L := by
    change localLimit L + 12 ≤ 2 ^ (2 ^ localLimit L)
    have y : 2 ^ localLimit L < 2 ^ (2 ^ localLimit L) := Nat.lt_two_pow_self
    have z : localLimit L - 1 < 2 ^ (localLimit L - 1) := Nat.lt_two_pow_self
    have w : 2 ^ localLimit L = 2 ^ (localLimit L - 1) * 2 :=
      (congrArg (fun n : Nat => 2 ^ n) (Nat.sub_add_cancel (by omega : 1 ≤ localLimit L)).symm).trans
        (Nat.pow_succ ..)
    omega
  omega

theorem bound (h : ∃ m, 32 ≤ period m 1) (len : L ≤ symbolLimit)
    (test : Reads T R) (ready : FiniteTest.Install a L)
    (D : Proof a R) (small : RawKernel.cost D ≤ localLimit L - 6) :
    WitnessBound T (q5 h) L :=
  FiniteTest.boundFor h len (FiniteTest.install_reply ready D small) test.1
    (width D small) (fun hp E _ => test.2 hp E)

end Fixed
end Q5Bounds.Q5.Lower

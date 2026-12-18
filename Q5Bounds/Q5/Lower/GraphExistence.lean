import Q5Bounds.Compiler.Heredity
import Q5Bounds.Compiler.Representatives
import Q5Bounds.Q5.Lower.GraphBundle
import Q5Bounds.Q5.Lower.GraphRank

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open MoveLive (formulaRank formulaRank_subst)
open RawAccessibleNames (guard)
open ScopeTransfer (slots slot)
open private Q5Bounds.Q5.Lower.GraphKit.onlyRaw Q5Bounds.Q5.Lower.GraphKit.lengths
  from Q5Bounds.Q5.Lower.GraphRank

variable {n : Nat} {F : Ctx}

private abbrev newest {F : Ctx} : Raw (.raw::F) := .fvar .here

/-- The ambient interpretation has no bound on the raw witnesses.
Membership and equality still use the hereditary quotient. -/
def ambient {n : Nat} (φ : HF.Formula n) {F : Ctx} (ρ : Fin n → Raw F) : Form F :=
  match φ with
  | .bot => .falsum
  | .eq i j => RawEventualHeredity.nameEquality (ρ i) (ρ j)
  | .mem i j => RawMemberRepresentative.quotientMember (ρ i) (ρ j)
  | .imp P Q => (ambient P ρ).imp (ambient Q ρ)
  | .all P =>
    ((guard newest).imp
      (ambient P (Fin.cases newest fun i => (ρ i).weakenFree Kind.raw))).forallFreeTop Kind.raw

def ambientPattern (φ : HF.Formula n) : Form (slots n) :=
  ambient φ (fun i => .fvar (slot n i))

def counterexample (P : HF.Formula (n+1)) : Form (.raw::slots n) :=
  (guard newest).conj (ambientPattern P).neg

def failureTest (P : HF.Formula (n+1)) : Test :=
  .reflect (counterexample P) (fun v => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw v))

def ambientTest (φ : HF.Formula n) : Test :=
  .move (ambientPattern φ)
    (fun v => Kind.noConfusion (Q5Bounds.Q5.Lower.GraphKit.onlyRaw v))

private theorem ambient_rank (φ : HF.Formula n) (ρ : Fin n → Raw F) :
    formulaRank (ambient φ ρ) ≤ 18 + 4 * depth φ := by
  induction φ generalizing F with
  | bot => exact Nat.zero_le _
  | eq i j =>
    rw [ambient,RawEventualHeredity.nameEquality,inst,Formula.substituteFree,
      formulaRank_subst,depth]
    exact le_rfl
  | mem i j =>
    rw [ambient,RawMemberRepresentative.quotientMember,formulaRank_subst,depth]
    exact le_rfl
  | imp P Q ih jh =>
    have := ih ρ
    have := jh ρ
    rw [ambient,formulaRank,depth]
    omega
  | @all n P ih =>
    let τ : Fin (n+1) → Raw (.raw::F) :=
      Fin.cases newest (fun i => (ρ i).weakenFree Kind.raw)
    have bound := ih τ
    rw [ambient,Formula.forallFreeTop,formulaRank,Formula.abstractFreeTop,formulaRank_subst,
      formulaRank,depth]
    change max 11 (formulaRank (ambient P τ) + 1) + 1 + 2 ≤ _
    omega

theorem ambientPattern_bound (φ : HF.Formula n) :
    formulaRank (ambientPattern φ) ≤ 18 + 4 * depth φ :=
  ambient_rank _ _

theorem ambientTest_bound (φ : HF.Formula n) :
    (ambientTest φ).size ≤ 8 * depth φ + 12 * n + 50 := by
  have l := Q5Bounds.Q5.Lower.GraphKit.lengths n
  have a := ambientPattern_bound φ
  change 0 + 2 * formulaRank (moveTest (ambientPattern φ)) + 10 ≤ _
  rw [moveRank]
  omega

theorem failureTest_bound (P : HF.Formula (n+1)) :
    (failureTest P).size ≤ 8 * depth P + 8 * n + 52 := by
  have l := (Q5Bounds.Q5.Lower.GraphKit.lengths n).1
  have len : (slots n).length = n := by
    clear P l
    induction n <;> simp_all [slots]
  have a := ambientPattern_bound P
  change 0 + 2 * formulaRank (reflectTest (counterexample P)) + 10 ≤ _
  rw [reflectRank,counterexample]
  change 0 + 2 * (max 11 (formulaRank (ambientPattern P) + 1) + 2 +
    2 * (indices (slots n)).length + 2 * (slots n).length) + 10 ≤ _
  omega

end Q5Bounds.Q5.Lower.GraphKit

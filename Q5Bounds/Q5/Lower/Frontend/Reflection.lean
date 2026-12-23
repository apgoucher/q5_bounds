import Q5Bounds.Q5.Lower.ContextProof
import Q5Bounds.Q5.Lower.Frontend.Scope
import Q5Bounds.Q5.Lower.GraphBundle

/-!
# From a proof under the seven graph parameters to the finite verifier

The author works with the bundle of graph tests and the numeral law as
ordinary assumptions. The graph witnesses must be the same at every use
of these tests. Eliminate the entire tuple once when exporting the proof.
-/
namespace Q5Bounds.Frontend
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphKit (Test bundle)
open GraphSetup (names close)
open FiniteTest (numeralLaw)

abbrev assumptions (ts : List Test) : Assumptions names :=
  bundle ts :: extend [numeralLaw] names

namespace Proof
variable {ts : List Test} {Q : Sentence language}

/-- Export any closed conclusion from a shared graph scope. -/
def finish (body : Proof (assumptions ts) (raise Q names)) :
    Proof [] (numeralLaw.imp ((GraphKit.sentence ts).imp Q)) :=
  .intro (withTuple (Γ := [numeralLaw]) (p := bundle ts) (q := Q) body)

theorem height_finish (body : Proof (assumptions ts) (raise Q names)) :
    body.finish.height = body.height + 16 := by
  unfold finish
  erw [height,height_withTuple]
  rfl

private theorem rank_close {F : Ctx} (p : Form F) :
    formulaRank (close p) ≤ max 1 (formulaRank p) := by
  induction F with
  | nil => exact Nat.le_max_right _ _
  | cons i F ih =>
    refine (ih (p.existsFreeTop i)).trans ?_
    rw [formulaRank_ex]
    have h : sortRank i ≤ 1 := by cases i <;> decide
    omega

private theorem rank_output (body : Proof (assumptions ts) (raise Q names)) {r : Nat}
    (rb : body.rank ≤ r) (rt : formulaRank (bundle ts) ≤ r) (rn : formulaRank numeralLaw ≤ r) :
    formulaRank Q ≤ r := by
  have rp := (RawKernel.ContextProof.cost_emitOpen body rb (by
    change formulaRank (Hilbert.pack [bundle ts, raise numeralLaw names]) ≤ r
    simp only [Hilbert.pack,formulaRank,formulaRank_raise]
    omega)).1
  rwa [formulaRank_raise] at rp

private theorem rank_export {F : Ctx} {p : Form F} {A : Sentence language}
    (body : Proof (p :: extend [A] F) (raise Q F)) {r : Nat}
    (rb : body.rank ≤ r) (rp : formulaRank p ≤ r) (ra : formulaRank A ≤ r)
    (rq : formulaRank Q ≤ r) :
    (intro (withTuple (Γ := [A]) (p := p) (q := Q) body)).rank ≤ r + 5 := by
  have closed := rank_close p
  rw [rank,formulaRank,formulaRank]
  refine Nat.max_le.mpr ⟨(rank_withTuple body).trans ?_,by omega⟩
  omega

theorem rank_finish (body : Proof (assumptions ts) (raise Q names)) {r : Nat}
    (rb : body.rank ≤ r) (rt : formulaRank (bundle ts) ≤ r) (rn : formulaRank numeralLaw ≤ r) :
    body.finish.rank ≤ r + 5 := by
  exact rank_export (p := bundle ts) (A := numeralLaw) (Q := Q)
    body rb rt rn (rank_output body rb rt rn)

end Proof
end Q5Bounds.Frontend

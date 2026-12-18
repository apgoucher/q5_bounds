import Q5Bounds.Q5.Lower.Frontend.CodeJointLocal
import Q5Bounds.Q5.Lower.Frontend.CodeJointMonotone

/-! # The same arithmetic laws at the prepared input and the proof row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)

open private Prepared.point Prepared.fiveFields from Q5Bounds.Q5.Lower.Frontend.CodePrepared
open private Prepared.bearingSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open DecoderArithmetic
open Row.Input (known exchangeSeparations)
variable {Ω : List (HF.Formula 1)} {R : HF.Formula 6}

theorem Filter.Ready.knownAt (r : Filter.Ready Ω) (sm : depth R ≤ 2^252) :
    ∀ q ∈ known, Pf (Prepared.localAt (Operation.theory (Filter.context Ω)) R)
      (tr Prepared.location 0 Fin.elim0 q) (72*T) := by
  let Λ := Operation.theory (Filter.context Ω)
  have i := Select.localExtension Λ R
  have v := (Prepared.fiveFields (Γ:=Prepared.localAt Λ R)
    (Prepared.bearingSize sm) (.tail _ List.mem_cons_self)).2.2.1
  have c := (setupNumbers (checks (Filter.context Ω))).map i
  have laws := ForcedUnique.equalities c.data c.closed v (h:=72*T) (by decide)
  intro q j
  simp only [known,List.mem_cons,List.not_mem_nil,or_false] at j
  rcases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact laws.refl
  · exact laws.symm
  · exact laws.trans
  · exact laws.mem
  · exact laws.ext
  · exact r.fixed.pair i v
  · exact r.fixed.cycle i v
  · exact r.fixed.patch i v

theorem Filter.Ready.separateAt (r : Filter.Ready Ω) (sm : depth R ≤ 2^252) :
    ∀ q ∈ exchangeSeparations, Pf (Prepared.localAt (Operation.theory (Filter.context Ω)) R)
      (tr Prepared.location 0 Fin.elim0 q) (60*T) := by
  let Λ := Operation.theory (Filter.context Ω)
  have v := (Prepared.fiveFields (Γ:=Prepared.localAt Λ R)
    (Prepared.bearingSize sm) (.tail _ List.mem_cons_self)).2.2.1
  intro q k
  rw [Filter.lists] at k
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp k
  have t : u ∈ Filter.tests := by
    simp only [Filter.tests,List.cons_append,List.nil_append,List.mem_cons] at j ⊢
    tauto
  exact r.atSite t (Select.localExtension Λ R) (p:=0) v

private theorem splitExchange {p : HF.Formula 0} (a : p ∈ Row.Rejection.exchangeLaws) :
    p ∈ known ∨ p ∈ exchangeSeparations := by
  simp only [Row.Rejection.exchangeLaws,Row.Input.sentences,known,exchangeSeparations,
    Row.Input.separations,List.mem_cons,List.not_mem_nil,or_false] at a ⊢
  tauto

theorem Filter.Ready.exchangeAt (r : Filter.Ready Ω) (sm : depth R ≤ 2^252)
    {p : HF.Formula 0} (a : p ∈ Row.Rejection.exchangeLaws) :
    Pf (Prepared.localAt (Operation.theory (Filter.context Ω)) R)
      (tr Prepared.location 0 Prepared.checkSlots (closedAtInput p)) (72*T) := by
  rw [closedAtInput,Force.trRename,show Prepared.checkSlots ∘ Fin.elim0 = Fin.elim0
    from funext fun i => i.elim0]
  rcases splitExchange a with h | h
  · exact r.knownAt sm p h
  exact pad (r.separateAt sm p h) (by decide)

def Mono.inputs := Mono.laws.map closedAtInput

theorem Orders.arithmeticAt (o : Orders (Joint.augment Ω))
    (h : closedAtInput (Filter.law Mono.test) ∈ Ω)
    (sm : depth R ≤ 2^252) :
    ∀ u ∈ Mono.inputs, Pf (Prepared.localAt (Joint.theoryAt Ω) R)
      (tr Prepared.location 0 Prepared.checkSlots u) (72*T) := by
  intro u i
  obtain ⟨p,b,rfl⟩ := List.mem_map.mp i
  rcases List.mem_cons.mp b with rfl | b
  · exact pad (o.separateLocal (Monotone.small.trans (by decide)) (.tail _ (.tail _ h)) sm) (by decide)
  rcases List.mem_cons.mp b with rfl | b
  · exact pad (o.separateLocal (Commutative.small.trans (by decide)) List.mem_cons_self sm) (by decide)
  rcases List.mem_cons.mp b with rfl | b
  · exact pad (o.separateLocal (Difference.small.trans (by decide)) (.tail _ List.mem_cons_self) sm) (by decide)
  exact (Filter.Bounded.ready (Orders.bounded o)).exchangeAt sm b

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end

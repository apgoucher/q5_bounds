import Q5Bounds.Q5.Lower.Frontend.CodeSearchComparison
import Q5Bounds.Q5.Lower.Frontend.CodeRowInputCombined

/-! # Reuse the numerical comparison laws at the actual verifier row

Eight of the sixteen closed row hypotheses are available without any
additional forcing inputs. The remaining eight are Separation instances.
The condition used below is the one projected from the proof row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic Force DecoderArithmetic CodeInduction
open Search.Reflection Search.Reflection.Operation
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {Ω : List (HF.Formula 1)}

def separations : List (HF.Formula 0) :=
  [Values.sep (Unpair.LeftProof.point 1 0),RawSeparate.sepF Iteration.P,orderSep,
   Values.sep (Values.pred symbols.add), Values.sep (Values.pred symbols.mul),
   Values.sep (Unpair.before 1 0), Values.sep (Unpair.after 1 0), Unpair.separation]

def known : List (HF.Formula 0) :=
  [Order.eqRefl, Order.eqSymm, Order.eqTrans, Order.eqMem, GroundMatrix.Equality.extF,
   PureZFCore.sentence .pairing, AddAdvance.noCycle, AddAdvance.patchF]

theorem splitCombined {u : HF.Formula 5} (i : u ∈ combined 5) :
    ∃ q ∈ known ++ separations, u = Order.closed 5 q := by
  have j : u ∈ ((separations.take 3 ++ sentences).map (Order.closed 5)) := i
  obtain ⟨q,k,rfl⟩ := List.mem_map.mp j
  refine ⟨q,?_,rfl⟩
  rcases List.mem_append.mp k with a | b
  · exact List.mem_append_right _ (List.mem_of_mem_take a)
  · have k' : q ∈ known ++ separations.drop 3 := b
    rcases List.mem_append.mp k' with g | g
    · exact List.mem_append_left _ g
    · exact List.mem_append_right _ (List.mem_of_mem_drop g)

abbrev contextAt (Ω : List (HF.Formula 1)) := common ++ raised (Operation.theory Ω)

theorem reuse (h : Forward.Fixed (site Ω) progressSite) :
    ∀ q ∈ known, Pf (contextAt Ω) (tr progressSite 0 Fin.elim0 q) (2^253) := by
  let Δ := Prepare.site :: contextAt Ω
  have i : Force.extend id (site Ω) Δ := by
    apply Atoms.EqLogic.keep
    intro u hu
    rcases List.mem_cons.mp hu with rfl | b
    · exact List.mem_cons_self
    · exact .tail _ (List.mem_append_right _ b)
  obtain ⟨a,v,_⟩ := progressData (Operation.theory Ω)
  have v' : Pf Δ (Force.valid progressSite 0) T := Order.extra _ v
  have c := (setupNumbers (checks Ω)).map i
  have laws := ForcedUnique.equalities c.data c.closed v' (h:=72*T) (by decide)
  intro q j
  have z : Pf Δ (tr progressSite 0 Fin.elim0 q) (72*T) := by
    simp only [known,List.mem_cons,List.not_mem_nil,or_false] at j
    rcases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact laws.refl
    · exact laws.symm
    · exact laws.trans
    · exact laws.mem
    · exact laws.ext
    · exact h.pair i v'
    · exact h.cycle i v'
    · exact h.patch i v'
  exact pad (z.inlineProof a) (by decide)

def Separated (Ω : List (HF.Formula 1)) : Prop :=
  ∀ q ∈ separations, Pf (contextAt Ω) (tr progressSite 0 Fin.elim0 q) (2^253)

theorem forcedCombined (h : Forward.Fixed (site Ω) progressSite) (s : Separated Ω) :
    ∀ u ∈ combined 5, Pf (contextAt Ω) (tr progressSite 0 progressSlots u) (2^253) := by
  intro u i
  obtain ⟨q,j,rfl⟩ := splitCombined i
  rw [Order.closed,Force.trRename,show progressSlots ∘ Fin.elim0 = Fin.elim0 from
    funext fun i => i.elim0]
  exact List.mem_append.mp j |>.elim (reuse h q) (s q)

end Q5Bounds.Frontend.SetProof.Row.Input
end

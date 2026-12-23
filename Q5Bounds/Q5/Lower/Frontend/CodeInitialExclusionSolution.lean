import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionRead
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionReject
import Q5Bounds.Q5.Lower.Frontend.CodeInitialBridge

/-! # From a positive solution at a stronger condition to exclusion -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction.Quot
open CodeInduction
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient rankFormula levelFormula singleFormula Clause)
open GraphKit.Premise (atIndex)
open RawAccessibleNames (guard)
open Measure.Pinned (binary registered)
open VonNeumannArithmetic (entry andF functional)
open SetArithmetic (rename two)
open Force (Pf K get)
open Order.Compose (sub)
open Stored (D)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

namespace Exclusion
open GraphKit (depth)
open GraphKit.Orders (carrierF edgeF setF limitStage)
open Force (carry ap pad comp)
open Measure.Pinned (image)
open private Line.rename_comp Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E W R L Y κ l p t η r x C B T U V : Fin n}

open SetArithmetic (three)
open Q5Bounds.Choice (solution)

/-- A positive solution is needed only at a refinement in the higher order.
There is no requirement that the solution itself have a graph preimage. -/
def Deliver (Γ : List (HF.Formula n)) (g q t C B r x : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Pf Δ (entry (f g) (f q) (f q)) (2^248) →
    Pf Δ (entry (f g) (f t) (f t)) (2^248) →
    ∀ v, Pf Δ (.mem v (f C)) (2^250) → Pf Δ (entry (f B) v (f q)) (2^250) →
    Pf Δ (First.tr v (f C) (f B) (three (f r) (f x) (f t)) solution) (2^250) →
    Pf Δ .bot (2^250+5)

theorem deliver {q C' B' r' x' : Fin n}
    (law : Pf Γ (registered E (.move rejection)) 0)
    (a : Images Γ E C B r x l C' B' r' x') (b : Pieces Γ q C B r x t) :
    Deliver Γ E q t C' B' r' x' := by
  intro m Δ f i eq et v valid edge yes
  have z := a.map i
  exact (b.map i).reject (renLaw _ i law) eq (pad z.carrier (by decide)) (pad z.order (by decide))
    (pad z.rule (by decide)) (pad z.range (by decide)) et valid edge yes

/-- All seven original names are still available at the point of invocation,
as are the two orders, their laws, and the four rows in the same graph. -/
def Solve (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex GraphKit.Orders.both (f 5)) (2^241) →
    ∀ p t η r x C B T C' B' r' x' q,
    LocalFailure Γ (f 1) (f 5) p t η r x C B T →
    Images Γ (f 0) C B r x (f 6) C' B' r' x' →
    SiteAt Γ C B (f 5) → SiteAt Γ C' B' (f 6) →
    Pf Γ (.mem q C) 0 → Pf Γ (entry B q p) (2^239+32) →
    Pieces Γ q C B r x t → Deliver Γ (f 0) q t C' B' r' x' →
    Pf Γ .bot (2^250+2^249)

private def assumptions (Φ : List (HF.Formula 7)) :=
  laws (0 : Fin 7) ++ (orderTheory ++ (scopeTests 0 ++ Φ))

private theorem invoke {Φ : List (HF.Formula 7)} (solve : Solve Φ) :
    Challenge (assumptions Φ) := by
  intro n Γ f h c o p t η r x C B T z
  have g : Force.extend f (scopeTests 0) Γ := fun _ i => h _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ i)))
  have ord : Force.extend f orderTheory Γ := fun _ i =>
    h _ (List.mem_append_right _ (List.mem_append_left _ i))
  have more : Force.extend f Φ Γ := fun _ i => h _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ i)))
  have left := h _ (List.mem_append_left _ (.head _))
  have right := h _ (List.mem_append_left _ (.tail _ (.head _)))
  rw [registered,Line.rename_comp] at left right
  have yes : Pf Γ (registered (f 0) (.move rejection)) 0 := get left
  obtain ⟨lo,hi⟩ := limits c o (get right)
  let a := 2^250 + 2^249
  refine pad (withImages (d:=a+118) c z (scopeAt g) ?_) (by unfold a; decide)
  intro m Δ ρ j C' B' r' x' im
  have z' := z.map j
  have low := carry j lo
  have high := carry j hi
  rw [renIndex] at low high
  have u := comp ord j
  refine pad (withSite (d:=a+109) u (pad z'.carrier (by decide)) (pad z'.order (by decide))
    low ?_) (by unfold a; decide)
  intro Ξ i s
  have im' := im.map i
  have hl := carry i high
  rw [renIndex] at hl
  refine pad (withSite (d:=a+100) (comp u i) im'.highCarrier im'.highOrder hl ?_) (by unfold a; decide)
  intro Ω k w
  have prior := comp (comp j i) k
  refine pad ((z.map prior).read (d:=a) ((s.map k).pre C') ?_) (by unfold a; decide)
  intro b Δ' ψ l q v below pieces
  have last := comp prior l
  have order := carry last o
  rw [renIndex] at order
  have im'' := im'.map (comp k l)
  exact solve (comp more last) (c.map last) order _ _ _ _ _ _ _ _ _ _ _ _ _ (z.map last) im''
    (s.map (comp k l)) (w.map l) v below pieces (deliver (renLaw _ last yes) im'' pieces)

theorem ofSolution {Φ : List (HF.Formula 7)}
    (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K) (len : Φ.length ≤ 2^238)
    (stable : Stable Φ) (solve : Solve Φ) : Exclusion := by
  have L : Stable (laws (0 : Fin 7)) := by
    intro m f g h
    simp only [laws,List.map_cons,List.map_nil,registered,Line.rename_comp,Function.comp_def,h]
  have O : Stable orderTheory := Stable.closedMap DC.First.ordList id
  have S : Stable (scopeTests (0 : Fin 7)) := by
    intro m f g h
    rw [scopeMap,scopeMap,h]
  refine ofChallenge (Φ:=assumptions Φ)
    (Shared.append lawsPaid (Shared.append orderPaid (Shared.append scopePaid s))) ?_ ?_
      (L.append (O.append (S.append stable))) (invoke solve)
  · intro p h
    rcases List.mem_append.mp h with i|i
    · exact lawsCost _ i
    rcases List.mem_append.mp i with j|j
    · exact orderCost _ j
    exact (List.mem_append.mp j).elim (scopePrice 0 p) (cost p)
  · have lo := orderLength
    have ln : (laws (0 : Fin 7)).length = 2 := rfl
    simp only [assumptions,List.length_append,scopeLength]
    omega

end Exclusion

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end

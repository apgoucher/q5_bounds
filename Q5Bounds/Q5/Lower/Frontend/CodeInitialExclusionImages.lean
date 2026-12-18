import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionTables
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionMap

/-! # Obtaining the four images in one extension of the graph -/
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

private theorem pickPair {i j : Fin n} (g : Pf Γ (total E R) 0)
    (a : Pf Γ (.mem i R) (2^238)) (b : Pf Γ (.mem j R) (2^238))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u v, Pf Δ (entry (f E) (f i) u) 0 → Pf Δ (entry (f E) (f j) v) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^239)+96) := by
  have hit (x : Fin n) (m : Pf Γ (.mem x R) (2^238)) : Pf Γ (image E x) (2^239) :=
    pad (ap (u:=.mem x R) (v:=image E x)
      ((g.allE x).enlarge (of_decide_eq_true rfl) le_rfl) m) (by decide)
  refine pad (openImage (h:=max d (2^239)+48) (p:=.bot) (hit i a) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f h u e
  have next : Pf Δ (image (f E) (f j)) (2^239) := carry h (hit j b)
  refine pad (openImage (h:=d) (p:=.bot) next (of_decide_eq_true rfl) ?_) (by omega)
  intro k Ξ q r v w
  exact body (comp h r) (q u) v (carry r e) w

structure Images (Γ : List (HF.Formula n)) (E C B r x l C' B' r' x' : Fin n) : Prop where
  carrier : Pf Γ (entry E C C') 0
  order : Pf Γ (entry E B B') 0
  rule : Pf Γ (entry E r r') 0
  range : Pf Γ (entry E x x') 0
  highCarrier : Pf Γ (rename (two C' l) (setF carrierF)) 1325
  highOrder : Pf Γ (rename (two B' l) (setF edgeF)) 1325

theorem withImages (c : Initial.Context Γ E W R L Y κ l)
    (z : LocalFailure Γ W κ p t η r x C B T) (inc : ∀ q ∈ scopeTests E, q ∈ Γ)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C' B' r' x', Images Δ (f E) (f C) (f B) (f r) (f x) (f l) C' B' r' x' →
        Pf Δ .bot d) : Pf Γ .bot (max d (2^239)+192) := by
  obtain ⟨cc,bb⟩ := tableDomain c z inc
  obtain ⟨rr,xx⟩ := inDomain c z
  refine pad (pickPair (d:=max d (2^239)+96) c.domain cc bb ?_) (by omega)
  intro m Δ f h C' B' a b
  have j : Force.extend f (scopeTests E) Δ := fun _ i => h _ (inc _ i)
  obtain ⟨ha,hb⟩ := tableDescriptions (c.map h) (z.map h) (scopeAt j) a b
  refine pickPair (d:=d) (c.map h).domain (i:=f r) (j:=f x) (carry h rr) (carry h xx) ?_
  intro k Ξ g e r' x' u v
  have ra := carry e ha
  have rb := carry e hb
  rw [Line.rename_comp,SetArithmetic.two_map] at ra rb
  exact body (comp h e) (g C') (g B') r' x' ⟨carry e a,carry e b,u,v,ra,rb⟩

theorem Images.map {C' B' r' x' : Fin n} (w : Images Γ E C B r x l C' B' r' x')
    (i : Force.extend f Γ Δ) :
    Images Δ (f E) (f C) (f B) (f r) (f x) (f l) (f C') (f B') (f r') (f x') := by
  have a := carry i w.highCarrier
  have b := carry i w.highOrder
  rw [Line.rename_comp,SetArithmetic.two_map] at a b
  exact ⟨carry i w.carrier,carry i w.order,carry i w.rule,carry i w.range,a,b⟩

end Exclusion

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end

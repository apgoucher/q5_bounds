import Q5Bounds.Q5.Lower.Frontend.CodeHeadBounds

/-! # Bounding two layers of empty-tag doubletons and an outer condition tag -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open BoundedName (Table)
open Hierarchy.FirstHead (renameAtomic)
namespace Dependent.Transition
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {κ X U B T t R H p q b c r a y : Fin n}
  {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

open Atoms.Equation (Unions openOne joinIntro)
open Hierarchy.FirstHead (pow powerLaw)
open private Hierarchy.FirstHead.makePower Hierarchy.FirstHead.doubleMem
  from Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge
open DecoderArithmetic.Values (closedMap)
open Normal (withProduct ProductBound)
open Decide.Graph (carryPair)
variable {ε S D L M W : Fin n} {k : Nat}

/-- Plug two membership proofs of arbitrary heights into the product test. -/
private theorem productAt (a : ProductBound Γ S L D)
    (i : Pf Γ (.mem b S) d) (j : Pf Γ (.mem c L) e)
    (o : Pf Γ (op b c r) 0) : Pf Γ (.mem r D) (d+e+512) := by
  let p := HF.Formula.mem b S
  let q := HF.Formula.mem c L
  have h := comp (Force.addContext Γ p) (Force.addContext (p :: Γ) q)
  have v := a h b c r (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (pad (Order.extra _ (Order.extra _ o)) (by decide))
  exact pad ((v.inlineProof (Order.extra _ j)).inlineProof i) (by omega)

/-- S is the space of possible children. D contains empty-tag doubletons
of those children, uniformly in the subsequent ground context. -/
def Layer (Γ : List (HF.Formula n)) (ε S D : Fin n) : Prop :=
  ∀ {m k} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y r t z, Pf Δ (.mem x (f S)) k → Pf Δ (.mem y (f S)) k →
      Pf Δ (op x (f ε) r) 0 → Pf Δ (op y (f ε) t) 0 →
      Pf Δ (doubleton r t z) 0 → Pf Δ (.mem z (f D)) (k+1024)

theorem Layer.map (a : Layer Γ ε S D) (i : Force.extend f Γ Δ) :
    Layer Δ (f ε) (f S) (f D) := fun j => a (comp i j)

private theorem withLayer (S : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (seed : Pf Γ (.mem ε L) 128)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ D, Layer Δ (f ε) (f S) D → Pf Δ .bot d) :
    Pf Γ .bot (max 4 d + 240) := by
  refine pad (withProduct (d:=max 2 d+48) S L E pair un pwr ?_) (by omega)
  intro m Δ f i labels a
  refine openOne (q:=.bot) (e:=d) (Hierarchy.FirstHead.makePower (closedMap i pwr) labels)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ j h
  refine go (comp i j) 0 ?_
  intro k l Ξ g r x y u v z ix iy left right out
  have e := comp j r
  have t := carry (comp i e) seed
  have l₁ := productAt (ProductBound.map a e) ix t left
  have l₂ := productAt (ProductBound.map a e) iy t right
  exact pad (Hierarchy.FirstHead.doubleMem (A:=g labels.succ) (B:=g 0)
    (E.map (comp i e)) (carry r h) (pad out (by decide)) l₁ l₂) (by omega)

structure Carrier (Γ : List (HF.Formula n)) (w : Site n) (ε S H : Fin n) : Prop where
  blank : Pf Γ (empty ε) 0
  levels : ∃ D M T, Layer Γ ε S D ∧ Layer Γ ε D M ∧
    Pf Γ (pow w.carrier T) 0 ∧ ProductBound Γ M T H

theorem Carrier.map (h : Carrier Γ w ε S H) (i : Force.extend f Γ Δ) :
    Carrier Δ (w.map f) (f ε) (f S) (f H) := by
  obtain ⟨D,M,T,u,v,p,z⟩ := h.levels
  exact ⟨carry i h.blank,f D,f M,f T,Layer.map u i,Layer.map v i,carry i p,
    ProductBound.map z i⟩

/-- The final bound H is chosen before the history, output and condition
which will be used to pay for the transition. -/
theorem withCarrier (w : Site n) (S : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (blank : Pf Γ (empty ε) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H, Carrier Δ (w.map f) (f ε) (f S) H → Pf Δ .bot d) :
    Pf Γ .bot (max 4 d+768) := by
  let j := max 4 d
  refine pad (openOne (q:=.bot) (e:=j+720) (Atoms.Equation.makeSet pair ε ε)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by unfold j; omega)
  intro Δ i e
  have seed : Pf Δ (.mem ε.succ 0) 128 :=
    pad ((E.map i).leftMem (pad e (by decide))) (by decide)
  refine pad (withLayer (d:=j+480) S.succ (E.map i) (carryPair i pair)
    (un.map i) (closedMap i pwr) seed ?_) (by unfold j; omega)
  intro k Θ f a D l
  have u := comp i a
  refine pad (withLayer (d:=j+240) D (E.map u) (carryPair u pair)
    (un.map u) (closedMap u pwr) (carry a seed) ?_) (by unfold j; omega)
  intro b Φ g s M h
  have us := comp u s
  refine pad (openOne (q:=.bot) (e:=j+192)
    (Hierarchy.FirstHead.makePower (closedMap us pwr) (g (f w.carrier.succ)))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by unfold j; omega)
  intro Ξ v p
  have all := comp us v
  refine pad (withProduct (d:=d) M.succ 0 (E.map all) (carryPair all pair)
    (un.map all) (closedMap all pwr) ?_) (by unfold j; omega)
  intro u Λ t z H tr
  have full := comp all z
  exact go full H ⟨carry full blank,t (g D).succ,t M.succ,t 0,
    Layer.map l (comp s (comp v z)),Layer.map h (comp v z),carry z p,tr⟩

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

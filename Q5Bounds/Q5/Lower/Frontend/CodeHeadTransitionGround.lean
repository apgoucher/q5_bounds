import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionBounded

/-! # Reserve the transition bound from the sequence space and the value name -/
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

open Atoms.Equation (bounded join allBounded domainDepth boundsDepth)
open Atoms.EqLogic (memAt)
variable {I i : Fin n} {h : Nat}

/-- I is a single ground bound on normalized histories. The other
argument X is the value *name*. We use a ground bound on all active
children of X so their representatives may be chosen later. -/
structure Ground (Γ : List (HF.Formula n)) (w : Site n) (I X H : Fin n) : Prop where
  data : ∃ D M S ε, Pf Γ (bounded w D X) 24 ∧ Pf Γ (doubleton I D M) 48 ∧
    Pf Γ (join M S) 0 ∧ Carrier Γ w ε S H

theorem Ground.map (u : Ground Γ w I X H) (j : Force.extend f Γ Δ) :
    Ground Δ (w.map f) (f I) (f X) (f H) := by
  obtain ⟨D,M,S,ε,x,r,t,c⟩ := u.data
  exact ⟨f D,f M,f S,f ε,carry j x,carry j r,carry j t,c.map j⟩

theorem withGround (w : Site n) (I X : Fin n) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H, Ground Δ (w.map f) (f I) (f X) H → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d+960) := by
  let l := max 626 d
  refine pad (openOne (e:=l+912) (allBounded E pair un w X X)
    ((domainDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by unfold l; omega)
  intro Δ j both
  have bd := both.left (Atoms.Mem.cap (boundsDepth ..) (by decide))
  refine pad (openOne (q:=.bot) (e:=l+864) (Atoms.Equation.makeSet (carryPair j pair) I.succ 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by unfold l; omega)
  intro Θ k mix
  have jk := comp j k
  refine pad (openOne (q:=.bot) (e:=l+816) ((un.map jk).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by unfold l; omega)
  intro Λ a union
  have f := comp jk a
  have e : Pf Λ (ex (empty 0)) 512 := carry f zero
  refine pad (openOne (q:=.bot) (e:=l+768) e (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by unfold l; omega)
  intro Ξ u blank
  have v := comp f u
  refine pad (withCarrier (d:=d) (w.map (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ))
    1 (E.map v) (carryPair v pair) (un.map v) (closedMap v pwr) blank ?_) (by unfold l; omega)
  intro m Φ g z H carrier
  have k₁ := comp u z
  have k₂ := comp a k₁
  exact go (comp v z) H ⟨g 3,g 2,g 1,g 0,carry (comp k k₂) bd,
    pad (carry k₂ mix) (by decide),carry k₁ union,carrier⟩

theorem Ground.produce (u : Ground Γ w I X H)
    (table : Table Γ test (params w κ X U B T t) H R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (vp : Pf Γ (Force.valid w p) 512)
    (aI : Pf Γ (.mem a I) 513)
    (act : Pf Γ (Atoms.EqLogic.active w p y X) h)
    (idx : Pf Γ (memAt w p i κ) d) (law : Pf Γ (moveAt w p i a y b κ X U B T t) e) :
    Pf Γ (Link w p R a y) (max (max d e) (max h (2^248))+14000) := by
  obtain ⟨D,M,S,ε,bd,mix,un,c⟩ := u.data
  have yD := (Atoms.Equation.child (w:=w) (D:=D) (s:=p) (u:=y)
    (Order.extra (Atoms.EqLogic.active w p y X) bd) (get List.mem_cons_self)).inlineProof act
  have x := joinIntro un (E.leftMem mix) aI
  have y' := joinIntro un (E.rightMem mix) yD
  exact pad (c.produce (k:=h+600) table A O E pair vp
    (pad x (by omega)) (pad y' (by omega)) idx law) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

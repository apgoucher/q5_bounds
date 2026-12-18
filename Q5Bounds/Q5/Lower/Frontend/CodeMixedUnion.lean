import Q5Bounds.Q5.Lower.Frontend.CodeMixedHistory
import Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderRead

import Q5Bounds.Q5.Lower.Frontend.CodeMixedCons
import Q5Bounds.Q5.Lower.Frontend.CodeMixedSupport
import Q5Bounds.Q5.Lower.Frontend.CodeJointGraphClose

/-! # The union of the image condition and the refinement, in one history. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open Q5Bounds.Frontend.SetProof.Order (history renameHistory pairLaw)
open Order.Compose (stepSelf unpack stepCarry renReg)
open Order.Compose.Joint (shrink Support)
open Order.Compose.Joint.Ordinals (Inputs fullSupport)
open Atoms.Equation (join Unions makeSet openOne)
open Measure.Pinned (joint jointOfSteps)
variable {W : Force.Site n}

private theorem atUnion (st : Stays Γ b p t q r) (ground : Ground Γ)
    (o : Order.Frame Γ b W.carrier W.order) (pairs : Order.pairLaw n ∈ Γ)
    (hist : Pf Γ (history g b) 0) (qq : Pf Γ (stepF g b q q) 0)
    (tr : Pf Γ (stepF g b t r) 0) (a : Support Γ b q t z) :
    Pf Γ (joint W q t) (2^232+89) := by
  have d := diagonal st ground hist qq tr a.left a.right a.split a.rawZ a.rankZ
  let A := stepF g b z z
  have zz : Pf (A :: Γ) (stepF g b z z) 64 := get List.mem_cons_self
  have h := Order.Compose.Joint.shrink zz (pad (extra A a.left) (by decide))
    (pad (extra A (Order.Compose.unpack qq).left.pf) (by decide))
  have k := Order.Compose.Joint.shrink zz (pad (extra A a.right) (by decide))
    (pad (extra A (Order.Compose.unpack tr).left.pf) (by decide))
  have u := jointOfSteps W (o.push A) (.tail _ pairs) (extra A hist)
    (pad h (by decide)) (pad k (by decide)) (pad (extra A (stepSelf tr)) (by decide)) (extra A qq)
  exact cite (P:=stepF g b z z) (Q:=joint W q t) d ((dep_step ..).trans (by decide)) (of_decide_eq_true rfl) u

theorem byUnion (st : Stays Γ b p t q r) (data : Order.Compose.Joint.Ordinals.Inputs Γ)
    (o : Order.Frame Γ b W.carrier W.order) (pairs : Order.pairLaw n ∈ Γ)
    (un : Unions Γ) (reg : Pf Γ (regularF b) 24)
    (hist : Pf Γ (history g b) 0) (qq : Pf Γ (stepF g b q q) 0)
    (tr : Pf Γ (stepF g b t r) 0) : Pf Γ (joint W q t) (2^232+185) := by
  refine openOne (q:=joint W q t) (e:=2^232+137) (makeSet pairs q t)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Ξ j h
  change Pf Ξ (joint (W.map Fin.succ) q.succ t.succ) _
  refine openOne (q:=joint (W.map Fin.succ) q.succ t.succ)
    (e:=2^232+89) ((un.map j).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ l a
  have f := Force.comp j l
  have rg := carry f reg
  have hs := carry f hist
  rw [renReg] at rg
  rw [renameHistory] at hs
  have v := stepCarry f qq
  have w := stepCarry f tr
  have k := data.map f
  have su := fullSupport (p:=1) (z:=0) k rg v w (carry l h) a
  exact atUnion (W:=W.map (Fin.succ ∘ Fin.succ)) (Stays.map st f) k.ground
    (o.map f) (f _ pairs) hs v w su

open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (MeetImage leftRelation)

theorem atImage (law : Order.closed n Order.Change.law ∈ Γ) (reg : Pf Γ (regularF b) 24)
    (data : Order.Compose.Joint.Ordinals.Inputs Γ) (o : Order.Frame Γ b W.carrier W.order)
    (pairs : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (tr : Pf Γ (Force.edge W t r) 512)
    (vq : Pf Γ (Force.valid W q) 0) (st : Stays Γ b p t q r) :
    Pf Γ (joint W q t) (2^233+105) := by
  have a := leftRelation (w:=W) data.ground.equality o tr
  let A := HF.Formula.mem q W.carrier
  have k := (o.push A).diagonal q List.mem_cons_self
  have h : Pf Γ (GraphKit.Orders.relationF b q q) 5318 :=
    pad (k.inlineProof vq) (by decide)
  refine atComparisons (P:=joint W q t) law reg h a (of_decide_eq_true rfl) ?_
  intro m Δ f i g hg hq ht
  have z := carry i reg
  rw [renReg] at z
  change Pf Δ (joint (W.map f) (f q) (f t)) _
  exact pad (byUnion (W:=W.map f) (Stays.map st i) (data.map i) (o.map i)
    (i _ pairs) (un.map i) z hg hq ht) (by decide)

theorem meet (law : Order.closed n Order.Change.law ∈ Γ) (reg : Pf Γ (regularF b) 24)
    (data : Order.Compose.Joint.Ordinals.Inputs Γ) (o : Order.Frame Γ b W.carrier W.order)
    (pairs : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (tr : Pf Γ (Force.edge W t r) 512)
    (st : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (entry (f F) (f p) q) 0 → Pf Δ (Force.valid (W.map f) q) 0 →
        Stays Δ (f b) (f p) (f t) q (f r)) : MeetImage Γ W F p t := by
  intro m Δ f i q l v
  have z := carry i reg
  rw [renReg] at z
  exact pad (atImage (W:=W.map f) (carryLaw i law) z (data.map i) (o.map i)
    (i _ pairs) (un.map i) (Force.carryEdge i tr) v (st i q l v)) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end

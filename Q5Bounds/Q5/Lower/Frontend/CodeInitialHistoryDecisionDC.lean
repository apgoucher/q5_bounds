import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionBody
/-! # The last mix is at the entire prescribed length
The same checked ordinal is used as the length of the run and as
the final index passed to the mixing operation.
-/
set_option pp.maxSteps 900
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
open GraphKit.Orders (cutF)
open Force (Site Pf K get ap pad comp carry carryValid carryEdge checkAt edge)
open GroundRules (Ready Rule)
open HeadForcing.Dependent (History Link Run)
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
  {p t η r x C B T C' B' r' x' q h z i j k a b c I J Y U A X F R κ l s y : Fin n}

open HeadForcing.Dependent.Transition.Short
open DC.First (chainJoin)
open HeadForcing (withCheck)
open Decide (carryCheck)
open Atoms.EqLogic (eqAt carryEq)
open Search.Reflection
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite
open Decide.Graph (carryPair)
open Atoms.EqLogic (memAt)
open Source.Forcing.Realize.Critical (forceDepth)
open SetArithmetic (three)
open Q5Bounds.Choice (seqFormula)
namespace Scope
variable {H W t₀ D : Fin n}

private theorem allocated (S : Scope Γ α p t η r x C B T C' B' r' x' q)
    (paid : Ready Γ decisionRules) (mix : General Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5))
    (vs : Pf Γ (.mem s C') 512) (vb : Pf Γ (.mem b C) 512)
    (h : Pf Γ (cutF s (α 5) b) 512) (bq : Pf Γ (entry B b q) (2^245))
    (short : Pf Γ (.mem I η) 0)
    (ord : Pf Γ (ordinalFormula I) 24) (bound : Pf Γ (.mem I (α 5)) 24)
    (ci : Pf Γ (checkAt J I) 0)
    (history : Pf Γ (History ⟨C',B',q⟩ s J Y U) (2^248+2^247+10214))
    (go : TakeMarks Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5) s I Y U) :
    Pf Γ .bot (2^250+2^246+27000) := by
  refine pad (Resolve.allocate (d:=2^250+2^246+24000) paid S.laws S.early S.later S.route
    S.low S.high (pad S.graph.toCore.critical (by decide)) vs (pad ci (by decide))
    history ?_) (by decide)
  intro m Δ f i F X t₀ H R V D cone start cx ct tab look dense read write
  have S' := S.map i
  have paid' := paid.map i
  have agree := decisionSame S'.early S'.laws paid'
  have route : Preserves Δ ⟨f C,f B,f q⟩ ⟨f C',f B',f q⟩ := S'.route
  have plan : Resolve.Installed Δ ⟨f C,f B,f q⟩ ⟨f C',f B',f q⟩ (f (α 5)) (f s)
      (f I) F (f Y) (f U) H R V D :=
    ⟨S'.early,agree,route,cone,tab,look,read⟩
  have h' := carry i h
  rw [Order.Compose.renCut] at h'
  have o := carry i ord
  rw [Order.Compose.renOrd] at o
  have a := S'.graph.toCore.ord S'.graph.first
  exact plan.dc paid' S'.laws (carry i vb) S'.old S'.pieces (carry i bq)
    (pad (carry i short) (by decide)) o (pad a (by decide)) (carry i bound)
    (pad (carryCheck i ci) (by decide)) cx (pad start (by decide)) ct
    (mix i (f s) (f b) X F D V t₀ (carry i vs) (carry i vb) h' cone cx ct read write)
    (Density.meets dense S'.early S'.later.O write)
    (Read.composes read S'.early agree route write) (go.map i)

private theorem atProjection (S : Scope Γ α p t η r x C B T C' B' r' x' q)
    (paid : Ready Γ decisionRules) (mix : General Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5))
    (vs : Pf Γ (.mem s C') 512) (sq : Pf Γ (entry B' s q) 512)
    (vb : Pf Γ (.mem b C) 512)
    (h : Pf Γ (cutF s (α 5) b) 512) (bq : Pf Γ (entry B b q) (2^245))
    (short : Pf Γ (.mem I η) 0) (ci : Pf Γ (checkAt J I) 0)
    (history : Pf Γ (History ⟨C',B',q⟩ q J Y U) (2^248+2^247+10214))
    (go : TakeMarks Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5) s I Y U) :
    Pf Γ .bot (2^250+2^246+28000) := by
  have a := S.graph.toCore.ord S.graph.first
  have ord := Order.Compose.ordinalDown (Order.Compose.ordinalDown a S.old.shorter) short
  have bound := Order.Compose.trans a S.old.shorter short
  have seq := refineHistory S.later.O (pad S.there (by decide)) vs (pad sq (by decide)) history
  let P := ordinalFormula I
  let Q := HF.Formula.mem I (α 5)
  let R := History (⟨C',B',q⟩ : Site n) s J Y U
  have i := Force.addContext Γ P
  have j := Force.addContext (P :: Γ) Q
  have k := Force.addContext (Q :: P :: Γ) R
  let Θ := R :: Q :: P :: Γ
  have all : Force.extend id Γ Θ := comp i (comp j k)
  have lift : ∀ {u : HF.Formula n} {cost : Nat}, Pf Γ u cost → Pf Θ u cost :=
    fun a => Order.extra R (Order.extra Q (Order.extra P a))
  have later : Scope Θ α p t η r x C B T C' B' r' x' q := S.map all
  have z := later.allocated (I:=I) (J:=J) (s:=s) (b:=b) (Y:=Y) (U:=U)
    (paid.map all) (mix.map all) (lift vs) (lift vb) (lift h) (lift bq)
    (lift short) (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (lift ci) (get List.mem_cons_self) (go.map all)
  have small : depth R ≤ 640 :=
    (forceDepth (seqFormula (0:Fin 3) 1 2) s C' B' (three U J Y)).trans (by decide +kernel)
  have u : Pf (Q :: P :: Γ) .bot (2^250+2^246+27010) := by
    apply ((Order.extra Q (Order.extra P seq)).cut z).enlarge _ (by decide)
    unfold R at small
    simp only [price,K,depth]
    omega
  exact pad (Exclusion.cut ord ((Order.Compose.ordDepth ..).trans (by decide))
    (Exclusion.cut (Order.extra P bound) (of_decide_eq_true rfl) u)) (by decide)

/-- For any prescribed shorter ordinal, all demanded indices can be read
after one extension in the larger order. The linked value at each index
is a literal active child of the given name. -/
theorem decision (S : Scope Γ α p t η r x C B T C' B' r' x' q)
    (paid : Ready Γ decisionRules) (mix : General Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5)) :
    Decision Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5) q η := by
  intro m Δ f i z a A Y U vz zq short ci hist go
  have S' := S.map i
  refine pad (S'.project (d:=2^250+2^246+28000) vz (pad S'.here (by decide))
    (pad zq (by decide)) ?_) (by decide)
  intro l Ξ g j b vb cut bq
  exact (S'.map j).atProjection (paid.map (comp i j)) (mix.map (comp i j))
    (carry j vz) (carry j zq) vb cut bq (carry j short)
    (carryCheck j ci) (carryHistory j hist) (go.map j)

end Scope

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end

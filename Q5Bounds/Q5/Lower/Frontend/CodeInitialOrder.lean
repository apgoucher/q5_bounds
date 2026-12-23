import Q5Bounds.Q5.Lower.Frontend.CodeInitialFinish
import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawUpper
import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawOrd
import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawFunctions
import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawAccess
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexFinish

/-! # Both order laws in the shared seven-name scope -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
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

open private relations basic moves from Q5Bounds.Q5.Lower.Frontend.CodeInitialRawAccess
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

open Force (carry comp pad)
open GraphKit (depth depth_rename)
open Order.Compose
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

/-- A continuation local to the intermediate section. No global names
are consumed by the two fresh witnesses. In particular the ordinal and
exclusion conclusions still live in the old seven-variable scope. -/
def High (Θ : List (HF.Formula 7)) : Prop :=
  ∀ {Ξ : List (HF.Formula 7)}, Force.extend id Θ Ξ → ∀ {d} {p : HF.Formula 7},
    depth p ≤ 750 →
    (∀ {m} {Ω : List (HF.Formula m)} {f : Fin 7 → Fin m}, Force.extend f Ξ Ω →
      ∀ Y l, Initial.Context Ω (f 0) Y (f 2) (f 3) Y (f 5) l →
        Pf Ω (atIndex GraphKit.Orders.both (f 5)) (2^241) → Pf Ω (rename f p) d) →
    Pf Ξ p (d+1020)

open GraphKit (depth depth_rename depth_and depth_ex stageCase boundedBy)
open private GraphKit.resultDepth from Q5Bounds.Q5.Lower.GraphCertificate

private theorem allowed (c : Clause) (d : c.complexity ≤ 700) (a : c.arity ≤ 5) :
    price (registered (0 : Fin 7) c) ≤ K := by
  apply capGap
  rw [registered,depth_rename]
  exact (Clause.depth_law _).trans (by omega)

private theorem opCost {c : Clause} (occ : c ∈ Initial.ops) :
    price (registered (0 : Fin 7) c) ≤ K := by
  have fail : depth (HF.Formula.imp stageCase .bot) ≤ 501 := by
    have h := caseDepth
    rw [depth,depth]
    omega
  rcases List.mem_append.mp occ with part|tail
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact allowed _ (by decide) (by decide)
    · exact allowed _ (by rw [Clause.complexity,depth_ex]; omega) (by decide)
    · exact allowed _ (fail.trans (by decide)) (by decide)
    · exact allowed _ (by
        rw [Clause.complexity,boundedBy,depth_ex,depth_and,depth,depth_rename]; omega) (by decide)
    · exact allowed _ (by decide +kernel) (by decide)
    · exact allowed _ (by decide +kernel) (by decide)
    · exact allowed _ (by decide) (by decide)
    · exact allowed _ (by decide +kernel) (by decide)
    · exact allowed _ (by decide) (by decide)
  · obtain ⟨op,_,rfl⟩ := List.mem_map.mp tail
    apply allowed
    · exact (GraphKit.resultDepth op).trans (by decide)
    · exact of_decide_eq_true rfl

private theorem relationCost : ∀ p ∈ relations, price p ≤ K := by
  intro p hp
  simp only [relations,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply capGap <;> (try simp only [binary,atIndex,registered,depth_rename]) <;> decide +kernel

private theorem costs : ∀ p ∈ relations ++ Initial.ops.map (registered 0), price p ≤ K := by
  intro p hp
  rcases List.mem_append.mp hp with core|tests
  · exact relationCost p core
  · obtain ⟨c,h,rfl⟩ := List.mem_map.mp tests
    exact opCost h

theorem assembleBounded : ∃ Θ : List (HF.Formula 7),
    Θ.length ≤ 512 ∧ (∀ p ∈ Θ, price p ≤ K) ∧ Shared Θ ∧ High Θ := by
  obtain ⟨U,lu,pu,su,u⟩ := rawUpper
  obtain ⟨A,la,pa,sa,av,ao⟩ := rawOrd
  obtain ⟨F,lf,pf,sf,ra,lv,si⟩ := rawFunctions
  let M := Initial.ops.map (registered (0 : Fin 7))
  let Θ := U ++ (A ++ (F ++ (relations ++ M)))
  have S := Shared.append su (Shared.append sa (Shared.append sf (Shared.append basic moves)))
  have i : Force.extend id U Θ := by
    intro p h
    rw [renameId]
    exact List.mem_append_left _ h
  have j : ∀ p ∈ A, p ∈ Θ := fun _ h => List.mem_append_right _ (List.mem_append_left _ h)
  have k : Force.extend id F Θ := by
    intro p h
    rw [renameId]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))
  have l (idx : Fin 13) : Pf Θ (relations.get idx) 0 :=
    get (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.get_mem ..)))))
  have t : Initial.Tests Θ 0 := fun _ h =>
    get (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem h)))))
  refine ⟨Θ,?_,?_,S,?_⟩
  · have h : (relations ++ M).length = 30 := by decide
    dsimp only [Θ]
    rw [List.length_append,List.length_append,List.length_append]
    omega
  · have tail : ∀ p ∈ relations ++ M, price p ≤ K := costs
    intro p hp
    rcases List.mem_append.mp hp with v|v
    · exact pu p v
    rcases List.mem_append.mp v with w|w
    · exact pa p w
    exact (List.mem_append.mp w).elim (pf p) (tail p)

  · intro Ξ h d p short body
    let ι := Force.comp k h
    have rank : FunctionAt Ξ 0 rankFormula := ra.map ι
    have step : Pf Ξ (VonNeumannArithmetic.twoStep 0 3 4) 0 := carry h (l 3)
    have start : Pf Ξ (binary rankFormula 5 3) 0 := carry h (l 8)
    have finish : Pf Ξ (binary rankFormula 6 4) 0 := carry h (l 9)
    have tr : Pf Ξ (.mem 6 2) 800 := (rank.doubleRanks (W:=1) (R:=2)
      (carry h (l 6)) (carry h (l 0)) (carry h (l 1)) (carry h (l 2))
      step (carry h (l 7)) start finish).2.2
    apply rank.openMiddle step start finish short
    intro m Ω g e Y μ₁ left right mid lo hi
    let f := Force.comp h e
    have live : Initial.Tests Ω (g 0) := fun q hq => renLaw _ f (t q hq)
    have down : Pf Θ (atIndex GraphKit.Premise.downward 0) 0 := l 10
    have down' := carry f down
    have ord : Pf Θ (atIndex (Binary.law GraphKit.Orders.badF) 2) 0 := l 12
    have ord' := carry f ord
    rw [renIndex] at down' ord'
    have v : Pf Θ (.all (Rho.value 0)) 0 := av.weaken j
    have z : Pf Θ (.all (Rho.F 0)) 0 := ao.weaken j
    have v' := carry f v
    have z' := carry f z
    rw [rename,Rho.renValue] at v'
    rw [rename,Rho.renF] at z'
    have high : Initial.Stairs Ω (g 0) Y (g 2) μ₁ :=
      ⟨g 4,g 1,g 6,right,carry f (l 2),carry f (l 4),hi,carry e tr⟩
    have a : Initial.Part Ω (g 0) Y (g 2) (g 3) Y μ₁ :=
      ⟨carry f (l 0),renLaw _ f (l 1),left,rfl,carry f (l 5),high⟩
    have b := carry e start
    rw [Measure.Pinned.renBinary] at b
    have c : Initial.Core Ω (g 0) Y (g 2) (g 3) Y (g 5) μ₁ :=
      ⟨u.map (Force.comp i f),a,rank.map e,carry f (l 6),lo,b,mid,v',z'⟩
    have ctx : Initial.Context Ω (g 0) Y (g 2) (g 3) Y (g 5) μ₁ :=
      ⟨c,lv.map (Force.comp k f),si.map (Force.comp k f),down',carry f (l 11),
       live.subset,live.laws⟩
    exact body e Y μ₁ ctx (ctx.both live ord')

theorem assembleFull : ∃ Θ, Shared Θ ∧ High Θ := by
  obtain ⟨Θ,_,_,usable⟩ := assembleBounded
  exact ⟨Θ,usable⟩

theorem fundedOrder : FundedOrder := by
  obtain ⟨Θ,sh,h⟩ := assembleFull
  have o : Pf Θ (atIndex GraphKit.Orders.both 5) (2^241+1020) := by
    apply h (Force.sameContext Θ) (d:=2^241)
      (by rw [atIndex,depth_rename]; exact Initial.ordersFit)
    intro m Ω g e Y l c order
    rw [renIndex]
    exact order
  have t := o.transport le_rfl sh
  rw [Line.read_ambient,atIndex,Local.ambientRename] at t
  exact Stored.grow t

/-- The remaining initial graph deduction only concerns the failure of
dependent choice. All order premises are now discharged in the same scope. -/
abbrev Exclusion := D tables (ambient ((Hierarchy.FirstHead.bad 2).imp .bot) positioned) ceiling

theorem pendingOfExclusion (h : Exclusion) : Pending := ⟨fundedOrder,h⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end

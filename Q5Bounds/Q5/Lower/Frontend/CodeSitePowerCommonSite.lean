import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonApply
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPreorder

/-! # Using the forced atomic laws at the smaller order

The two equality inductions in setupTheory were closed with sixteen
variables. Instantiate them at the head order, reusing the very same
collection and separation instances. No last-height axiom at the
smaller order is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}
open Source.Forcing.Realize (goodHead dcOrder allForceDC)
open GraphKit.Orders (carrierF edgeF coordinateF regularF)
open Prepared.Bearing.HeadSite (orderBody atCoordinate)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
variable {C R κ : Fin n}
open GraphCollect.Assemble.Gap.Early.Index.DC
open Order.Compose.Joint.Ordinals (headClosed)
open Atoms.Equation (Closed)
open Foundation.AtomicInduction (Predicate instanceFor reflexivity transitivity
  reflexiveTest transitiveTest)
open Foundation.Chain (ordinaryInput atomic atomicProof twice box atomicSize)
open Line.Ground (inductionF progressiveF beforeF)
variable {Λ : List (HF.Formula 1)} {N : Fin n}

private theorem siteOrder (c : Closed Γ (setupTheory Λ)) (x : Fin n) :
    Force.extend (fun _ : Fin 7 => x) Exclusion.orderTheory Γ := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  rw [Order.closed,Line.rename_comp,show (fun _ : Fin 7 => x) ∘
    (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  apply c
  have b := orderInputs Λ
  simp only [First.ordList,RawSeparate.laws,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b.meet
  · exact inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact b.levels
  · exact b.steps
  · exact inputPairing _
  · exact b.equality.refl
  · exact b.equality.symm
  · exact b.equality.trans
  · exact b.equality.mem

private theorem atHead (A : Predicate) (c : Closed Γ (setupTheory Λ))
    (paid : ordinaryInput (atomic A Atoms.site) ∈ setupTheory Λ)
    (w : Site n) : Pf Γ (instanceFor A w) (2^243) := by
  have e := (orderInputs Λ).equality
  have env : Order.EqEnv Γ := ⟨c _ e.refl,c _ e.symm,c _ e.trans,c _ e.mem⟩
  apply atomicProof A env
  let f : Fin 16 → Fin n := fun i => if i = 5 then w.carrier else
    if i = 6 then w.order else w.names
  have le : depth (inductionF (box (box (atomic A Atoms.site)))) + 16 ≤ 2^252 + 32 := by
    rw [Line.Ground.depth_induction]
    have := twice (atomicSize A)
    omega
  have h := Foundation.reopenAt f le (c _ paid)
  simp only [inductionF,progressiveF,beforeF,box,Line.rename_and,rename,atomic,A.move] at h ⊢
  exact pad h (by decide)

theorem dataAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (O : Force.Preorder Γ w) : Foundation.Data Γ w := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have c := (headClosed (setupTheory Λ)).map e
  have g : GraphInputs (setupTheory Λ) :=
    graphInputs (collectionInputs (Operation.base (full (Joint.augment (baseList (site Ω))))))
  have sets : Atoms.Equation.Sets (setupTheory Λ) :=
    ⟨inputEquality _,inputPairing _,g.union,g.filter⟩
  have u : Atoms.EqLogic.Expansion Γ w := sets.expansionAt g.instances c w
  refine ⟨Atoms.Equation.lawsAt O u,u,?_⟩
  intro m Δ f i
  have r := atHead reflexiveTest (c.map i) (inputKept List.mem_cons_self) (w.map f)
  have t := atHead transitiveTest (c.map i) (inputKept (.tail _ List.mem_cons_self)) (w.map f)
  exact ⟨reflexivity (O.map i) (u.map i) r,transitivity (O.map i) (u.map i) t⟩

theorem withLaws (e : Force.extend α (expanded (target (site Ω))) Γ)
    (S : Slice Γ θ β σ C R κ) (N : Fin n)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Force.Preorder Δ ⟨C,R,N⟩ → Foundation.Data Δ ⟨C,R,N⟩ → Pf Δ .bot d) :
    Pf Γ .bot (d+72) := by
  let P := Order.describes carrierF C θ
  let Q := Order.describes edgeF R θ
  let Ξ := Q :: P :: Γ
  have i : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have c := (headClosed (setupTheory (Prepared.Bearing.HeadSite.Five.initial (site Ω)))).map e
  have O := Exclusion.preorder (Force.comp (siteOrder c θ) i)
    (C:=C) (D:=R) (κ:=θ) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (Order.extra Q (Order.extra P S.limit)) N
  have h := go i O (dataAt (comp e i) O)
  exact pad ((h.inlineProof (Order.extra P S.choice.edges)).inlineProof S.choice.carrier)
    (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

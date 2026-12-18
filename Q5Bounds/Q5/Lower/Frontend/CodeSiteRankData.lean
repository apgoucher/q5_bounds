import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankFrame
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankAnchor
import Q5Bounds.Q5.Lower.Frontend.CodeJointFreeze

/-! # Allocate the rank name under the retained graph

This construction uses the original nineteen slots, followed by
fresh variables for the naturals, last level and listing. All three
variables disappear on return to the original conclusion.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared (shiftSlots)
open Prepared.Bearing (terminal terminalDepth)
open Prepared.Bearing.HeadSite (graphSlots expanded)
open Measure.Pinned (targetSite)
open Order.Compose (Ground levelsOf)
open Order.Compose.Joint.Ordinals (headClosed)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.left Order.Given.right
  Order.Given.split from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

private theorem lastSets (Ω : List (HF.Formula 1)) :
    Pf (expanded Ω) (Order.describes GraphKit.Orders.carrierF 14 11) 72 ∧
    Pf (expanded Ω) (rename (two 16 11) GraphKit.NameTests.nameSet) 96 := by
  have x : Pf (Prepared.Bearing.HeadSite.diagram Ω) Prepared.Bearing.HeadSite.data 0 := get List.mem_cons_self
  have b := Order.Given.left (Order.Given.right (Order.Given.mk x Prepared.Bearing.HeadSite.dataDepth))
  have e : Force.extend (shiftSlots 14 5) (Prepared.Bearing.HeadSite.diagram Ω) (expanded Ω) :=
    fun _ i => .tail _ (List.mem_map_of_mem i)
  have a := Order.Given.mk (carry e (Order.Given.pf b))
    ((depth_rename _ terminal).le.trans (terminalDepth.trans (by decide)))
  have r := Order.Given.split a
  have k := Order.Given.pf (Order.Given.left r)
  have l := Order.Given.pf (Order.Given.right (Order.Given.split (Order.Given.right r)))
  rw [Line.rename_comp,SetArithmetic.two_map] at k l
  exact ⟨k,l⟩

theorem frames {q : HF.Formula 19} (size : price q + 64 ≤ K)
    (body : Use (expanded (setupTheory Ω)) (targetSite id) 6 12 11 q d) :
    Pf (expanded (setupTheory Ω)) q (8192+d+96) := by
  let Δ := expanded (setupTheory Ω)
  have h := headClosed (setupTheory Ω)
  have k := orderInputs Ω
  have a := k.equality
  have r : Ground Δ := ⟨⟨h _ a.refl,h _ a.symm,h _ a.trans,h _ a.mem⟩,h _ k.meet,levelsOf (h _ k.levels)⟩
  obtain ⟨lo,l,b,j,s,t⟩ := bounds (setupTheory Ω)
  obtain ⟨car,nms⟩ := lastSets (setupTheory Ω)
  have v : FamilySite.Basis Δ (targetSite id) 6 12 11 :=
    ⟨r,pad lo (by decide),pad l (by decide),pad b (by decide),pad j (by decide),
      pad car (by decide),pad nms (by decide)⟩
  exact atLevels v (pad s (by decide)) (pad t (by decide)) size body

structure Universe (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (U W M : Fin n) : Prop where
  data : FamilySite.Data Γ (targetSite α) W (α 6) (α 12) (α 11) M
  name : Pf Γ (named (targetSite α) U) 0
  law : Pf Γ (Law (targetSite α) (α 12) U) 0

theorem Universe.map {α : Fin 19 → Fin n} (r : Universe Γ α U W M)
    (e : Force.extend f Γ Δ) : Universe Δ (f ∘ α) (f U) (f W) (f M) :=
  ⟨r.data.map e,carry e r.name,carryDescription e r.law⟩

theorem withUniverse {q : HF.Formula 19} (size : price q + 64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {α : Fin 19 → Fin m},
      Force.extend α (expanded (setupTheory Ω)) Δ →
      ∀ U W M, Universe Δ α U W M → Pf Δ (rename α q) d) :
    Pf (expanded (setupTheory Ω)) q (8192+(max 10 (2^142+d)+48)+96) := by
  apply frames size
  intro m Δ f e W M a
  have t : price (rename f q) + 64 ≤ K := by rw [price,depth_rename]; exact size
  have h := comp (Select.headExtension (setupTheory Ω)) e
  refine choose a ((setupLaws Ω).map h) (setupSeparation Ω)
    ((headClosed (setupTheory Ω)).map e) t ?_
  intro l Θ g i U proof u
  rw [Line.rename_comp]
  exact body (comp e i) U (g W) (g M) ⟨a.map i,u,proof⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end

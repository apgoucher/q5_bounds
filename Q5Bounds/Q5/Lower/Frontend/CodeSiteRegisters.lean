import Q5Bounds.Q5.Lower.Frontend.CodeSiteSteps
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagScheme

/-! # Charge the schema tables to ground Separation
The list of five-slot predicates fixes both the ground instances and
the closed formulas available in the final decoder. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force
open GraphKit (depth)
open Prepared.Bearing
open Prepared.Tag (rankF rankDepth)
variable {Ω Λ : List (HF.Formula 1)} {Δ : List (HF.Formula 0)}

open Row.Rejection.Probe.Logic.Finite (multipleTest productTest multipleDepthSmall productDepth)
open Prepared.Tag.Scheme (code codeSize)

def schemaTables : List (HF.Formula 5) := [code,multipleTest,productTest]

theorem schemaSizes : ∀ p ∈ schemaTables, depth p ≤ 210 := by
  intro p hp
  simp only [schemaTables,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact codeSize
  · exact multipleDepthSmall
  · exact productDepth

def closes (ps : List (HF.Formula 5)) := ps.map RawSeparate.sepF
def localTables (ps : List (HF.Formula 5)) := (closes ps).map closedAtInput
variable {ps : List (HF.Formula 5)}

theorem closesPaid : ∀ p ∈ closes ps, closedAtInput p ∈ decoderAt (localTables ps) :=
  fun _ h => List.mem_append_right _ (.tail _ (List.mem_map_of_mem h))

theorem localSizes (small : ∀ p ∈ ps, depth p ≤ 9000) :
    ∀ u ∈ localTables ps, depth u ≤ 2^246 := by
  intro u i
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp j
  have a := Mono.Extra.depthSeparation v
  rw [Order.closed,GraphKit.depth_rename] at a
  rw [closedAtInput,GraphKit.depth_rename,a]
  have := small _ k
  omega

theorem localSupply (small : ∀ p ∈ ps, depth p ≤ 9000) (Ω : List (HF.Formula 1)) :
    ∀ u ∈ localTables ps, Pf
      (Prepared.localAt (target (site (Mono.Extra.install ps Ω))) HeadSite.R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  intro u i
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp j
  let A := Mono.Extra.install ps Ω
  have o : Orders (Joint.augment (baseList (site A))) := seedOrders [] (endowed A)
  have mem : closedAtInput (Filter.law v) ∈ site A :=
    retained (.tail _ (.tail _ (Mono.Extra.contains ps Ω v k)))
  exact pad (o.separateLocal (P:=v) (small _ k)
    (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ mem)))))
    HeadSite.small) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end

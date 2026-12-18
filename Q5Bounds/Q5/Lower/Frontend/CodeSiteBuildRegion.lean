import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuild
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildClosed
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildBare

/-! # A sufficient witness for the lookup plan

No table, number closure or pairing promise is attached to the
witness. They follow from the region and the paid decoder laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (record diagramTest recordDepth entryDepth orderedDepth numberDepth atomTest)
open HistoryAgreement.Graph (Ground)
open Row.Unary.Lookup (entryI openEntry member)
open Search.Reflection.Operation.Forward.Joint (insertAt)
open private Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D T r i j s t X v w : Fin n} {p : HF.Formula n}
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open DecoderLookup (iffF iffDepth)
open HistoryAgreement.Graph (mapIff)
open private Line.diagram_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open HistoryAgreement (background)
open Search.Reflection.Operation.Forward
variable {G : HF.Formula 1} {Λ : List (HF.Formula 1)}

private theorem prepare (A : Base Γ) (sm : depth G ≤ 2^245) (h : Pf Γ (good G U) 0) :
    Pf Γ (ready G U) 6448 := by
  have sz : price (good G U) ≤ K := by
    have b := Line.region_depth
    rw [price,good,depth_and,depth_rename,depth_rename]; unfold K; omega
  let H := rename (fun _ => U) Line.regionF
  have e := Force.addContext Γ H
  have a : Bounds.Region (H :: Γ) U := ⟨get List.mem_cons_self,(A.map e).eq⟩
  have t := Bounds.closed a (A.map e).facts.data.basis.env.pair
  exact (t.inlineProof (h.left sz)).andI (h.right sz) (readyPrice sm U)

theorem upgrade (A : Base Γ) (sm : depth G ≤ 2^245)
    (w : Pf Γ (Order.closed n (bare G)) 0) :
    Pf Γ (Order.closed n (region G)) 6508 := by
  rw [openBare] at w
  rw [openRegion]
  let W : HF.Formula (n+1) := good G 0
  have e := Strong.bind Γ W
  have p := prepare (G:=G) (U:=0) (A.map e) sm (get List.mem_cons_self)
  have s : price (ex (ready G (0 : Fin (n+1)))) + 64 ≤ K := by
    have d := readySize sm (0 : Fin (n+1))
    rw [price,depth_ex]; unfold K; omega
  have t : price (ex W)+64 ≤ K := by
    have d := Line.region_depth
    simp only [price,W,depth_ex,good,depth_and,depth_rename,K]
    omega
  exact w.exE (q:=ex (ready G 0)) (p.exFresh ((Nat.le_add_right _ 64).trans s)) t s

theorem ofBare (inc : ∀ u ∈ Joint.Lookup.decoderExtras, u ∈ Λ)
    (sm : depth G ≤ 2^245)
    (rank : closedAtInput (bare G) ∈ Λ) :
    Pf (numbers (background Λ)) (telescope 4 3 (tables G)) stageCost := by
  apply build inc sm
  have e := inNumbers (background Λ)
  have h : Order.closed 4 (bare G) ∈ numbers (background Λ) :=
    DecoderArithmetic.Values.closedMap e (List.mem_append_right _ rank)
  exact pad (upgrade (base inc e) sm (get h)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end

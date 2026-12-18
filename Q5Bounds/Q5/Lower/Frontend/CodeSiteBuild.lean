import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildPack
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildDiagram

/-! # Constructing the decoder book from the chosen rank

The term and diagram choices depend on the same rank, with the diagram
depending in turn on the term table. The chosen rank does not have to
contain either table. The header uses the parsed input's root slot.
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
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {G : HF.Formula 1} {Λ : List (HF.Formula 1)}

attribute [local irreducible] telescope tables

private theorem discharge {Q : HF.Formula 4} {W : HF.Formula (n+1)} {e : Nat}
    (θ : Fin 4 → Fin n) (a : Pf Γ (ex W) d)
    (b : Pf (W :: Γ.map (rename Fin.succ)) (rename (Fin.succ ∘ θ) Q) e)
    (low : depth (ex W) ≤ 1000) (high : price Q + 64 ≤ K) :
    Pf Γ (rename θ Q) (max d e + 48) := by
  refine a.exE (q:=rename θ Q) (e:=e) ?_ (room (low.trans (by decide))) ?_
  · rw [Line.rename_comp]; exact b
  · rw [price,depth_rename]; exact high

private theorem fromTerms (sm : depth G ≤ 2^245)
    (A : Base Γ) (B : Ground Γ U) (add : Order.closed n adjoinF ∈ Γ)
    (ok : Pf Γ (ready G U) 0)
    (a : Pf Γ (rename (two U T) Line.termsF) 0)
    (θ : Fin 4 → Fin n) :
    Pf Γ (rename θ (telescope 4 3 (tables G))) 15048 := by
  let W := entries U.succ T.succ (θ 0).succ 0
  let Θ := W :: Γ.map (rename Fin.succ)
  have e := Strong.bind Γ W
  have b : Pf Θ W 0 := get List.mem_cons_self
  have k : price W ≤ K := fit ((entriesSize U.succ T.succ (θ 0).succ 0).trans (by decide))
  have y := carry e ok
  rw [readyMap] at y
  have z := carry e a
  rw [Line.rename_comp,SetArithmetic.two_map] at z
  have m := chooseDiagram A B add T (θ 0)
  have head : Pf Θ (rename (three U.succ 0 (θ 0).succ) Line.headerF) 24 := b.left k
  have diag : Pf Θ (rename (three U.succ 0 T.succ) Line.diagramF) 24 := b.right k
  have run := assemble (U:=U.succ) (D:=0) (T:=T.succ) sm (Fin.succ ∘ θ) y z head diag
  exact discharge (W:=W) (Q:=telescope 4 3 (tables G)) θ m run
    (existsDiagramSize U T (θ 0)) (packageRoom sm)

theorem fromRegion (sm : depth G ≤ 2^245)
    (A : Base Γ) (B : Ground Γ U) (add : Order.closed n adjoinF ∈ Γ)
    (ok : Pf Γ (ready G U) 0) (θ : Fin 4 → Fin n) :
    Pf Γ (rename θ (telescope 4 3 (tables G))) (2^228+48) := by
  let W := rename (two U.succ 0) Line.termsF
  have e := Strong.bind Γ W
  have y := carry e ok
  rw [readyMap] at y
  have run := fromTerms (T:=0) sm (A.map e) (B.map e)
    (DecoderArithmetic.Values.closedMap e add) y (get List.mem_cons_self) (Fin.succ ∘ θ)
  exact discharge (W:=W) (Q:=telescope 4 3 (tables G)) θ (terms B) run
    (existsTermsSize U) (packageRoom sm)

/-- The build field of Prepared.Stages. The decoder table choices are
discharged internally. Only the rank itself has to be supplied. -/
theorem build (inc : ∀ u ∈ Joint.Lookup.decoderExtras, u ∈ Λ)
    (sm : depth G ≤ 2^245)
    (rank : Pf (numbers (background Λ)) (Order.closed 4 (region G)) (2^244)) :
    Pf (numbers (background Λ)) (telescope 4 3 (tables G)) stageCost := by
  let Γ₀ := numbers (background Λ)
  let W : HF.Formula 5 := ready G 0
  let Θ := W :: Γ₀.map (rename Fin.succ)
  have e := Force.comp (inNumbers (background Λ)) (Strong.bind Γ₀ W)
  have b : Pf Θ W 0 := get List.mem_cons_self
  have B := ground (U:=0) inc e (pad (b.left (readyPrice sm 0)) (by decide))
  have f := fromRegion sm (base inc e) B (adjunction inc e) b Fin.succ
  have bound : price (ex W)+64 ≤ K := by
    have h : depth W ≤ 2^245+1000 := readySize sm 0
    rw [price,depth_ex]
    unfold K
    omega
  rw [openRegion] at rank
  exact pad (rank.exE (p:=W) (q:=telescope 4 3 (tables G)) f bound (packageRoom sm))
    (by decide)

theorem ofInput (inc : ∀ u ∈ Joint.Lookup.decoderExtras, u ∈ Λ)
    (sm : depth G ≤ 2^245)
    (rank : closedAtInput (region G) ∈ Λ) :
    Pf (numbers (background Λ)) (telescope 4 3 (tables G)) stageCost := by
  apply build inc sm
  exact get (DecoderArithmetic.Values.closedMap (inNumbers (background Λ))
    (List.mem_append_right _ rank))

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end

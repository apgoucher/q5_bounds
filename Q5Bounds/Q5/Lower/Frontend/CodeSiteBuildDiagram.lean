import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildRows

/-! # Choosing the designated atomic diagram

Separate on U with the single ordered pair (U,r) adjoined. Its
designation cannot interfere with an entry whose key is numerical.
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
open Search.Reflection.Operation.Forward.Joint (adjoinF)

def entries (U T r D : Fin n) :=
  andF (rename (three U D r) Line.headerF) (rename (three U D T) Line.diagramF)

def existsDiagram (U T r : Fin n) := ex (entries U.succ T.succ r.succ 0)

theorem entriesMap (f : Fin n → Fin m) :
    rename f (entries U T r D) = entries (f U) (f T) (f r) (f D) := by
  simp only [entries,Line.rename_and,Line.rename_comp,SetArithmetic.three_map]

theorem existsDiagramMap (f : Fin n → Fin m) :
    rename f (existsDiagram U T r) = existsDiagram (f U) (f T) (f r) := by
  rw [existsDiagram,Line.rename_ex,entriesMap]
  rfl

theorem entriesSize (U T r D : Fin n) : depth (entries U T r D) ≤ 950 := by
  have a := Line.diagram_depth
  have b : depth Line.headerF ≤ 900 := by decide +kernel
  rw [entries,depth_and,depth_rename,depth_rename]
  omega

theorem existsDiagramSize (U T r : Fin n) : depth (existsDiagram U T r) ≤ 1000 := by
  have a := entriesSize U.succ T.succ r.succ 0
  rw [existsDiagram,depth_ex]
  omega

private theorem select (A : Base Γ) (G : Ground Γ U)
    (o : Pf Γ (ordered U r w) 0) (j : Pf Γ (insertAt U w X) 0) (T : Fin n) :
    Pf Γ (existsDiagram U T r) 5000 := by
  obtain ⟨_,e⟩ := G.site.testInputs
  have ch := Strong.separate (Strong.paid e (P:=diagramTest)
    (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) diagramDepth X (keys U T r)
  let W := Strong.law diagramTest X.succ (0 : Fin (n+1)) (keys U.succ T.succ r.succ)
  have k := Strong.bind Γ W
  have a : Pf (W :: Γ.map (rename Fin.succ)) W 0 := get List.mem_cons_self
  have sb := Strong.subsetSize diagramDepth X (keys U T r)
  rw [Strong.subset,keysMap] at ch sb
  have ins : Pf (W :: Γ.map (rename Fin.succ)) (insertAt U.succ w.succ X.succ) 0 := carry k j
  have o' := carry k o
  rw [Order.renameOrdered] at o'
  have q := header (A.map k) (G.map k) a o' ins
  have b := diagram (A.map k) (G.map k) a ins
  have y : Pf (W :: Γ.map (rename Fin.succ)) (rename Fin.succ (existsDiagram U T r)) 4094 := by
    rw [existsDiagramMap]
    refine Deriv.exI (p:=entries U.succ.succ T.succ.succ r.succ.succ 0) 0 ?_
      (fit ((existsDiagramSize U.succ T.succ r.succ).trans (by decide)))
    rw [entriesMap]
    exact q.andI b (fit ((entriesSize U.succ T.succ r.succ 0).trans (by decide)))
  exact pad (ch.exE (q:=existsDiagram U T r) y (room (sb.trans (by decide)))
    (room ((existsDiagramSize ..).trans (by decide)))) (by decide)

theorem chooseDiagram (A : Base Γ) (G : Ground Γ U) (add : Order.closed n adjoinF ∈ Γ)
    (T r : Fin n) : Pf Γ (existsDiagram U T r) 15000 := by
  refine Row.Unary.Lookup.extendGraph (d:=5000) add G.env U U r
    (existsDiagramSize U T r) ?_
  intro m Δ f e w X o j
  rw [existsDiagramMap]
  exact select (A.map e) (G.map e) o j (f T)

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end

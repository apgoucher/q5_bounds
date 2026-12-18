import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildSelect
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildWrite

/-! # Closing the two kinds of diagram rows under their binders -/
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

private theorem designation (A : Base Γ) (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (head : Pf Γ (entry D U r) 237) (i s : Fin n) :
    Pf Γ (iffF (headerKey D i s) (andF (.eq i U) (.eq s r))) 4050 := by
  let H := headerKey D i s
  let J := andF (.eq i U) (.eq s r)
  have u : Pf (H :: Γ) H 0 := get List.mem_cons_self
  have e := Force.addContext Γ H
  have h := Force.addContext Γ J
  have k : price H ≤ K := fit ((headerSize ..).trans (by decide))
  have k' := Force.comp e (Force.addContext (H :: Γ) (entry D i s))
  have v := readDiagram (i:=i) (s:=s) (G.map k') (diagramMap k' l) (get List.mem_cons_self)
  have back := headerComplete (i:=i) (s:=s) (A.map h) (G.map h)
    (extra _ head) (get List.mem_cons_self)
  have fwd : Pf (H :: Γ) J 4024 :=
    (headerSound v (extra _ (u.right k))).inlineProof (u.left k)
  have m : depth (iffF H J) ≤ 2^245 := by
    rw [iffDepth]
    have q : depth H ≤ 100 := headerSize ..
    have p : depth J ≤ 100 := of_decide_eq_true rfl
    omega
  exact (done fwd).imp.and (done back).imp m

theorem header (A : Base Γ) (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (o : Pf Γ (ordered U r w) 0) (j : Pf Γ (insertAt U w X) 0) :
    Pf Γ (rename (three U D r) Line.headerF) 4058 := by
  let Δ := Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ Δ := fun _ h => List.mem_map_of_mem h
  have h : Force.extend Fin.succ Δ Θ := fun _ q => List.mem_map_of_mem q
  have k := Force.comp e h
  have a := carry k (headerWrite G l o j)
  rw [Order.renameEntry] at a
  have y := designation (A.map k) (G.map k) (diagramMap k l) a 1 0
  have b : depth (rename (three U D r) Line.headerF) ≤ 2^245 := by
    rw [depth_rename]; decide +kernel
  suffices Fits Γ (rename (three U D r) Line.headerF) 4058 from this b
  change Fits Γ (rename (three U D r) (.all (.all (iffF
    (headerKey 3 1 0) (andF (.eq 1 2) (.eq 0 4)))))) _
  rw [rename,rename,mapIff,headerMap,Line.rename_and,rename,rename]
  exact (done y).all.all

private theorem atomic (A : Base Γ) (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (j : Pf Γ (insertAt U w X) 0) (ni : Pf Γ (number i) 0) (ms : Pf Γ (.mem s U) 0) :
    Pf Γ (iffF (entry D i s) (rename (three s i T) atomTest)) 4026 := by
  let H := entry D i s
  let J := rename (three s i T) atomTest
  have e := Force.addContext Γ H
  have h := Force.addContext Γ J
  have v := readDiagram (i:=i) (s:=s) (G.map e) (diagramMap e l) (get List.mem_cons_self)
  have fwd := atomSound (A.map e) (G.map e) v (extra _ ni)
  have back := atomWrite (i:=i) (s:=s) (w:=w) (G.map h) (diagramMap h l) (extra _ j)
    (extra _ ni) (extra _ ms) (get List.mem_cons_self)
  have m : depth (iffF H J) ≤ 2^245 := by
    simp only [H,J,iffDepth,entryDepth,depth_rename,DecoderLookup.atomDepth]
    decide
  exact (done fwd).imp.and (done back).imp m

private def atomsAt (U D T : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (.all (.imp (number 0)
    (iffF (entry D.succ.succ 0 1) (rename (three 1 0 T.succ.succ) atomTest)))))

private theorem atomsMap (f : Fin n → Fin m) :
    rename f (atomsAt U D T) = atomsAt (f U) (f D) (f T) := by
  rw [atomsAt,rename,rename,rename,rename,rename,Line.rename_number,mapIff,
    Order.renameEntry,Line.rename_comp,SetArithmetic.three_map]
  rfl

theorem diagram (A : Base Γ) (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (j : Pf Γ (insertAt U w X) 0) :
    Pf Γ (rename (three U D T) Line.diagramF) 4038 := by
  let Δ := HF.Formula.mem 0 U.succ :: Γ.map (rename Fin.succ)
  have e := Strong.bind Γ (.mem 0 U.succ)
  have h := Strong.bind Δ (number 0)
  have k := Force.comp e h
  have u : Pf Δ (.mem 0 U.succ) 0 := get List.mem_cons_self
  have y := atomic (i:=0) (s:=1) (w:=w.succ.succ)
    (A.map k) (G.map k) (diagramMap k l) (carry k j)
    (get List.mem_cons_self) (carry h u)
  have b : depth (rename (three U D T) Line.diagramF) ≤ 2^245 := by
    rw [depth_rename]
    exact Line.diagram_depth.trans (by decide)
  suffices Fits Γ (rename (three U D T) Line.diagramF) 4038 from this b
  change Fits Γ (rename (three U D T) (atomsAt 0 1 2)) _
  rw [atomsMap]
  have z : Fits Γ (atomsAt U D T) 4038 := (done y).imp.all.imp.all
  exact z

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end

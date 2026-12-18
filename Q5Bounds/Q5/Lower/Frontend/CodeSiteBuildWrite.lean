import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildRead

/-! # Writing the designation and live atomic entries to the same diagram -/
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
open Row.Rejection.Trail (Fits done)
open Row.Unary.Lookup (newest)
open HistoryAgreement.Graph (within)

private theorem mark (o : Pf Γ (ordered i s w) 24)
    (a : Pf Γ (record i s U T r) 128) :
    Pf Γ (Strong.test diagramTest (keys U T r) w) 176 := by
  rw [shape]
  have sz : depth (marked U T r w) ≤ 2^245 := by
    simp only [marked,depth_ex,depth_and,orderedDepth,recordDepth]
    decide
  refine Fits.some (a:=ex (andF (ordered 1 0 w.succ.succ)
    (record 1 0 U.succ.succ T.succ.succ r.succ.succ))) i ?_ sz
  rw [Line.rename_ex,Line.rename_and,Order.renameOrdered,recordMap]
  refine Fits.some s ?_
  rw [Line.rename_and,Order.renameOrdered,recordMap]
  exact (done o).and (done a)

theorem writeDiagram
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (o : Pf Γ (ordered i s w) 24) (mw : Pf Γ (.mem w X) 48)
    (a : Pf Γ (record i s U T r) 128) :
    Pf Γ (entry D i s) 237 := by
  let σ := keys U T r
  have b := Strong.rowSize diagramDepth X.succ D.succ (Fin.succ ∘ keys U T r) 0
  have u := (l.allE w).enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at u
  change Pf _ (Strong.row diagramTest X D (keys U T r) w) 2 at u
  have law := u.right (fit ((Strong.rowSize diagramDepth X D σ w).trans (by decide)))
  have data := mw.andI (mark o a)
    (fit ((Strong.partSize diagramDepth X σ w).trans (by decide)))
  exact entryI o (ap law data)

theorem headerWrite (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (o : Pf Γ (ordered U r w) 0) (j : Pf Γ (insertAt U w X) 0) :
    Pf Γ (entry D U r) 237 := by
  have e := Order.AtRank.refl (k:=K) (by decide) G.site.eq w
  have a : Pf Γ (orF (.mem w U) (.eq w w)) 4 :=
    Fits.right _ (done e) (of_decide_eq_true rfl)
  have m := ap ((member j w).right (of_decide_eq_true rfl)) a
  refine writeDiagram l (pad o (by decide)) (pad m (by decide)) ?_
  have b := Order.AtRank.refl (k:=K) (by decide) G.site.eq U
  have c := Order.AtRank.refl (k:=K) (by decide) G.site.eq r
  have k : depth (record U r U T r) ≤ 2^245 := by rw [recordDepth]; decide
  exact pad (Fits.left _ ((done b).and (done c)) k) (by decide)

theorem atomWrite (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (j : Pf Γ (insertAt U w X) 0) (ni : Pf Γ (number i) 0) (ms : Pf Γ (.mem s U) 0)
    (a : Pf Γ (rename (three s i T) atomTest) 0) :
    Pf Γ (entry D i s) 568 := by
  have k : depth (record i s U T r) ≤ 2^245 := by rw [recordDepth]; decide
  have b : Pf Γ (record i s U T r) 50 :=
    Fits.right _ ((done ni).and ((done ms).and (done a))) k
  have z := HistoryAgreement.Graph.close G.closed (pad ni (by decide)) (pad ms (by decide))
  let H := andF (.mem 0 U.succ) (ordered i.succ s.succ 0)
  let Θ := H :: Γ.map (rename Fin.succ)
  have u : Pf Θ H 0 := get List.mem_cons_self
  have e := Strong.bind Γ H
  have c : Pf Θ (orF (.mem 0 U.succ) (.eq 0 w.succ)) 37 :=
    Fits.left _ (done (u.left (of_decide_eq_true rfl))) (of_decide_eq_true rfl)
  have ins : Pf Θ (insertAt U.succ w.succ X.succ) 0 := carry e j
  have y := ap ((member ins 0).right (of_decide_eq_true rfl)) c
  have d := carry e b
  rw [recordMap] at d
  refine z.exE (p:=H) (q:=entry D i s) (e:=237) ?_
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  rw [Order.renameEntry]
  exact writeDiagram (w:=0) (diagramMap e l) (u.right (of_decide_eq_true rfl))
    (pad y (by decide)) (pad d (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end

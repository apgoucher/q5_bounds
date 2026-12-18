import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupInsert
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftExtend
import Q5Bounds.Q5.Lower.Frontend.CodePreparedPack

/-! # Reading an entry from the selected atomic diagram

Cancellation of a single ordered pair identifies the actual key and stack.
The header case needs the same cancellation as the atomic entries.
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
open private HistoryAgreement.Graph.equalPair
  from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGraph

def keys (U T r : Fin n) : Fin 4 → Fin n :=
  Fin.cases U (Fin.cases T (fun _ => r))

theorem keysMap (f : Fin n → Fin m) :
    f ∘ keys U T r = keys (f U) (f T) (f r) :=
  funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))

theorem recordMap (f : Fin n → Fin m) :
    rename f (record i s U T r) = record (f i) (f s) (f U) (f T) (f r) := by
  simp only [record,Line.rename_or,Line.rename_and,Line.rename_number,rename,
    Line.rename_comp,SetArithmetic.three_map]

def marked (U T r w : Fin n) :=
  ex (ex (andF (ordered 1 0 w.succ.succ)
    (record 1 0 U.succ.succ T.succ.succ r.succ.succ)))

theorem shape (U T r w : Fin n) :
    Strong.test diagramTest (keys U T r) w = marked U T r w := by
  rw [Strong.test,diagramTest,Line.rename_ex,Line.rename_ex,Line.rename_and,
    Order.renameOrdered,recordMap]
  rfl

theorem diagramMap (e : Force.extend f Γ Δ)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0) :
    Pf Δ (Strong.law diagramTest (f X) (f D) (keys (f U) (f T) (f r))) 0 := by
  have g := carry e l
  rw [Strong.renameLaw,keysMap] at g
  exact g

private def fields (i s U T r : Fin n) : Fin 5 → Fin n :=
  Fin.cases i (Fin.cases s (three U T r))

private theorem atFields (i s U T r : Fin n) :
    rename (fields i s U T r) (record 0 1 2 3 4) = record i s U T r := by
  rw [recordMap]
  rfl

private theorem moveRecord (E : Order.EqEnv Γ) (ei : Pf Γ (.eq j i) 524)
    (es : Pf Γ (.eq t s) 524) (a : Pf Γ (record j t U T r) 24) :
    Pf Γ (record i s U T r) 3000 := by
  have e : Order.AtRank.Agree K Γ (fields j t U T r) (fields i s U T r) 529 := by
    intro u
    refine Fin.cases ?_ (Fin.cases ?_ (fun y => ?_)) u
    · exact ⟨pad ei (by decide),Order.AtRank.symm (by decide) E ei⟩
    · exact ⟨pad es (by decide),Order.AtRank.symm (by decide) E es⟩
    · have b := pad (e:=529) (Order.AtRank.refl (k:=K) (by decide) E (three U T r y)) (by decide)
      exact ⟨b,b⟩
  have g := Order.AtRank.congr E (record 0 1 2 3 4)
    (by rw [recordDepth]; decide) _ _ e (by decide)
  rw [atFields,atFields,recordDepth] at g
  exact pad (ap g a) (by decide)

private theorem decode (G : Ground Γ U) (o : Pf Γ (ordered i s w) 24)
    (a : Pf Γ (marked U T r w) 51) :
    Pf Γ (record i s U T r) 3100 := by
  let h := shiftSlots n 2
  let P := andF (ordered 1 0 (h w)) (record 1 0 (h U) (h T) (h r))
  let Θ := P :: Γ.map (rename h)
  have e : Force.extend h Γ Θ := fun _ l => .tail _ (List.mem_map_of_mem l)
  have k : Pf Θ P 0 := get List.mem_cons_self
  have b : price P ≤ K := fit (by simp only [P,depth_and,orderedDepth,recordDepth]; decide)
  have y := carry e o
  rw [Order.renameOrdered] at y
  have eqs := HistoryAgreement.Graph.equalPair (G.map e).env (k.left b) y
  have q : Pf Θ (rename h (record i s U T r)) 3000 := by
    rw [recordMap]
    exact moveRecord (G.map e).site.eq (eqs.left (of_decide_eq_true rfl))
      (eqs.right (of_decide_eq_true rfl)) (k.right b)
  have g : Pf Γ (telescope n 2 P) 51 := a
  exact pad (openBlock g q
    (room (by simp only [telescopeDepth,P,depth_and,orderedDepth,recordDepth]; decide))
    (room (by rw [recordDepth]; decide))) (by decide)

theorem diagramDepth : depth diagramTest ≤ 1000 :=
  DecoderLookup.diagramTestDepth.le.trans (by decide)

theorem readDiagram (G : Ground Γ U)
    (l : Pf Γ (Strong.law diagramTest X D (keys U T r)) 0)
    (h : Pf Γ (entry D i s) 0) : Pf Γ (record i s U T r) 3148 := by
  refine openEntry (d:=3100) h (by rw [recordDepth]; decide) ?_
  intro m Δ f e w o mw
  have c := diagramMap e l
  let σ := keys (f U) (f T) (f r)
  have b := Strong.rowSize diagramDepth (f X).succ (f D).succ (Fin.succ ∘ keys (f U) (f T) (f r)) 0
  have u := (c.allE w).enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at u
  change Pf _ (Strong.row diagramTest (f X) (f D) (keys (f U) (f T) (f r)) w) 2 at u
  have a := u.left (fit ((Strong.rowSize diagramDepth (f X) (f D) σ w).trans (by decide)))
  have t := (ap a mw).right (fit ((Strong.partSize diagramDepth (f X) σ w).trans (by decide)))
  rw [shape] at t
  rw [recordMap]
  exact decode (G.map e) o t

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end

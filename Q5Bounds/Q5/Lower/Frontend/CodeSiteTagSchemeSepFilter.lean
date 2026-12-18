import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBody
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftLive

/-! # A single Separation predicate for arbitrary internal formula codes

The assignment B already contains the duplicate input x. The only
witness to be constructed at a member y is the stack with y on top.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit room pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Row.Propositional (law lawSize)
open Source.Forcing.Decoder (four four_map)
open DecoderLookup (orderedDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {Q : HF.Formula n}
    {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {U D X B x y p b z t u v : Fin n}

def sepPoint (y U D p B : Fin n) :=
  ex (andF (sat U.succ D.succ p.succ 0) (ordered y.succ B.succ 0))

def sepFilter : HF.Formula 5 := sepPoint 0 1 2 3 4

theorem sepPointSize (y U D p B : Fin n) : depth (sepPoint y U D p B) ≤ 210 := by
  simp only [sepPoint,depth_ex,depth_and,satDepth,orderedDepth]
  decide

theorem sepFilterSize : depth sepFilter ≤ 210 := sepPointSize ..

theorem sepPointMap (f : Fin n → Fin m) :
    rename f (sepPoint y U D p B) = sepPoint (f y) (f U) (f D) (f p) (f B) := by
  rw [sepPoint,Line.rename_ex,Line.rename_and,satMap,Order.renameOrdered]
  rfl

theorem sepTestEq (y U D p B : Fin n) :
    Strong.test sepFilter (four U D p B) y = sepPoint y U D p B := by
  rw [Strong.test,sepFilter,sepPointMap]
  rfl

theorem sepRow (w : Pf Γ (Strong.law sepFilter x b (four U D p B)) 0) (y : Fin n) :
    Pf Γ (law (.mem y b) (andF (.mem y x) (sepPoint y U D p B))) 2 := by
  let σ := four U D p B
  have small := sepFilterSize.trans (show 210 ≤ 1000 by decide)
  have h := Strong.rowSize small x.succ b.succ (Fin.succ ∘ σ) 0
  have t := (w.allE y).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row sepFilter x.succ b.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at t
  have a : Pf Γ (Strong.row sepFilter x b σ y) 2 := t
  simp only [Strong.row,Strong.part,σ,sepTestEq] at a
  exact a

theorem sepPartSize (y x U D p B : Fin n) :
    depth (andF (.mem y x) (sepPoint y U D p B)) ≤ 220 := by
  have i := sepPointSize y U D p B
  rw [depth_and,depth]
  omega

theorem sepRowSize (y b x U D p B : Fin n) :
    depth (law (.mem y b) (andF (.mem y x) (sepPoint y U D p B))) ≤ 814 :=
  lawSize (of_decide_eq_true rfl) ((sepPartSize ..).trans (by decide))

theorem sepSubset (w : Pf Γ (Strong.law sepFilter x b (four U D p B)) 0) :
    Pf Γ (Superhuge.subset b x) 2048 := by
  let P := HF.Formula.mem 0 b.succ
  have h := carry (Strong.bind Γ P) w
  rw [Strong.renameLaw,four_map] at h
  have t := ap ((sepRow h 0).left (fit ((sepRowSize ..).trans (by decide))))
    (get (d:=0) List.mem_cons_self)
  have i := t.left (fit ((sepPartSize ..).trans (by decide)))
  exact i.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end

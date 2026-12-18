import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductBase
import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementOriginal

/-! # Specialization and transport of the decoder term book

Expose the three binders on the numerical part of the decoder book.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong
open GuardRewrite (Bi)
open GuardRewrite.Lookup (original originalOnly originalDepth)
open DecoderLookup (iffF iffDepth numberDepth)
open GuardRewrite.Lookup (tripleDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth mapIff)
open MP.Witness.Reach (Base)
open Source.Forcing (SyntaxStep)
open private Line.rename_and Line.rename_or Line.rename_comp Line.rename_number Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Source.Forcing.Arithmetic.Test.Terms.onlyF
  from Q5Bounds.Q5.Lower.Frontend.TermRead
variable {n m : Nat} {Γ : List (HF.Formula n)} {U L T s i x : Fin n}

theorem tableMap (f : Fin n → Fin m) :
    rename f (GuardRewrite.Lookup.table L U) = GuardRewrite.Lookup.table (f L) (f U) := by
  rw [GuardRewrite.Lookup.table,rename,rename,GuardRewrite.Lookup.renStack]
  rfl

theorem tripleMap (f : Fin n → Fin m) :
    rename f (tripleF T i s x) = tripleF (f T) (f i) (f s) (f x) := rfl

private theorem soleMap (f : Fin n → Fin m) :
    rename f (originalOnly U s i x) = originalOnly (f U) (f s) (f i) (f x) := by
  simp only [originalOnly,Source.Forcing.Arithmetic.Test.Terms.onlyF,Line.rename_and,rename,
    Line.rename_comp,SetArithmetic.three_map]
  rfl

private theorem formulaMap (f : Fin n → Fin m) {g : Fin n} :
    rename f (original.formula U s g i x) =
      original.formula (f U) (f s) (f g) (f i) (f x) := by
  change rename f (andF (.mem x U)
    (orF (ex (andF (rename (two i.succ 0) DecoderLookup.child) (entry g.succ 0 x.succ)))
      (andF (.imp (ex (rename (two i.succ 0) DecoderLookup.child)) .bot) (orF (originalOnly U s i x)
      (andF (empty x) (.imp (ex (originalOnly U.succ s.succ i.succ 0)) .bot)))))) = _
  simp only [Line.rename_and,Line.rename_or,Line.rename_ex,rename,Line.rename_comp,
    SetArithmetic.two_map,soleMap,Order.renameEntry]
  rfl

theorem originalMap (f : Fin n → Fin m) :
    rename f (original.satF U s i x) = original.satF (f U) (f s) (f i) (f x) := by
  simp only [SyntaxStep.satF,SyntaxStep.historyF,Line.rename_and,Line.rename_ex,rename,
    Order.renameEntry,formulaMap]
  rfl

private def result (U T s i : Fin n) : HF.Formula n :=
  .all (iffF (tripleF T.succ i.succ s.succ 0) (original.satF U.succ s.succ i.succ 0))

private def rows (U T s : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (result U.succ T.succ s.succ 0))

private def book (U T : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (rows U.succ T.succ 0))

private theorem resultMap (f : Fin n → Fin m) :
    rename f (result U T s i) = result (f U) (f T) (f s) (f i) := by
  rw [result,rename,mapIff,tripleMap,originalMap]
  rfl

private theorem rowsMap (f : Fin n → Fin m) :
    rename f (rows U T s) = rows (f U) (f T) (f s) := by
  rw [rows,rename,rename,Line.rename_number,resultMap]
  rfl

private theorem bookMap (f : Fin n → Fin m) :
    rename f (book U T) = book (f U) (f T) := by
  rw [book,rename,rename,rowsMap]
  rfl

theorem extracted (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem s U) 8192) (ni : Pf Γ (number i) 512) (x : Fin n) :
    Pf Γ (iffF (tripleF T i s x) (original.satF U s i x)) 8200 := by
  change Pf Γ (rename (two U T) (book 0 1)) 8192 at h
  rw [bookMap] at h
  have a : Pf Γ (book U T) 8192 := h
  have b : Pf Γ (rows U T s) 8195 := by
    have t := a.allE s
    rw [rename,rowsMap] at t
    exact (t.mp live).enlarge (max_le (max_le le_rfl (fit (by
      simp only [rows,result,depth,numberDepth,iffDepth,tripleDepth,originalDepth]
      decide))) le_rfl) le_rfl
  have c : Pf Γ (result U T s i) 8198 := by
    have t := b.allE i
    rw [rename,Line.rename_number,resultMap] at t
    exact (t.mp ni).enlarge (max_le (max_le le_rfl (fit (by
      simp only [result,depth,numberDepth,iffDepth,tripleDepth,originalDepth]
      decide))) le_rfl) le_rfl
  have t := c.allE x
  rw [mapIff,tripleMap,originalMap] at t
  exact t.enlarge (max_le le_rfl (fit (by
    simp only [depth,iffDepth,tripleDepth,originalDepth]
    decide))) le_rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end

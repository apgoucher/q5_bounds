import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildPoint

/-! # Constructing the term book

Choose one separated term table before any assignment or term index.
After closing its equation, discharge both Separation instances. Only
the retained table occurs in the conclusion.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (termTest iffF readF stepF histF readDepth stepDepth histDepth numberDepth iffDepth)
open GuardRewrite.Lookup (table original tripleDepth originalDepth)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U L T i s x : Fin n} {p : HF.Formula n}
open private Row.Rejection.Term.result Row.Rejection.Term.rows Row.Rejection.Term.book
  Row.Rejection.Term.bookMap from Q5Bounds.Q5.Lower.Frontend.CodeRowTermTableMap
open private Line.terms_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

private theorem tableTransfer (e : Force.extend f Γ Δ)
    (lt : Pf Γ (table L U) 512) : Pf Δ (table (f L) (f U)) 512 := by
  have t := carry e lt
  rw [tableMap] at t
  exact t

private theorem allValues (G : Ground Γ U) (lt : Pf Γ (table L U) 512)
    (law : Pf Γ (Strong.law termTest U T (slots U L)) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128) :
    Pf Γ (Row.Rejection.Term.result U T s i) 30361 := by
  have e : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have x := point (G.map e) (tableTransfer e lt) (termMap e law)
    (i:=i.succ) (s:=s.succ) (carry e ni) (carry e hs) 0
  exact x.allI.enlarge (max_le le_rfl (fit
    (by simp only [depth,iffDepth,tripleDepth,originalDepth]; decide))) le_rfl

private theorem allCodes (G : Ground Γ U) (lt : Pf Γ (table L U) 512)
    (law : Pf Γ (Strong.law termTest U T (slots U L)) 0)
    (hs : Pf Γ (.mem s U) 128) : Pf Γ (Row.Rejection.Term.rows U T s) 30367 := by
  have e := Strong.bind Γ (number 0)
  have u := allValues (G.map e) (tableTransfer e lt) (termMap e law)
    (i:=0) (s:=s.succ) (get List.mem_cons_self) (carry e hs)
  exact u.impI.allI.enlarge (max_le (max_le le_rfl
    (fit (by simp only [Row.Rejection.Term.result,depth,numberDepth,iffDepth,tripleDepth,originalDepth]; decide)))
    (fit (by simp only [Row.Rejection.Term.result,depth,numberDepth,iffDepth,tripleDepth,originalDepth]; decide))) le_rfl

theorem allStacks (G : Ground Γ U) (lt : Pf Γ (table L U) 512)
    (law : Pf Γ (Strong.law termTest U T (slots U L)) 0) :
    Pf Γ (rename (two U T) Line.termsF) 30373 := by
  change Pf Γ (rename (two U T) (Row.Rejection.Term.book 0 1)) _
  rw [Row.Rejection.Term.bookMap]
  have e := Strong.bind Γ (.mem 0 U.succ)
  have u := allCodes (G.map e) (tableTransfer e lt) (termMap e law)
    (s:=0) (get List.mem_cons_self)
  exact u.impI.allI.enlarge (max_le (max_le le_rfl
    (fit (by simp only [Row.Rejection.Term.rows,Row.Rejection.Term.result,depth,numberDepth,iffDepth,tripleDepth,originalDepth]; decide)))
    (fit (by simp only [Row.Rejection.Term.rows,Row.Rejection.Term.result,depth,numberDepth,iffDepth,tripleDepth,originalDepth]; decide))) le_rfl

def existsTerms (U : Fin n) := ex (rename (two U.succ 0) Line.termsF)

theorem existsTermsSize (U : Fin n) : depth (existsTerms U) ≤ 1000 := by
  rw [existsTerms,depth_ex,depth_rename]
  have h := Line.terms_depth
  omega

theorem existsTermsMap (f : Fin n → Fin m) :
    rename f (existsTerms U) = existsTerms (f U) := by
  rw [existsTerms,Line.rename_ex,Line.rename_comp,SetArithmetic.two_map]
  rfl

private theorem chooseTerms (G : Ground Γ U) (lt : Pf Γ (table L U) 512) :
    Pf Γ (existsTerms U) 32000 := by
  obtain ⟨_,e⟩ := G.site.testInputs
  have h : depth termTest ≤ 1000 := DecoderLookup.termTestDepth.le.trans (by decide)
  have ch := Strong.separate (Strong.paid e (P:=termTest)
    (.tail _ (.tail _ List.mem_cons_self))) h U (slots U L)
  let W := Strong.law termTest U.succ (0 : Fin (n+1)) (slots U.succ L.succ)
  have j := Strong.bind Γ W
  have a : Pf (W :: Γ.map (rename Fin.succ)) W 0 := get List.mem_cons_self
  have sb := Strong.subsetSize h U (slots U L)
  rw [Strong.subset,slotsMap] at ch sb
  have filled := allStacks (G.map j) (tableTransfer j lt) a
  have m : Pf (W :: Γ.map (rename Fin.succ)) (rename Fin.succ (existsTerms U)) 30385 := by
    rw [existsTermsMap]
    refine Deriv.exI (p:=rename (two U.succ.succ 0) Line.termsF) 0 ?_
      (fit ((existsTermsSize U.succ).trans (by decide)))
    rw [Line.rename_comp,SetArithmetic.two_map]
    exact filled
  exact pad (ch.exE (q:=existsTerms U) m
    (room (sb.trans (by decide)))
    (room ((existsTermsSize U).trans (by decide)))) (by decide)

theorem terms (G : Ground Γ U) : Pf Γ (existsTerms U) (2^228) := by
  refine pad (withLookup ⟨readLookup,writeLookup⟩ G
    ((existsTermsSize U).trans (by decide)) (d:=32000) ?_) (by decide)
  intro m Δ f e L b
  rw [existsTermsMap]
  exact chooseTerms (G.map e) b

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end

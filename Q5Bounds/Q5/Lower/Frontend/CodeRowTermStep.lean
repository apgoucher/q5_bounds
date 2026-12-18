import Q5Bounds.Q5.Lower.Frontend.CodeRowTermStepBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTable
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermZero

/-! # The induction step for totality of the term decoder

A recursive child supplies both the strict comparison needed by
the induction hypothesis and its numerical guard. Recover the
child's output from the term table. Its two equations supply the
original reading and the membership guard for this same output.
Together they certify the parent at that output, without a new
choice of witness. The remaining case is the total default lookup.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get extra carry ap pad fit room)
open GuardRewrite.Lookup (original originalDepth tripleDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth)
open DecoderLookup (child childDepth iffF iffDepth)
open MP.Witness.Reach (Base)
open Trail (Fits done)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T i σ L j x : Fin n}

private structure Context (Γ : List (HF.Formula n)) (U T L σ : Fin n) : Prop where
  base : Base Γ
  ground : Ground Γ U
  table : Pf Γ (GuardRewrite.Lookup.table L U) 512
  terms : Pf Γ (rename (two U T) Line.termsF) 8192
  live : Pf Γ (.mem σ U) 8192

private theorem Context.map (C : Context Γ U T L σ) (w : Force.extend f Γ Δ) :
    Context Δ (f U) (f T) (f L) (f σ) := by
  have a := carry w C.table
  rw [tableMap] at a
  have b := carry w C.terms
  rw [Line.rename_comp,SetArithmetic.two_map] at b
  exact ⟨C.base.map w,C.ground.map w,a,b,carry w C.live⟩

private theorem Context.accept (C : Context Γ U T L σ) (ni : Pf Γ (number i) 512) :
    Accept Γ U T σ i := by
  intro m Δ f w x
  have B := C.map w
  exact equation B.base B.ground B.table B.terms B.live (MP.numMap w ni) x

private theorem childFacts (a : Pf Γ (rename (two i j) child) 0) :
    Pf Γ (.mem j i) 24 ∧ Pf Γ (number j) 512 := by
  have r : depth (rename (two i j) child) ≤ 2000 := by rw [depth_rename,childDepth]; decide
  obtain ⟨l,t,_,s⟩ := MP.parts a r
  exact ⟨l,pad (MP.parts t s).1 (by decide)⟩

private theorem Context.fromTriple (C : Context Γ U T L σ) (nj : Pf Γ (number j) 512)
    (t : Pf Γ (tripleF T j σ x) 0) :
    Pf Γ (.mem x U) (2^229+49) ∧ Pf Γ (original.satF U σ j x) (2^229+25) := by
  have v := equation C.base C.ground C.table C.terms C.live nj x
  have l := decode C.base C.ground C.terms C.live nj x
  have s := originalViewDepth U σ j x
  have w : price (iffF (tripleF T j σ x) (originalView U σ j x)) ≤ Strong.K :=
    fit (by rw [iffDepth,tripleDepth];omega)
  have r : price (iffF (tripleF T j σ x) (original.satF U σ j x)) ≤ Strong.K :=
    fit (by rw [iffDepth,tripleDepth,originalDepth];decide)
  exact ⟨(ap (v.left w) t).left (fit (s.trans (by decide))),ap (l.left r) t⟩

private theorem useChild (a : Pf Γ (rename (two i j) child) 0)
    (v : Pf Γ (.mem x U) (2^229+49))
    (t : Pf Γ (original.satF U σ j x) (2^229+25)) :
    Fits Γ (originalView U σ i x) (2^229+98) := by
  let P := andF (rename (two i.succ 0) child) (original.satF U.succ σ.succ 0 x.succ)
  have b : Fits Γ (ex P) (2^229+61) := by
    apply Fits.some j
    unfold P
    rw [Line.rename_and,Line.rename_comp,SetArithmetic.two_map,originalMap]
    exact (done a).and (done t)
  exact (done v).and (b.left _)

private def earlier (T i σ : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (total T.succ 0 σ.succ))

private theorem getTotal (h : Pf Γ (earlier T i σ) 51) (b : Pf Γ (.mem j i) 24) :
    Pf Γ (total T j σ) 54 := by
  have t := h.allE j
  rw [rename,totalMap] at t
  exact (t.mp b).enlarge (max_le (max_le le_rfl (fit (by simp only [depth,totalSize];decide))) le_rfl) le_rfl

private theorem withChild (C : Context Γ U T L σ) (ni : Pf Γ (number i) 512)
    (ih : Pf Γ (earlier T i σ) 51) (a : Pf Γ (rename (two i j) child) 0) :
    Pf Γ (total T i σ) (2^229+160) := by
  obtain ⟨lt,nj⟩ := childFacts a
  have out := getTotal ih lt
  let W := tripleF T.succ j.succ σ.succ 0
  let Θ := W :: Γ.map (rename Fin.succ)
  have w := Strong.bind Γ W
  have h : Pf Θ W 0 := get List.mem_cons_self
  obtain ⟨v,t⟩ := (C.map w).fromTriple (x:=0) (MP.numMap w nj) h
  have c := carry w a
  rw [Line.rename_comp,SetArithmetic.two_map] at c
  have u := Accept.use (C.accept ni) w 0 (useChild c v t)
  exact pad (out.exE (p:=W) (q:=total T i σ) u (room (by rw [depth_ex];unfold W;rw [tripleDepth];decide))
    (room (by rw [totalSize];decide))) (by decide)

private theorem recursiveCase (C : Context Γ U T L σ) (ni : Pf Γ (number i) 512)
    (ih : Pf Γ (earlier T i σ) 51) : Pf (hasChild i :: Γ) (total T i σ) (2^230) := by
  let W := rename (two i.succ 0) child
  have e := Force.comp (Force.addContext Γ (hasChild i)) (Strong.bind _ W)
  have a : Pf (hasChild i :: Γ) (hasChild i) 0 := get List.mem_cons_self
  have r : depth (hasChild i) ≤ 500 := by rw [hasChild,depth_ex,depth_rename,childDepth];decide
  have t := withChild (j:=0) (C.map e) (MP.numMap e ni) (carry e ih) (get List.mem_cons_self)
  exact pad (a.exE (p:=W) (q:=total T i σ) t (room (r.trans (by decide)))
    (room (by rw [totalSize];decide))) (by decide)

theorem step (A : Base Γ) (G : Ground Γ U)
    (table : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (ni : Pf Γ (number i) 512)
    (ih : Pf Γ (.all (.imp (.mem 0 i.succ) (total T.succ 0 σ.succ))) 51) :
    Pf Γ (total T i σ) (2^231) := by
  have C : Context Γ U T L σ := ⟨A,G,table,h,live⟩
  have r : depth (hasChild i) ≤ 500 := by rw [hasChild,depth_ex,depth_rename,childDepth];decide
  exact pad (termCases r (by rw [totalSize];decide) (recursiveCase C ni ih)
    (Accept.fallback (C.accept ni) (zero A G))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end

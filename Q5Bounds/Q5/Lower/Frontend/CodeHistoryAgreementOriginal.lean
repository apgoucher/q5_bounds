import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementRewrite
import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewriteTable

/-! # The original term reading on a live assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong
open GuardRewrite (Bi lift)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderLookup (iffF iffDepth numberDepth entryDepth histF stepF matchesF child onlyF readF)
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (decoder)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {σ : Fin 4 → Fin n} {P : HF.Formula 6}
    {g f a b c x y i j U L s D : Fin n}

open GuardRewrite.Lookup (original originalOnly)

def originalView (U s i x : Fin n) :=
  andF (.mem x U) (orF (ex (andF (rename (two i.succ 0) child)
      (original.satF U.succ s.succ 0 x.succ)))
    (andF (.imp (ex (rename (two i.succ 0) child)) .bot) (orF (originalOnly U s i x)
      (andF (empty x) (.imp (ex (originalOnly U.succ s.succ i.succ 0)) .bot)))))

theorem originalViewDepth (U s i x : Fin n) : depth (originalView U s i x) ≤ 500 := by
  have e : depth (empty x) = 2 := rfl
  simp only [originalView,depth_and,DecoderLookup.orDepth,depth_ex,depth_rename,
    DecoderLookup.childDepth,GuardRewrite.Lookup.originalOnlyDepth,
    GuardRewrite.Lookup.originalDepth,e,depth]
  decide

theorem Ground.belowNumber (a : Ground Γ U) (ni : Pf Γ (number i) 9120) :
    Pf Γ (GuardRewrite.Lookup.lower i) 10000 := by
  have s := a.map (Force.addContext Γ (number i))
  obtain ⟨_,h⟩ := s.site.testInputs
  have t := goodCut s.site.eq s.site.region h (i:=i) (get List.mem_cons_self)
  have y : Pf (number i :: Γ) (GuardRewrite.Lookup.lower i) 9112 :=
    ((t.right (of_decide_eq_true rfl)).right (of_decide_eq_true rfl)).right
      (of_decide_eq_true rfl)
  exact (ni.cut y).enlarge (of_decide_eq_true rfl) (by decide)

theorem Ground.compatibleReading (a : Ground Γ U)
    (table : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (live : Pf Γ (.mem s U) 512) (ni : Pf Γ (number i) 9120) (x : Fin n) :
    Bi Γ (readF L U s i x) (original.satF U s i x) K 10304 :=
  GuardRewrite.Lookup.fromTable (pad table (by decide)) (pad live (by decide))
    (pad ni (by decide)) (a.belowNumber ni) (by decide) x

open private HistoryAgreement.memChild from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementSyntax

theorem Ground.compatibleStep (a : Ground Γ U)
    (table : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (live : Pf Γ (.mem s U) 512) (ni : Pf Γ (number i) 512) (x : Fin n) :
    Bi Γ (termView L U s i x) (originalView U s i x) K 11000 := by
  let C := rename (two i.succ 0) DecoderLookup.child
  have e := Strong.bind Γ C
  have y : Pf (C :: lift Γ) C 0 := get List.mem_cons_self
  have b := (a.map e).childNumber (i:=i.succ) (b:=0) (carry e ni)
    (HistoryAgreement.memChild y)
  have t := carry e table
  rw [GuardRewrite.Lookup.table,rename,rename,rename,GuardRewrite.Lookup.renStack] at t
  have z := (a.map e).compatibleReading (L:=L.succ) (s:=s.succ) t (carry e live) b x.succ
  have l := GuardRewrite.Lookup.atIndex
    (GuardRewrite.Lookup.live table live (by decide)) ni (by decide)
  have base := (GuardRewrite.Lookup.only l (by decide) x).or
    ((Bi.refl (empty x)).and (GuardRewrite.Lookup.noResult l (by decide)))
  have rest := (Bi.refl (GuardRewrite.neg (ex C))).and base
  exact ((Bi.refl (.mem x U)).and (z.guardAnd.ex.or rest)).pad (by decide)

/-- Both sides are now free of the lookup table and the temporary graph. -/
theorem Ground.originalEquation (a : Ground Γ U)
    (table : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (live : Pf Γ (.mem s U) 512) (ni : Pf Γ (number i) 512) (x : Fin n) :
    Pf Γ (iffF (original.satF U s i x) (originalView U s i x)) 150049 := by
  have left := a.compatibleReading table live (pad ni (by decide)) x
  have right := a.compatibleStep table live ni x
  have convertBoth := left.iff right
  have h := a.termEquation ni L s x
  have k : price (.imp (iffF (readF L U s i x) (termView L U s i x))
      (iffF (original.satF U s i x) (originalView U s i x))) ≤ K := by
    have t := termViewDepth L U s i x
    have z := originalViewDepth U s i x
    simp only [price,depth,iffDepth,DecoderLookup.readDepth,GuardRewrite.Lookup.originalDepth,K]
    omega
  exact convertBoth.use h k

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end

import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTableMap

/-! # Reading the original term equation at a live row of the decoder book

The assignment and index guards are discharged only once. The auxiliary
lookup table is used to unfold one recursive step, and does not occur in
either side of the resulting equation.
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

theorem decode (_A : Base Γ) (_G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem s U) 8192) (ni : Pf Γ (number i) 512) (x : Fin n) :
    Pf Γ (iffF (tripleF T i s x) (original.satF U s i x)) (2^229) :=
  pad (extracted h live ni x) (by decide)

theorem equation (_A : Base Γ) (G : Ground Γ U)
    (table : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem s U) 8192) (ni : Pf Γ (number i) 512) (x : Fin n) :
    Pf Γ (iffF (tripleF T i s x) (originalView U s i x)) (2^229) := by
  let a := HF.Formula.mem s U
  have e := Force.addContext Γ a
  have t := (G.map e).originalEquation (extra a table) (s:=s) (get List.mem_cons_self)
    (extra a ni) x
  have c : price (iffF (original.satF U s i x) (originalView U s i x)) ≤ K := by
    apply fit
    rw [iffDepth,originalDepth]
    have q := originalViewDepth U s i x
    omega
  have b := Bi.ofProofs (t.left c) (t.right c)
  have y := (Bi.refl (tripleF T i s x)).iff b
  have w : price (.imp (iffF (tripleF T i s x) (original.satF U s i x))
      (iffF (tripleF T i s x) (originalView U s i x))) ≤ K := by
    apply fit
    simp only [depth,iffDepth,tripleDepth,originalDepth]
    have q := originalViewDepth U s i x
    omega
  exact pad ((y.use (extra a (extracted h live ni x)) w).inlineProof live) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end

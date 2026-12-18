import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflStep
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermStep

/-! # The parent application returns the very value of its child

The recursive test for a coded application is satisfied by the specified
child. This is the converse of the projection used by substitution.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra carry fit room bind)
open GuardRewrite.Lookup (original originalDepth tripleDepth)
open DecoderLookup (iffF iffDepth child childDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth)
open MP.Witness.Reach (Base)
open private Line.rename_and Line.rename_comp Line.rename_ex Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private appRows childSyntax lessChild from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialApp
open private useChild from Q5Bounds.Q5.Lower.Frontend.CodeRowTermStep
open Probe.Logic.Special.Alignment (Application)
open Trail (Fits done)
variable {n d : Nat} {Γ : List (HF.Formula n)} {U T x a b σ L : Fin n}

private theorem explicitChild (A : Base Γ) (c : Application Γ a b) :
    Pf Γ (rename (two a b) child) (2^227) := by
  obtain ⟨r,z,na,nb,nr,tag,zero,eq⟩ := c
  have vars : Fits Γ (appRows a b) 72 := by
    apply Fits.some z
    rw [Line.rename_ex]
    apply Fits.some r
    rw [Line.rename_comp,Line.rename_and,Line.rename_and,Line.rename_pair]
    simp only [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done zero).and ((done eq).and (done tag))
  rw [childSyntax]
  have out := (done (lessChild A na nr tag zero eq)).and ((done nb).and vars)
  exact pad (out (by rw [←childSyntax,depth_rename,childDepth];decide)) (by decide)

private theorem fromChildAt (A : Base Γ) (G : Ground Γ U)
    (tb : Pf Γ (GuardRewrite.Lookup.table L U) 512)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (ch : Pf Γ (rename (two a b) child) 0)
    (row : Pf Γ (tripleF T b σ x) 0) : Pf Γ (tripleF T a σ x) (2^230) := by
  have v := equation A G tb h live nb x
  have l := decode A G h live nb x
  have s := originalViewDepth U σ b x
  have w : price (iffF (tripleF T b σ x) (originalView U σ b x)) ≤ Strong.K :=
    fit (by rw [iffDepth,tripleDepth];omega)
  have r : price (iffF (tripleF T b σ x) (original.satF U σ b x)) ≤ Strong.K :=
    fit (by rw [iffDepth,tripleDepth,originalDepth];decide)
  have y := useChild ch ((ap (v.left w) row).left (fit (s.trans (by decide)))) (ap (l.left r) row)
  have p := equation A G tb h live na x
  have u := originalViewDepth U σ a x
  exact pad (ap (p.right (fit (by simp only [depth_and,depth,tripleDepth];omega))) (y (u.trans (by decide)))) (by decide)

theorem parentTriple (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (c : Application Γ a b) (row : Pf Γ (tripleF T b σ x) 0) :
    Pf Γ (tripleF T a σ x) (2^232) := by
  have w : LookupRules := ⟨fun g a h => readLookup g a h,
    fun g a b u v h => writeLookup g a b u v h⟩
  refine pad (withLookup (d:=2^231) w G (by rw [tripleDepth];decide) ?_) (by decide)
  intro m Δ f e L tb
  have h' := carry e h
  rw [Line.rename_comp,SetArithmetic.two_map] at h'
  rw [tripleMap]
  have y := carry e row
  rw [tripleMap] at y
  let P := rename (two (f a) (f b)) child
  have B := A.map e
  have k := Force.addContext Δ P
  have z := explicitChild B (c.map e)
  obtain ⟨_,_,na,nb,_⟩ := c.map e
  have step := fromChildAt (a:=f a) (b:=f b) (B.map k) ((G.map e).map k)
    (extra _ tb) (extra _ h') (extra _ (carry e live)) (extra _ na) (extra _ nb)
    (get List.mem_cons_self) (extra _ y)
  exact pad (step.inlineProof z) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end

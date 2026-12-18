import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryRead
import Q5Bounds.Q5.Lower.Frontend.CodeLogicRowAtom

/-! # Membership and equality consult the atomic diagram

At either tag, the atomic guard holds. The value clause reduces to
the row stored at the original formula and assignment addresses.
The witness below the tag is the whole payload, even for equality.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MP.Witness.Reach (Base)
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry fit)
open HistoryAgreement.Graph (Ground formulaView formulaViewDepth)
open MP (sat satDepth satMap Move)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t σ z : Fin n}

open private Rejection.skip Rejection.select Rejection.guarded
  from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderAll
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open DecoderArithmetic (Build done)
open Propositional (law)

theorem valueTag (hk : k ≤ 28) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t x a) 0) : Pf Γ (tagF k a) 2200 := by
  have nx : Pf Γ (number x) 2048 := by
    let p := pairF t x a
    have r := MP.Strict.rightGuard (x:=t) (y:=x) (z:=a)
      (AddSeed.get (Γ:=p :: Γ) List.mem_cons_self)
    exact (r.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof outer
  have w : Build Γ (tagF k a) K (2048+24+12) := by
    apply Build.one x
    simp only [Line.rename_and,Line.rename_number,tagged,Line.rename_ex,Line.rename_num,Line.rename_pair]
    exact (done nx).and (done (taggedAt hk tag outer))
  exact pad (w (fit (by
    rw [tagF,depth_ex,depth_and,DecoderLookup.numberDepth]
    have := MP.Tag.tagSize hk a.succ 0
    omega))) (by decide)

private theorem activeTag (hk : k = 2 ∨ k = 3) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (orF (tagF 2 a) (tagF 3 a)) 2216 := by
  have w := valueTag (by omega) tag outer
  have h : depth (orF (tagF 2 a) (tagF 3 a)) ≤ 500 := by
    simp only [DecoderLookup.orDepth,tagF,depth_ex,depth_and,DecoderLookup.numberDepth,
      tagged,MP.Tag.size]
    have lo (k : Nat) : depth (numeralF (0 : Fin (n+2)) k) = depth (numeralF (0 : Fin 1) k) := by
      have v := depth_rename (fun _ => (0 : Fin (n+2))) (numeralF (0 : Fin 1) k)
      rw [Line.rename_num] at v
      exact v
    rw [lo 2,lo 3]
    decide +kernel
  rcases hk with rfl|rfl
  · exact Rejection.select w h
  · exact Rejection.skip (fun _ => w) h

theorem atomInto (live : Pf Γ (.mem σ U) 8192)
    (hk : k = 2 ∨ k = 3) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t x a) 0) (row : Pf Γ (entry D a σ) 0) :
    Pf Γ (formulaView U D a σ) 10000 := by
  have w := activeTag hk tag outer
  have atom : Pf Γ (rename (two D a) decoder.atomic) 2248 := by
    have h : depth (rename (two D a) decoder.atomic) ≤ 500 := by
      rw [depth_rename]; decide +kernel
    simp only [decoder,Line.rename_or,tagF,Line.rename_ex,Line.rename_and,Line.rename_number,
      tagged,Line.rename_num,Line.rename_pair] at h ⊢
    exact Rejection.skip (Rejection.skip (fun _ => w)) h
  have val : Pf Γ (rename (Decoder.four U D a σ) decoder.value) 2256 := by
    have h : depth (rename (Decoder.four U D a σ) decoder.value) ≤ 500 := by
      rw [depth_rename]; decide +kernel
    simp only [decoder,Line.rename_or,tagF,Line.rename_ex,Line.rename_and,Line.rename_number,
      tagged,Line.rename_num,Line.rename_pair,Order.renameEntry] at h ⊢
    refine Rejection.skip ?_ h
    intro hi
    exact w.andI row (fit (hi.trans (by decide)))
  have both := atom.andI val (fit (by rw [depth_and,depth_rename,depth_rename]; decide +kernel))
  refine pad (Rejection.guarded (d:=2296) live ?_ (formulaViewDepth U D a σ)) (by decide)
  exact Rejection.select both

private theorem rowMove (L : Label Γ U a k) (ne : 1 ≠ k) :
    Move Γ (orF (tagF 1 a) (andF (orF (tagF 2 a) (tagF 3 a)) (entry D a σ)))
      (entry D a σ) (2^225) := by
  intro h w
  let F := orF (tagF 1 a) (andF (orF (tagF 2 a) (tagF 3 a)) (entry D a σ))
  have v : Pf (F :: Γ) F 0 := get List.mem_cons_self
  rw [DecoderLookup.orDepth] at h
  have no := L.single 1 (by decide) ne (by omega) (of_decide_eq_true rfl)
  have p := ap v (extra F no)
  exact pad (Recognize.close (by rw [DecoderLookup.orDepth]; omega) w
    (p.right (fit (by omega)))) (by decide)

private theorem atomMove (L : Label Γ U a k) (ne : 1 ≠ k) :
    Move Γ (andF (rename (two D a) decoder.atomic)
      (rename (Decoder.four U D a σ) decoder.value)) (entry D a σ) (2^225+5000) := by
  intro h w
  let P := andF (rename (two D a) decoder.atomic) (rename (Decoder.four U D a σ) decoder.value)
  obtain ⟨_,v,_,size⟩ := MP.parts (get (Γ:=P :: Γ) (d:=0) List.mem_cons_self) h
  simp only [decoder,Line.rename_or,Line.rename_and,tagF,Line.rename_ex,
    Line.rename_number,tagged,Line.rename_num,Line.rename_pair,Order.renameEntry] at v size
  exact pad (Recognize.close h w (ap (extra P (rowMove L ne size w)) v)) (by decide)

theorem atomShort (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (hk : k = 2 ∨ k = 3) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) (entry D a σ)) (2^232+2048) := by
  have L := Label.ofPair (baseContext A G) (pad tag (by decide)) (pad outer (by decide)) (by omega)
  refine lawOfViewShort G na (by rw [DecoderLookup.entryDepth]; decide) ?_ ?_
  · refine nonbinary (e:=2^225+12+54) L (by omega) (atomMove L (by omega)) ?_ (by decide)
    unfold notCase
    exact Move.eliminate (L.fresh.oneCase 4 (by decide) (by omega))
  · let R := entry D a σ
    exact pad (atomInto (extra R live) hk (extra R tag) (extra R outer)
      (get List.mem_cons_self)) (by decide)

theorem atom (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (hk : k = 2 ∨ k = 3) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) (entry D a σ)) (2^233) :=
  pad (atomShort A G live na hk tag outer) (by decide)

variable {r : Fin n}

theorem eqBinary (tag : Pf Γ (numeralF t 3) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x y r) 0) : Pf Γ (MP.Tag.binary 3 a x y) 72 := by
  have b : Build Γ (MP.Tag.binary 3 a x y) K 72 := by
    apply Build.one (d:=60) r
    rw [Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,
      Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done inner).and (done (taggedAt (by decide) tag outer))
  have sm := MP.Tag.tagSize (k:=3) (by decide) a.succ 0
  exact b (fit (by rw [MP.Tag.binary,depth_ex,depth_and,MP.Tag.size]; omega))

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms

theorem eqTest (s : Fin 6 → Fin n) (σ v : Fin n)
    (tag : Pf Γ (numeralF t 3) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x x r) 0) : Pf Γ (Quantified.eqTest s a σ x v) 72 := by
  simp only [Quantified.eqTest,Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt,
    Line.rename_ex,Line.rename_and,Line.rename_pair,tagged,Line.rename_num]
  exact eqBinary tag outer inner

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end

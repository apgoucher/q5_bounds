import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderNine
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderWitness
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagInjective

/-! # Introducing negation and the true constant in a verifier row

For negation the strictly positive tag gives the strict child bound.
The true constant has tag one, tested both by the atomic guard and
by the value test. It has no strict-child premise.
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

open private Rejection.smallerTagged from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderNine
open private Rejection.guarded Rejection.skip Rejection.select
  from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderAll
open DecoderArithmetic (Build done)

theorem baseContext (A : Base Γ) (G : Ground Γ U) : MP.Context Γ U :=
  ⟨A.facts,A.closed _ (.tail _ List.mem_cons_self),pad G.site.region (by decide),
    fun p hp => A.closed p (.tail _ hp)⟩

theorem belowTagged (A : Base Γ) (j : Nat) (hj : j+1 ≤ 30)
    (nx : Pf Γ (number x) 512) (tag : Pf Γ (numeralF t (j+1)) 0)
    (outer : Pf Γ (pairF t x a) 0) : Pf Γ (.mem x a) (2^228) := by
  let N := number x
  let T := numeralF t (j+1)
  let R := pairF t x a
  let i := Force.comp (Force.addContext Γ N) (Force.comp (Force.addContext (N :: Γ) T)
    (Force.addContext (T :: N :: Γ) R))
  have h := Rejection.smallerTagged (t:=t) (a:=a) (y:=x) hj (A.map i)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have u := h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (((u.inlineProof (extra T (extra N outer))).inlineProof (extra N tag)).inlineProof nx)
    (by decide)

theorem taggedAt (hk : k ≤ 28) (tag : Pf Γ (numeralF t k) 0)
    (outer : Pf Γ (pairF t x a) 0) : Pf Γ (tagged k a x) 36 := by
  have p : Build Γ (tagged k a x) K 36 := by
    apply Build.one (d:=24) t
    rw [Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done tag).and (done outer)
  exact p (fit ((MP.Tag.tagSize hk a x).trans (by decide)))

def notCase (U D a σ : Fin n) :=
  ex (andF (andF (.mem 0 a.succ) (rename (three D.succ a.succ 0) decoder.neg))
    ((sat U.succ D.succ 0 σ.succ).imp .bot))

theorem negInto (A : Base Γ) (live : Pf Γ (.mem σ U) 8192)
    (nx : Pf Γ (number x) 512) (tag : Pf Γ (numeralF t 4) 0)
    (outer : Pf Γ (pairF t x a) 0) (body : Pf Γ ((sat U D x σ).imp .bot) 0) :
    Pf Γ (formulaView U D a σ) (2^229) := by
  have b := belowTagged A 3 (by decide) nx tag outer
  have h : Pf Γ (rename (three D a x) decoder.neg) 36 := by
    change Pf Γ (rename (three D a x) (unaryF 4)) 36
    rw [MP.Tag.unaryEq]
    exact taggedAt (by decide) tag outer
  have w : Build Γ (notCase U D a σ) K (max (max (2^228) 36+24) 0+24+12) := by
    unfold notCase
    apply Build.one x
    rw [Line.rename_and,Line.rename_and,rename,Line.rename_comp,SetArithmetic.three_map,
      rename,satMap,rename]
    exact ((done b).and (done h)).and (done body)
  have r : depth (notCase U D a σ) ≤ 500 := by
    simp only [notCase,depth_ex,depth_and,depth_rename,depth,satDepth]
    decide +kernel
  have u : Pf Γ (notCase U D a σ) (2^228+72) := pad (w (fit (r.trans (by decide)))) (by decide)
  refine pad (Rejection.guarded (d:=2^228+72+16+16) live ?_ (formulaViewDepth U D a σ))
    (by decide)
  exact Rejection.skip (Rejection.select u)

theorem trueInto (live : Pf Γ (.mem σ U) 8192)
    (nx : Pf Γ (number x) 512) (tag : Pf Γ (numeralF t 1) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (formulaView U D a σ) 10000 := by
  have w : Build Γ (tagF 1 a) K 548 := by
    apply Build.one x
    simp only [Line.rename_and,Line.rename_number,tagged,Line.rename_ex,Line.rename_num,Line.rename_pair]
    exact (done nx).and (done (taggedAt (by decide) tag outer))
  have r : Pf Γ (tagF 1 a) 548 := w (fit (by
    rw [tagF,depth_ex,depth_and,DecoderLookup.numberDepth]
    have := MP.Tag.tagSize (k:=1) (by decide) a.succ 0
    omega))
  have atom : Pf Γ (rename (two D a) decoder.atomic) 580 := by
    change Pf Γ (rename (two D a) (orF (tagF 0 1) (orF (tagF 1 1)
      (orF (tagF 2 1) (tagF 3 1))))) _
    have h : depth (rename (two D a) (orF (tagF 0 1) (orF (tagF 1 1)
      (orF (tagF 2 1) (tagF 3 1))))) ≤ 500 := by rw [depth_rename]; decide +kernel
    simp only [Line.rename_or,tagF,Line.rename_ex,Line.rename_and,Line.rename_number,
      tagged,Line.rename_num,Line.rename_pair] at h ⊢
    exact Rejection.skip (Rejection.select r) h
  have val : Pf Γ (rename (Decoder.four U D a σ) decoder.value) 564 := by
    have h : depth (rename (Decoder.four U D a σ) decoder.value) ≤ 500 := by
      rw [depth_rename]; decide +kernel
    simp only [decoder,Line.rename_or,tagF,Line.rename_ex,Line.rename_and,Line.rename_number,
      tagged,Line.rename_num,Line.rename_pair] at h ⊢
    exact Rejection.select r h
  have both := atom.andI val (fit (by rw [depth_and,depth_rename,depth_rename]; decide +kernel))
  refine pad (Rejection.guarded (d:=620) live ?_ (formulaViewDepth U D a σ)) (by decide)
  exact Rejection.select both

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end

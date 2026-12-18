import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReport
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportReverse

/-! # Reconciling the two reads of a proof line

The row shape reads the header H. The header decoder independently
reads a pair J(i,A). Compare their parent nodes to recover J(i,A)=H.
This is the index and formula needed by the first positive comparison
of the badMP test. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Mismatch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed (Pf get pad)
open DecoderArithmetic (Build done)
open DecoderArithmetic.Values (carry num)
open Reach (Base)
open Reach.Pure (openTwo pairProject pairChange)
open private Line.rename_ex Line.rename_and Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m : Nat} {Γ : List (HF.Formula n)}
  {h a t i u v z j b w : Fin n}

def index (h a : Fin n) := ex (andF (number 0) (pairF 0 a.succ h.succ))

theorem indexMap (f : Fin n → Fin m) (h a : Fin n) :
    rename f (index h a) = index (f h) (f a) := by
  rw [index,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_pair]
  rfl

theorem short (h a : Fin n) : depth (index h a) ≤ 2000 := by
  rw [index,depth_ex,depth_and,Tag.size,DecoderLookup.numberDepth]
  decide

private theorem recover (B : Base Γ) (n₁ : Pf Γ (number i) 24)
    (shape : Pf Γ (pairF h w t) 6000) (eq : Pf Γ (.eq z t) 24)
    (header : Pf Γ (pairF j b z) 48)
    (left : Pf Γ (.eq u i) 24) (right : Pf Γ (.eq v a) 48) (core : Pf Γ (pairF u v j) 48) :
    Pf Γ (index h a) (2^225) := by
  let p := pairF h w t
  have k := Force.addContext Γ p
  have e := pairProject (i:=h) (j:=w) (w:=t) (B.map k)
    (AddSeed.extra p eq) (AddSeed.extra p header) (get List.mem_cons_self) j h (.inl ⟨rfl,rfl⟩)
  have g := pairChange B (pad left (by decide)) (pad right (by decide)) (e.inlineProof shape) core
  refine pad (Deriv.exI (d:=max 24 (6000 + (24 + 2 ^ 224 + 10000) + 5000)+24) (p:=andF (number 0) (pairF 0 a.succ h.succ)) i ?_
    (DecoderArithmetic.Values.fit ((short h a).trans (by decide)))) (by decide)
  rw [Line.rename_and,Line.rename_number,Line.rename_pair]
  exact n₁.andI g (by rw [price,depth_and,DecoderLookup.numberDepth,Tag.size];decide)

private theorem fromHeader {Γ : List (HF.Formula 20)} (A : Base Γ)
    (shape : Pf Γ (pairF 9 0 14) 6000) (hd : Pf Γ (pairAt head 14 13) 0) :
    Pf Γ (index 9 13) (2^226) := by
  let p : HF.Formula 27 := andF (.eq 1 6) (andF (.eq 0 20) (pairF 1 0 3))
  let q : HF.Formula 25 := andF (ex (ex p)) (andF (.eq 0 3) (pairF 1 0 2))
  let l : HF.Formula 23 := andF (.eq 0 17) (ex (ex q))
  let r : HF.Formula 22 := andF (number 0) (ex l)
  change Pf Γ (ex (andF (number 0) (ex r))) 0 at hd
  refine pad (Rejection.Probe.read (T:=index 9 13) (e:=2^225+600) hd (by decide +kernel) (short ..) ?_) (by decide)
  intro Δ f ni d
  rw [indexMap]
  refine pad (Rejection.Probe.read (T:=index 10 14) (e:=2^225+500) d (by decide +kernel) (short ..) ?_) (by decide)
  intro Θ g _ h
  rw [indexMap]
  refine pad (Rejection.Probe.read (T:=index 11 15) (e:=2^225+400) h (by decide +kernel) (short ..) ?_) (by decide)
  intro Ψ k e h
  rw [indexMap]
  refine pad (openTwo (T:=index 12 16) (e:=2^225+200) h (by decide +kernel) (short ..) ?_) (by decide)
  intro Φ a inn _ y
  rw [indexMap]
  refine pad (openTwo (T:=index 14 18) (e:=2^225) inn (by decide +kernel) (short ..) ?_) (by decide)
  intro Ω b eqi eqa t
  have m := Force.comp a b
  have v := Force.comp g (Force.comp k m)
  have u := Force.comp f v
  have S := carry u shape
  have R := carry b y
  rw [Line.rename_pair] at S R
  rw [indexMap]
  exact recover (i:=6) (w:=7) (t:=21) (z:=4) (j:=3) (b:=2) (u:=1) (v:=0)
    (A.map u) (num v ni) S (carry m e) R eqi eqa t

theorem header : Pf base (index 6 10) (2^227) := by
  have A : Base base := ⟨arithmetic.1,fun _ hu => closedIn hu⟩
  have l : Pf base (Recognize.shape 11 6 5 4) 0 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))
  have h : Pf base (pairAt head 11 10) 0 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))))))
  let p : HF.Formula 22 := andF (.eq 1 10) (andF (.eq 0 9) (pairF 1 0 2))
  let q : HF.Formula 20 := andF (.eq 1 9) (andF (ex (ex p)) (pairF 1 0 2))
  change Pf base (ex (andF (.eq 0 12) (ex (ex q)))) 0 at l
  refine pad (Rejection.Probe.read (T:=index 6 10) (e:=2^226+200) l (by decide +kernel) (short ..) ?_) (by decide)
  intro Δ f eq w
  rw [indexMap]
  refine pad (openTwo (T:=index 7 11) (e:=2^226) w (by decide +kernel) (short ..) ?_) (by decide)
  intro Ω i le _ t
  have k := Force.comp f i
  have H := carry k h
  rw [Children.renamePairAt] at H
  have B := A.map k
  have S := pairChange (x:=1) (y:=0) (z:=2) (i:=9) (j:=0) (w:=14) B le
    (pad (B.facts.data.basis.env.refl 0) (by decide)) (carry i eq) t
  rw [indexMap]
  exact fromHeader B (pad S (by decide)) H

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Mismatch
end

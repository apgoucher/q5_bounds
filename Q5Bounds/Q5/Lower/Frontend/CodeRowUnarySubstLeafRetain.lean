import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafGraph
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftExtend

/-! # Weakening the graph of a vector lookup by one entry

At index zero the certificate is independent of the graph. At a successor,
retain the predecessor entry with exactly the same tail and index.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap extra)
open GraphKit (depth depth_and depth_ex depth_rename)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T N v i a b c p w t s x y z g : Fin n} {f : Fin 17 → Fin n}

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open Source.Forcing.Decoder (four)
variable {Q : HF.Formula n} {r : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open Lookup (envMap insertMap retain newest extendGraph)

theorem binaryIntro (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0) :
    Pf Γ (MP.Tag.binary 1 c a b) 72 := by
  have sz : depth (MP.Tag.binary 1 c a b) ≤ 2^245 := by
    have v := taggedSize (j:=1) (by decide) c.succ 0
    rw [MP.Tag.binary,depth_ex,depth_and,MP.Tag.size]
    omega
  refine pad (Fits.some (d:=24) p ?_ sz) (by decide)
  rw [Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair]
  exact (done pr).and (done tag)

theorem whyIntro (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (code : Pf Γ (MP.Tag.binary 1 c a b) 72) (h : Pf Γ (path g y i a b) d) :
    Pf Γ (whyF g c i y) (max d 512+128) := by
  let R := andF (number (1 : Fin (n+2))) (andF (number 0)
     (andF (MP.Tag.binary 1 c.succ.succ 1 0) (path g.succ.succ y.succ.succ i.succ.succ 1 0)))
  have sz : depth (ex (ex R)) ≤ 167 := whySize g c i y
  change Pf Γ (ex (ex R)) _
  refine pad (Fits.some (a:=ex R) (d:=max d 512+100) a ?_ (sz.trans (by decide))) (by omega)
  rw [Line.rename_ex]
  refine Fits.pad (Fits.some (d:=max 512 (max 512 (max 72 d+24)+24)+24) b ?_) (by omega)
  unfold R
  rw [Line.rename_comp,Line.rename_and,Line.rename_number,Line.rename_and,
    Line.rename_number,Line.rename_and,pathMap,MP.Tag.binary,Line.rename_ex,Line.rename_and,
    Line.rename_pair,tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  exact (done na).and ((done nb).and ((done code).and (done h)))

theorem prevMap (f : Fin n → Fin m) :
    rename f (prev g i b) = prev (f g) (f i) (f b) := by
  simp only [prev,Line.rename_ex,Line.rename_number,Line.rename_and,Order.renameEntry]
  rfl

theorem prevIntro (nx : Pf Γ (number x) 512) (s : Pf Γ (successor x i) 0)
    (ent : Pf Γ (entry g b x) 122) : Pf Γ (prev g i b) 548 := by
  have sz : depth (prev g i b) ≤ 2^245 := by
    have su : depth (successor 0 i.succ) = 7 := rfl
    rw [prev,depth_ex,depth_and,depth_and,DecoderLookup.numberDepth,su,DecoderLookup.entryDepth]
    decide
  apply Fits.some x _ sz
  rw [Line.rename_and,Line.rename_number,Line.rename_and,Order.renameEntry]
  exact (done nx).and ((done s).and (done ent))

private theorem keepPrev (k : Pf Γ (insertAt g p v) 0) (h : Pf Γ (prev g i b) 0) :
    Pf Γ (prev v i b) 748 := by
  refine openPrev (d:=548) h (of_decide_eq_true rfl) ?_
  intro m Δ l e j nj sj old
  have kk := carry e k
  rw [insertMap] at kk
  rw [prevMap]
  exact prevIntro (pad nj (by decide)) sj (retain kk (pad old (by decide)))

private theorem keepPath (k : Pf Γ (insertAt g p v) 0) (h : Pf Γ (path g y i a b) 72) :
    Pf Γ (path v y i a b) 900 := by
  let D := path g y i a b
  have sz := (pathSize v y i a b).trans (by decide : 80 ≤ 2^245)
  refine pad ((casesAt (Γ:=D :: Γ) (P:=stop i a y) (R:=prev g i b) (Q:=path v y i a b)
    (d:=800) (get List.mem_cons_self) ((pathSize ..).trans (by decide))
    (room ((pathSize ..).trans (by decide))) ?_ ?_).inlineProof h) (by decide)
  · exact pad (Fits.left _ (done (get (d:=0) List.mem_cons_self)) sz) (by decide)
  · have u := keepPrev (i:=i) (b:=b) (extra _ (extra D k)) (get List.mem_cons_self)
    exact pad (Fits.right _ (done u) sz) (by decide)

theorem keep (k : Pf Γ (insertAt g p v) 0) (h : Pf Γ (whyF g c i y) d) :
    Pf Γ (whyF v c i y) (max d 1200 + 3) := by
  refine pad (openWhy (d:=1028) h ((whySize ..).trans (by decide)) ?_) (by omega)
  intro m Δ l e x z nx nz reader q
  have kk := carry e k
  rw [insertMap] at kk
  rw [whyMap]
  exact whyIntro (pad nx (by decide)) (pad nz (by decide)) reader (keepPath kk q)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end

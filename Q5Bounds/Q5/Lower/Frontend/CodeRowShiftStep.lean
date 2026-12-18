import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftStart
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignGraph
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUnique
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTransport
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupRow
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTag

/-! # Extending the marked assignment by one entry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {i T N a z x U L h τ : Fin n}

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open Strong (carry extra bind)
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
variable {s t g p v b y j c : Fin n} {P : HF.Formula n}

private theorem distrib {A B C D L R : HF.Formula n}
    (a : Pf Γ (iffF L (orF A B)) 9000)
    (b : Pf Γ (iffF R (orF C D)) 26)
    (old : Pf Γ (iffF A (andF C P)) 600)
    (new : Pf Γ (iffF B (andF D P)) (2^234+30000))
    (sl : depth L ≤ 30) (sr : depth R ≤ 30)
    (sa : depth A ≤ 30) (sb : depth B ≤ 30)
    (sc : depth C ≤ 30) (sd : depth D ≤ 30)
    (sp : depth P ≤ 200) :
    Pf Γ (iffF L (andF R P)) (2^234+40000) := by
  let M := andF R P
  have d₁ : depth (orF A B) ≤ 100 := by rw [DecoderLookup.orDepth]; omega
  have d₂ : depth (orF C D) ≤ 100 := by rw [DecoderLookup.orDepth]; omega
  have d₃ : depth (andF C P) ≤ 300 := by rw [depth_and]; omega
  have d₄ : depth (andF D P) ≤ 300 := by rw [depth_and]; omega
  have d₅ : depth M ≤ 300 := by unfold M; rw [depth_and]; omega
  have d₆ : depth (iffF L M) ≤ 400 := by rw [DecoderLookup.iffDepth]; omega
  have l := fit (show depth (iffF L (orF A B)) ≤ 4000 by rw [DecoderLookup.iffDepth]; omega)
  have r := fit (show depth (iffF R (orF C D)) ≤ 4000 by rw [DecoderLookup.iffDepth]; omega)
  have o := fit (show depth (iffF A (andF C P)) ≤ 4000 by rw [DecoderLookup.iffDepth]; omega)
  have u := fit (show depth (iffF B (andF D P)) ≤ 4000 by rw [DecoderLookup.iffDepth]; omega)
  let S := orF A B
  let T := orF C D
  have toR : Pf (S :: Γ) M (2^234+32024) := by
    refine casesAt (P:=A) (R:=B) (d:=2^234+32000) (get List.mem_cons_self) (by omega)
      (room (by omega)) ?_ ?_
    · have both := ap (extra A (extra S (old.left o))) (get (d:=0) List.mem_cons_self)
      have t := Fits.left D (done (both.left (fit (by omega)))) (d₂.trans (by decide))
      have k := ap (extra A (extra S (b.right r))) t
      exact pad (k.andI (both.right (fit (by omega))) (fit (d₅.trans (by decide)))) (by decide)
    · have both := ap (extra B (extra S (new.left u))) (get (d:=0) List.mem_cons_self)
      have t := Fits.right C (done (both.left (fit (by omega)))) (d₂.trans (by decide))
      have k := ap (extra B (extra S (b.right r))) t
      exact pad (k.andI (both.right (fit (by omega))) (fit (d₅.trans (by decide)))) (by decide)
  have toL : Pf (T :: M :: Γ) S (2^234+32024) := by
    have w : Pf (T :: M :: Γ) M 0 := get (.tail _ List.mem_cons_self)
    have p := w.right (fit (d₅.trans (by decide)))
    refine casesAt (P:=C) (R:=D) (d:=2^234+32000) (get List.mem_cons_self) (by omega)
      (room (d₁.trans (by decide))) ?_ ?_
    · have q : Pf (C :: T :: M :: Γ) C 0 := get List.mem_cons_self
      have k := ap (extra C (extra T (extra M (old.right o)))) (q.andI (extra C p) (fit (by omega)))
      exact pad (Fits.left B (done k) (d₁.trans (by decide))) (by decide)
    · have q : Pf (D :: T :: M :: Γ) D 0 := get List.mem_cons_self
      have k := ap (extra D (extra T (extra M (new.right u)))) (q.andI (extra D p) (fit (by omega)))
      exact pad (Fits.right A (done k) (d₁.trans (by decide))) (by decide)
  have h : Pf (L :: Γ) M (2^234+33000) := by
    have l' := ap (extra L (a.left l)) (get (d:=0) List.mem_cons_self)
    have w := (done toR).imp (show depth (S.imp M) ≤ 2^245 from
      (show depth (S.imp M) ≤ 400 by rw [depth]; unfold S; omega).trans (by decide))
    exact pad (ap (extra L w) l') (by decide)
  have k : Pf (M :: Γ) L (2^234+33000) := by
    have w : Pf (M :: Γ) M 0 := get List.mem_cons_self
    have q := ap (extra M (b.left r)) (w.left (fit (d₅.trans (by decide))))
    exact pad (ap (extra M (a.right l)) (toL.inlineProof q)) (by decide)
  exact pad ((done h).imp.and (done k).imp (d₆.trans (by decide))) (by decide)

private theorem latest (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192)
    (tag : Pf Γ (tagged 1 a N) 0)
    (val : Pf Γ (shiftValue T τ h N v) 0)
    (call : Pf Γ (tagged 1 c i) 0) (x : Fin n) :
    Pf Γ (iffF (andF (.eq c a) (.eq x v))
      (andF (.eq i N) (shiftValue T τ h i x))) (2^234+30000) := by
  let B := andF (HF.Formula.eq c a) (.eq x v)
  let D := andF (HF.Formula.eq i N) (shiftValue T τ h i x)
  have sb : depth B ≤ 20 := of_decide_eq_true rfl
  have sd : depth D ≤ 200 := by
    have := shiftTight T τ h i x
    unfold D; rw [depth_and,depth]; omega
  have fw : Pf (B :: Γ) D (2^234+20000) := by
    have w : Pf (B :: Γ) B 0 := get List.mem_cons_self
    have j := Force.addContext Γ B
    have eq := Lookup.sameTag (A.map j) (G.map j) (extra B call) (extra B tag)
      (w.left (of_decide_eq_true rfl))
    let H := HF.Formula.eq i N
    have t := transport (G.site.eq.map (Force.comp j (Force.addContext (B :: Γ) H)))
      (i:=i) (N:=N) (get List.mem_cons_self)
      (extra H (w.right (of_decide_eq_true rfl))) (extra H (extra B val))
    exact pad (eq.andI (t.inlineProof eq) (fit (sd.trans (by decide)))) (by decide)
  have bw : Pf (D :: Γ) B (2^234+20000) := by
    have w : Pf (D :: Γ) D 0 := get List.mem_cons_self
    have l := w.left (fit (sd.trans (by decide)))
    have r := w.right (fit (sd.trans (by decide)))
    have j := Force.addContext Γ D
    have p := freeCodeSame (A.map j) (extra D call) (extra D tag) (pad l (by decide))
    have k := G.site.eq.map j
    have t := transport k l (pad (Order.AtRank.refl (by decide) k v) (by decide)) (extra D val)
    let V := shiftValue T τ h i v
    let X := shiftValue T τ h i x
    have z := Force.comp j (Force.comp (Force.addContext (D :: Γ) X)
      (Force.addContext (X :: D :: Γ) V))
    have y := shiftUnique (A.map z) (G.map z) (extra V (extra X (extra D terms)))
      (extra V (extra X (extra D live))) (t:=τ) (i:=i) (x:=x) (y:=v) (h:=h)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    exact pad (p.andI ((y.inlineProof (extra X t)).inlineProof r) (of_decide_eq_true rfl))
      (by decide)
  have s : depth (iffF B D) ≤ 300 := by rw [DecoderLookup.iffDepth]; omega
  exact pad ((done fw).imp.and (done bw).imp (s.trans (by decide))) (by decide)

theorem advancePoint (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192)
    (old : Pf Γ (shiftGraph T τ h N g) 0)
    (next : Pf Γ (successor N j) 24)
    (tag : Pf Γ (tagged 1 a N) 0)
    (val : Pf Γ (shiftValue T τ h N v) 0)
    (order : Pf Γ (ordered a v p) 0)
    (added : Pf Γ (insertAt g p s) 0)
    (ni : Pf Γ (number i) 512) (call : Pf Γ (tagged 1 c i) 0) (x : Fin n) :
    Pf Γ (iffF (entry s c x) (andF (.mem i j) (shiftValue T τ h i x))) (2^234+40000) := by
  have r : Pf Γ (iffF (.mem i j) (orF (.mem i N) (.eq i N))) 26 :=
    (next.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  exact distrib (Lookup.row G.env added order c x) r (ShiftGraph.atValue old ni call x)
    (latest A G terms live tag val call x)
    ((entryDepth ..).le.trans (by decide)) (of_decide_eq_true rfl)
    ((entryDepth ..).le.trans (by decide)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    ((shiftTight ..).trans (by decide))

theorem advanceGraph (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192)
    (old : Pf Γ (shiftGraph T τ h N g) 0)
    (next : Pf Γ (successor N j) 24)
    (tag : Pf Γ (tagged 1 a N) 0)
    (val : Pf Γ (shiftValue T τ h N v) 0)
    (order : Pf Γ (ordered a v p) 0)
    (added : Pf Γ (insertAt g p s) 0) :
    Pf Γ (shiftGraph T τ h j s) (2^234+40000+16) := by
  refine graphIntro (d:=2^234+40000) ?_
  intro m Δ f e i c x ni called
  have t := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at t
  have o := carry e old
  rw [shiftGraphMap] at o
  have q := carry e val
  rw [shiftValueMap] at q
  have l := carry e order
  rw [Order.renameOrdered] at l
  exact advancePoint (A.map e) (G.map e) t (carry e live) o (j:=f j) (carry e next)
    (MP.Tag.mapTag e tag) q l (s:=f s) (carry e added) ni called x

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end

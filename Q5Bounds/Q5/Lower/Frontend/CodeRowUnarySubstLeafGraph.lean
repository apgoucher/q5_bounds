import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupRow
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged

/-! # Reading a finite certificate for substitution-vector lookup

The graph certifies every pair (vector, index) it contains against one
common output y. The entry in the successor clause therefore gives a
lookup in the tail with the very same graph and output.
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

open Prepared (shiftSlots telescope)

def history (g y : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.all (.imp (number 0) (.imp (entry g.succ.succ 1 0)
    (whyF g.succ.succ 1 0 y.succ.succ)))))

def stop (i a y : Fin n) := andF (empty i) (.eq a y)
def prev (g i b : Fin n) := ex (andF (number 0)
  (andF (successor 0 i.succ) (entry g.succ b.succ 0)))
def path (g y i a b : Fin n) := orF (stop i a y) (prev g i b)

theorem historyMap (f : Fin n → Fin m) :
    rename f (history g y) = history (f g) (f y) := by
  simp only [history,rename,Line.rename_number,Order.renameEntry,whyMap]
  rfl

theorem pathMap (f : Fin n → Fin m) :
    rename f (path g y i a b) = path (f g) (f y) (f i) (f a) (f b) := by
  simp only [path,prev,stop,Line.rename_or,Line.rename_ex,Line.rename_number,
    Line.rename_and,Order.renameEntry,rename]
  rfl

theorem historySize (g y : Fin n) : depth (history g y) ≤ 174 := by
  have := whySize g.succ.succ 1 0 y.succ.succ
  simp only [history,depth,DecoderLookup.entryDepth,DecoderLookup.numberDepth]
  omega

theorem pathSize (g y i a b : Fin n) : depth (path g y i a b) ≤ 80 := by
  simp only [path,prev,stop,depth_and,depth_ex,DecoderLookup.entryDepth,
    DecoderLookup.numberDepth,DecoderLookup.orDepth,depth]
  exact of_decide_eq_true rfl

theorem getWrite (h : Pf Γ (history g y) d) (w : Pf Γ (entry g c i) e) :
    Pf Γ (getF c i y) (max e d+36) := by
  change Pf Γ (ex (andF (entry 0 c.succ i.succ) (history 0 y.succ))) _
  have sz : depth (ex (andF (entry 0 c.succ i.succ) (history 0 y.succ))) ≤ 178 := getSize c i y
  apply Fits.some g _ (sz.trans (by decide))
  rw [Line.rename_and,Order.renameEntry,historyMap]
  exact (done w).and (done h)

theorem getOpen (h : Pf Γ (getF c i y) e) (sm : depth Q ≤ 2000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ g, Pf Δ (history g (f y)) 0 → Pf Δ (entry g (f c) (f i)) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (e+d+100) := by
  exact Alignment.takeBoth (q:=history 0 y.succ) (p:=entry 0 c.succ i.succ) h
    ((getSize c i y).trans (by decide)) sm (fun e u v => body e 0 v u)

theorem whyAt (h : Pf Γ (history g y) d)
    (nc : Pf Γ (number c) 512) (ni : Pf Γ (number i) 512)
    (w : Pf Γ (entry g c i) e) : Pf Γ (whyF g c i y) (max (max d e) 512+10) := by
  have sz := historySize g y
  have p' := (h.allE c).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename,Line.rename_number] at p'
  have q := ap p' nc
  simp only [history,depth] at sz
  have q' := (q.allE i).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]; omega))) le_rfl
  rw [Line.rename_comp,rename,Line.rename_number,rename,Order.renameEntry,whyMap] at q'
  exact pad (ap (ap q' ni) w) (by omega)

theorem openWhy (h : Pf Γ (whyF g c i y) e) (sm : depth Q ≤ 2000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ a b, Pf Δ (number a) 24 → Pf Δ (number b) 48 →
      Pf Δ (MP.Tag.binary 1 (f c) a b) 72 → Pf Δ (path (f g) (f y) (f i) a b) 72 →
      Pf Δ (rename f Q) d) : Pf Γ Q (max e (d+96)+3) := by
  let u := shiftSlots n 2
  let Z := andF (number 1) (andF (number 0)
    (andF (MP.Tag.binary 1 (u c) 1 0) (path (u g) (u y) (u i) 1 0)))
  let Θ := Z :: Γ.map (rename u)
  have r : Force.extend u Γ Θ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have v : Pf Θ Z 0 := get List.mem_cons_self
  have k : Pf Γ (telescope n 2 Z) e := h
  have sz : depth (telescope n 2 Z) ≤ 167 := whySize g c i y
  have sd : depth Z ≤ 2000 := by rw [Prepared.telescopeDepth] at sz; omega
  have z₀ := MP.parts v sd
  have z₁ := MP.parts z₀.2.1 z₀.2.2.2
  have z₂ := MP.parts z₁.2.1 z₁.2.2.2
  exact Prepared.openBlock k (body r 1 0 z₀.1 z₁.1 z₂.1 z₂.2.1)
    (room (sz.trans (by decide))) (room (sm.trans (by decide)))

theorem openPrev (h : Pf Γ (prev g i b) 0) (sm : depth Q ≤ 2000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ j, Pf Δ (number j) 0 → Pf Δ (successor j (f i)) 0 →
      Pf Δ (entry (f g) (f b) j) 0 → Pf Δ (rename f Q) d) : Pf Γ Q (d+200) := by
  refine pad (Alignment.takeBoth (d:=d+60) h (of_decide_eq_true rfl) sm ?_) (by omega)
  intro Δ w n₀ q
  let L := successor 0 i.succ
  let R := entry g.succ b.succ 0
  have b := body (Force.comp w (Force.comp (Force.addContext Δ L)
    (Force.addContext (L :: Δ) R))) 0 (extra _ (extra _ n₀))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have r : price (andF L R) ≤ Strong.K := of_decide_eq_true rfl
  exact pad ((b.inlineProof (extra L (q.right r))).inlineProof (q.left r)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end

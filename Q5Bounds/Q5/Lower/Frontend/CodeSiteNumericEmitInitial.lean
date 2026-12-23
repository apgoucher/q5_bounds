import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitPush
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableSample
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPartialBase

/-! # Starting a tracked assignment and opening the common equality binder

The two zeroes may have been obtained independently. At the fresh binder
we use the particular empty predecessor supplied by the numeral one.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
open private withTrackAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTracked

private theorem initialSum (B : Base Γ) (ni : Pf Γ (number i) 3224)
    (zero : Pf Γ (numeralF z 0) 0) : Pf Γ (plus i z i) 7322 := by
  rw [numeralF] at zero
  let j := Force.addContext Γ (number i)
  have s := DecoderArithmetic.Unpair.sumZero (x:=i) (i:=z) (B.map j).facts.data.basis.env
    (AddSeed.get List.mem_cons_self) (extra (number i) zero).arithmetic
  exact (s.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof ni

private theorem initialEntry (B : Tag.Supplied Γ G s Λ)
    (zero : Pf Γ (numeralF w 0) 0) (zero' : Pf Γ (numeralF z 0) 0)
    (li : Pf Γ (.mem i (s 2)) 0)
    (row : Pf Γ (assignRow (combined Rest.rest) (s 4) σ w W i v x y j) 0) :
    Pf Γ (trackEntry (s 2) (s 4) σ σ i w z) 9000 := by
  obtain ⟨_,lv,val,sum,_⟩ := sampleValue B.ground (Prefix.sizeGood.trans (by decide)) row
  have h : Pf Γ (AddAdvance.graph i w j) 3200 := sum
  have sm : depth (AddAdvance.graph i w j) ≤ 4000 := by rw [AddAdvance.graphDepth];decide
  have ni := h.left (Strong.fit sm)
  have l := initialSum B.basis ni zero
  have r := initialSum B.basis ni zero'
  have out : Fits Γ (trackEntry (s 2) (s 4) σ σ i w z) 9000 := by
    unfold trackEntry Least.someIn
    apply Fits.pad (d:=_)
    · apply Fits.some i
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done li)
      apply Fits.some i
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done li)
      apply Fits.some v
      simp only [Line.rename_and,trackAtMap,rename]
      exact (done lv).and ((done ni).and ((done ni).and ((done l).and
        ((done r).and ((done val).and (done val))))))
    · decide
  exact out ((trackEntrySize ..).trans (by decide))

theorem initialTracks (B : Tag.Supplied Γ G s Λ)
    (zero : Pf Γ (numeralF w 0) 0) (zero' : Pf Γ (numeralF z 0) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w W) 0) :
    Pf Γ (Tracks (s 2) (s 4) σ σ N w z) 10000 := by
  let L := HF.Formula.mem (0 : Fin (n+1)) (s 2).succ
  let M := HF.Formula.mem (0 : Fin (n+1)) N.succ
  let f := Force.comp (Strong.bind Γ L) (Force.addContext (L :: Γ.map (rename Fin.succ)) M)
  let Δ := M :: L :: Γ.map (rename Fin.succ)
  suffices h : Pf Δ (trackEntry (s 2).succ (s 4).succ σ.succ σ.succ 0 w.succ z.succ) 9400 by
    have k : Fits Γ (Tracks (s 2) (s 4) σ σ N w z) 9408 := (done h).imp.imp.all
    exact k.pad (by decide) ((tracksSize ..).trans (by decide))
  have t := carry f assigned
  rw [assignedMap] at t
  refine sample (i:=0) (d:=9000) (Prefix.sizeGood.trans (by decide)) t
    (get List.mem_cons_self) ((trackEntrySize ..).trans (by decide)) ?_
  intro m Θ g e v x y j row
  let l := Force.comp f e
  have li : Pf Δ L 0 := get (.tail _ List.mem_cons_self)
  rw [trackEntryMap]
  exact initialEntry (B.map l) (mapLit e (mapLit f zero)) (mapLit e (mapLit f zero')) (carry e li) row

theorem firstPush (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (zero : Pf Γ (numeralF w 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w W) 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ N w o) (2^235+20000) := by
  rw [numeralF,numeralF] at one
  refine pad (Row.Unary.Alignment.takeBoth (d:=2^235+10000) one (of_decide_eq_true rfl)
    ((tracksSize ..).trans (by decide)) ?_) (by decide)
  intro Δ e empty step
  have z : Pf Δ (numeralF 0 0) 0 := by rw [numeralF]; exact empty
  have q := carry e assigned
  have r := carry e ord
  rw [assignedMap] at q
  rw [Order.renameOrdered] at r
  have t := initialTracks (B.map e) (mapLit e zero) z q
  let P := Tracks (s 2).succ (s 4).succ σ.succ σ.succ N.succ w.succ 0
  let j := Force.comp e (Force.addContext Δ P)
  have k := pushTracks (B.map j) add (carry j live) (carry j arg) (extra P r)
    (carry j fresh) (σ:=σ.succ) (N:=N.succ) (w:=w.succ)
    (get List.mem_cons_self) (extra P step)
  rw [tracksMap]
  exact k.inlineProof t

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

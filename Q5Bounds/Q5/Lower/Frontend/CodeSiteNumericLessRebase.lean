import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessMove
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackIssue

/-! # Pushing a numerical head into the source stack while consuming one displacement -/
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
variable {w' N' σ' i' : Fin n}

private theorem shiftedEntry (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered a σ σ') 0)
    (fresh : Pf Γ (.mem σ' (s 2)) 0) (nN : Pf Γ (number N) 0)
    (sn : Pf Γ (successor N N') 0) (sw : Pf Γ (successor w w') 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ' τ N' w r) 0)
    (m : Pf Γ (.mem i N) 0) (ni : Pf Γ (number i) 0) :
    Pf Γ (trackEntry (s 2) (s 4) σ τ i w' r) (2^234) := by
  refine pad (withSuccAt (d:=2^233+20000) B.basis ni
    ((trackEntrySize ..).trans (by decide)) ?_) (by decide)
  intro Δ e ni' si
  rw [trackEntryMap]
  have l := Rebase.below (N':=N'.succ) (i:=i.succ) (i':=0) (B.map e).basis (Row.MP.numMap e nN).arithmetic
    (carry e sn).arithmetic si.arithmetic (carry e m).arithmetic
  let P := HF.Formula.mem (0 : Fin (n+1)) N'.succ
  let j := Force.addContext Δ P
  let a := Force.comp e j
  suffices out : Pf (P::Δ) (trackEntry (s 2).succ (s 4).succ σ.succ τ.succ
      i.succ w'.succ r.succ) (2^233+10000) by
    exact pad (out.inlineProof (l.enlarge (show AddSeed.K ≤ K by decide) le_rfl)) (by decide)
  have t := carry a tr
  rw [tracksMap] at t
  refine withTrackAt (i:=0) (d:=2^233+1000) t (get List.mem_cons_self)
    (pad (Least.liveNum (B.map a).ground (extra P ni')) (by decide))
    ((trackEntrySize ..).trans (by decide)) ?_
  intro l Θ g b x y v row
  let c := Force.comp a b
  have o := carry c ord
  rw [Order.renameOrdered] at o
  rw [trackEntryMap]
  exact pad (Rebase.entry (i:=g i.succ) (i':=g 0) (w:=g w.succ) (w':=g w'.succ) (B.map c) add (carry c live) o (carry c fresh)
    (Row.MP.numMap (f:=g ∘ id ∘ Fin.succ) c ni) (carry b (extra P si)) (carry c sw) row) (by decide)

theorem rebaseTracks (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered a σ σ') 0)
    (fresh : Pf Γ (.mem σ' (s 2)) 0) (nN : Pf Γ (number N) 0)
    (sn : Pf Γ (successor N N') 0) (sw : Pf Γ (successor w w') 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ' τ N' w r) 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ N w' r) (2^235) := by
  let L := HF.Formula.mem (0 : Fin (n+1)) (s 2).succ
  let M := HF.Formula.mem (0 : Fin (n+1)) N.succ
  let f := Force.comp (Strong.bind Γ L) (Force.addContext (L :: Γ.map (rename Fin.succ)) M)
  let Δ := M :: L :: Γ.map (rename Fin.succ)
  suffices h : Pf Δ (trackEntry (s 2).succ (s 4).succ σ.succ τ.succ 0 w'.succ r.succ)
      (2^234+10000) by
    have k : Fits Γ (Tracks (s 2) (s 4) σ τ N w' r) (2^234+10008) :=
      (done h).imp.imp.all
    exact k.pad (by decide) ((tracksSize ..).trans (by decide))
  have m : Pf Δ M 0 := get List.mem_cons_self
  let C := B.map f
  have ni := C.ground.childNumber (pad (Row.MP.numMap f nN) (by decide))
    (pad m (by decide))
  let P := number (0 : Fin (n+1))
  let a := Force.comp f (Force.addContext Δ P)
  have o := carry a ord
  have t := carry a tr
  rw [Order.renameOrdered] at o
  rw [tracksMap] at t
  have out := shiftedEntry (N':=N'.succ) (w:=w.succ) (w':=w'.succ) (B.map a) add (carry a live) o (carry a fresh)
    (Row.MP.numMap a nN) (carry a sn) (carry a sw) t (extra P m) (get List.mem_cons_self)
  exact pad (out.inlineProof ni) (by decide)

theorem rebaseEmission (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered a σ σ') 0)
    (fresh : Pf Γ (.mem σ' (s 2)) 0) (nN : Pf Γ (number N) 0)
    (sn : Pf Γ (successor N N') 0) (sw : Pf Γ (successor w w') 0)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w' x u) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ' N' w x u) (2^235+10000) := by
  refine pad (makeEmission (d:=2^235+9000) ?_) (by decide)
  intro m Δ f e τ r z p h lt nr nz np nh rz row tr
  have o := carry e ord
  have t := carry e child
  rw [Order.renameOrdered] at o
  rw [emissionMap] at t
  have H := rebaseTracks (B.map e) add (carry e live) o (carry e fresh)
    (Row.MP.numMap e nN) (carry e sn) (carry e sw) tr
  have j := useEmission (B.map e) t lt nr nz np nh rz row H
  exact pad (Tag.fromBi j (by rw [satDepth];decide) (by rw [valueSize];decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

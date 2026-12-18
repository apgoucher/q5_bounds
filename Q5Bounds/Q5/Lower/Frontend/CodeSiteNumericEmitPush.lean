import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitPushBase

/-! # A tracked assignment survives extending only the translated stack -/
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

open private pushValue nextSum setEntry from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitPushBase

private theorem pushAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (ord : Pf Γ (ordered a τ τ') 0)
    (live' : Pf Γ (.mem τ' (s 2)) 0)
    (tr : Pf Γ (trackAt (s 2) (s 4) σ τ i w r x y v) 24)
    (step : Pf Γ (successor r r') 0) :
    Pf Γ (trackEntry (s 2) (s 4) σ τ' i w r') (2^234) := by
  obtain ⟨nx,h,_,sz⟩ := Row.MP.parts tr ((trackAtSize ..).trans (by decide))
  obtain ⟨ny,h,_,sz⟩ := Row.MP.parts h sz
  obtain ⟨left,h,_,sz⟩ := Row.MP.parts h sz
  obtain ⟨right,h,_,sz⟩ := Row.MP.parts h sz
  obtain ⟨vs,vt,_⟩ := Row.MP.parts h sz
  let P := number y
  let Q := variableValue (s 2) (s 4) τ y v
  let u := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  suffices out : Pf (Q::P::Γ) (trackEntry (s 2) (s 4) σ τ' i w r') (2^233+1700) by
    exact pad ((out.inlineProof (extra P vt)).inlineProof ny) (by decide)
  refine pad (withSuccAt (u:=y) (d:=2^233+600) (B.map u).basis
    (get (.tail _ List.mem_cons_self)) ((trackEntrySize ..).trans (by decide)) ?_) (by decide)
  intro Δ g nt t
  let l := Force.comp u g
  let C := B.map l
  have o := carry l ord
  have a := carry l left
  have b := carry l right
  have c := carry l vs
  have h := carry g (show Pf (Q::P::Γ) Q 0 from get List.mem_cons_self)
  rw [Order.renameOrdered] at o
  rw [Line.rename_plus] at a b
  rw [valueMap] at c
  unfold Q at h
  rw [valueMap] at h
  have v := pushValue C add (carry l live) o (carry l live')
    (Row.MP.numMap g (a:=y) (get (.tail _ List.mem_cons_self))) nt t h
  have sum := nextSum (r':=r'.succ) C.basis (pad b (by decide)) (carry l step) t
  have n := Row.MP.numMap l nx
  rw [trackEntryMap]
  exact setEntry (pad (Least.liveNum C.ground n) (by decide))
    (pad (Least.liveNum C.ground nt) (by decide)) (pad n (by decide)) nt
    (pad a (by decide)) sum (pad c (by decide)) v

theorem pushTracks (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (_arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ') 0) (live' : Pf Γ (.mem τ' (s 2)) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (step : Pf Γ (successor r r') 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ' N w r') (2^235) := by
  let L := HF.Formula.mem (0 : Fin (n+1)) (s 2).succ
  let M := HF.Formula.mem (0 : Fin (n+1)) N.succ
  let f := Force.comp (Strong.bind Γ L) (Force.addContext (L :: Γ.map (rename Fin.succ)) M)
  let Δ := M :: L :: Γ.map (rename Fin.succ)
  suffices h : Pf Δ (trackEntry (s 2).succ (s 4).succ σ.succ τ'.succ 0 w.succ r'.succ)
      (2^234+9000) by
    have k : Fits Γ (Tracks (s 2) (s 4) σ τ' N w r') (2^234+9008) :=
      (done h).imp.imp.all
    exact k.pad (by decide) ((tracksSize ..).trans (by decide))
  have t := carry f tr
  rw [tracksMap] at t
  refine withTrackAt (i:=0) (d:=2^234) t (get List.mem_cons_self)
    (get (.tail _ List.mem_cons_self)) ((trackEntrySize ..).trans (by decide)) ?_
  intro m Θ g e x y v row
  let l := Force.comp f e
  have o := carry l ord
  rw [Order.renameOrdered] at o
  rw [trackEntryMap]
  exact pushAt (B.map l) add (carry l live) o (carry l live') row (carry l step)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

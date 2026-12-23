import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessShift

/-! # Retrieving the original source index from the pushed variable row -/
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

open Row.Unary.Alignment (withTagZero readAgree equalUse)
open Source.Forcing.Arithmetic.Test (tagged)
open Row.MP.Tag (mapTag)
namespace Rebase

private theorem recover (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered a σ σ') 0)
    (fresh : Pf Γ (.mem σ' (s 2)) 0) (ni : Pf Γ (number i) 0)
    (step : Pf Γ (successor i i') 0)
    (val : Pf Γ (variableValue (s 2) (s 4) σ' i' v) 160) :
    Pf Γ (andF (.mem v (s 2)) (variableValue (s 2) (s 4) σ i v)) (2^233) := by
  refine pad (withTagZero (d:=2^232+2^230+6000)
    B.basis (pad ni (by decide)) (by rw [depth_and,depth,valueSize]; decide) ?_) (by decide)
  intro m Δ f e c nc tag
  have v₀ := carry e val
  rw [valueMap] at v₀
  refine pad (withValue (d:=2^232+2^230+5000) v₀ (by rw [depth_rename,depth_and,depth,valueSize];decide) ?_) (by decide)
  intro o Θ g j y _ ty t
  let l := Force.comp e j
  let C := B.map l
  have h := carry l ord
  rw [Order.renameOrdered] at h
  have tg := mapTag j tag
  have paths : Row.Rejection.Term.SameLookup Θ (g (f σ')) (g (f σ)) y (g c) :=
    Row.Unary.Lookup.boundTail C.basis C.ground (pad h (by decide))
      (C.laws _ add) (Row.MP.numMap l ni) (j:=g (f i')) (carry l step) ty tg
  have eq := readAgree C.basis C.ground (pad C.terms (by decide))
    (pad (carry l fresh) (by decide)) (pad (carry l live) (by decide)) (by decide) ty tg paths
  have g₀ := equalUse eq t

  let P := tripleF (g (f (s 4))) (g c) (g (f σ)) (g (f v))
  let a := C.map (Force.addContext Θ P)
  have z : Pf (P::Θ) P 0 := get List.mem_cons_self
  have nc' := Row.MP.numMap j nc
  have ly := liveTriple (y:=g (f v)) a (extra P (carry l live)) (extra P nc') z
  have out := valueIntro (pad (Least.liveNum a.ground (extra P nc')) (by decide))
    (pad (extra P nc') (by decide)) (pad (extra P tg) (by decide)) (pad z (by decide))
  rw [Line.rename_comp,Line.rename_and,rename,valueMap]
  have q := ly.andI out (Strong.fit (by rw [depth_and,depth,valueSize];decide))
  exact pad (q.inlineProof g₀) (by decide)

theorem entry (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered a σ σ') 0)
    (fresh : Pf Γ (.mem σ' (s 2)) 0) (ni : Pf Γ (number i) 0)
    (si : Pf Γ (successor i i') 0) (sw : Pf Γ (successor w w') 0)
    (tr : Pf Γ (trackAt (s 2) (s 4) σ' τ i' w r x y v) 24) :
    Pf Γ (trackEntry (s 2) (s 4) σ τ i w' r) (2^233+600) := by
  obtain ⟨nx,h,_,sz⟩ := Row.MP.parts tr ((trackAtSize ..).trans (by decide))
  obtain ⟨ny,h,_,sz⟩ := Row.MP.parts h sz
  obtain ⟨left,h,_,sz⟩ := Row.MP.parts h sz
  obtain ⟨right,h,_,sz⟩ := Row.MP.parts h sz
  obtain ⟨vs,vt,_⟩ := Row.MP.parts h sz
  have b := recover B add live ord fresh ni si (pad vs (by decide))
  let P := plus i' w x
  have sum := shift (i:=i) (i':=i') (w:=w) (j:=x)
    (B.map (Force.addContext Γ P)).basis (extra P ni).arithmetic
    (extra P si).arithmetic
    (extra P sw).arithmetic (AddSeed.get List.mem_cons_self)
  have l := (sum.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof left
  obtain ⟨lv,va,_⟩ := Row.MP.parts b (by rw [depth_and,depth,valueSize];decide)
  have lx := Least.liveNum B.ground nx
  have ly := Least.liveNum B.ground ny
  have out : Fits Γ (trackEntry (s 2) (s 4) σ τ i w' r) (2^233+600) := by
    unfold trackEntry Least.someIn
    apply Fits.pad (d:=_)
    · apply Fits.some x
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done lx)
      apply Fits.some y
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done ly)
      apply Fits.some v
      simp only [Line.rename_and,trackAtMap,rename]
      exact (done lv).and ((done nx).and ((done ny).and ((done l).and
        ((done right).and ((done va).and (done vt))))))
    · decide
  exact out ((trackEntrySize ..).trans (by decide))

end Rebase

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

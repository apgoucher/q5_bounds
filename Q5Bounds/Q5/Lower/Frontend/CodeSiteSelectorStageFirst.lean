import Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageAssignment

/-! # Firstness at a refinement of the original cut

Any possible hit below the refined cut is possible below the original
cut, with the same assignment. This lets the projected winning hit and
the minimal index obtained before projection be used in a single row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done small)
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
open private actual from Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageSetup
open private Listing.lower Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Prepared.Bearing.HeadSite (expanded)
open CodeInduction.ForcedFinish
open Measure.Pinned (targetSite)
open Source.Forcing.Realize.Selector (hitF possibleF indexDepth selectorDepth)
open Atoms.EqLogic (memAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {p h u v r i y z X : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

private theorem possibleSize (C R σ S p X i : Fin n) :
    depth (possibleF C R σ S p X i) ≤ 160 := by
  rw [←actual,BoundedName.Test.atRow,depth_rename]
  exact indexDepth

theorem firstAtSize (C R σ S p X i : Fin n) :
    depth (firstAt C R σ S p X i) ≤ 165 := by
  have t := possibleSize C.succ R.succ σ.succ S.succ p.succ X.succ 0
  simp only [firstAt,depth]
  omega

theorem possibleIntro (vh : Pf Γ (Force.valid w h) d)
    (hp : Pf Γ (edge w h p) d) (ys : Pf Γ (.mem y S) d)
    (hit : Pf Γ (hitF w.carrier w.order σ h i y X) d) :
    Pf Γ (possibleF w.carrier w.order σ S p X i) (d+96) := by
  have g : Goal Γ (possibleF w.carrier w.order σ S p X i) (d+96) := by
    unfold possibleF
    refine Goal.witness (d:=d+84) h ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+72) y ?_
    simp only [Line.rename_and,rename,hitMap]
    exact ((done vh).leftRight ((done hp).leftRight ((done ys).leftRight (done hit)))).raise
      (by omega)
  exact g (small (possibleSize ..))

theorem possibleOpen {Q : HF.Formula n} (s : depth Q ≤ 430)
    (t : Hit Γ (possibleF w.carrier w.order σ S p X i) 51)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h y, Pf Δ (Force.valid (w.map f) h) 24 → Pf Δ (edge (w.map f) h (f p)) 48 →
        Pf Δ (.mem y (f S)) 72 →
        Hit Δ (hitF (f w.carrier) (f w.order) (f σ) h (f i) y (f X)) 72 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (d+144) := by
  unfold possibleF at t
  refine pad (Union.single (d:=d+64) t (Order.room s) ?_) (by omega)
  intro Θ k a s'
  refine pad (Union.single (d:=d) a s' ?_) (by omega)
  intro Ξ l b _
  rw [Line.rename_comp]
  exact go (comp k l) 1 0 b.left.pf b.right.left.pf b.right.right.left.pf b.right.right.right

private theorem possibleEarlier (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^239))
    (t : Pf Γ (possibleF w.carrier w.order σ S r X i) 0) :
    Pf Γ (possibleF w.carrier w.order σ S p X i) (2^240) := by
  refine pad (possibleOpen (w:=w) (d:=2^239+128)
    (Q:=possibleF w.carrier w.order σ S p X i) (small (possibleSize ..))
    ⟨pad t (by decide),small (possibleSize ..)⟩ ?_) (by decide)
  intro m Δ f e h y vh hr ys hit
  have link := ap (ap (ap (ap (ap ((o.map e).trans (f p) (f r) h)
    (carryValid e vp)) (carryValid e vr)) vh) hr) (carryEdge e rp)
  rw [possibleMap]
  exact pad (possibleIntro (w:=w.map f) (d:=2^239+1)
    (pad vh (by decide)) link (pad ys (by decide)) (pad hit.pf (by decide))) (by decide)

theorem firstDown (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^239))
    (a : Pf Γ (firstAt w.carrier w.order σ S p X i) 256) :
    Pf Γ (firstAt w.carrier w.order σ S r X i) (2^241) := by
  let P := possibleF w.carrier.succ w.order.succ σ.succ S.succ r.succ X.succ 0
  let Q := HF.Formula.mem 0 i.succ
  let Ξ := P :: Q :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ Ξ := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have b := possibleEarlier (i:=0) (X:=X.succ) (σ:=σ.succ) (S:=S.succ)
    (o.map e) (carryValid e vp) (carryValid e vr) (carryEdge e rp) (get List.mem_cons_self)
  have h := Hit.mk a (small (firstAtSize ..))
  have l : Pf Ξ Q 0 := get (.tail _ List.mem_cons_self)
  have bad := ap (ap ((h.fresh.under Q).under P).pf l) b
  exact pad ((done bad).imp.imp.all (small (firstAtSize w.carrier w.order σ S r X i))) (by decide)

open Q5Bounds.Choice.SetForcing.Atomic (mapFive)

set_option maxHeartbeats 200000 in
theorem rowIntro (vr : Pf Γ (Force.valid w r) d) (ys : Pf Γ (.mem y S) d)
    (index : Pf Γ (.mem i σ) d) (xs : Pf Γ (.mem X S) d)
    (mem : Pf Γ (memAt w r X B) d)
    (hit : Pf Γ (hitF w.carrier w.order σ r i y X) d)
    (first : Pf Γ (firstAt w.carrier w.order σ S r X i) d) :
    Pf Γ (row (selectionSlots B S σ w.carrier w.order) y r) (d+192) := by
  have a : Goal Γ (row (selectionSlots B S σ w.carrier w.order) y r) (d+192) := by
    unfold row criteria
    rw [Line.rename_and,Line.rename_and,Line.rename_ex]
    refine Goal.raise (d:=max d (max d (d+120)+24)+24) ?_ (by omega)
    refine (done vr).leftRight ((done ys).leftRight ?_)
    refine Goal.witness (d:=d+108) i ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=d+96) X ?_
    simp only [Line.rename_and,Line.rename_comp,mapFive,hitMap,possibleMap,rename]
    refine Goal.raise (d:=max d (max d (max d (max d d+24)+24)+24)+24) ?_ (by omega)
    refine (done index).leftRight ?_
    refine (done xs).leftRight ?_
    refine (done mem).leftRight ?_
    refine (done hit).leftRight ?_
    exact done first
  have s := selectorDepth
  rw [selectorShape] at s
  simp only [depth_ex,parts,depth_and,row,depth_rename] at s
  apply a
  rw [row,depth_rename]
  omega

/-- Given reflection of the one membership atom across the cut, all
other fields of the selector row follow in the actual window. -/
theorem Window.lowRow (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (hi : CheckRank.Frame Γ (α 11) M)
    (cut : LowTag.Cut Γ h c J r)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512) (lp : Pf Γ (.mem p J) 512)
    (vh : Pf Γ (Force.valid (targetSite α) h) 512) (hp : Pf Γ (edge (targetSite α) h p) 512)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (ys : Pf Γ (.mem y S) 72) (xs : Pf Γ (.mem X S) 512) (ix : Pf Γ (.mem i σ) 51)
    (xb : Pf Γ (memAt (targetSite α) p X B) (2^245))
    (hit : Hit Γ (hitF (α 14) (α 15) σ h i y X) 72)
    (first : Pf Γ (firstAt (α 14) (α 15) σ S p X i) 256)
    (project : Pf Γ (memAt (targetSite α) h y X) 96 →
      Pf Γ (memAt (targetSite α) r y X) (2^245)) :
    Pf Γ (row (selectionSlots B S σ (α 14) (α 15)) y r) (2^246) := by
  have rel : Activity.Compare Γ (targetSite α) J h r :=
    cut.compare (w:=targetSite α) hi a.stage.below a.stage.order a.stage.pair
  have rp := rel (Force.sameContext Γ) p vp lp hp
  have op := Union.preorderAt e
  have f := firstDown op vp vr rp first
  obtain ⟨yx,post⟩ := hitParts (w:=targetSite α) hit
  have placed := a.compressHit hi op cut vh (pad post (by decide)) (project yx)
  have moved := Listing.lower (Listing.basis e) vp vr rp xb
  exact pad (rowIntro (w:=targetSite α) (B:=B) (X:=X) (d:=2^245+24)
    (i:=i) (y:=y) (S:=S) (σ:=σ) (r:=r)
    (pad vr (by decide)) (pad ys (by decide)) (pad ix (by decide)) (pad xs (by decide))
    (pad moved (by decide)) placed (pad f (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end

import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundState

/-! # Reading a checked comparison in a short history

Open the forced link, then read its ground pair from the comparison
table. Check uniqueness identifies the coordinates. The comparison
itself says every common extension covers its second endpoint, exactly
the assertion tested by the selector at this head.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

open Order.Compose (raw depthRaw level)
open Q5Bounds.Frontend.SetProof.Order (extra)
open GroundRules (Ready Rule)
open Prepared.Bearing.HeadSite.Five.Mixing (spec)
open GraphKit.Orders (inLevelF regularF)
open HeadForcing.Dependent.Transition (carryHistory carryPrefix)

open HeadForcing.Dependent.Transition.Short (Rules Read sameMap)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (SiteAt)
open MixedHistory
open MixedHistory.Projected (Image Reading Reach Secures)
variable {δ₀ F₀ G E L K₀ F k J : Fin n}

namespace GeneralMix

open HeadForcing.Dependent.Transition (validStep prefixArgs pairAt)
open HeadForcing.Dependent.Transition.Short (linkSlots carryLink openLink)
open HeadForcing.Dependent.Transition.Short.Inject (pairRename)
open HeadForcing.Dependent.Transition.Short.Tight (coordinates)
open private MixedHistory.Projected.transfer from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortReach
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Greatest.Permutation (cite)
attribute [local irreducible] checkAt

variable {A : QuotientRows.Args n} {I : Fin n}

private theorem arcCover (a : Arc Γ A.head A.w F₀ A.θ p x y (2^244)) :
    Pf Γ (covers A.w x p y) (2^244+10) := by
  let V := Force.valid (A.w.map Fin.succ) 0
  let X := edge (A.w.map Fin.succ) 0 x.succ
  let P := edge (A.w.map Fin.succ) 0 p.succ
  let Θ := P :: X :: V :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Θ :=
    fun _ h => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have u := a.below j 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact ((done u).imp.imp.imp.all) ((coversSize ..).trans (by decide))

private theorem checkedLink (a : Reach Γ A p x y e) (R : Rules Γ A.head)
    (N : Read Γ A.head A.w F₀ A.θ B) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vp : Pf Γ (.mem p A.C) 512)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt J y) 2000)
    (hit : Pf Γ (Link A.head p B I J) d) (smallCost : e ≤ 2^248) :
    Pf Γ .bot (max d limit+29400) := by
  refine pad (openLink (e:=limit) R vp hit ?_) (by unfold limit; omega)
  intro m Δ f k q c vq qp act pair
  refine pad (N (e:=2^248+40000) k q c vq act ?_) (by unfold limit; decide)
  intro r Ξ g l b b' z pr cc row
  have kl := comp k l
  have pp := carry l pair
  rw [pairRename] at pp
  refine pad (HeadForcing.Dependent.Transition.Short.Tight.coordinates (p:=g q) (e:=2^248+10000) (R.map kl) (sameMap kl same)
    (carryValid (w:=A.head.map f) l vq) (carryCheck kl cx) (carryCheck kl cy) (pad cc (by decide)) pr pp ?_) (by decide)
  intro o Ξ₁ u j ex ey
  have all := comp kl j
  have valid := carryValid (w:=A.head.map f) (comp l j) vq
  have refl := ap ((R.O.map all).refl (u (g q))) valid
  have cv := arcCover (A:=A.map (u ∘ g ∘ f)) (p:=u (g q)) (x:=u b) (y:=u b') (F₀:=u (g (f F₀))) (row.map j)
  let P := covers (A.w.map (u ∘ g ∘ f)) (u b) (u (g q)) (u b')
  have i := Force.addContext Ξ₁ P
  have ce := MixedHistory.Projected.transfer (w:=A.w.map (u ∘ g ∘ f))
    (h:=u (g q)) (R.E.map (comp all i)) (Order.extra P ex) (Order.extra P ey)
    (get List.mem_cons_self)
  have qv := carryEdge (w:=A.head.map f) (comp l j) qp
  have fin := Reach.atHead (A:=A.map (u ∘ g ∘ f)) (a.map (comp all i))
    (r:=u (g q)) (h:=u (g q)) (Order.extra P valid) (Order.extra P qv)
    (Order.extra P valid) (pad (Order.extra P refl) (by decide)) ce
  exact pad (cite (Q:=.bot) cv ((coversSize ..).trans (by decide))
    (of_decide_eq_true rfl) fin) (by omega)

theorem start (a : Reach Γ A p x y (2^244)) (R : Rules Γ A.head)
    (N : Read Γ A.head A.w F₀ A.θ B) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vp : Pf Γ (.mem p A.C) 512)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt J y) 2000)
    (hit : Pf Γ (StepAt A.head p i s I U B T J) d) :
    Pf Γ .bot (max d (max (2^244) limit)+30000) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at hit
  refine pad (HeadForcing.Normal.takeRight (e:=max (2^244) limit+29900)
    R.O vp (by decide +kernel) hit ?_) (by unfold limit; omega)
  intro m Δ f k r vr rp body
  have vr' := pad vr (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Dependent.openBoth (a:=entry (4:Fin 7) 0 6)
    (e:=max (2^244) limit+29800) (R.O.map k) vr' .arrow
    (by decide +kernel) body ?_) (by unfold limit; omega)
  intro o Ξ g l q vq qr link _
  have j := comp k l
  have vq' := pad vq (by decide : 0 ≤ 512)
  have first : Reach Δ (A.map f) r (f x) (f y) (max (2^244) (2^247+14000)+40) :=
    Reach.down (a.map k) (R.O.map k) (carry k vp) vr' rp
  have second : Reach Ξ (A.map (g ∘ f)) q (g (f x)) (g (f y)) _ := Reach.down (A:=A.map (g ∘ f)) (first.map l) (R.O.map j)
    (carry l vr') vq' qr
  erw [linkSlots (w:=A.head.map (g ∘ f))] at link
  have cx' := carryCheck j cx
  have cy' := carryCheck j cy
  exact pad (checkedLink (A:=A.map (g ∘ f)) second (R.map j) (Read.map N j) (sameMap j same)
    vq' cx' cy' link (by decide)) (by unfold limit; omega)

private def prior : HF.Formula 7 :=
  .all ((HF.Formula.mem 0 2).imp (.all ((entry 4 1 0).imp (entry 6 2 0))))

private theorem callPrior {ρ : Fin 7 → Fin n}
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (m : Pf Γ (memAt w p J (ρ 1)) (2^247)) (read : Pf Γ (Link w p (ρ 2) J Y) (2^247))
    (h : Pf Γ (tr p w.carrier w.order ρ prior) 0) :
    Pf Γ (Link w p (ρ 4) (ρ 0) Y) (2^247+12) := by
  unfold prior at h
  have b := everyAt (by decide +kernel) h J
  have pp := ap (O.refl p) vp
  have i : Pf Γ (tr p w.carrier w.order (Fin.cases J ρ) (.mem 0 2)) (2^247) := m
  have r := everyAt (by decide +kernel) (applyAt (by decide +kernel) b vp pp i) Y
  have s : Pf Γ (tr p w.carrier w.order (Fin.cases Y (Fin.cases J ρ))
      (entry 4 1 0)) (2^247) := by
    rw [linkSlots (w:=w)]
    exact read
  have t := applyAt (by decide +kernel) r vp pp s
  rw [linkSlots (w:=w)] at t
  exact pad t (by decide)

theorem before (a : Reach Γ A p x y (2^244)) (R : Rules Γ A.head)
    (N : Read Γ A.head A.w F₀ A.θ B) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vp : Pf Γ (.mem p A.C) 512)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt Y y) 2000)
    (m : Pf Γ (memAt A.head p J i) (2^246))
    (read : Pf Γ (Link A.head p s J Y) (2^246))
    (hit : Pf Γ (StepAt A.head p i s I U B T D) d) :
    Pf Γ .bot (max d (max (2^244) limit)+31000) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at hit
  refine pad (HeadForcing.Normal.takeRight (e:=max (2^244) limit+30900)
    R.O vp (by decide +kernel) hit ?_) (by unfold limit; omega)
  intro o Δ f k r vr rp body
  have vr' := pad vr (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.takeRight (e:=max (2^244) limit+30800)
    (R.O.map k) vr' (by decide +kernel) body ?_) (by unfold limit; omega)
  intro u Ξ g l q vq qr tail
  have kl := comp k l
  have vq' := pad vq (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.takeRight (e:=max (2^244) limit+30700)
    (R.O.map kl) vq' (by decide +kernel) tail ?_) (by unfold limit; omega)
  intro b Θ h j t vt tq pr
  have all := comp kl j
  have vt' := pad vt (by decide : 0 ≤ 512)
  have first : Reach Δ (A.map f) r (f x) (f y) (max (2^244) (2^247+14000)+40) :=
    Reach.down (a.map k) (R.O.map k) (carry k vp) vr' rp
  have second : Reach Ξ (A.map (g ∘ f)) q (g (f x)) (g (f y))
      (max (max (2^244) (2^247+14000)+40) (2^247+14000)+40) :=
    Reach.down (first.map l) (R.O.map kl) (carry l vr') vq' qr
  let z := h ∘ (g ∘ f)
  have third : Reach Θ (A.map z) t (z x) (z y) _ := Reach.down (A:=A.map z) (second.map j) (R.O.map all) (carry j vq') vt' tq
  let w := A.head.map z
  have rr : Pf Θ (Force.valid w (h (g r))) 512 := carry (comp l j) vr'
  have qq : Pf Θ (Force.valid w (h q)) 512 := carry j vq'
  have pp : Pf Θ (Force.valid w (z p)) 512 := carry all vp
  have tr' := chainJoin (R.O.map all) rr qq vt' tq (carry j qr)
  have tp := chainJoin (R.O.map all) pp rr vt' tr' (carry (comp l j) rp)
  have m' := lower (R.A.map all) pp vt' tp (carryMem all m)
  have read' := descendLink (R.O.map all) pp vt' tp (carryLink all read)
  let ρ : Fin 7 → Fin b := h ∘ (g ∘ (f ∘ Fin.cases I (prefixArgs i s U B T D)))
  have link := callPrior (w:=w) (ρ:=ρ) (J:=z J) (Y:=z Y) (R.O.map all) vt'
    (pad m' (by decide)) (pad read' (by decide)) pr
  exact pad (checkedLink (A:=A.map z) third (R.map all) (Read.map N all) (sameMap all same)
    vt' (carryCheck all cx) (carryCheck all cy) link (by decide)) (by unfold limit; omega)

end GeneralMix

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

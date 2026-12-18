import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortDense

/-! A checked quotient comparison yields an actual tag below a common head refinement. -/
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

open HeadForcing.Dependent.Transition (validStep prefixArgs pairAt)
open HeadForcing.Dependent.Transition.Short (Rules sameMap linkSlots carryLink)
open HeadForcing.Dependent.Transition.Short.Inject (pairRename)
open HeadForcing.Dependent.Transition.Short.Tight (coordinates)
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Greatest.Permutation (cite changeTwo)
attribute [local irreducible] checkAt

namespace MixedHistory.Projected
variable {A : QuotientRows.Args n} {J I F L k Z : Fin n}

abbrev limit := 2^247+2^246+2^245

/-- A comparison tag h is usable at some r below the common head p. -/
def Reach (Γ : List (HF.Formula n)) (A : QuotientRows.Args n) (p x y : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r h, Pf Δ (.mem r (f A.C)) 512 → Pf Δ (entry (f A.R) r (f p)) 512 →
    Pf Δ (.mem h (f A.C)) 512 → Pf Δ (entry (f A.R) r h) 512 →
    Pf Δ (covers (A.w.map f) (f x) h (f y)) 512 → Pf Δ .bot d

theorem Reach.map (a : Reach Γ A p x y d) (j : Force.extend f Γ Δ) :
    Reach Δ (A.map f) (f p) (f x) (f y) d := fun k => a (comp j k)

theorem Reach.atHead (a : Reach Γ A p x y d)
    (vr : Pf Γ (.mem r A.C) 512) (rp : Pf Γ (entry A.R r p) e)
    (vh : Pf Γ (.mem h A.C) 512) (rh : Pf Γ (entry A.R r h) (2^240))
    (c : Pf Γ (covers A.w x h y) (2^247+14000)) :
    Pf Γ .bot (max e (max d (2^247+14000))+9) := by
  let P := entry A.R r p
  let Q := entry A.R r h
  let H := covers A.w x h y
  have j := comp (Force.addContext Γ P) (comp (Force.addContext _ Q) (Force.addContext _ H))
  have u := a j r h (carry j vr) (get (.tail _ (.tail _ List.mem_cons_self))) (carry j vh)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have t := cite (Q:=.bot) (Order.extra Q (Order.extra P c))
    ((coversSize ..).trans (by decide)) (of_decide_eq_true rfl) u
  have v := cite (Q:=.bot) (Order.extra P rh) (of_decide_eq_true rfl) (of_decide_eq_true rfl) t
  exact pad (cite rp (of_decide_eq_true rfl) (of_decide_eq_true rfl) v) (by omega)

theorem Reach.down (a : Reach Γ A p x y d) (O : Force.Preorder Γ A.head)
    (vp : Pf Γ (.mem p A.C) 512) (vq : Pf Γ (.mem q A.C) 512)
    (qp : Pf Γ (entry A.R q p) (2^239)) :
    Reach Γ A q x y (max d (2^247+14000)+40) := by
  intro m Δ f k r h vr rq vh rh c
  have rp := chainJoin (O.map k) (carry k vp) (carry k vq) vr rq (carry k qp)
  exact pad (Reach.atHead (A:=A.map f) (a.map k) vr rp vh (pad rh (by decide))
    (pad c (by decide))) (by omega)

private theorem transfer (E : Order.EqEnv Γ)
    (ex : Pf Γ (.eq j x) (2^247+1)) (ey : Pf Γ (.eq k y) (2^247+1))
    (c : Pf Γ (covers w j h k) 96) : Pf Γ (covers w x h y) (2^247+14000) := by
  let P : HF.Formula 6 := covers ⟨2,3,4⟩ 0 5 1
  let u : Fin 4 → Fin n := Fin.cases w.carrier (three w.order w.names h)
  have sz : depth P ≤ 1000 := (coversSize ..).trans (by decide)
  have a : Pf Γ (rename (Fin.cases j (Fin.cases k u)) P) 96 := c
  exact pad (changeTwo E P sz u ex ey a) (by decide)

theorem Reach.equal (a : Reach Γ A p x y d) (R : Rules Γ A.head)
    (vp : Pf Γ (.mem p A.C) 512) (eq : Pf Γ (.eq x y) 0) :
    Pf Γ .bot (max d (2^247+14000)+12) := by
  let w := A.w.map Fin.succ
  let P := Force.valid w 0
  let Q := edge w 0 x.succ
  let T := edge w 0 p.succ
  have q : Pf (T :: Q :: P :: Γ.map (rename Fin.succ)) Q 0 :=
    get (.tail _ List.mem_cons_self)
  have c : Pf Γ (covers A.w x p x) 96 :=
    pad ((done q).imp.imp.imp.all (of_decide_eq_true rfl)) (by decide)
  have cv := transfer R.E (pad (R.E.refl x) (by decide)) (pad eq (by decide)) c
  have pp := ap (R.O.refl p) vp
  exact pad (a.atHead vp pp vp (pad pp (by decide)) cv) (by omega)

private theorem fromPayload (a : Reach Γ A p x y e) (R : Rules Γ A.head)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vq : Pf Γ (.mem q A.C) 512) (qp : Pf Γ (entry A.R q p) 512)
    (vh : Pf Γ (.mem h A.C) 48) (qh : Pf Γ (entry A.R q h) 4096)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt J y) 2000)
    (cc : Pf Γ (checkAt c z) 2000)
    (act : Pf Γ (pairAt A.head q I J c) (2^246))
    (law : Pf Γ (QuotientRows.payload .below A h z) 72) :
    Pf Γ .bot (max e limit+28400) := by
  have t := Hit.mk law (QuotientRows.payloadSize .below A h z)
  unfold QuotientRows.payload at t
  refine pad (Union.single (Q:=.bot) (d:=max e limit+28300) t
    (of_decide_eq_true rfl) ?_) (by unfold limit; omega)
  intro Δ₁ i k _
  refine pad (Union.single (Q:=.bot) (d:=max e limit+28200) k
    (of_decide_eq_true rfl) ?_) (by unfold limit; omega)
  intro Δ₂ l b _
  have il := comp i l
  have act' := carry il act
  rw [pairRename] at act'
  unfold QuotientRows.belowAt at b
  refine pad (coordinates (e:=max e limit+40) (R.map il) (sameMap il same)
    (carry il vq) (carryCheck il cx) (carryCheck il cy) (carryCheck il cc)
    b.left.pf act' ?_) (by unfold limit; omega)
  intro m Δ f r ex ey
  have ir := comp il r
  have poss := carry r b.right.right.right.pf
  rw [coversMap] at poss
  have cv := transfer (R.E.map ir) ex ey (pad poss (by decide))
  have w := Reach.atHead (A:=A.map (f ∘ Fin.succ ∘ Fin.succ)) (a.map ir)
    (r:=f q.succ.succ) (h:=f h.succ.succ) (carry ir vq) (carry ir qp)
    (pad (carry ir vh) (by decide)) (pad (carry ir qh) (by decide)) cv
  exact pad w (by unfold limit; omega)

theorem Reach.link (a : Reach Γ A p x y e) (R : Rules Γ A.head)
    (N : Names Γ A X U B T) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vp : Pf Γ (.mem p A.C) 512)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt J y) 2000)
    (hit : Pf Γ (Link A.head p B I J) d) :
    Pf Γ .bot (max d (max e limit)+29400) := by
  refine pad (HeadForcing.Dependent.Transition.Short.openLink
    (e:=max e limit+29100) R vp hit ?_) (by unfold limit; omega)
  intro m Δ f k q c vq qp act pair
  obtain ⟨_,_,_,_,_,tab⟩ := (N.map k).below
  refine pad (QuotientRows.decode (A:=A.map f) (Q:=.bot) (d:=max e limit+28400)
    tab (R.E.map k) act (of_decide_eq_true rfl) ?_) (by unfold limit; omega)
  intro r Ξ g l h z vh qh cc law
  have kl := comp k l
  have pr := carry l pair
  rw [pairRename] at pr
  exact fromPayload (A:=A.map (g ∘ f)) (e:=e) (a.map kl) (R.map kl) (sameMap kl same)
    (carryValid l vq) (carryEdge l qp) vh qh (carryCheck kl cx) (carryCheck kl cy) cc pr law

theorem Reach.start (a : Reach Γ A p x y e) (R : Rules Γ A.head)
    (N : Names Γ A X U B T) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vp : Pf Γ (.mem p A.C) 512)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt J y) 2000)
    (hit : Pf Γ (StepAt A.head p i s I U B T J) d) :
    Pf Γ .bot (max d (max e limit)+30000) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at hit
  refine pad (HeadForcing.Normal.takeRight (e:=max e limit+29900)
    R.O vp (by decide +kernel) hit ?_) (by unfold limit; omega)
  intro m Δ f k r vr rp body
  have vr' := pad vr (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Dependent.openBoth (a:=entry (4:Fin 7) 0 6)
    (e:=max e limit+29800) (R.O.map k) vr' .arrow
    (by decide +kernel) body ?_) (by unfold limit; omega)
  intro o Ξ g l q vq qr link _
  have j := comp k l
  have vq' := pad vq (by decide : 0 ≤ 512)
  have first : Reach Δ (A.map f) r (f x) (f y) (max e (2^247+14000)+40) :=
    Reach.down (a.map k) (R.O.map k) (carry k vp) vr' rp
  have second : Reach Ξ (A.map (g ∘ f)) q (g (f x)) (g (f y)) _ := Reach.down (A:=A.map (g ∘ f)) (first.map l) (R.O.map j)
    (carry l vr') vq' qr
  erw [linkSlots (w:=A.head.map (g ∘ f))] at link
  have cx' := carryCheck j cx
  have cy' := carryCheck j cy
  exact pad (Reach.link (A:=A.map (g ∘ f)) second (R.map j) (N.map j) (sameMap j same)
    vq' cx' cy' link) (by unfold limit; omega)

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

theorem Reach.before (a : Reach Γ A p x y e) (R : Rules Γ A.head)
    (N : Names Γ A X U B T) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vp : Pf Γ (.mem p A.C) 512)
    (cx : Pf Γ (checkAt I x) 2000) (cy : Pf Γ (checkAt Y y) 2000)
    (m : Pf Γ (memAt A.head p J i) (2^246))
    (read : Pf Γ (Link A.head p s J Y) (2^246))
    (hit : Pf Γ (StepAt A.head p i s I U B T D) d) :
    Pf Γ .bot (max d (max e limit)+31000) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at hit
  refine pad (HeadForcing.Normal.takeRight (e:=max e limit+30900)
    R.O vp (by decide +kernel) hit ?_) (by unfold limit; omega)
  intro o Δ f k r vr rp body
  have vr' := pad vr (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.takeRight (e:=max e limit+30800)
    (R.O.map k) vr' (by decide +kernel) body ?_) (by unfold limit; omega)
  intro u Ξ g l q vq qr tail
  have kl := comp k l
  have vq' := pad vq (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.takeRight (e:=max e limit+30700)
    (R.O.map kl) vq' (by decide +kernel) tail ?_) (by unfold limit; omega)
  intro b Θ h j t vt tq pr
  have all := comp kl j
  have vt' := pad vt (by decide : 0 ≤ 512)
  have first : Reach Δ (A.map f) r (f x) (f y) (max e (2^247+14000)+40) :=
    Reach.down (a.map k) (R.O.map k) (carry k vp) vr' rp
  have second : Reach Ξ (A.map (g ∘ f)) q (g (f x)) (g (f y))
      (max (max e (2^247+14000)+40) (2^247+14000)+40) :=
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
  exact pad (Reach.link (A:=A.map z) third (R.map all) (N.map all) (sameMap all same)
    vt' (carryCheck all cx) (carryCheck all cy) link) (by unfold limit; omega)

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

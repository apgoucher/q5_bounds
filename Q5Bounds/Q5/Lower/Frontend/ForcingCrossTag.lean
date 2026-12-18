import Q5Bounds.Q5.Lower.Frontend.ForcingCrossEdge
import Q5Bounds.Q5.Lower.Frontend.CodeNameChild

/-! # Compare active rows across the cut. A singleton label belongs to the
early carrier by the clean family witnessing eligibility of the parent. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion

open Prepared Prepared.Bearing
open Measure.Pinned (sourceSite targetSite)
open Force (Site valid edge N)
open Q5Bounds.Choice.SetForcing.Certificate (belowF)
open GraphKit.NameTests (nameSet)
open private Decide.NameChild.atName Decide.NameChild.family Decide.NameChild.clean
  Decide.NameChild.carrier from Q5Bounds.Q5.Lower.Frontend.CodeNameChild
variable {A V : Site n} {p q : Fin n}

private theorem inCarrier (name : Pf Γ (rename (two S a) nameSet) (T+48))
    (car : Pf Γ (Pin.carrier w a) T) (nx : Pf Γ (.mem x S) T)
    (en : Pf Γ (entry x u z) 24) (tag : Pf Γ (doubleton y y z) 24) :
    Pf Γ (.mem y w) (T+160) := by
  let P := andF (Decide.NameChild.carrier 0 a.succ) (Decide.NameChild.family x.succ 0)
  let Q := andF (.mem x.succ.succ 0) (Decide.NameChild.clean 1 0)
  have i := added P Γ
  have j := added Q (P :: Γ.map (rename Fin.succ))
  have h := ((Decide.NameChild.atName name x).left.ap nx).right
  have t := h.opened.right.opened
  have k := (t.right.atSlot x.succ.succ).ap t.left.pf
  have e : Pf (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (entry x.succ.succ u.succ.succ z.succ.succ) 24 := carry (comp i j) en
  have m := ((k.atSlot u.succ.succ).atSlot z.succ.succ).ap e
  have v := (m.right.atSlot y.succ.succ).ap (carry (comp i j) tag)
  have h₁ : Pf (P :: Γ.map (rename Fin.succ)) (relationF a.succ y.succ y.succ) 203 := by
    have b := (PinBuild.readCarrier (B:=0) (s:=a.succ)
      (pad h.opened.left.pf (by decide)) y.succ).1
    have b' := carry j b
    rw [rename,renameRelation] at b'
    refine h.opened.right.elim (p:=relationF a.succ y.succ y.succ) (e:=155) ?_ (small (dep_relation ..))
    rw [renameRelation]
    exact done (ap b' v.pf)
  have h₂ : Pf Γ (relationF a y y) (T+147) := by
    refine h.elim (p:=relationF a y y) (e:=203) ?_ (small (dep_relation ..))
    rw [renameRelation]
    exact done h₁
  let L := Pin.carrier w a
  have l := (PinBuild.readCarrier (B:=w) (s:=a) (Γ:=L :: Γ) (get List.mem_cons_self) y).2
  have sz : depth L ≤ 430 := (depth_rename ..).le.trans
    (dep_set _ ((dep_relation ..).trans (by decide)))
  exact pad (shortCut car (ap l (extra L h₂)) sz (of_decide_eq_true rfl) (by decide)) (by decide)

private def condAt (A : Site n) (p z : Fin n) :=
  ex (andF (doubleton 0 0 z.succ)
    (andF (.mem 0 A.carrier.succ) (belowF p.succ 0 A.carrier.succ A.order.succ)))

private def markAt (A : Site n) (p z : Fin n) := orF (empty z) (condAt A p z)

def MovesTag (Γ : List (HF.Formula n)) (A V : Site n) (p q x u : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ y z, Pf Δ (entry (f x) (f u) z) 24 → Pf Δ (doubleton y y z) 24 →
    Pf Δ (valid (A.map f) y) 48 → Pf Δ (edge (A.map f) (f p) y) 72 →
    Pf Δ (valid (V.map f) y) (2*T) ∧ Pf Δ (edge (V.map f) (f q) y) (2*T+3)

private theorem changeTag (move : MovesTag Γ A V p q x u)
    (live : Pf Γ (valid V q) (2*T))
    (row : Pf Γ (entry x u z) 24) (source : Pf Γ (condAt A p z) 25) :
    Pf Γ (condAt V q z) (2*T+135) := by
  let P := andF (doubleton 0 0 z.succ)
    (andF (.mem 0 A.carrier.succ) (belowF p.succ 0 A.carrier.succ A.order.succ))
  let Λ := P :: Γ.map (rename Fin.succ)
  have h : Hit Γ (ex P) 25 := ⟨source,of_decide_eq_true rfl⟩
  have j := added P Γ
  have k := h.opened
  have a := move j 0 z.succ (carry j row) k.left.pf k.right.left.pf k.right.right.right.pf
  have b := (Force.carryValid j live).andI a.2 (of_decide_eq_true rfl)
  have e := k.left.pf.andI (a.1.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have w : Pf Λ (condAt (V.map Fin.succ) q.succ z.succ) (2*T+87) := by
    unfold condAt
    exact Deriv.exI 0 e (of_decide_eq_true rfl)
  exact h.elim (p:=condAt V q z) (done w) (of_decide_eq_true rfl)

private theorem carryTag (move : MovesTag Γ A V p q x u)
    (live : Pf Γ (valid V q) (2*T))
    (row : Pf Γ (entry x u z) 24) (source : Pf Γ (markAt A p z) 24) :
    Pf Γ (markAt V q z) (2*T+137) := by
  let P := N (empty z)
  have m : MovesTag (P :: Γ) A V p q x u := fun j => move (comp (push Γ P) j)
  have h : Pf (P :: Γ) (condAt A p z) 25 :=
    ap (extra P source) (get (d:=0) List.mem_cons_self)
  have w := changeTag m (extra P live) (extra P row) h
  exact w.impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem MovesTag.map (m : MovesTag Γ A V p q x u) (j : Force.extend f Γ Δ) :
    MovesTag Δ (A.map f) (V.map f) (f p) (f q) (f x) (f u) := by
  intro k Ξ g l y z row tag v e
  exact m (comp j l) y z row tag v e

private theorem passMark {X P Q : HF.Formula (n+1)}
    (h : Hit Γ (ex (andF X P)) T)
    (step : Pf (andF X P :: Γ.map (rename Fin.succ)) Q (2*T+137))
    (size : depth (ex (andF X Q)) ≤ 430) : Pf Γ (ex (andF X Q)) (2*T+221) := by
  have smallQ : depth (andF X Q) ≤ 430 := by rw [depth_ex] at size; omega
  have t := h.opened.left.pf.andI step (fits smallQ)
  have w := t.exFresh (fits size)
  exact pad (h.elim (p:=ex (andF X Q)) (done w) size) (by decide)

attribute [local irreducible] Force.tr Atoms.EqLogic.active

theorem moveActive (move : MovesTag Γ A V p q x u)
    (live : Pf Γ (valid V q) (2*T))
    (source : Pf Γ (Atoms.EqLogic.active A p u x) T) :
    Pf Γ (Atoms.EqLogic.active V q u x) (2*T+221) := by
  let P := andF (entry x.succ u.succ 0) (markAt (A.map Fin.succ) p.succ 0)
  have sz := small (Atoms.EqLogic.activeDepth A p u x)
  have sq := small (Atoms.EqLogic.activeDepth V q u x)
  unfold Atoms.EqLogic.active at source ⊢ sz sq
  have h : Hit Γ (ex P) T := ⟨source,sz⟩
  have j := added P Γ
  have a := carryTag (z:=0) (MovesTag.map move j) (Force.carryValid j live)
    h.opened.left.pf h.opened.right.pf
  exact passMark (Q:=markAt (V.map Fin.succ) q.succ 0) h a sq

/-- Recover early tag validity from the clean family for the parent. -/
theorem tagValid (i : Force.extend α (head Ω) Γ)
    (names : Pf Γ (rename (two S (α 9)) nameSet) (T+48))
    (nx : Pf Γ (.mem x S) T) (row : Pf Γ (entry x u z) 24)
    (tag : Pf Γ (doubleton y y z) 24) : Pf Γ (.mem y (α 3)) (T+160) := by
  have t := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
  rw [Line.rename_comp,SetArithmetic.two_map] at t
  exact inCarrier names t nx row tag

theorem activityDown (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (names : Pf Γ (rename (two S (α 9)) nameSet) (T+48))
    (vp : Pf Γ (.mem p (α 14)) T) (cut : Pf Γ (cutF p (α 9) c) 24)
    (nx : Pf Γ (.mem x S) T) (source : Pf Γ (Atoms.EqLogic.active (targetSite α) p u x) T) :
    Pf Γ (Atoms.EqLogic.active (sourceSite α R S) c u x) (2*T+221) := by
  refine moveActive (A:=targetSite α) (V:=sourceSite α R S) (p:=p) (q:=c) ?_ (validCutAt i vp cut) source
  intro m Δ f j y z row tag _ py
  have n := carry j names
  have a := carry j desc
  rw [Line.rename_comp,SetArithmetic.two_map] at n
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a
  have h := tagValid (S:=f S) (x:=f x) (u:=f u) (y:=y) (z:=z)
    (comp i j) n (carry j nx) row tag
  refine ⟨pad h (by decide),?_⟩
  let P := HF.Formula.mem y (f (α 3))
  have v := (Hit.mk cut (small (dep_cut ..))).shiftCut j
  have k : Pf Δ (Order.describes edgeF (f R) (f (α 9))) (T+48) := a
  have t := crossDown (x:=f p) (y:=y) (c:=f c) (R:=f R) (comp (comp i j) (push _ P))
    (extra P k) (extra P (carry j vp)) (extra P v.pf)
    (get List.mem_cons_self) (pad (extra P py) (by decide))
  exact shortCut h t (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)

theorem activityUp (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vp : Pf Γ (.mem p (α 14)) T) (cut : Pf Γ (cutF p (α 9) c) 24)
    (source : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) c u x) T) :
    Pf Γ (Atoms.EqLogic.active (targetSite α) p u x) (2*T+221) := by
  refine moveActive (A:=sourceSite α R S) (V:=targetSite α) (p:=c) (q:=p) ?_ (pad vp (by decide)) source
  intro m Δ f j y z _ _ vy cy
  have a := carry j desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a
  have v := (Hit.mk cut (small (dep_cut ..))).shiftCut j
  have t := crossUp (x:=f p) (y:=y) (c:=f c) (R:=f R) (comp i j)
    a (carry j vp) v.pf (pad vy (by decide)) (pad cy (by decide))
  exact ⟨crossValid (x:=f p) (y:=y) (comp i j) (carry j vp) (pad vy (by decide)),pad t (by decide)⟩

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end

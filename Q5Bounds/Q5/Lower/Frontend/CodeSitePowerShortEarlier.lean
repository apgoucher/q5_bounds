import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortBase
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortArc
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortInjectLow

/-! Recover the two ground coordinates of a decision tag and its
readiness certificate within the move allowance. Then obtain every
earlier comparison from coverage of checked history readings. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Tight
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Inject (pairRename)
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {p q z s t b y a v u r x : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open Search.Reflection
open Decide (carryCheck)
variable {c : Fin n}

/-- A forced pair with three checked names has the given ground
coordinates. We can continue in a further extension with both equalities. -/
theorem coordinates (C : Rules Γ w) (same : Pf Γ (Same.allChecks w) (2^246+31))
    (vp : Pf Γ (Force.valid w p) 512)
    (cs : Pf Γ (checkAt s x) 2000) (ct : Pf Γ (checkAt t y) 2000)
    (cc : Pf Γ (checkAt c z) 2000)
    (pr : Pf Γ (ordered a b z) 24) (act : Pf Γ (pairAt w p s t c) (2^246))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f a) (f x)) (2^247+1) →
      Pf Δ (.eq (f b) (f y)) (2^247+1) → Pf Δ .bot e) :
    Pf Γ .bot (max e (2^247+2^246+2^245)+28000) := by
  let d := max e (2^247+2^246+2^245)
  refine pad (withCheck (Q:=.bot) (d:=d+27900) C.checks a (of_decide_eq_true rfl) ?_)
    (by unfold d; omega)
  intro m Δ f k u cu
  refine pad (withCheck (Q:=.bot) (d:=d+27800) (C.checks.map k) (f b)
    (of_decide_eq_true rfl) ?_) (by omega)
  intro o Θ g l v cv
  have kl := comp k l
  let P := checkAt (g (f c)) (g (f z))
  have add := Force.addContext Θ P
  have j := comp kl add
  have D := C.map j
  have q := carryValid j vp
  have left := pad (Inject.checkPairTight D.A D.E D.O D.pair D.zero D.uniq q
    (pad (carryCheck (comp l add) cu) (by decide)) (pad (carryCheck add cv) (by decide))
    (get List.mem_cons_self) (carry j pr))
    (show _ ≤ 2^247+2^246+2^245+26600 by decide)
  have right := carry j act
  rw [pairRename] at right
  have cmp : Pf (P :: Θ) .bot (d+27700) := by
    refine pad (Inject.injectLow (e:=e) D.A D.O q left right ?_) (by unfold d; omega)
    intro m' Ξ h i r vr _ eq1 eq2
    have all := comp j i
    have sa := sameMap all same
    have vr' := pad vr (by decide : 512 ≤ Force.T)
    have ca := carryCheck (comp (comp l add) i) cu
    have cb := carryCheck (comp add i) cv
    have one := Same.toGround sa vr' (pad ca (by decide)) (pad (carryCheck all cs) (by decide))
    have two := Same.toGround sa vr' (pad cb (by decide)) (pad (carryCheck all ct) (by decide))
    exact go all (pad (ap one eq1) (by decide)) (pad (ap two eq2) (by decide))
  exact pad (Greatest.Permutation.cite (Q:=.bot) (carryCheck kl cc)
    ((Decide.checkDepth ..).trans (by decide)) (of_decide_eq_true rfl) cmp) (by omega)

end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Tight
end

/-! The decision component of a history step, read back at a
ground index and a ground value. -/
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

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing.Dependent.Transition (validStep validPrefix prefixArgs carryPrefix refinePrefix)
open HeadForcing.Dependent.Transition.Short (belowLink carryLink)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
variable {A : QuotientRows.Args n} {J I F : Fin n}
attribute [local irreducible] checkAt

open HeadForcing.Dependent.Transition (pairAt)
open HeadForcing.Dependent.Transition.Short (Rules sameMap)
open HeadForcing.Dependent.Transition.Short.Tight (coordinates)
open HeadForcing.Dependent.Transition.Short.Inject (pairRename)
namespace MixedHistory

private theorem transferReady (E : Order.EqEnv Γ)
    (hj : Pf Γ (.eq j a) (2^247+1)) (hx : Pf Γ (.eq x b) (2^247+1))
    (r : Pf Γ (ready w u σ y j x) 72) : Pf Γ (ready w u σ y a b) (2^247+12300) := by
  let P : HF.Formula 8 := ready ⟨2,3,4⟩ 5 6 7 0 1
  let τ : Fin 6 → Fin n :=
    Fin.cases w.carrier (Fin.cases w.order (Fin.cases w.names (three u σ y)))
  have sz : depth P ≤ 1000 := (readySize _ _ _ _ _ _).trans (by decide)
  have q : Pf Γ (rename (Fin.cases j (Fin.cases x τ)) P) 72 := by
    unfold P
    rw [readyMap]
    exact r
  have v := Greatest.Permutation.changeTwo E P sz τ hj hx q
  unfold P at v
  rw [readyMap] at v
  exact pad v (by decide)

private abbrev budget := 2^247+2^246+2^245

private theorem fromDecision (R : Rules Γ A.head)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31)) (vp : Pf Γ (Force.valid A.head p) 512)
    (cj : Pf Γ (checkAt J j) 2000) (cx : Pf Γ (checkAt Y x) 2000)
    (cc : Pf Γ (checkAt c z) 2000)
    (dec : Pf Γ (QuotientRows.payload .decides A q z) 72)
    (act : Pf Γ (pairAt A.head p J Y c) (2^246))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (ready (A.w.map f) (f A.u) (f A.σ) (f A.y) (f j) (f x)) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max e budget+28400) := by
  have t := Hit.mk dec (QuotientRows.payloadSize .decides A q z)
  unfold QuotientRows.payload at t
  refine pad (Union.single (Q:=.bot) (d:=max e budget+28300) t
    (of_decide_eq_true rfl) ?_) (by unfold budget; omega)
  intro Δ₁ i k _
  refine pad (Union.single (Q:=.bot) (d:=max e budget+28200) k
    (of_decide_eq_true rfl) ?_) (by unfold budget; omega)
  intro Δ₂ l h _
  have il := comp i l
  have act' := carry il act
  rw [pairRename] at act'
  unfold QuotientRows.decidesAt at h
  refine pad (coordinates (e:=max e budget+40) (R.map il) (sameMap il same)
    (carryValid il vp) (carryCheck il cj) (carryCheck il cx) (carryCheck il cc)
    h.left.pf act' ?_) (by unfold budget; omega)
  intro m Δ f r he hf
  have ir := comp il r
  have poss := carry r h.right.right.right.pf
  rw [readyMap] at poss
  have g := transferReady (R.E.map ir) he hf poss
  refine pad (Greatest.Permutation.cite (Q:=.bot) (e:=e) g
    ((readySize ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by unfold budget; omega)
  exact go (comp ir (Force.addContext Δ
    (ready (A.w.map (f ∘ Fin.succ ∘ Fin.succ)) (f A.u.succ.succ)
      (f A.σ.succ.succ) (f A.y.succ.succ) (f j.succ.succ) (f x.succ.succ))))
    (get List.mem_cons_self)

private theorem fromTag (R : Rules Γ A.head) (N : Names Γ A X U B T)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31)) (vp : Pf Γ (Force.valid A.head p) 512)
    (cj : Pf Γ (checkAt J j) 2000) (cx : Pf Γ (checkAt Y x) 2000)
    (tag : Pf Γ (Link A.head p T J Y) (2^240))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (ready (A.w.map f) (f A.u) (f A.σ) (f A.y) (f j) (f x)) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max e budget+29400) := by
  refine pad (HeadForcing.Dependent.Transition.Short.openLink
    (e:=max e budget+29100) R vp tag ?_) (by unfold budget; omega)
  intro m Δ f k q c vq _ act pair
  obtain ⟨_,_,_,_,_,tab⟩ := (N.map k).decisions
  refine pad (QuotientRows.decode (A:=A.map f) (Q:=.bot) (d:=max e budget+28400)
    tab (R.E.map k) act (of_decide_eq_true rfl) ?_) (by unfold budget; omega)
  intro r Ξ g l y z _ _ cc law
  have kl := comp k l
  have hit := carry l pair
  rw [pairRename] at hit
  exact fromDecision (A:=A.map (g ∘ f)) (e:=e) (R.map kl) (sameMap kl same)
    (carryValid l vq) (carryCheck kl cj) (carryCheck kl cx) cc law hit
    (fun i => go (comp kl i))

theorem stepReady (R : Rules Γ A.head) (N : Names Γ A X U B T)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31)) (vp : Pf Γ (Force.valid A.head p) 512)
    (cj : Pf Γ (checkAt J j) 2000) (cx : Pf Γ (checkAt Y x) 2000)
    (yes : Pf Γ (StepAt A.head p J s Y U B T D) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (ready (A.w.map f) (f A.u) (f A.σ) (f A.y) (f j) (f x)) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e budget)+29700) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at yes
  refine pad (HeadForcing.Normal.takeRight (e:=max e budget+29600)
    R.O vp (by decide +kernel) yes ?_) (by unfold budget; omega)
  intro m Δ f k r vr _ body
  refine pad (HeadForcing.Normal.takeRight (e:=max e budget+29500)
    (R.O.map k) (pad vr (by decide)) (by decide +kernel) body ?_) (by unfold budget; omega)
  intro o Ξ g l q vq _ tail
  have kl := comp k l
  refine pad (HeadForcing.Dependent.openBoth (a:=entry (5:Fin 7) 1 0)
    (e:=max e budget+29400) (R.O.map kl) (pad vq (by decide)) .arrow
    (by decide +kernel) tail ?_) (by unfold budget; omega)
  intro b Θ h i a va _ link _
  have all := comp kl i
  erw [HeadForcing.Dependent.Transition.Short.linkSlots (w:=A.head.map (h ∘ g ∘ f))] at link
  exact fromTag (A:=A.map (h ∘ g ∘ f)) (e:=e) (R.map all) (N.map all) (sameMap all same) (pad va (by decide))
    (carryCheck all cj) (carryCheck all cx) link (fun j => go (comp all j))

end MixedHistory

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

/-! Reading an entry of a good history produces a ground condition and a
stronger head below its projection. Both checks are retained at that head. -/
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

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing.Dependent.Transition (validStep validPrefix prefixArgs carryPrefix refinePrefix)
open HeadForcing.Dependent.Transition.Short (belowLink carryLink)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
variable {A : QuotientRows.Args n} {J I F : Fin n}
attribute [local irreducible] checkAt

namespace MixedHistory

theorem step (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ok : Pf Γ (GoodAt w p a s U B T D) d)
    (hi : Pf Γ (memAt w p j a) (2^246))
    (read : Pf Γ (Link w p s j y) (2^246)) :
    Pf Γ (StepAt w p j s y U B T D) (max d (2^246) + 14) := by
  unfold GoodAt validPrefix HeadForcing.Dependent.Transition.good at ok
  have b := everyAt (by decide +kernel) ok j
  have pp := ap (O.refl p) vp
  have m : Pf Γ (tr p w.carrier w.order (Fin.cases j (prefixArgs a s U B T D))
      (.mem 0 1)) (2^246) := hi
  have h := everyAt (by decide +kernel) (applyAt (by decide +kernel) b vp pp m) y
  let ρ : Fin 8 → Fin n := Fin.cases y (Fin.cases j (prefixArgs a s U B T D))
  have r : Pf Γ (tr p w.carrier w.order ρ (entry 3 1 0)) (2^246) := by
    rw [HeadForcing.Dependent.Transition.Short.linkSlots (w:=w)]
    exact read
  have u := applyAt (by decide +kernel) h vp pp r
  let g : Fin 7 → Fin 8 := Fin.cases 0 (Fin.cases 1 (Fin.cases 3 (Fin.cases 4 (three 5 6 7))))
  change Pf Γ (tr p w.carrier w.order ρ (rename g validStep)) _ at u
  rw [reindex] at u
  have v : ρ ∘ g = Fin.cases y (prefixArgs j s U B T D) := by
    funext k
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))) k
  rw [v] at u
  exact pad u (by omega)

theorem replace (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (hi : Pf Γ (eqAt w p j J) (2^245)) (hy : Pf Γ (eqAt w p y Y) (2^245))
    (read : Pf Γ (Link w p s j y) d) :
    Pf Γ (Link w p s J Y) (max d (2^246) + 1) := by
  have refl := pad (ap (A.here.refl p s) vp) (show _ ≤ 2^245+4 by decide)
  have eq : EqualAt Γ w p (three s j y) (three s J Y) (2^245+4) :=
    ⟨Fin.cases refl (Fin.cases (pad hi (by decide))
      (Fin.cases (pad hy (by decide)) (fun i => i.elim0))),
     Fin.cases refl (Fin.cases (HeadForcing.Dependent.Transition.Short.Inject.flipEq A vp hi)
      (Fin.cases (HeadForcing.Dependent.Transition.Short.Inject.flipEq A vp hy)
        (fun i => i.elim0)))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (eq.transfer A vp (by decide) sm) read) (by omega)

theorem admitted (O : Force.Preorder Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512) (vq : Pf Γ (Force.valid A.head q) 48)
    (pq : Pf Γ (edge A.head p q) 4096)
    (yes : Pf Γ (QuotientRows.payload .member A q x) 72)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (Force.valid (A.w.map f) (f x)) 512 →
      Admits Δ (A.head.map f) (f A.θ) (f p) (f x) (2^239) → Pf Δ .bot d) :
    Pf Γ .bot (max 96 d + 48) := by
  have a := Hit.mk yes (QuotientRows.payloadSize .member A q x)
  change Hit Γ (QuotientRows.activeAt A q x) 72 at a
  unfold QuotientRows.activeAt QuotientRows.feeds at a
  refine Union.single (Q:=.bot) (d:=d) a.right (of_decide_eq_true rfl) ?_
  intro Δ j b _
  have z : Pf Δ (Force.valid (A.head.map Fin.succ) 0) 512 := pad b.right.left.pf (by decide)
  have h := chainJoin (O.map j) z (pad (carryValid j vq) (by decide))
    (carryValid j vp) (carryEdge j pq) b.right.right.pf
  exact go j (pad (carryValid j a.left.pf) (by decide))
    ⟨0,pad b.left.pf (by decide),z,pad h (by decide)⟩

private theorem selected (N : Names Γ A X U B T) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ A.head)
    (vq : Pf Γ (Force.valid A.head q) 512) (qp : Pf Γ (edge A.head q p) (2^239+6))
    (act : Pf Γ (Atoms.EqLogic.active A.head q Y U) 512)
    (eq : Pf Γ (eqAt A.head q y Y) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x Y, Pf Δ (Force.valid (A.head.map f) q) 512 →
        Pf Δ (edge (A.head.map f) q (f p)) (2^239+6) →
        Pf Δ (Force.valid (A.w.map f) x) 512 →
        Admits Δ (A.head.map f) (f A.θ) q x (2^239) →
        Pf Δ (checkAt Y x) 2000 → Pf Δ (eqAt (A.head.map f) q (f y) Y) 512 →
        Pf Δ .bot e) : Pf Γ .bot (max (2^245) e+800) := by
  obtain ⟨_,_,tab⟩ := N.domain
  refine pad (QuotientRows.decode (Q:=.bot) (d:=max 96 e+48) tab E
    act (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f k r x vl ql cx law
  refine admitted (A:=A.map f) (d:=e) (p:=f q) (q:=r) (x:=x)
    (O.map k) (carryValid k vq) vl ql law ?_
  intro l Ξ g j vx below
  have all := comp k j
  exact go all (g (f q)) (g x) (g (f Y)) (carryValid all vq) (carryEdge all qp)
    vx below (carryCheck j cx) (carryEq all eq)

section
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt eqAt

theorem value (N : Names Γ A X U B T) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (yes : Pf Γ (StepAt A.head p j s y U B T t) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x Y, Pf Δ (Force.valid (A.head.map f) q) 512 →
        Pf Δ (edge (A.head.map f) q (f p)) (2^239+6) →
        Pf Δ (Force.valid (A.w.map f) x) 512 →
        Admits Δ (A.head.map f) (f A.θ) q x (2^239) →
        Pf Δ (checkAt Y x) 2000 → Pf Δ (eqAt (A.head.map f) q (f y) Y) 512 →
        Pf Δ .bot e) : Pf Γ .bot (max (max d (2^245)) e+1200) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at yes
  refine pad (HeadForcing.Normal.takeMember (e:=max (2^245) e+1100) (j:=0) (u:=3)
    D O vp (by decide +kernel) yes ?_) (by omega)
  intro m Δ f k r vr rp mem _
  have v : Pf Δ (Force.valid (A.head.map f) r) 512 := pad vr (by decide)
  have t := O.map k
  refine pad (Foundation.witness (q:=r) (k:=max (2^245) e+800)
    (w:=A.head.map f) (x:=f y) (y:=f U) mem (pad v (by decide))
    (pad (ap (t.refl r) v) (by decide : _ ≤ 2^239)) ?_) (by omega)
  intro o Ξ g l q Y vq qr act eq
  have kl := comp k l
  have up := carryValid kl vp
  have ur := carryValid l v
  have rp' := carry l rp
  have qp := chainJoin (O.map kl) up ur vq qr rp'
  refine selected (e:=e) (p:=g (f p)) (q:=q) (y:=g (f y)) (Y:=Y)
    (N.map kl) (E.map kl) (O.map kl) vq (pad qp (by decide)) act eq ?_
  intro m' Δ' f' j
  exact go (comp kl j)

end

section
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- Every ground row whose selector witnesses this checked history entry
is covered at that selector. The comparison is required only on the
actual interval of indices of the history. -/
def Protect (Γ : List (HF.Formula n)) (A : QuotientRows.Args n) (i v s z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ j J q x Y, Pf Δ (.mem j (f i)) 24 → Pf Δ (checkAt J j) 24 →
      Pf Δ (Force.valid (A.head.map f) q) 512 →
      Pf Δ (edge (A.head.map f) q (f v)) (2^240) →
      Pf Δ (Force.valid (A.w.map f) x) 512 → Pf Δ (checkAt Y x) 2000 →
      Admits Δ (A.head.map f) (f A.θ) q x (2^239) →
      Pf Δ (Link (A.head.map f) q (f s) J Y) 512 →
      Pf Δ (covers (A.w.map f) (f z) q x) (2^244)

theorem Protect.map (h : Protect Γ A i v s z) (k : Force.extend f Γ Δ) :
    Protect Δ (A.map f) (f i) (f v) (f s) (f z) := fun j => h (comp k j)

theorem descendLink (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) d) (l : Pf Γ (Link w p B x y) e) :
    Pf Γ (Link w q B x y) (max d (max e (2^239)) + 1503) := by
  let P := edge w q p
  have k := Force.addContext Γ P
  have h := belowLink (O.map k) (carryValid k vp) (carryValid k vq)
    (get List.mem_cons_self) (carryLink k l)
  have sz : depth (Link w q B x y) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) q
      w.carrier w.order (three B x y)).trans (by decide +kernel)
  exact pad (Greatest.Permutation.cite qp (of_decide_eq_true rfl) (sz.trans (by decide)) h)
    (by omega)

private theorem Protect.useAt (L : Protect Γ A i v s z)
    (hj : Pf Γ (.mem j i) 24) (cj : Pf Γ (checkAt J j) 24)
    (vq : Pf Γ (Force.valid A.head q) 512)
    (qv : Pf Γ (edge A.head q v) (2^240))
    (vx : Pf Γ (Force.valid A.w x) 512) (cx : Pf Γ (checkAt Y x) 2000)
    (below : Admits Γ A.head A.θ q x (2^239))
    (link : Pf Γ (Link A.head q s J Y) (2^247))
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (covers A.w z q x) (2^244) → Pf Δ .bot e) :
    Pf Γ .bot (max e (2^247)+100) := by
  let P := Link A.head q s J Y
  have k := Force.addContext Γ P
  have cv := L k j J q x Y (Order.extra P hj) (Order.extra P cj)
    (Order.extra P vq) (Order.extra P qv) (Order.extra P vx) (Order.extra P cx)
    (below.map k) (get List.mem_cons_self)
  have sz : depth P ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) q
      A.C A.R (three s J Y)).trans (by decide +kernel)
  exact pad (Greatest.Permutation.cite (Q:=.bot) link (sz.trans (by decide))
    (of_decide_eq_true rfl) (go k cv)) (by omega)

theorem Protect.actual (L : Protect Γ A i v s z) (N : Names Γ A X U B T)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (vv : Pf Γ (Force.valid A.head v) 512)
    (vp : Pf Γ (Force.valid A.head p) 512) (pv : Pf Γ (edge A.head p v) (2^239))
    (ca : Pf Γ (checkAt a i) 24) (ok : Pf Γ (GoodAt A.head v a s U B T t) (2^247))
    (hi : Pf Γ (memAt A.head p j a) (2^245+4))
    (read : Pf Γ (Link A.head p s j y) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x Y, Pf Δ (Force.valid (A.head.map f) q) 512 →
        Pf Δ (edge (A.head.map f) q (f p)) (2^240) →
        Pf Δ (Force.valid (A.w.map f) x) 512 →
        Admits Δ (A.head.map f) (f A.θ) q x (2^239) →
        Pf Δ (checkAt Y x) 2000 → Pf Δ (eqAt (A.head.map f) q (f y) Y) 512 →
        Pf Δ (covers (A.w.map f) (f z) q x) (2^244) → Pf Δ .bot e) :
    Pf Γ .bot (max e (2^247)+5000) := by
  have law := step O vp (refinePrefix O vv vp pv ok) (pad hi (by decide)) (pad read (by decide))
  refine pad (HeadForcing.Normal.readMember (e:=max e (2^247)+4600)
    E O vp (pad ca (by decide)) hi ?_) (by omega)
  intro m Δ f k r j' J vr rp mem cj eq
  have b := O.map k
  have sz : depth validStep ≤ 140 := by decide +kernel
  have act := carryAt (a:=validStep) k law
  have m₀ : f ∘ Fin.cases y (prefixArgs j s U B T t) =
      Fin.cases (f y) (prefixArgs (f j) (f s) (f U) (f B) (f T) (f t)) := by
    rw [← HeadForcing.Dependent.Transition.prefixMap]
    exact funext (Fin.cases rfl (fun _ => rfl))
  rw [m₀] at act
  have act' := descend (a:=validStep) b .arrow sz (carryValid k vp) vr (pad rp (by decide)) act
  refine pad (value (e:=max e (2^247)+100) (j:=f j) (s:=f s) (y:=f y) (t:=f t)
    (N.map k) (E.map k) b (D.map k) vr act' ?_) (by omega)
  intro o Ξ g l q x Y vq qr vx below cx eq'
  have kl := comp k l
  have a₀ := O.map kl
  have h := D.map kl
  have vp' := carryValid kl vp
  have vr' := carryValid l vr
  have rp' := carryEdge l rp
  have qp := chainJoin a₀ vp' vr' vq qr rp'
  have qv := chainJoin a₀ (carryValid kl vv) vp' vq qp (carryEdge kl pv)
  have eq₀ := carryEq l eq
  have ix := h.lowerEq vr' vq qr eq₀
  have atQ := descendLink a₀ vp' vq qp (carryLink kl read)
  have ground := replace h vq (pad ix (by decide)) (pad eq' (by decide)) atQ
  have ix' := carry l mem
  have cj' := carryCheck l cj
  refine Protect.useAt (e:=e) (L.map kl) ix' cj' vq (pad qv (by decide))
    vx cx below (pad ground (by decide)) ?_
  intro Λ add cv
  have all := comp kl add
  have vq' := carryValid add vq
  have vx' := carryValid add vx
  have cx' := carryCheck add cx
  have below' := below.map add
  have eq'' := carryEq add eq'
  have qp' := carry add qp
  exact go all q x Y vq' (pad qp' (by decide)) vx' below' cx' eq'' cv

end

private def reject : HF.Formula 3 :=
  .all ((andF (op 2 3 0) (.mem 0 1)).imp .bot)

private abbrev Deny (w : Site n) (p B x y : Fin n) :=
  tr p w.carrier w.order (three B x y) reject

private theorem refute (k : Force.extend f Γ Δ) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) {q : Fin m}
    (vq : Pf Δ (Force.valid (w.map f) q) 512)
    (qp : Pf Δ (edge (w.map f) q (f p)) (2^240)) (no : Pf Γ (Deny w p B x y) 0)
    (yes : Pf Δ (Link (w.map f) q (f B) (f x) (f y)) d) :
    Pf Δ .bot (max d (2^241) + 12) := by
  let P := edge (w.map f) q (f p)
  have j := Force.addContext Δ P
  have h := comp k j
  have v := carryValid j vq
  have a := carryAt h no
  rw [SetArithmetic.three_map] at a
  have sz : depth reject ≤ 140 := by decide +kernel
  have neg := descend (a:=reject) (O.map h) (.every .arrow) sz (carryValid h vp) v
    (get List.mem_cons_self) a
  have pos := carryLink j yes
  change Pf (P :: Δ) (tr q (f w.carrier) (f w.order) (three (f B) (f x) (f y))
    (reject.imp .bot)) _ at pos
  have r := applyAt (by decide +kernel) pos v (ap ((O.map h).refl q) v) neg
  exact pad (Greatest.Permutation.cite qp (of_decide_eq_true rfl)
    (Q:=.bot) (of_decide_eq_true rfl) r) (by omega)

private theorem post (N : Names Γ A X U B T) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (high : Force.Preorder Γ A.w) (vp : Pf Γ (Force.valid A.head p) 512)
    (vx : Pf Γ (Force.valid A.w x) 512) (vz : Pf Γ (Force.valid A.w z) 512)
    (xz : Pf Γ (edge A.w x z) (2^239)) (cx : Pf Γ (checkAt c x) 0)
    (active : Admits Γ A.head A.θ p x (2^245))
    (vy : Pf Γ (Force.valid A.w y) 512) (cy : Pf Γ (checkAt Y y) 2000)
    (other : Admits Γ A.head A.θ p y (2^239))
    (eq : Pf Γ (eqAt A.head p b Y) 512) (cov : Pf Γ (covers A.w z p y) (2^244)) :
    Pf Γ (Link A.head p B c b) (2^247+2^246+2^245+35000) := by
  obtain ⟨l,cl,vl,pl⟩ := active
  obtain ⟨r,cr,vr,pr⟩ := other
  have arc : Arc Γ A.head A.w A.w.carrier A.θ p x y (2^246) := by
    refine ⟨vx,vy,⟨l,cl,vl,pad pl (by decide)⟩,⟨r,cr,vr,pad pr (by decide)⟩,?_⟩
    intro m Δ f k t vt tx tp
    have tz := chainJoin (high.map k) (carryValid k vz) (carryValid k vx)
      vt tx (carryEdge k xz)
    let P := covers (A.w.map f) (f z) (f p) (f y)
    have v := useCover (w:=A.w.map f) (q:=f z) (a:=f p) (s:=f y)
      (get (Γ:=P :: Δ) List.mem_cons_self) (Order.extra P vt)
      (Order.extra P tz) (Order.extra P tp)
    exact pad (v.inlineProof (carry k cov)) (by decide)
  let P := checkAt Y y
  have k := Force.addContext Γ P
  have pos := (N.map k).below.publish (d:=max (2^246) 512+180) (paid.map k)
    (O.map k) (D.map k) (carryValid k vp) (carryValid k vx) (carryValid k vy)
    (pad (carryCheck k cx) (by decide)) (get List.mem_cons_self)
    (by
      intro m Δ f j l o
      exact QuotientRows.arcPayload (A:=A.map f) (arc.map (comp k j)) o)
  have h := pos.inlineProof cy
  exact pad (replace D vp (pad (ap (D.here.refl p c) vp) (by decide))
    (pad (D.symmetry vp eq) (by decide)) h) (by decide)

section
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem finish (L : Protect Γ A i v s z) (N : Names Γ A X U B T)
    (paid : Receipt Γ) (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (high : Force.Preorder Γ A.w) (vv : Pf Γ (Force.valid A.head v) 512)
    (ca : Pf Γ (checkAt a i) 24) (ok : Pf Γ (GoodAt A.head v a s U B T Y) (2^247))
    (vz : Pf Γ (Force.valid A.w z) 512) (vq : Pf Γ (Force.valid A.head q) 512)
    (vx : Pf Γ (Force.valid A.w x) 512) (cut : Pf Γ (cutF x A.θ q) 512)
    (xz : Pf Γ (edge A.w x z) (2^239)) (cx : Pf Γ (checkAt c x) 0)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (pq : Pf Γ (edge A.head p q) (2^239)) (pv : Pf Γ (edge A.head p v) (2^239))
    (idx : Pf Γ (memAt A.head p u a) (2^245+4))
    (link : Pf Γ (Link A.head p s u b) (2^245))
    (no : Pf Γ (Deny A.head p B c b) 0) :
    Pf Γ .bot (2^247+2^246+2^245+50000) := by
  refine pad (Protect.actual L (e:=2^247+2^246+2^245+36000) N
    paid.basis.ords.ground.equality O D vv vp pv ca ok idx link ?_) (by decide)
  intro m Δ f k t y Y' vt tp vy live cy eq cv
  have tq := chainJoin (O.map k) (carryValid k vq) (carryValid k vp) vt tp (carryEdge k pq)
  have ct := carry k cut
  rw [Order.Compose.renCut] at ct
  have yes := post (N.map k) (paid.map k) (O.map k) (D.map k)
    (high.map k) vt (carryValid k vx) (carryValid k vz)
    (carryEdge k xz) (carryCheck k cx)
    ⟨_,ct,carryValid k vq,pad tq (by decide)⟩ vy cy live eq cv
  exact pad (refute k O vp vt tp no yes) (by decide)

end

private theorem viaDeny
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 →
        Pf Δ (edge (w.map f) q (f p)) 512 →
        Pf Δ (Deny (w.map f) q (f B) (f x) (f y)) 0 → Pf Δ .bot e) :
    Pf Γ (Link w p B x y) (e+10) := by
  change Pf Γ (tr p w.carrier w.order (three B x y) (reject.imp .bot)) _
  apply introAt _ (by decide +kernel)
  intro m Δ f k q vq qp no
  rw [SetArithmetic.three_map] at no
  exact go k q (pad vq (by decide)) (pad qp (by decide)) no

section
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt eqAt

theorem Protect.asLower (L : Protect Γ A i v s z) (N : Names Γ A X U B T)
    (paid : Receipt Γ) (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (high : Force.Preorder Γ A.w) (vv : Pf Γ (Force.valid A.head v) 512)
    (ca : Pf Γ (checkAt a i) 24) (ok : Pf Γ (GoodAt A.head v a s U B T Y) (2^247))
    (vz : Pf Γ (Force.valid A.w z) 512) (cz : Pf Γ (cutF z A.θ v) 512)
    (zt : Pf Γ (edge A.w z t) (2^244)) :
    Lower Γ A.head A.w A.θ v a s t B z := by
  refine ⟨vz,cz,zt,?_⟩
  intro m Δ f k q x X' vq qv vx cut xz cx l Ξ g j r u b vr rq hi read
  refine pad (viaDeny (w:=A.head.map (g ∘ f)) (p:=r) (B:=g (f B))
    (x:=g X') (y:=b) (e:=2^247+2^246+2^245+50000) ?_) (by decide)
  intro o Θ c a' p vp' pr no
  have kj := comp k j
  have ja := comp j a'
  have all := comp kj a'
  have o₁ := O.map all
  have d₁ := D.map all
  have vr' := carryValid a' vr
  have vq' := carryValid ja vq
  have vv' := carryValid all vv
  have rq' := carryEdge a' rq
  have qv' := carryEdge ja qv
  have hi' := carryMem a' hi
  have read' := carryLink a' read
  have pq := chainJoin o₁ vq' vr' vp' pr rq'
  have pv := chainJoin o₁ vv' vq' vp' pq qv'
  have idx := lower d₁ vr' vp' pr hi'
  have link := belowLink o₁ vr' vp' (pad pr (by decide)) read'
  have vx' := carryValid ja vx
  have xz' := carryEdge ja xz
  have cx' := carryCheck ja cx
  have ct := carry ja cut
  rw [Order.Compose.renCut] at ct
  exact finish (L.map all) (N.map all) (paid.map all) o₁ d₁ (high.map all) vv'
    (carryCheck all ca) (carryPrefix all ok) (carryValid all vz) vq'
    vx' ct xz' cx' vp'
    (pad pq (by decide)) (pad pv (by decide)) (pad idx (by decide)) (pad link (by decide)) no

end

/-- The only ground obligation for the short case. -/
def Mixing (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T},
    Query Ω Γ α θ H u β M t y σ C R κ p X D →
    Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T →
    ∀ i a s v, (Pf Γ (.mem i σ) 24 ∨ i = σ) → Pf Γ (checkAt a i) 24 →
      Pf Γ (.mem v C) 512 → Pf Γ (entry R v p) (2^239+18) →
      Pf Γ (History ⟨C,R,α 16⟩ v a X s) (2^247) →
      Pf Γ (GoodAt ⟨C,R,α 16⟩ v a s U B T D) (2^247) →
    ∀ {e : Nat}, (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ z,
        Pf Δ (Force.valid (targetSite (f ∘ α)) z) 512 →
        Pf Δ (cutF z (f θ) (f v)) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) z (f t)) (2^244) →
        Protect Δ ⟨f C,f R,f θ,targetSite (f ∘ α),f u,f σ,f y⟩
          (f i) (f v) (f s) z → Pf Δ .bot e) →
      Pf Γ .bot (max moveBudget e + 2^244)

theorem Mixing.short (k : Mixing Ω) : ShortClosure Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names i a s v hi ca vv vp hist ok e go
  refine k h names i a s v (.inl hi) ca vv vp hist ok ?_
  intro m Δ f j z vz cz zt bound
  have u := h.map j
  exact go j z (Protect.asLower bound (names.map j) u.paid u.order u.data
    (Union.preorderAt u.scope) (carry j vv) (carryCheck j ca)
    (carryPrefix j ok) vz cz zt)

end MixedHistory

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

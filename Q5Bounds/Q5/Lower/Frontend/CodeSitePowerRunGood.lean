import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRunRule
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRunBase
import Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRowRank

/-! # Comparing entries and changing the history of a step

Use checked names to reduce the ordinal calculation to the ground theory.
Forced equality transports the premises and the resulting step. -/

set_option pp.maxSteps 1500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid checkAt)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open Decide (carryCheck)
open HeadForcing.Dependent (Link History nextLaw)
open HeadForcing.Dependent.Transition (GoodAt StepAt prefixArgs prefixMap validStep validPrefix)
open HeadForcing.Dependent.Transition.Short (Rules linkSlots carryLink belowLink)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U B T D u v t x y z i j a b c I J p q r s κ σ X Y : Fin n}

namespace RunProof
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

theorem checkedMember (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt I i) 512) (cj : Pf Γ (checkAt J j) 512)
    (ji : Pf Γ (.mem j i) 512) : Pf Γ (memAt w p J I) (2^245) := by
  have z := Decide.Graph.realiseAt w p C.E C.pair C.zero C.uniq ci ji cj
  exact pad (Decide.childMember C.A vp z) (by decide)

theorem smaller (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula i) 128)
    (ci : Pf Γ (checkAt I i) 512) (cj : Pf Γ (checkAt J j) 512)
    (ji : Pf Γ (.mem j i) 24) (xj : Pf Γ (memAt w p x J) (2^245)) :
    Pf Γ (memAt w p x I) (2^245+3000) := by
  unfold memAt
  refine pad (Decide.regular (d:=2^245+2800) (σ:=two x I) C.A vp
    (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f a q vq qp no
  rw [SetArithmetic.two_map] at no
  have low := lower (C.A.map a) (carryValid a vp) vq qp (carryMem a xj)
  refine pad (HeadForcing.Normal.readMember (e:=2^245+2500) (C.E.map a) (C.O.map a)
    vq (carryCheck a cj) low ?_) (by decide)
  intro l Ξ g b r k K vr rq kj ck eq
  have z := comp a b
  have w' := C.map z
  have o := carry z ord
  rw [Order.Compose.renOrd] at o
  have ki := Order.Compose.trans o (carry z ji) kj
  have u := checkedMember w' vr (carryCheck z ci) (pad ck (by decide)) (pad ki (by decide))
  have m := Decide.transport w'.A vr (w'.A.symmetry vr eq)
    (ap (w'.A.here.refl _ _) vr) u
  have n := Decide.carryNotMem (w:=w.map f) (p:=q) (x:=f x) (y:=f I) b no
  exact pad (Decide.denyMem vr rq n m) (by decide)

section
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem readAtCheck (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p j J) 512)
    (l : Pf Γ (Link w p s j y) d) :
    Pf Γ (Link w p s J y) (max d (2^246)+1) := by
  have self (x : Fin n) : Pf Γ (eqAt w p x x) (2^245) :=
    pad (ap (A.here.refl p x) vp) (by decide)
  have eq : EqualAt Γ w p (three s j y) (three s J y) (2^245) :=
    ⟨Fin.cases (self s) (Fin.cases (pad same (by decide)) (fun _ => self y)),
     Fin.cases (self s) (Fin.cases (pad (A.symmetry vp same) (by decide)) (fun _ => self y))⟩
  have sz : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (eq.transfer A vp (by decide) sz) l) (by omega)

theorem stepFromCheck (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p j J) 512) (l : Pf Γ (StepAt w p J s y U B T D) d) :
    Pf Γ (StepAt w p j s y U B T D) (max d (2^246)+1) := by
  have self (x : Fin n) : Pf Γ (eqAt w p x x) (2^245) :=
    pad (ap (A.here.refl p x) vp) (by decide)
  have eq : EqualAt Γ w p (prefixArgs j s U B T D) (prefixArgs J s U B T D) (2^245) :=
    ⟨Fin.cases (pad same (by decide)) (fun k => self (prefixArgs j s U B T D k.succ)),
     Fin.cases (pad (A.symmetry vp same) (by decide)) (fun k => self (prefixArgs j s U B T D k.succ))⟩
  have sz : depth validStep ≤ 140 := by decide +kernel
  exact pad (ap ((eq.flip.fresh A vp y (by decide)).transfer A vp (by decide) sz) l) (by omega)

theorem stepValue (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p x y) (2^246)) (l : Pf Γ (StepAt w p i s x U B T D) d) :
    Pf Γ (StepAt w p i s y U B T D) (max d (2^246+10000)+1) := by
  have self (a : Fin n) : Pf Γ (eqAt w p a a) (2^246+4) :=
    pad (ap (A.here.refl p a) vp) (by decide)
  have rev := HeadForcing.Dependent.Transition.Short.Inject.flipEq A vp same
  have eq : EqualAt Γ w p (Fin.cases x (prefixArgs i s U B T D))
      (Fin.cases y (prefixArgs i s U B T D)) (2^246+4) :=
    ⟨Fin.cases (pad same (by decide)) (fun j => self (prefixArgs i s U B T D j)),
     Fin.cases rev (fun j => self (prefixArgs i s U B T D j))⟩
  have sz : depth validStep ≤ 140 := by decide +kernel
  exact pad (ap (eq.transfer A vp (by decide) sz) l) (by omega)
end

/-! # Moving a step to a history with the same earlier entries

Only the last clause of a step refers to the history. For that clause
we need an entry of the new history to imply the corresponding entry of
the old history. This implication is needed only below the step index. -/
open HeadForcing.Dependent (openBoth)
open HeadForcing.Dependent.Transition.Short (Earlier)
open Order.Compose.Joint.GuardRow (cutHere)

abbrev level := 2^246+2^243

def Includes (Γ : List (HF.Formula n)) (w : Site n) (p i a s : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q j z, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (edge (w.map f) q (f p)) 0 →
      Pf Δ (memAt (w.map f) q j (f i)) (2^245) →
      Pf Δ (Link (w.map f) q (f a) j z) 0 →
      Pf Δ (Link (w.map f) q (f s) j z) level

private theorem useIncludes (incl : Includes Γ w p i a s)
    (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) d) (m : Pf Γ (memAt w q j i) (2^245))
    (hit : Pf Γ (Link w q a j z) 0) :
    Pf Γ (Link w q s j z) (max d level + 3) := by
  have sm : depth (Link w q s j z) ≤ 430 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2)
      q w.carrier w.order (three s j z)).trans (by decide +kernel)
  have b := Force.addContext Γ (edge w q p)
  exact cutHere qp (of_decide_eq_true rfl) sm
    (incl b q j z (carryValid b vq) (get List.mem_cons_self) (carryMem b m) (carryLink b hit))

def past : HF.Formula 7 :=
  .all (.imp (.mem 0 2) (.all (.imp (entry 4 1 0) (entry 6 2 0))))

private theorem transferPast (incl : Includes Γ w p i a s)
    (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^241))
    (yes : Pf Γ (tr q w.carrier w.order (Fin.cases y (prefixArgs i s U B T D)) past) 0) :
    Earlier Γ w q i a B y (level+50) := by
  intro l Ξ g b r j z vr rq mem hit
  have hq := carryValid b vq
  have rp := chainJoin (o.map b) (carryValid b vp) hq vr rq (carryEdge b qp)
  have old : Includes Ξ (w.map g) (g p) (g i) (g a) (g s) :=
    fun k => incl (comp b k)
  have src := useIncludes old vr rp mem hit
  have u := carryAt b yes
  rw [stepSlots] at u
  unfold past at u
  have gmem := everyAt (by decide +kernel) u j
  let ρ : Fin 8 → Fin l := Fin.cases j (Fin.cases (g y) (prefixArgs (g i) (g s) (g U) (g B) (g T) (g D)))
  have m : Pf Ξ (tr r (g w.carrier) (g w.order) ρ (.mem 0 2)) (2^245) := mem
  have t := everyAt (by decide +kernel) (applyAt (by decide +kernel) gmem vr rq m) z
  have row : Pf Ξ (tr r (g w.carrier) (g w.order) (Fin.cases z ρ) (entry 4 1 0)) (level+3) := by
    erw [linkSlots (w:=w.map g)]
    exact src
  have ans := applyAt (by decide +kernel) t vr (ap ((o.map b).refl r) vr) row
  erw [linkSlots (w:=w.map g)] at ans
  exact pad ans (by decide)

section
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate
theorem transferStep (incl : Includes Γ w p i a s) (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (yes : Pf Γ (StepAt w p i s y U B T D) d) :
    Pf Γ (StepAt w p i a y U B T D) (max d level + 10000) := by
  refine pad (proveStep (e:=max d level + 9900) C.O (level+5000) ?_) (by omega)
  intro l Ξ g b t vt tp no
  have sz : depth validStep ≤ 140 := by decide +kernel
  have low := descend (a:=validStep) (C.O.map b) .arrow sz (carryValid b vp) vt
    (pad tp (by decide)) (carryStep b yes)
  have law := pad low (show _ ≤ max d (2^239)+1500 by omega)
  unfold validStep HeadForcing.Dependent.Transition.next at law
  refine pad (HeadForcing.Normal.takeMember (e:=level+9700) (j:=0) (u:=3)
    (C.A.map b) (C.O.map b) vt (by decide +kernel) law ?_) (by unfold level; omega)
  intro m Δ f k q vq qt active body
  have bk := comp b k
  have hq := pad vq (by decide : 0 ≤ 512)
  refine pad (openBoth (e:=level+9500) (C.O.map bk) hq .arrow
    (by decide +kernel) body ?_) (by unfold level; omega)
  intro m' Λ h t' r vr rq start tail
  have bkt := comp bk t'
  have hr := pad vr (by decide : 0 ≤ 512)
  refine pad (openBoth (e:=level+9200) (C.O.map bkt) hr .arrow
    (by decide +kernel) tail ?_) (by unfold level; omega)
  intro j Θ α e u vu ur meet old
  have te := comp t' e
  have ke := comp k te
  have all := comp b ke
  let F := α ∘ h ∘ f ∘ g
  have R := C.map all
  have hp := carryValid all vp
  have ht := carryValid ke vt
  have hq' := carry te hq
  have hr' := carry e hr
  have hu : Pf Θ (Force.valid (w.map F) u) 512 := pad vu (by decide)
  have uq := chainJoin R.O hq' hr' hu ur (carry e rq)
  have ut := chainJoin R.O ht hq' hu uq (carry te qt)
  have tp' := carryEdge ke tp
  have up := chainJoin R.O hp ht hu ut tp'
  have val := carryMem te active
  have mem := lower R.A hq' hu uq val
  erw [linkSlots (w:=w.map (h ∘ f ∘ g))] at start
  have first := carryLink e start
  have below := belowLink R.O hr' hu ur first
  erw [linkSlots (w:=w.map F)] at meet
  have inc : Includes Θ (w.map F) (F p) (F i) (F a) (F s) := fun z => incl (comp all z)
  change Pf Θ (tr u (F w.carrier) (F w.order)
    ((α ∘ h ∘ f) ∘ Fin.cases (g y) (prefixArgs (g i) (g s) (g U) (g B) (g T) (g D))) past) 0 at old
  rw [stepSlots] at old
  have past' : Earlier Θ (w.map F) u (F i) (F a) (F B) (F y) (level+50) :=
    transferPast (U:=F U) (T:=F T) (D:=F D) inc R.O hp hu (pad up (by decide)) old
  have yes' := HeadForcing.Dependent.Transition.Short.issue (d:=level+50) (i:=F i) (s:=F a) (y:=F y) (U:=F U) (B:=F B) (T:=F T)
    (t:=F D) R.A R.O hu (pad mem (by decide)) (pad below (by decide)) (pad meet (by decide)) past'
  exact pad (no ke u hu (pad ut (by decide)) (pad yes' (by decide))) (by decide)

end
/-! # Applying the induction hypothesis to arbitrary forced indices -/
theorem rowApply (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^242))
    (yes : Pf Γ (RowAt w p i s U B T D) d)
    (read : Pf Γ (Link w q s i y) e) :
    Pf Γ (StepAt w q i s y U B T D) (max (max d e) (2^242)+10) := by
  unfold RowAt row at yes
  have h := everyAt (by decide +kernel) yes y
  have m : Pf Γ (tr q w.carrier w.order (Fin.cases y (prefixArgs i s U B T D))
      (entry 2 1 0)) e := by
    rw [linkSlots (w:=w)]; exact read
  exact pad (applyAt (by decide +kernel) h vq qp m) (by omega)

theorem rowIntro
    (h : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Pf Δ (Link (w.map f) q (f s) (f i) y) 0 →
        Pf Δ (StepAt (w.map f) q (f i) (f s) y (f U) (f B) (f T) (f D)) d) :
    Pf Γ (RowAt w p i s U B T D) (d+14) := by
  unfold RowAt row
  apply introEvery (by decide +kernel)
  intro m Δ f b y
  rw [prefixMap]
  apply introAt _ (by decide +kernel)
  intro l Ξ g c q vq qp got
  rw [stepSlots] at got ⊢
  erw [linkSlots (w:=w.map (g ∘ f))] at got
  exact h (comp b c) q (g y) (pad vq (by decide)) qp got

theorem goodIntro
    (h : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q j, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Pf Δ (memAt (w.map f) q j (f i)) 0 →
        Pf Δ (RowAt (w.map f) q j (f s) (f U) (f B) (f T) (f D)) d) :
    Pf Γ (GoodAt w p i s U B T D) (d+14) := by
  unfold GoodAt validPrefix HeadForcing.Dependent.Transition.good
  apply introEvery (by decide +kernel)
  intro m Δ f a j
  rw [prefixMap]
  apply introAt _ (by decide +kernel)
  intro l Ξ g b q vq qp mem
  let ρ : Fin 7 → Fin l := g ∘ Fin.cases j (prefixArgs (f i) (f s) (f U) (f B) (f T) (f D))
  let u : Fin 6 → Fin 7 := Fin.cases 0 (Fin.cases 2 (Fin.cases 3 (three 4 5 6)))
  change Pf Ξ (tr q (g (f w.carrier)) (g (f w.order)) ρ (rename u row)) d
  rw [reindex]
  have t : ρ ∘ u = prefixArgs (g j) (g (f s)) (g (f U)) (g (f B)) (g (f T)) (g (f D)) := by
    funext k
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => i.elim0)))))) k
  rw [t]
  exact h (comp a b) q (g j) (pad vq (by decide)) qp mem

theorem Rows.good (rows : Rows Γ w p i s U B T D d) (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (ci : Pf Γ (checkAt I i) 512) :
    Pf Γ (GoodAt w p I s U B T D) (max d (2^246)+4000) := by
  refine pad (goodIntro (d:=max d (2^246)+3500) ?_) (by omega)
  intro l Ξ g a q j vq qp mem
  refine pad (rowIntro (d:=max d (2^246)+3400) ?_) (by omega)
  intro m Δ f b r y vr rq read
  have ab := comp a b
  refine pad (proveStep (e:=max d (2^246)+3300) (C.O.map ab) (max d (2^246)+100) ?_) (by omega)
  intro l' Λ h c t vt tr no
  have bc := comp b c
  have abc := comp a bc
  have R := C.map abc
  have hq := carryValid bc vq
  have vr' := carryValid c vr
  have rq' := carryEdge c rq
  have tq := chainJoin R.O hq vr' vt tr rq'
  have m' := carryMem bc mem
  have hm := lower R.A hq vt tq m'
  refine pad (HeadForcing.Normal.readMember (e:=max d (2^246)+3000) R.E R.O vt
    (carryCheck abc ci) hm ?_) (by unfold Force.T; omega)
  intro j' Θ α e u z Z vu ut hz cz eq
  have all := comp abc e
  have S := C.map all
  have ce := comp c e
  have bce := comp bc e
  have ht := carryValid e vt
  have hr := carryValid ce vr
  have hq' := carryValid e hq
  have qp' := carryEdge bce qp
  have tr' := carryEdge e tr
  have val := carryLink ce read
  have uq := chainJoin S.O hq' ht vu ut (carry e tq)
  have up := chainJoin S.O (carryValid all vp) hq' vu uq qp'
  have ur := chainJoin S.O hr ht vu ut tr'
  have low := belowLink S.O hr vu (pad ur (by decide)) val
  have got := readAtCheck S.A vu eq low
  have row := rows all z Z hz cz
  have hit := rowApply vu (pad up (by decide)) row got
  have back := stepFromCheck S.A vu eq hit
  exact pad (no e u vu (pad ut (by decide)) (pad back (by omega))) (by omega)

end RunProof
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end


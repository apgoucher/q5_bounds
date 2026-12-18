import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseDeny
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortActive
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortInjectLow

/-! # Reading the actual arguments of a transition

An activated pair and a table entry share the code of the pair, but may
present different names for each coordinate. Project the two equalities
at a common refinement and transport the entire legal-move assertion. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula)
open BoundedName (Table)
open HeadForcing HeadForcing.Dependent HeadForcing.Dependent.Transition
open HeadForcing.Dependent.Transition.Short (Rules)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {p q i j a y b κ X U B T D H r s z : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate
namespace Reading

private theorem align (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ha : Pf Γ (eqAt w p a s) (2^245)) (hy : Pf Γ (eqAt w p y z) (2^245))
    (law : Pf Γ (moveAt w p j s z b κ X U B T D) (2^240)) :
    Pf Γ (moveAt w p j a y b κ X U B T D) (2^246) := by
  let d := 2^245+10
  have refl (t : Fin n) : Pf Γ (eqAt w p t t) d :=
    pad (ap (C.A.here.refl p t) vp) (by decide)
  let tail : Fin 7 → Fin n := Fin.cases b (Fin.cases κ (Fin.cases X (Fin.cases U (three B T D))))
  have self (i : Fin 7) := refl (tail i)
  have both : EqualAt Γ w p (arguments s z b κ X U B T D) (arguments a y b κ X U B T D) d :=
    ⟨Fin.cases (pad (Short.Inject.flipEq C.A vp ha) (by decide))
      (Fin.cases (pad (Short.Inject.flipEq C.A vp hy) (by decide)) self),
     Fin.cases (pad ha (by decide)) (Fin.cases (pad hy (by decide)) self)⟩
  have sm : depth allowed ≤ 140 := by decide +kernel
  have same := both.fresh C.A vp j (by decide)
  exact pad (ap (same.transfer C.A vp (by decide) sm) law) (by unfold d; omega)

private theorem lowerPair (k : Force.extend f Γ Δ) {q : Fin m}
    (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Δ (Force.valid (w.map f) q) 512) (qp : Pf Δ (edge (w.map f) q (f p)) (2^239))
    (pair : Pf Γ (pairAt w p a y b) d) :
    Pf Δ (pairAt (w.map f) q (f a) (f y) (f b)) (max d (2^239)+218) := by
  have t := carry k pair
  rw [Short.Inject.pairRename] at t
  exact pairBelow (C.O.map k) (carryValid k vp) vq qp t

private theorem expose (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (pair : Pf Γ (pairAt w p a y b) (2^246))
    (yes : Pf Γ (forces w p s z b κ X U B T D) (2^240))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q j, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239+20) →
      Pf Δ (pairAt (w.map f) q (f a) (f y) (f b)) (2^246+700) →
      Pf Δ (pairAt (w.map f) q (f s) (f z) (f b)) (2^240) →
      Pf Δ (moveAt (w.map f) q j (f s) (f z) (f b) (f κ) (f X) (f U) (f B) (f T) (f D)) 0 →
      Pf Δ .bot e) : Pf Γ .bot (max e (2^240)+80) := by
  let σ := arguments s z b κ X U B T D
  let core := andF (VonNeumannArithmetic.ordered (1:Fin 10) 2 3) allowed
  refine pad (openEx (σ:=σ) (a:=andF (.mem 0 4) core) (e:=max e (2^240)+60)
    C.O vp (by decide +kernel) yes ?_) (by omega)
  intro m Δ f k u j vu up first
  have hu := pad vu (by decide : 0 ≤ 512)
  have l := lowerPair k C vp hu (pad up (by decide)) pair
  refine pad (Normal.takeRight (a:=.mem (0:Fin 10) 4) (b:=core)
    (e:=max e (2^240)+30) (C.O.map k) hu (by decide +kernel) first ?_) (by omega)
  intro t Θ g h v hv vu' second
  have hv' := pad hv (by decide : 0 ≤ 512)
  have kh := comp k h
  have l' := lowerPair h (C.map k) hu hv' vu' l
  have mid := chainJoin (C.O.map kh) (carryValid kh vp) (carryValid (f:=g) h hu) hv' vu' (carryEdge (f:=g) h up)
  refine pad (openBoth (a:=VonNeumannArithmetic.ordered (1:Fin 10) 2 3) (b:=allowed) (e:=e)
    (C.O.map kh) hv' .arrow (by decide +kernel) second ?_) (by omega)
  intro o Ξ r i q hq qv pr law
  have hq' := pad hq (by decide : 0 ≤ 512)
  have all := comp kh i
  have low := lowerPair i (C.map kh) hv' hq' qv l'
  have qp := chainJoin (C.O.map all) (carryValid all vp) (carryValid (f:=r) i hv') hq' qv (carryEdge (w:=w.map (g ∘ f)) (f:=r) i mid)
  let F := r ∘ g ∘ f
  have act : Pf Ξ (pairAt (w.map F) q (F s) (F z) (F b)) (2^240) := by
    erw [indexPair (w:=w.map F)] at pr
    exact pr
  have veq : r ∘ g ∘ (Fin.cases j (f ∘ σ) : Fin 10 → Fin m) =
      Fin.cases (r (g j)) (arguments (F s) (F z) (F b) (F κ) (F X) (F U) (F B) (F T) (F D)) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (fun i => i.elim0)))))))))))
  rw [veq] at law
  exact go all q (r (g j)) hq' (pad qp (by decide)) (pad low (by decide)) act law

theorem readMove (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (table : Table Γ Transition.test (params w κ X U B T D) H r)
    (link : Pf Γ (Link w p r a y) (2^246+2000))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q j b, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239+40) →
      Pf Δ (moveAt (w.map f) q j (f a) (f y) b (f κ) (f X) (f U) (f B) (f T) (f D)) (2^246) →
      Pf Δ .bot e) : Pf Γ .bot (max e (2^246)+3000) := by
  refine pad (Short.openLink (e:=max e (2^246)+2400) C vp link ?_) (by omega)
  intro m Δ f k v b hv vp' active pair
  refine pad (Transition.decode (Q:=.bot) (d:=max e (2^246)+1700) (mapTable table k)
    (C.E.map k) (C.O.map k) hv active (of_decide_eq_true rfl) ?_) (by omega)
  intro t Θ g l s z yes
  have kg := comp k l
  have pr := carry l pair
  rw [Short.Inject.pairRename] at pr
  have hv' := carryValid l hv
  refine pad (expose (e:=max e (2^246)+1500) (C.map kg) hv' pr yes ?_) (by omega)
  intro m' Ξ h j q i vq qv old act law
  have kgj := comp kg j
  have qp := chainJoin (C.O.map kgj) (carryValid kgj vp) (carryValid (f:=h) j hv') vq qv
    (carryEdge (f:=h ∘ g) (comp l j) vp')
  refine pad (Short.Inject.injectLow (e:=e) (C.A.map kgj) (C.O.map kgj) vq old act ?_) (by omega)
  intro o Λ r u p' hp pq ha hy
  have all := comp kgj u
  have low := chainJoin (C.O.map all) (carryValid all vp) (carryValid (f:=r) u vq) hp pq (carryEdge (w:=w.map (h ∘ g ∘ f)) (f:=r) u qp)
  have sm : depth allowed ≤ 140 := by decide +kernel
  have down := descend (a:=allowed) (C.O.map all) .arrow sm (carryValid (f:=r) u vq) hp
    (pad pq (by decide)) (carryMove (f:=r) u law)
  exact go all p' (r i) (r (h (g b))) hp (pad low (by decide))
    (align (C.map all) hp ha hy (pad down (by omega)))

/-! ## Extracting the positive implication -/
open private Cases.preMap Cases.stepMap Cases.seqMap
  from Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsClosePoint

abbrev positive (w : Site n) (p j a y b κ X U B T D : Fin n) :=
  tr p w.carrier w.order (Fin.cases j (arguments a y b κ X U B T D)) Cases.left

theorem takePrefix (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (law : Pf Γ (moveAt w p j a y b κ X U B T D) (2^246))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239+20) →
      Pf Δ (History (w.map f) q (f j) (f X) (f a)) (2^241) →
      Pf Δ (positive (w.map f) q (f j) (f a) (f y) (f b)
        (f κ) (f X) (f U) (f B) (f T) (f D)) (2^240) →
      Pf Δ .bot e) : Pf Γ .bot (max e (2^246)+90) := by
  let σ : Fin 10 → Fin n := Fin.cases j (arguments a y b κ X U B T D)
  let both := andF Cases.left Cases.right
  refine pad (openBoth (σ:=σ) (a:=Cases.sequence) (b:=andF (.mem 2 5) both)
    (e:=max e (2^246)+60) C.O vp .arrow (by decide +kernel) law ?_) (by omega)
  intro m Δ f k u vu up hist rest
  have hu := pad vu (by decide : 0 ≤ 512)
  have hu' : Pf Δ (History (w.map f) u (f j) (f X) (f a)) (2^240) := by
    erw [Cases.seqMap (w:=w.map f)] at hist
    exact hist
  refine pad (Normal.takeRight (a:=.mem (2:Fin 10) 5) (b:=both)
    (e:=max e (2^246)+30) (C.O.map k) hu (by decide +kernel) rest ?_) (by omega)
  intro t Θ g h v vv vur pair
  have hv := pad vv (by decide : 0 ≤ 512)
  have kh := comp k h
  have hv' := refineHistory (C.O.map kh) (carryValid (f:=g) h hu) hv vur (carryHistory (f:=g) h hu')
  have mid := chainJoin (C.O.map kh) (carryValid kh vp) (carryValid (f:=g) h hu) hv vur
    (carryEdge (f:=g) h up)
  refine pad (openBoth (a:=Cases.left) (b:=Cases.right) (e:=e) (C.O.map kh) hv
    .arrow (by decide +kernel) pair ?_) (by omega)
  intro o Ξ r i q vq qv yes _
  have hq := pad vq (by decide : 0 ≤ 512)
  have all := comp kh i
  have hq' := refineHistory (C.O.map all) (carryValid (f:=r) i hv) hq qv (carryHistory (f:=r) i hv')
  have qp := chainJoin (C.O.map all) (carryValid all vp) (carryValid (f:=r) i hv) hq qv
    (carryEdge (w:=w.map (g ∘ f)) (f:=r) i mid)
  let F := r ∘ g ∘ f
  have veq : r ∘ g ∘ f ∘ σ =
      Fin.cases (F j) (arguments (F a) (F y) (F b) (F κ) (F X) (F U) (F B) (F T) (F D)) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (fun i => i.elim0)))))))))))
  rw [veq] at yes
  exact go all q hq (pad qp (by decide)) (pad hq' (by decide)) yes

theorem onPrefix (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p i j) (2^246+2^244+10000))
    (yes : Pf Γ (positive w p j a y b κ X U B T D) (2^240))
    (good : Pf Γ (GoodAt w p i a U B T D) (2^246+2^244+10000)) :
    Pf Γ (StepAt w p i a y U B T D) (2^246+2^244+20000) := by
  let d := 2^246+2^244+10010
  let slots := arguments a y b κ X U B T D
  have self (v : Fin 9) : Pf Γ (eqAt w p (slots v) (slots v)) d :=
    pad (ap (C.A.here.refl p _) vp) (by decide)
  have vars : EqualAt Γ w p (Fin.cases j slots) (Fin.cases i slots) d :=
    ⟨Fin.cases (pad (Short.Inject.flipEq C.A vp same) (by decide)) self,
     Fin.cases (pad same (by decide)) self⟩
  have sz : depth Cases.left ≤ 140 := by decide +kernel
  have moved := ap (vars.transfer C.A vp (by decide) sz) yes
  have pre : Pf Γ (tr p w.carrier w.order (Fin.cases i slots) Cases.admissible)
      (2^246+2^244+10000) := by
    rw [Cases.preMap (w:=w)]
    exact good
  have step := applyAt (a:=Cases.admissible) (b:=Cases.fresh) sz moved vp (ap (C.O.refl _) vp) pre
  rw [Cases.stepMap (w:=w)] at step
  exact pad step (by unfold d; omega)

end Reading
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

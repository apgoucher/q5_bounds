import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeCardSucc
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesDown
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrder

/-! # Upward transfer of uncountable cardinality using the checked set of numbers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Cross.split Cross.merge from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionPair

private theorem upEmpty (l : Fin r) : Up (VonNeumannArithmetic.empty l) (33*T) :=
  Up.raise (upGuard (guardMem l) (downMem 0 l.succ) upBot (of_decide_eq_true rfl)) (by decide)

private theorem downEmpty (l : Fin r) : Down (VonNeumannArithmetic.empty l) (9*T) :=
  Down.raise (downAll (downNot (upMem 0 l.succ) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)

theorem upInductive (l : Fin r) : Up (LaverWA0.VonNeumannArithmetic.inductiveSet l) (37*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upAnd
    (upEx (upAnd (upEmpty 0) (upMem 0 l.succ) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (upGuard (guardMem l) (downMem 0 l.succ)
      (upEx (upAnd (upSucc 1 0) (upMem 0 l.succ.succ) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem guardRight (l : Fin r) (sm : depth (andF G (.mem 0 l.succ)) ≤ 1000) :
    Guard (andF G (.mem 0 l.succ)) :=
  guardShows (j:=l) (ShowsMember.right (memberShows 0 l.succ) sm) (by decide)

theorem downInductive (l : Fin r) : Down (LaverWA0.VonNeumannArithmetic.inductiveSet l) (34*T) := by
  intro n Γ α D S p c σ s pt ns yes
  have start : Guard (andF (VonNeumannArithmetic.empty 0) (.mem 0 l.succ)) :=
    guardRight l (of_decide_eq_true rfl)
  have step : Guard (andF (VonNeumannArithmetic.successor 1 0) (.mem 0 l.succ.succ)) :=
    guardRight l.succ (of_decide_eq_true rfl)
  exact pad (downAnd
    (downEx start (downAnd (downEmpty 0) (downMem 0 l.succ) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl))
    (downAll (downImp (upMem 0 l.succ)
      (downEx step (downAnd (downSucc 1 0) (downMem 0 l.succ.succ) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem downNumber (l : Fin r) : Down (number l) (38*T) :=
  Down.raise (downAll (downImp (upInductive 0) (downMem l.succ 0)
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

/-- The old universal test for a number applies to each old set in the
ambient forcing. We will specialize this to the check of ω. -/
theorem numberOver (l : Fin r)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (ns : Names Γ S σ)
    (yes : Pf Γ (tr (sourceSite α D S) c σ (number l)) 512) :
    Over Γ α S p σ (.imp (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (.mem l.succ 0)) (35*T) := by
  intro m Δ f i y old
  exact pad (overAll (upImp (downInductive 0) (upMem l.succ 0) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes i y old) (by decide)

namespace High

open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {C : Fin n}

private theorem atNumber (σ : Fin r → Fin n) (i : Fin r) (w : Site n) (p : Fin n) :
    tr w p σ (number i) = Decide.numeric w p (σ i) := by
  have e := Force.trRename (σ:=σ) (w:=w) (p:=p) (fun _ : Fin 1 => i) (number 0)
  rw [Line.rename_number] at e
  exact e

/-- Check the ground set of numbers below the old level. This single
check is both an old name and the family used by the decision rules. -/
private theorem withNumbers (s : State Γ α D S)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ C W, Pf Δ (.mem C (f S)) T → Pf Δ (named (targetSite (f ∘ α)) C) (2^243) →
      FamilyRules Δ (targetSite (f ∘ α)) C W → Numericity.Facts Δ (targetSite (f ∘ α)) →
      Pf Δ .bot k) : Pf Γ .bot (max k (2*T)+2600) := by
  obtain ⟨ps,W,M,L,H,e,_,_,a⟩ := s.high
  let P := HF.Formula.mem W (α 9)
  have i := Force.addContext Γ P
  have aux : Pf (P :: Γ) .bot (max (max k (2*T)+5) T+2500) := by
    refine Upper.withOrdinal (d:=max k (2*T)+5) (x:=W) (comp e i) (a.data.map i) Funded.checkPaid
      Funded.checkLowPaid (get List.mem_cons_self) ?_
    intro m Δ f j C ck live
    let ij := comp i j
    let Ξ := full (Joint.augment (baseList (site (Funded.inputs ps))))
    let Λ := withCollection (Operation.base Ξ)
    have h := comp (Select.headExtension (setupTheory Λ)) (comp e ij)
    have checks := setupChecks (collectionInputs (Operation.base Ξ)) (setupFamily Λ)
    have r : FamilyRules Δ (targetSite (f ∘ α)) C (f W) :=
      ⟨(setupGround Λ).map h,checks.map h,(a.map ij).data.nums,pad ck (by decide)⟩
    let Q := HF.Formula.mem C (f S)
    have l := Force.addContext Δ Q
    have bad := go (comp ij l) C (f W) (get List.mem_cons_self)
      (Order.extra Q live.live) (r.map l) (((setupNumbers checks).map h).map l)
    exact (((a.map ij).old live).cut bad).enlarge (of_decide_eq_true rfl)
      (by unfold T; omega)
  exact (a.data.small.cut aux).enlarge (of_decide_eq_true rfl) (by omega)

/-- Every forced number belongs to the checked inductive family. Its
active labels therefore supply old representatives at refinements. -/
theorem guardNumber : Guard (number (0 : Fin (r+1))) := by
  intro n Γ α D S p x σ k hk s ns v nx yes go
  rw [atNumber] at yes
  change Pf Γ (Decide.numeric (targetSite α) p x) _ at yes
  refine pad (withNumbers (k:=k+500) s ?_) (by unfold T at *; omega)
  intro m Δ f i C W old live r facts
  have vp := carryValid i v
  have family : InductiveAt Δ (targetSite (f ∘ α)) C :=
    forceInd successorLaw r.checks.data r.zero r.step
  let P := Decide.numeric (targetSite (f ∘ α)) (f p) (f x)
  have o := Force.addContext Δ P
  have value : Pf Δ P (2*T) := carryTr (σ:=fun _ : Fin 1 => x) (a:=number 0) i yes
  have h := Decide.atFamily (U:=C) (x:=f x) (facts.data.map o).order (Order.extra P vp)
    (get List.mem_cons_self) (pad (Order.extra P live) (by decide))
    (family o (f p) (f x) (Order.extra P vp))
  have refl := Force.self facts.data.order (pad vp (by decide))
  refine pad (Foundation.witness (k:=k+3) (x:=f x) (y:=C) (h.inlineProof value)
    (pad vp (by decide)) refl ?_) (by unfold T at *; omega)
  intro b Ξ g j q y vq qp act eq
  have child := (s.map (comp i j)).toState.child (p:=q) (y:=y) (carry j old) act
  let Q := HF.Formula.mem y (g (f S))
  have ex := Force.addContext Ξ Q
  have bad := go (comp (comp i j) ex) q y (Order.extra Q vq) (pad (Order.extra Q qp) (by decide))
    (get List.mem_cons_self) (Order.extra Q eq)
  exact (child.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T at *; omega)

private theorem asMember (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (old : Pf Γ (.mem C S) T) (lx : Pf Γ (.mem x S) T)
    (r : FamilyRules Γ (targetSite α) C W)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (yes : Pf Γ (Decide.numeric (sourceSite α D S) c x) 512) :
    Pf Γ (memAt (targetSite α) p x C) (36*T) := by
  have family : InductiveAt Γ (targetSite α) C :=
    forceInd successorLaw r.checks.data r.zero r.step
  have ind := family (Force.sameContext Γ) p x vp
  have all := numberOver (σ:=fun _ : Fin 1 => x) 0 s.toState pt (fun _ => lx) yes
    (Force.sameContext Γ) C old
  have refl := Force.self s.last.order pt.live
  have t := Force.mp (a:=Decide.ind) (b:=.mem 1 0) (e:=2^247) (by decide +kernel)
    all (pad vp (by decide)) (pad refl (by decide)) ind
  rw [atomicAt] at t
  exact pad t (by decide)

private theorem fromOld (s : State Γ α D S) (pt : Literal.Point Γ α p c)
    (old : Pf Γ (.mem C S) T) (lx : Pf Γ (.mem x S) T)
    (r : FamilyRules Γ (targetSite α) C W) (facts : Numericity.Facts Γ (targetSite α))
    (yes : Pf Γ (Decide.numeric (sourceSite α D S) c x) 512) :
    Pf Γ (Decide.numeric (targetSite α) p x) (68*T) := by
  let P := Force.valid (targetSite α) p
  let Q := named (targetSite α) x
  let R := memAt (targetSite α) p x C
  have a := Force.addContext Γ P
  have b := Force.addContext (P :: Γ) Q
  have d := Force.addContext (Q :: P :: Γ) R
  let i := comp (comp a b) d
  have vp : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have mem : Pf (P :: Γ) R (36*T) := asMember (s.map a) (pt.map a) (Order.extra P old) (Order.extra P lx)
    (r.map a) vp (Order.extra P yes)
  have v : Pf (R :: Q :: P :: Γ) (Decide.numeric (targetSite α) p x) (2^250+90000) :=
    FamilyName.fromFamily (x:=x) (p:=p) (facts.map i) (r.map i)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have f := (Order.extra Q mem).cut v
  have e := (Order.extra P (s.live lx)).cut f
  apply (pt.live.cut e).enlarge _ (by decide)
  have m := Decide.numericDepth (targetSite α) p x
  have u : depth R ≤ 86 := by unfold R memAt; exact Atoms.Mem.memDepth ..
  simp only [price,depth,K,Force.named]
  omega

theorem upNumber (l : Fin r) : Up (number l) (70*T) := by
  intro n Γ α D S p c σ s pt ns yes
  rw [atNumber] at yes ⊢
  let Q := (Decide.numeric (targetSite α) p (σ l)).imp .bot
  have a := Force.addContext Γ Q
  have fail : Pf (Q :: Γ) .bot (69*T) := by
    refine pad (withNumbers (k:=68*T+1) (s.map a) ?_) (by decide)
    intro m Δ f i C W old _ r facts
    let ai := comp a i
    have h : Pf Δ (Decide.numeric (sourceSite (f ∘ α) (f D) (f S)) (f c) (f (σ l))) 512 :=
      carryTr (σ:=fun _ : Fin 1 => σ l) (a:=number 0) ai yes
    have v := fromOld (s.map ai) (pt.map ai) old (carry ai (ns l)) r facts h
    have no : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
    have neg := carry i no
    unfold Q Decide.numeric at neg
    rw [rename,tr,Line.Ground.renameTranslate] at neg
    unfold Decide.numeric tr at v
    exact ap neg v
  apply fail.impI.classical.enlarge _ (by decide)
  have m := Decide.numericDepth (targetSite α) p (σ l)
  simp only [Q,price,depth,K]
  omega

end High

open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Superhuge (uncountableCardinal bijective)

private theorem upTransitive (i : Fin r) : Up (transitiveFormula i) (34*T) :=
  Up.raise (upGuard (guardMem i) (downMem 0 i.succ)
    (upGuard (guardMem 0) (downMem 0 (1 : Fin (r+2)))
      (upMem 0 i.succ.succ) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem upOrdinal (i : Fin r) : Up (ordinalFormula i) (35*T) :=
  Up.raise (upAnd (upTransitive i)
    (upGuard (guardMem i) (downMem 0 i.succ) (upTransitive 0) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)

namespace High

/-- Use membership to guard the forward implication and the checked
family to guard the converse. -/
private theorem upNumbers (i : Fin r) :
    Up (.all (Superhuge.both (.mem 0 i.succ) (number 0))) (88*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let G : HF.Formula (r+1) := .mem 0 i.succ
  let H : HF.Formula (r+1) := number 0
  have sm : depth (.all (andF (G.imp H) (H.imp G))) ≤ 1000 := of_decide_eq_true rfl
  obtain ⟨a,b⟩ := Cross.split s.old (s.valid pt) sm yes
  have m : Up (.all (G.imp H)) (86*T) :=
    Up.raise (upGuard (liftGuard (guardMem i)) (downMem 0 i.succ) (upNumber 0)
      (of_decide_eq_true rfl)) (by decide)
  have t : Up (.all (H.imp G)) (86*T) :=
    Up.raise (upGuard guardNumber (liftDown (downNumber 0)) (upMem 0 i.succ)
      (of_decide_eq_true rfl)) (by decide)
  exact pad (Cross.merge s.last.order pt.live sm (m.take (of_decide_eq_true rfl) s pt ns a)
    (t.take (of_decide_eq_true rfl) s pt ns b)) (by decide)

theorem upCard (i : Fin r)
    (guard : ∀ {m} (a b : Fin m), Guard (bijective 0 a.succ b.succ)) :
    Up (uncountableCardinal i) (220*T) := by
  have b := bijectiveSize 0 (0 : Fin (r+1)).succ i.succ.succ
  have ord : depth (ordinalFormula i) ≤ 100 := of_decide_eq_true rfl
  have num : depth (number (0 : Fin (r+2))) ≤ 100 := of_decide_eq_true rfl
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upAnd (liftUp (upOrdinal i))
    (upAnd
      (upEx (upAnd (upMem 0 i.succ) (upNumbers 0) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl))
      (upGuard (liftGuard (guardMem i)) (downMem 0 i.succ)
        (upNot (downEx (guard 0 i.succ) (liftDown (downBijection 0 1 i.succ.succ))
          (by rw [GraphKit.depth_ex]; omega))
          (by simp only [depth,GraphKit.depth_ex]; omega))
        (by simp only [depth,GraphKit.depth_ex]; omega))
      (by simp only [depth,GraphKit.depth_and,GraphKit.depth_ex,Superhuge.both]; omega))
    (by simp only [depth,GraphKit.depth_and,GraphKit.depth_ex,Superhuge.both]; omega) s pt ns yes)
    (by decide)

end High

end Cross
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end

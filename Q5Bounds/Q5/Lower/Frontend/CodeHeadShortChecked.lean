import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortProjection

/-! # Checked pair names at the actual tag condition

Use the two contributions of the outer check for the two inner
doubletons. This avoids choosing a canonical implementation of names. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
namespace Inject
open Normal
open Decide (carryNotEq carryNotMem denyEq denyMem)
variable {v u r x c l : Fin n}

open Atoms.Equation (openOne)
open Order.Compose (Hit)
open Decide.Graph (withContribution)
open GraphKit (depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem pairSize (w : Site n) (p a b c : Fin n) : depth (pairAt w p a b c) ≤ 256 :=
  (Source.Forcing.Realize.Critical.forceDepth (ordered (0:Fin 3) 1 2)
    p w.carrier w.order (three a b c)).trans (by decide +kernel)

theorem pairRename (f : Fin n → Fin m) : rename f (pairAt w p a b c) =
    pairAt (w.map f) (f p) (f a) (f b) (f c) := by
  unfold pairAt tr
  rw [Hierarchy.FirstHead.renameAtomic,SetArithmetic.three_map]
  rfl

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def core : HF.Formula 5 :=
  andF (doubleton 2 2 1) (andF (doubleton 2 3 0) (doubleton 1 0 4))

private abbrev doubleBudget := 2^247+2^246+2^245+20000

private theorem fromParts (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (one : Pf Γ (doubleAt w p x x s) (doubleBudget)) (both : Pf Γ (doubleAt w p x y t) (doubleBudget))
    (outer : Pf Γ (doubleAt w p s t z) (doubleBudget)) :
    Pf Γ (pairAt w p x y z) (doubleBudget+6200) := by
  let vec : Fin 5 → Fin n := Fin.cases t (Fin.cases s (three x y z))
  have h₁ : Pf Γ (tr p w.carrier w.order vec (doubleton 2 2 1)) (doubleBudget) := by
    rw [indexDouble (w:=w)]
    exact one
  have h₂ : Pf Γ (tr p w.carrier w.order vec (doubleton 2 3 0)) (doubleBudget) := by
    rw [indexDouble (w:=w)]
    exact both
  have h₃ : Pf Γ (tr p w.carrier w.order vec (doubleton 1 0 4)) (doubleBudget) := by
    rw [indexDouble (w:=w)]
    exact outer
  have tail := forceBoth (P:=doubleton (2:Fin 5) 3 0) (S:=doubleton 1 0 4)
    A O vp (.inl (.every .arrow)) (.every .arrow) (by decide +kernel) h₂ h₃
  have v := forceBoth (P:=doubleton (2:Fin 5) 2 1)
    (S:=andF (doubleton 2 3 0) (doubleton 1 0 4)) A O vp
    (.inl (.every .arrow)) .arrow (by decide +kernel) h₁ tail
  have a := forceEx (φ:=core) (σ:=Fin.cases s (three x y z)) (i:=t)
    O vp .arrow (by decide +kernel) v
  change Pf Γ (tr p w.carrier w.order (three x y z) (ex (ex core))) _
  have b := forceEx (φ:=ex core) (σ:=three x y z) (i:=s)
    O vp .arrow (by decide +kernel) a
  exact pad b (by decide)

private theorem fromDoubleChecks (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (uniq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c r) 512)
    (one : Pf Γ (doubleton i i s) 48) (both : Pf Γ (doubleton i x t) 48)
    (outer : Pf Γ (doubleton s t r) 48)
    : Pf Γ (pairAt w p a b c) (doubleBudget+6400) := by
  have room := Order.room ((pairSize w p a b c).trans (by decide))
  refine pad (withContribution (d:=doubleBudget+6304) cc (pad (E.leftMem outer) (by decide))
    room ?_) (by decide)
  intro m Δ f j S cs _
  rw [pairRename]
  have room' := Order.room ((pairSize (w.map f) (f p) (f a) (f b) (f c)).trans (by decide))
  refine pad (withContribution (d:=doubleBudget+6208) (carryCheck j cc)
    (pad (carry j (E.rightMem outer)) (by decide)) room' ?_) (by decide)
  intro l Θ g k T ct _
  rw [pairRename]
  have jk := comp j k
  have checked {y z d a b c : Fin l} :=
    checkedDoubleTight (i:=y) (x:=z) (s:=d) (a:=a) (b:=b) (c:=c)
      (A.map jk) (E.map jk) (carryPair jk pair) (carry jk zero)
      (uniq.map jk) (carryValid jk vp)
  have ca' := carryCheck jk ca
  have cs' := carryCheck k cs
  have dl := checked ca' ca' cs' (carry jk one)
  have dr := checked ca' (carryCheck jk cb) ct (carry jk both)
  have dz := checked cs' ct (carryCheck jk cc) (carry jk outer)
  have vq := carryValid jk vp
  exact pad (fromParts (w:=w.map (g ∘ f)) (A.map jk) (O.map jk) vq dl dr dz) (by decide)

/-- The check of a ground Kuratowski pair realizes the ordered pair of its checks. -/
theorem checkPairTight (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (uniq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c r) 512) (ord : Pf Γ (ordered i x r) 24)
    : Pf Γ (pairAt w p a b c) (doubleBudget+6500) := by
  have sm := (pairSize w p a b c).trans (by decide : _ ≤ 256)
  unfold ordered at ord
  refine pad (openOne (e:=doubleBudget+6448) ord (of_decide_eq_true rfl) sm ?_) (by decide)
  intro Δ j first
  refine pad (openOne (e:=doubleBudget+6400) first (of_decide_eq_true rfl)
    ((depth_rename ..).le.trans sm) ?_) (by decide)
  intro Θ k second
  rw [Line.rename_comp,pairRename]
  have jk := comp j k
  have h := Hit.mk second (of_decide_eq_true rfl)
  exact fromDoubleChecks (s:=1) (t:=0) (A.map jk) (E.map jk) (O.map jk)
    (carryPair jk pair) (carry jk zero) (uniq.map jk) (carryValid jk vp)
    (carryCheck jk ca) (carryCheck jk cb) (carryCheck jk cc)
    (pad h.left.pf (by decide)) h.right.left.pf h.right.right.pf

theorem checkPair (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (uniq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c r) 512) (ord : Pf Γ (ordered i x r) 24)
    : Pf Γ (pairAt w p a b c) (2^248+6500) :=
  pad (checkPairTight A E O pair zero uniq vp ca cb cc ord) (by decide)

end Inject
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end


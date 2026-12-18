import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsPairSame
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsChecked

/-! # Ground representatives of forced ordered pairs

The ground pair check gives both of its child checks. They in turn
give the three forced doubleton laws for the *same* outer check.
No choice of a simultaneous system of representatives is required.
-/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open GraphKit (depth depth_rename)
open Force (Pf K Site get pad carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq renEq renMem eqDepth)
open Atoms.Equation (openOne)
open Order.Compose (Hit)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Decide (carryCheck)
open Decide.Graph (carryPair withContribution)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private carried from Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCoordinates
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q i x a b u v z y c s t r I X B V H L : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate eqAt checkAt

private theorem fromDoubleChecks (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (uniq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c r) 512)
    (one : Pf Γ (doubleton i i s) 48) (both : Pf Γ (doubleton i x t) 48)
    (outer : Pf Γ (doubleton s t r) 48)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (name : Pf Γ (IsPair w p u v z) 0) :
    Pf Γ (eqAt w p z c) (2^248+448) := by
  have room := Order.room ((eqDepth w p z c).trans (by decide))
  refine pad (withContribution (d:=2^248+352) cc (pad (E.leftMem outer) (by decide))
    room ?_) (by decide)
  intro m Δ f j S cs _
  rw [renEq]
  have room' := Order.room ((eqDepth (w.map f) (f p) (f z) (f c)).trans (by decide))
  refine pad (withContribution (d:=2^248+256) (carryCheck j cc)
    (pad (carry j (E.rightMem outer)) (by decide)) room' ?_) (by decide)
  intro l Θ g k T ct _
  rw [renEq]
  have jk := comp j k
  have checked {y z d a b c : Fin l} :=
    checkedDouble (i:=y) (x:=z) (s:=d) (a:=a) (b:=b) (c:=c)
      (A.map jk) (E.map jk) (carryPair jk pair) (carry jk zero)
      (uniq.map jk) (carryValid jk vp)
  have ca' := carryCheck jk ca
  have cs' := carryCheck k cs
  have dl := checked ca' ca' cs' (carry jk one)
  have dr := checked ca' (carryCheck jk cb) ct (carry jk both)
  have dz := checked cs' ct (carryCheck jk cc) (carry jk outer)
  have result := pairSame (A.map jk) (O.map jk) (carryValid jk vp) (carryEq jk ua) (carryEq jk vb)
    (carried (g ∘ f) jk name) dl dr dz
  exact result

/-- Equality with the check of the ground Kuratowski pair. -/
theorem checkedPair (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (uniq : Decide.CheckUnique.Small Γ)
    (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (cc : Pf Γ (checkAt c r) 512) (ord : Pf Γ (ordered i x r) 24)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (name : Pf Γ (IsPair w p u v z) 0) :
    Pf Γ (eqAt w p z c) (2^248+544) := by
  have sm := (eqDepth w p z c).trans (by decide : _ ≤ 256)
  unfold ordered at ord
  refine pad (openOne (e:=2^248+496) ord (of_decide_eq_true rfl) sm ?_) (by decide)
  intro Δ j first
  refine pad (openOne (e:=2^248+448) first (of_decide_eq_true rfl)
    ((depth_rename ..).le.trans sm) ?_) (by decide)
  intro Θ k second
  rw [Line.rename_comp,renEq]
  have jk := comp j k
  have h := Hit.mk second (of_decide_eq_true rfl)
  exact fromDoubleChecks (s:=1) (t:=0) (A.map jk) (E.map jk) (O.map jk)
    (carryPair jk pair) (carry jk zero) (uniq.map jk) (carryValid jk vp)
    (carryCheck jk ca) (carryCheck jk cb) (carryCheck jk cc)
    (pad h.left.pf (by decide)) h.right.left.pf h.right.right.pf
    (carryEq jk ua) (carryEq jk vb) (carried _ jk name)

/-- An ordered pair with the decoded coordinates belongs to the
checked product bound already at the common refinement. -/
theorem Bounds.pairMem (h : Bounds Γ w I X B V H L)
    (A : Foundation.Data Γ w) (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (hi : Pf Γ (.mem i I) 24) (hx : Pf Γ (.mem x X) 24)
    (ca : Pf Γ (checkAt a i) 24) (cb : Pf Γ (checkAt b x) 24)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (name : Pf Γ (IsPair w p u v z) 0) :
    Pf Γ (memAt w p z V) (2^248+1388) := by
  have sm : depth (memAt w p z V) ≤ 256 :=
    (Atoms.Mem.memDepth w p z V).trans (by decide : 86 ≤ 256)
  refine pad (openOne (e:=2^248+1340) (Order.makePairs pair i x)
    (of_decide_eq_true rfl) sm ?_) (by decide)
  intro Δ j ground
  refine pad ((h.map j).withPair (d:=2^248+1244) p.succ (carryPair j pair)
    (carry j zero) (carry j hi) (carry j hx) (pad ground (by decide))
    (Order.room ((depth_rename ..).le.trans (sm.trans (by decide)))) ?_) (by decide)
  intro l Θ g k c cc act
  rw [Line.rename_comp,renMem]
  have jk := comp j k
  have o' : Pf Θ (ordered (g i.succ) (g x.succ) (g 0)) 0 := carry k ground
  have v' := carryValid jk vp
  have eq := checkedPair (A.map jk) (E.map jk) (O.map jk)
    (carryPair jk pair) (carry jk zero) (uniq.map jk) v'
    (pad (carryCheck jk ca) (by decide)) (pad (carryCheck jk cb) (by decide)) cc
    (pad o' (by decide)) (carryEq jk ua) (carryEq jk vb) (carried _ jk name)
  exact Decide.assignChild (A.map jk) v' (pad act (by decide)) eq

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end

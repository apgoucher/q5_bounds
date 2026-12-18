import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortRead

/-! # Composing two actual decoded comparisons

Only the two middle values have to agree in the ground order.
Equality of their checks follows at the refinement supplied by
the second comparison, even if they use different check graphs. -/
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
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W : Site n} {v u r x c l F : Fin n}

open Search.Reflection
variable {j k o t' a' b' : Fin n}

private theorem wide {d} (u : Arc Γ w W F κ p x y d) (h : d ≤ 2^245) :
    Arc Γ w W F κ p x y (2^245) := by
  obtain ⟨i,ci,vi,pi⟩ := u.first
  obtain ⟨j,cj,vj,pj⟩ := u.second
  exact ⟨u.left,u.right,⟨i,ci,vi,pad pi h⟩,⟨j,cj,vj,pad pj h⟩,
    fun x r vr rx rp => pad (u.below x r vr rx rp) h⟩

private theorem recover (A : Foundation.Data Γ w)
    (agrees : Pf Γ (Same.allChecks w) (2^246+31))
    (vp : Pf Γ (Force.valid w p) 512) (ca : Pf Γ (checkAt a i) 512)
    (cb : Pf Γ (checkAt b j) 512) (ha : Pf Γ (eqAt w p y a) (2^248+30004))
    (hb : Pf Γ (eqAt w p y b) (2^248+30000)) :
    Pf Γ (.eq i j) (2^248+100000) := by
  have hy := Inject.flipEq A vp ha
  have eq := ap (ap (ap (A.here.trans p a y b) vp) hy) hb
  have ground := Same.toGround agrees (pad vp (by decide)) (pad ca (by decide)) (pad cb (by decide))
  exact pad (ap ground eq) (by decide)

private theorem transport (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (xa : Pf Γ (eqAt w p x a) (2^248+30004)) (yb : Pf Γ (eqAt w p y b) (2^248+30000))
    (step : Pf Γ (Link w p B a b) (2^249)) : Pf Γ (Link w p B x y) (2^249+1) := by
  let d := 2^248+40000
  have refl := pad (ap (A.here.refl p B) vp) (show _ ≤ d by decide)
  have vars : EqualAt Γ w p (three B a b) (three B x y) d :=
    ⟨Fin.cases refl (Fin.cases (pad (Inject.flipEq A vp xa) (by decide))
      (Fin.cases (pad (Inject.flipEq A vp yb) (by decide)) fun i => i.elim0)),
    Fin.cases refl (Fin.cases (pad xa (by decide))
      (Fin.cases (pad yb (by decide)) fun i => i.elim0))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (vars.transfer A vp (by decide) sm) step) (by decide +kernel)

theorem Row.connect (u : Row Γ w W F κ p x y i j a b)
    (v : Row Γ w W F κ q y z k l a' b') (C : Rules Γ w)
    (agrees : Pf Γ (Same.allChecks w) (2^246+31))
    (route : Preserves Γ w W) (write : Write Γ w W F κ B)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239)) :
    Pf Γ (Link w q B x z) (2^249+1) := by
  have eq := recover C.A agrees vq u.cb v.ca (C.A.lowerEq vp vq qp u.right) v.left
  have first := u.laws.down C.O route vp vq (pad qp (by decide))
  have test := (wide first (by decide)).join (wide v.laws (by decide)) C.E eq
  have hit : Posts Γ w q B i l := write (Force.sameContext Γ) q i l vq test
  exact transport C.A vq (C.A.lowerEq vp vq qp u.left) v.right (hit.link C vq u.ca v.cb)

private def reject : HF.Formula 3 :=
  .all ((andF (ordered 2 3 0) (.mem 0 1)).imp .bot)

private abbrev Denial (w : Site n) (p B x y : Fin n) :=
  tr p w.carrier w.order (three B x y) reject

private theorem downDenial (j : Force.extend f Γ Δ) {q : Fin m} (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Δ (Force.valid (w.map f) q) 512)
    (qp : Pf Δ (edge (w.map f) q (f p)) (2^239)) (u : Pf Γ (Denial w p B x y) d) :
    Pf Δ (Denial (w.map f) q (f B) (f x) (f y)) (max d (2^239)+1500) := by
  have u' := carryAt j u
  rw [SetArithmetic.three_map] at u'
  have sz : depth reject ≤ 140 := by decide +kernel
  exact pad (descend (a:=reject) (O.map j) (.every .arrow) sz (carryValid j vp) vq qp u') (by omega)

theorem Read.map (u : Read Γ w W F κ B) (j : Force.extend f Γ Δ) :
    Read Δ (w.map f) (W.map f) (f F) (f κ) (f B) := fun k => u (comp j k)

theorem Preserves.map (u : Preserves Γ w W) (j : Force.extend f Γ Δ) :
    Preserves Δ (w.map f) (W.map f) := fun k => u (comp j k)

private theorem refute (C : Rules Γ w)
    (agrees : Pf Γ (Same.allChecks w) (2^246+31))
    (route : Preserves Γ w W) (write : Write Γ w W F κ B)
    (read : Read Γ w W F κ B) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (Link w p B x y) (2^249+3000))
    (l : Pf Γ (Link w p B y z) (2^249+3000))
    (no : Pf Γ (Denial w p B x z) 0) : Pf Γ .bot (2^249+2^245) := by
  refine pad (read.decode (e:=2^249+2^244) C route vp h ?_) (by decide)
  intro m Δ f j q i j' a b vq qp left
  have no' := downDenial j C.O vp vq qp no
  have right := belowLink (C.O.map j) (carryValid j vp) vq qp (carryLink j l)
  refine pad (Read.decode (e:=2^249+10) (read.map j) (C.map j) (route.map j) vq right ?_) (by decide)
  intro m' Ξ g t r k l u v vr rq second
  have jt := comp j t
  have neg := downDenial t (C.O.map j) vq vr rq no'
  have hv := carryValid t vq
  have lifted := left.map t
  have ag := sameMap jt agrees
  have yes := lifted.connect (B:=g (f B)) second (C.map jt) ag
    (route.map jt) (fun h => write (comp jt h)) hv vr rq
  change Pf Ξ (tr r (g (f w.carrier)) (g (f w.order)) (three (g (f B)) (g (f x)) (g (f z)))
    (reject.imp .bot)) _ at yes
  exact pad (applyAt (by decide +kernel) yes vr (ap ((C.O.map jt).refl r) vr) neg) (by decide)

theorem Read.composes (read : Read Γ w W F κ B) (C : Rules Γ w)
    (agrees : Pf Γ (Same.allChecks w) (2^246+31))
    (route : Preserves Γ w W) (write : Write Γ w W F κ B) :
    Composes Γ w B (2^249) := by
  intro m Δ f j q x y z vq first second
  change Pf Δ (tr q (f w.carrier) (f w.order) (three (f B) x z) (reject.imp .bot)) _
  refine pad (d:=2^249+2^245+10) ?_ (by decide)
  apply introAt _ (by decide +kernel)
  intro m' Ξ g k r vr rq neg
  rw [SetArithmetic.three_map] at neg
  have jk := comp j k
  have hv := carryValid k vq
  have hr := pad vr (show 0 ≤ 512 by decide)
  have first' := carryLink k first
  have second' := carryLink k second
  have l := belowLink (C.O.map jk) hv hr (pad rq (by decide)) first'
  have h := belowLink (C.O.map jk) hv hr (pad rq (by decide)) second'
  exact refute (C.map jk) (sameMap jk agrees) (route.map jk) (fun h => write (comp jk h))
    (read.map jk) hr l h neg
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end


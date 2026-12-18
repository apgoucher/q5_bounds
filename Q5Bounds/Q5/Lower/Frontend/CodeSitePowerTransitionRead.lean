import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerTransitionAlign
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerTransitionLength
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRunBase

/-! # Reading a successful step from a forced transition

A challenge to the step permits a refinement. Read an actual row there,
align both arguments of its pair and compare the recovered domain with
the caller's domain. The resulting positive test refutes the challenge.
-/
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

private theorem useFact {P Q : HF.Formula n} (yes : Pf Γ P d) (ps : depth P ≤ 640)
    (qs : depth Q ≤ 640) (body : Pf (P :: Γ) Q e) : Pf Γ Q (max d e+3) := by
  apply (yes.cut body).enlarge _ (by omega)
  simp only [price,depth,K]; omega

private theorem histSize (w : Site n) (p i X a : Fin n) : depth (History w p i X a) ≤ 640 :=
  (Source.Forcing.Realize.Critical.forceDepth (seqFormula (0:Fin 3) 1 2)
    p w.carrier w.order (three a i X)).trans (by decide +kernel)

private theorem matchDomain (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h₁ : Pf Γ (History w p i X a) (2^246+2^244+5000))
    (h₂ : Pf Γ (History w p j X a) (2^241)) :
    Pf Γ (eqAt w p i j) (2^246+2^244+10000) := by
  have qs := (Atoms.EqLogic.eqDepth w p i j).trans (by decide : 86 ≤ 640)
  have k := Force.addContext Γ (History w p i X a)
  have l := Force.addContext (History w p i X a :: Γ) (History w p j X a)
  have g := comp k l
  have same := historyLength (C.map g) (carryValid g vp)
    (i:=i) (j:=j) (a:=a) (X:=X) (get (.tail _ (.head _))) (get (.head _))
  have partialEq := useFact (carryHistory k h₂) (histSize ..) qs same
  exact pad (useFact h₁ (histSize ..) qs partialEq) (by decide)

theorem answer (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (hist : Pf Γ (History w p i X a) (2^246))
    (good : Pf Γ (GoodAt w p i a U B T D) (2^246+2^244))
    (e : Force.extend f Γ Δ) {q : Fin m} (vq : Pf Δ (Force.valid (w.map f) q) 512)
    (qp : Pf Δ (edge (w.map f) q (f p)) (2^243))
    {j b : Fin m} (hist' : Pf Δ (History (w.map f) q j (f X) (f a)) (2^241))
    (yes : Pf Δ (positive (w.map f) q j (f a) (f y) b
       (f κ) (f X) (f U) (f B) (f T) (f D)) (2^240)) :
    Pf Δ (StepAt (w.map f) q (f i) (f a) (f y) (f U) (f B) (f T) (f D))
      (2^246+2^244+21000) := by
  have s₁ : depth (edge (w.map f) q (f p)) ≤ 640 := by
    unfold edge entry
    simp only [GraphKit.depth_ex,GraphKit.depth_and,depth]
    exact of_decide_eq_true rfl
  have s₂ : depth (StepAt (w.map f) q (f i) (f a) (f y) (f U) (f B) (f T) (f D)) ≤ 640 :=
    (Source.Forcing.Realize.Critical.forceDepth validStep q (f w.carrier) (f w.order)
      (Fin.cases (f y) (prefixArgs (f i) (f a) (f U) (f B) (f T) (f D)))).trans (by decide +kernel)
  refine pad (useFact (e:=2^246+2^244+20000) qp s₁ s₂ ?_) (by decide)
  have k := Force.addContext Δ (edge (w.map f) q (f p))
  have ek := comp e k
  have vh := carryValid k vq
  have low : Pf (edge (w.map f) q (f p) :: Δ) (edge (w.map f) q (f p)) (2^239) :=
    get (.head _)
  have h := refineHistory (C.O.map ek) (carryValid ek vp) vh low (carryHistory ek hist)
  have pr := refinePrefix (C.O.map ek) (carryValid ek vp) vh low (carryPrefix ek good)
  have alt := carryHistory k hist'
  have equal := matchDomain (C.map ek) vh (pad h (by decide)) alt
  exact onPrefix (b:=b) (κ:=f κ) (X:=f X) (C.map ek) vh equal (Order.extra _ yes) (pad pr (by decide))

end Reading

theorem transitionStep (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (table : Table Γ Transition.test (params w κ X U B T D) H r)
    (hist : Pf Γ (History w p i X a) (2^246))
    (link : Pf Γ (Link w p r a y) (2^246))
    (good : Pf Γ (GoodAt w p i a U B T D) (2^246+2^244)) :
    Pf Γ (StepAt w p i a y U B T D) (2^246+2^245) := by
  refine pad (RunProof.proveStep (e:=2^246+2^244+30000) C.O (2^246+2^244+21000) ?_)
    (by decide)
  intro m Δ f k q vq qp no
  have lk := Short.belowLink (C.O.map k) (carryValid k vp) vq (pad qp (by decide))
    (Short.carryLink k link)
  refine pad (Reading.readMove (e:=2^246+2^244+26000) (C.map k) vq (mapTable table k)
    (pad lk (by decide)) ?_) (by decide)
  intro l Ξ g h v j b vv vq' law
  have kh := comp k h
  refine pad (Reading.takePrefix (e:=2^246+2^244+24000) (C.map kh) vv law ?_) (by decide)
  intro o Θ u z t vt tv hj yes
  have all := comp kh z
  have tq := chainJoin (C.O.map all) (carryValid (f:=u ∘ g) (comp h z) vq) (carryValid (f:=u) z vv)
    vt tv (carryEdge (f:=u) z vq')
  have tp := chainJoin (C.O.map all) (carryValid all vp) (carryValid (f:=u ∘ g) (comp h z) vq)
    vt tq (carryEdge (f:=u ∘ g) (comp h z) qp)
  have step := Reading.answer (y:=y) (κ:=κ) C vp hist good all vt (pad tp (by decide)) hj yes
  exact pad (no (comp h z) t vt (pad tq (by decide)) step) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

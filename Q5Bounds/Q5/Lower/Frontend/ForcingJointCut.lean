import Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinAction
import Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildValid

/-! # Existence and validity of the cut from slot 11 to slot 9 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Prepared.Bearing.HeadSite
open Measure.Pinned (joint)
open Force (T)
open GraphKit.Orders (relationF dep_relation dep_step dep_cut)
variable {α : Fin 19 → Fin n} {j : Fin n}

open Prepared.Bearing
open GraphKit.Orders (edgeF carrierF setF)
open Measure.Pinned (sourceSite targetSite)

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private theorem withCarriers (i : Force.extend α (head Ω) Γ)
    (vq : Pf Γ (Force.valid (targetSite α) x) T)
    {X : HF.Formula n}
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      PinBuild.CutData Δ (α 3) (α 14) (α 9) (α 11) →
      Pf Δ (.mem (α 9) (α 11)) 512 → Pf Δ (.mem x (α 14)) 0 → Pf Δ X d) :
    Pf Γ X (T+48+d) := by
  let A := regularF (α 9)
  let B := regularF (α 11)
  let C := HF.Formula.mem (α 9) (α 11)
  let D := Pin.carrier (α 3) (α 9)
  let E := Pin.carrier (α 14) (α 11)
  let V := HF.Formula.mem x (α 14)
  let Ξ := V :: E :: D :: C :: B :: A :: Γ
  have h : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep (fun _ k => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ k))))))
  have a : Pf Γ A 896 := by
    have t := carry i (heights Ω).1
    rw [renReg] at t
    exact t
  have b : Pf Γ B 896 := by
    have t := carry i (heights Ω).2.1
    rw [renReg] at t
    exact t
  have l : Pf Γ D T := by
    have t := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
    rw [Line.rename_comp,SetArithmetic.two_map] at t
    exact t
  have r : Pf Γ E (T+48) := by
    have t := carry i (Measure.Pinned.finalComponents (setupTheory (insert Ω))).1
    rw [Measure.Pinned.renBinary] at t
    exact t
  have k : PinBuild.CutData Ξ (α 3) (α 14) (α 9) (α 11) :=
    ⟨(atSetup Ω).ground.map (Force.comp i h),
      get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))),
      get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))),
      get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
      get (.tail _ (.tail _ List.mem_cons_self)),get (.tail _ List.mem_cons_self)⟩
  apply (body h k (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get List.mem_cons_self)).supplyAll le_rfl
  intro u hu
  simp only [Ξ,List.mem_cons] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | h'
  · exact pad vq (by decide)
  · exact r
  · exact pad l (by decide)
  · exact pad (carry i (heights Ω).2.2) (by decide)
  · exact pad b (by decide)
  · exact pad a (by decide)
  · exact get h'

theorem cutAt (i : Force.extend α (head Ω) Γ)
    (vq : Pf Γ (Force.valid (targetSite α) x) T) :
    Pf Γ (ex (cutF x.succ (α 9).succ 0)) (T+48+2^220) := by
  apply withCarriers i vq
  intro Δ _ k low _
  exact Pin.ofRegular k.ground k.reg k.big low (Force.sameContext Δ) x

theorem validCutAt (i : Force.extend α (head Ω) Γ)
    (vq : Pf Γ (Force.valid (targetSite α) x) T)
    (cut : Pf Γ (cutF x (α 9) c) 24) :
    Pf Γ (.mem c (α 3)) (2*T) := by
  apply pad (d:=T+48+(24+(2^100+2311))) _ (by decide)
  apply withCarriers i vq
  intro Δ j k _ h
  let P := cutF x (α 9) c
  have z := k.map (push Δ P)
  have b := z.point (extra P h) (get (u:=P) List.mem_cons_self)
  exact b.inlineProof (cut.weaken (by
    intro u hu
    have t := j u hu
    rwa [renameId] at t))

open Measure.Pinned (linked atImages actionAt backwardGraph)
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

/-- The site supplies the carrier, cut validity and the joint refinement.
It remains to evaluate the two signed formulas on the linked arguments. -/
theorem backwardCut {k h l : Nat} {R S : Fin n} {a : HF.Formula l} {σ τ : Fin l → Fin n}
    (i : Force.extend α (head Ω) Γ)
    (info : SiteInfo (setupTheory (insert Ω)))
    (early : Force.Laws Γ (sourceSite α R S))
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (Force.valid (targetSite α) x) T)
    (qp : Pf Γ (Force.edge (targetSite α) x (α 13)) T)
    (cut : Pf Γ (cutF x (α 9) c) 24)
    (sets : Pf (linked Γ (sourceSite α R S) (α 5))
      (atImages (sourceSite α R S) (targetSite α) (α 5) σ τ (Force.N a)) k)
    (sm : depth a ≤ 2^220) (room : T+635 ≤ k) (cost : max (2^245+218) (k+185) + 7 ≤ h)
    (yes : Pf Γ (Force.tr (targetSite α) x τ a) h) :
    Pf Γ (Force.tr (sourceSite α R S) c σ a) (h+122) := by
  let V := HF.Formula.mem c (α 3)
  let j := push Γ V
  have signed := actionAt i R S room (a:=Force.N a)
    (by simp only [depth]; omega) sets
  have big : 2*T ≤ h := by unfold T; omega
  have meet := liftAt i S desc vq cut
  have o := Force.comp i j
  have use : Pf (V :: Γ) (Force.tr (sourceSite α R S) c σ a) (h+119) :=
    backwardGraph (α:=α) (Ω:=insert Ω) (q:=x) (σ:=σ) (τ:=τ) (c:=c)
      o info R S (early.map j) (extra V vq) (extra V qp) (get List.mem_cons_self)
      (pad (extra V meet) (le_max_left _ _)) (pad (extra V signed) (le_max_right _ _))
      sm cost big (extra V yes)
  apply ((validCutAt i vq cut).cut use).enlarge _ (by omega)
  have d : depth (Force.tr (sourceSite α R S) c σ a) ≤ 86 + 4 * depth a :=
    Line.Ground.depth_bound a c (α 3) R S σ
  simp only [price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end

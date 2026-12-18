import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetMove

/-! Projection to a common smaller selector, and transfer back to the
same history at the image stage. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {R S y' p' u : Fin n}
open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry)
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.first Five.Arrows.second Five.eqs Five.carrierImages
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph

open private Five.atHistory from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseUp
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose

theorem moveTable {j : Fin n → Fin m} (v : Force.extend j Γ Δ) (T : Five.Table Γ B R s) :
    Five.Table Δ (j B) (j R) (j s) := by
  have a := carry v T.order
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at a
  have u := carry v T.dc
  rw [Line.rename_comp,SetArithmetic.three_map] at u
  exact ⟨carryCarrier v T.carrier,a,u⟩

theorem Active.project (a : Active Γ g B D η e τ t i x p y) (top : Stage Γ g δ V)
    (reg : Pf Γ (regularF s) 512) (st : Pf Γ (.mem s τ) 0)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (src : Five.Table Γ B R s) (cut : Pf Γ (cutF t s l) 0) :
    Pf Γ (relationF s l p) (2^159) := by
  let P := HF.Formula.mem p B
  let A := stepF g τ t p
  have v := Force.comp (Joint.push Γ P) (Joint.push (P :: Γ) A)
  have K := top.map v
  have h := projectSelector K.ground (extra A (extra P reg)) (pad K.regular (by decide))
    K.history (carry v st) (carry v lt) (extra A (extra P co)) (extra A (extra P src.carrier))
    (p:=p) (t:=t) (j:=l) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra A (extra P cut))
  exact pad ((h.inlineProof (extra P a.below)).inlineProof a.selector) (by decide)

theorem firstMember (src : Five.Table Γ B R s) (h : Pf Γ (relationF s l p) (2^159)) :
    Pf Γ (.mem l B) (2^160) := by
  let P := Order.record 0 s.succ l.succ p.succ
  have v := added P Γ
  have e : Hit Γ (ex P) (2^159) := ⟨h,Order.Compose.small (dep_relation ..)⟩
  have a := stepSelf (g:=0) (s:=s.succ) (x:=l.succ) (y:=p.succ) e.opened.right.pf
  have r := Order.introduce (e.opened.left.pf.andI a (Order.recordFits 0 s.succ l.succ l.succ))
  have m := ap (readCarrier (carryCarrier v src.carrier) l.succ).2 r
  exact pad (e.elim (p:=.mem l B) (e:=512) (done (pad m (by decide)))
    (of_decide_eq_true rfl)) (by decide)

theorem Active.transport (a : Active Γ g B D η (f 10) τ t i x p y)
    (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (top : Stage Γ g δ V)
    (src : Five.Table Γ B R s) (dst : Five.Table Γ D S δ)
    (sd : Pf Γ (entry (f 10) s δ) 512)
    (lz : Pf Γ (entry (f 10) l z) 0)
    (u : Pf Γ (relationF s l p) (2^159)) :
    Pf Γ (stepF g δ z y) (2^231) := by
  have pp := ap (readCarrier src.carrier p).1 a.selector
  have order := writeOrder ext src.order u (pad pp (by decide))
  have high := transportOrder ext src dst sd lz a.linked (pad order (by decide))
  let A := entry S z y
  let P := relationF δ z y
  have j := Joint.push Γ A
  have k := Force.comp j (Joint.push (A :: Γ) P)
  have r := readOrder (x:=z) (y:=y) (Force.comp ext j)
    (extra A dst.order) (get List.mem_cons_self)
  have v := Five.atHistory (x:=z) (y:=y) (Force.comp ext k)
    (pad (extra P (extra A top.regular)) (by decide))
    (pad (extra P (extra A top.history)) (by decide)) (get List.mem_cons_self)
  exact pad ((v.inlineProof r).inlineProof high) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

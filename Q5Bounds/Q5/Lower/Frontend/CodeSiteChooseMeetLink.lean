import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetProject

/-! Choose one common image. Once chosen, the same reference is used
on both sides, including in the proof it lies in the target carrier. -/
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
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose

theorem withLinked (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (src : Five.Table Γ B R s) (dst : Five.Table Γ D S δ)
    (sd : Pf Γ (entry (f 10) s δ) 512) (v : Pf Γ (relationF s l p) (2^159))
    (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ z, Pf Δ (.mem (j l) (j B)) 0 → Pf Δ (entry (j (f 10)) (j l) z) 0 →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^161) := by
  have r := Five.arrows (j:=graphMap f) (graphFacts ext).2
  have H := Five.Arrows.gr r
  have im := H.maps (Five.eqs ext) Measure.Pinned.carrierDef (h:=1024) (by decide)
    (u:=s) (v:=δ) (z:=B) (j:=D)
    (pad sd (by decide)) (pad src.carrier (by decide)) (pad dst.carrier (by decide))
  let P := HF.Formula.mem l B
  let E := entry (f 10).succ l.succ 0
  have i := Joint.push Γ P
  have l₀ : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have w : Hit (P :: Γ) (ex E) (2^105) :=
    ⟨Five.carrierImages (u:=B) (v:=D) (e:=f 10) (Five.Arrows.down r) im i l
      (pad l₀ (by decide)),of_decide_eq_true rfl⟩
  have j := added E (P :: Γ)
  have m := use (Force.comp i j) 0 (carry j l₀) w.opened.pf
  have c := w.elim (p:=Q) (e:=d) (done m) sz
  exact pad (c.inlineProof (firstMember src v)) (by omega)

theorem imageMember (top : Stage Γ g δ V) (dst : Five.Table Γ D S δ)
    (v : Pf Γ (stepF g δ z y) (2^231)) : Pf Γ (.mem z D) (2^231+267) := by
  have p := Order.introduce (top.history.andI (stepSelf v) (Order.recordFits g δ z z))
  exact ap (readCarrier dst.carrier z).2 p

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFrames

/-! # Building the mixed candidate and identifying its actual cut -/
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

open Source.Forcing.Realize.Critical.Local.Vacant (emptySet groundEmpty)

def mixRule := Rule.separate test (by decide)
    ((selectedSize (1 : Fin 6) 2 3 4 5 0).trans (by decide))

def emptyRule : Rule :=
  ⟨0,emptySet,by decide,by decide,5961,145,groundEmpty,by decide,by decide⟩

def rules : List Rule := mixRule :: emptyRule :: HistoryTable.rules

theorem vacant (a : Ready Γ rules) : Pf Γ (ex (empty 0)) 0 :=
  get (a emptyRule (.tail _ List.mem_cons_self))

theorem Stage.vacantRank (lo : Stage Γ g η U) (v : Pf Γ (empty H) 0) :
    Pf Γ (inLevelF H η) (2^130) :=
  pad (inOfMem lo.layer (lo.frame.emptyMember (pad v (by decide)))) (by decide)

theorem Stage.mix (lo : Stage Γ g η U) (hi : Stage Γ g b V)
    (k : Order.Compose.Joint.Ordinals.Inputs Γ)
    (a : Ready Γ rules) (lt : Pf Γ (.mem η b) 0)
    (old : Pf Γ (inLevelF H η) (2^130)) (B D e : Fin n)
    (sz : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ M, Pf Δ (spec M (j V) (j H) (j B) (j D) (j η) (j e)) 0 →
      Pf Δ (cutF M (j η) (j H)) 0 → Pf Δ (rename j Q) d) : Pf Γ Q (d+2^158) := by
  let P := spec 0 V.succ H.succ B.succ D.succ η.succ e.succ
  let A := cutF 0 η.succ H.succ
  let R := inLevelF H.succ η.succ
  let i := added P Γ
  let j := Joint.push (P :: Γ.map (rename Fin.succ)) R
  let h := Force.comp i j
  have m := separate (a mixRule List.mem_cons_self) V H B D η e
  have z : Hit Γ (ex P) 12 := ⟨m,by
    rw [depth_ex]
    have t : depth P ≤ 150 := specSize ..
    omega⟩
  have c := headCut (M:=0) (H:=H.succ) (k.map h)
    (ordOfReg (lo.map h).frame.reg) (ordOfReg (hi.map h).frame.reg)
    (pad (carry h lt) (by decide)) (hi.map h).layer
    (Order.extra R z.opened.pf) (get List.mem_cons_self)
  have v := c.inlineProof (Rank.carryIn i old)
  let l := Force.comp i (Joint.push _ A)
  have y := use l 0 (Order.extra A z.opened.pf) (get List.mem_cons_self)
  refine pad (z.elim (p:=Q) (e:=2^130+(2^157+30)+d) ?_ sz) (by omega)
  exact done (y.inlineProof v)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

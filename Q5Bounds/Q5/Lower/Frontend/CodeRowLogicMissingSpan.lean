import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingValues

/-! # Two sums and a successor put the requested index inside the table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Alignment (Compressed code)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

open DecoderArithmetic.Unpair (plusMap)

theorem withSpan (A : Base Γ)
    (nz : AddSeed.Pf Γ (number z) 512) (ez : AddSeed.Pf Γ (numeralF z 0) 24)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ r i a, AddSeed.Pf Δ (number r) 0 →
      Span Δ r (f z) i a (f x) (f y) → Pf Δ .bot d) :
    Pf Γ .bot (d+9000) := by
  refine pad (add (d:=d+4700) A nz nx ?_) (by omega)
  intro Δ e ni first
  refine pad (add (d:=d+1300) (A.map e) (AddSeed.pad ni (by decide)) (num e ny) ?_) (by omega)
  intro Θ j na last
  have t := Force.comp e j
  refine Trail.nextNumber (Q:=.bot) (d:=d+300) (A.map t) na (of_decide_eq_true rfl) ?_
  intro m Ξ g k r nr step
  let w := HF.Formula.mem (g 0) r
  have a := Force.addContext Ξ w
  have l := Force.comp k a
  have h := Force.comp t l
  have u := DecoderArithmetic.Values.carry h ez
  rw [Line.rename_num] at u
  have ii := Force.comp j l
  have m₂ := num ii ni
  have m₃ := plusMap ii first
  have out := use h r (g (Fin.succ 0)) (g 0) (num a nr)
    ⟨AddSeed.pad (num a nr) (by decide), num h nz,num h nx,num h ny,
      AddSeed.pad m₂ (by decide),
      AddSeed.pad (num l na) (by decide),u,
      AddSeed.pad m₃ (by decide),
      AddSeed.pad (plusMap l last) (by decide),AddSeed.get List.mem_cons_self⟩
  have eq := (A.map (Force.comp t k)).facts.data.basis.env.refl (g 0)
  have b := DecoderArithmetic.Unpair.right (p:=.mem (g 0) (g 0)) eq
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have m₁ := AddSeed.ap (AddAdvance.successorTest (AddSeed.pad step (by decide)) (g 0)).2 b
  exact pad (out.inlineProof (m₁.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

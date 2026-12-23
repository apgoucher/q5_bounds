import Q5Bounds.Q5.Lower.Frontend.ForcingSignedTests
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedPair
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRules

/-! The eight Separation instances needed to compute formula truth sets. Only source subsets need a place in the enclosing box. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

theorem formulaSize (i : Basic) : depth (formula i) ≤ 100 := by
  cases i <;> decide +kernel

theorem ruleIn (i : Basic) : Collection.Paid.operation i ∈ Collection.rules := by
  cases i <;> simp only [Collection.rules,List.mem_cons,List.not_mem_nil,or_false,
    or_true,true_or]

structure Scope (Γ : List (HF.Formula n)) (e H U V : Fin n) (h : Nat) : Prop where
  tags : Tags Γ e H h
  left : Absolute.Box Γ U h
  right : Absolute.Box Γ V h
  linked : Pf Γ (entry e U V) h
  small : Pf Γ (.mem U H) h
  paid : T ≤ h
  sep : GroundRules.Ready Γ Collection.rules
  subs : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ R, Pf Δ (subF (f U) R) 96 → Pf Δ (.mem R (f H)) h

theorem Scope.map (a : Scope Γ e H U V h) (j : Force.extend f Γ Δ) :
    Scope Δ (f e) (f H) (f U) (f V) h :=
  ⟨a.tags.map j,a.left.map j,a.right.map j,carry j a.linked,carry j a.small,
    a.paid,a.sep.map j,fun l => a.subs (Force.comp j l)⟩

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end

import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerLate

/-! The retained graph explicitly identifies its two intermediate
limits. Provide these fields together with the selector and head cut
to the common trigger construction. -/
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
open GraphKit.Orders (limitStage)
open private Five.gaps from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Given Given.mk Given.split Given.left Given.right Given.pf
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
variable {u q : Fin n}

private theorem limits {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (rename (fun _ => j 3) limitStage) 512 ∧
    Pf Γ (rename (fun _ => j 5) limitStage) 512 := by
  have i := Given.mk h ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have k₁ := Given.left (Given.split u)
  have k₂ := Given.right (Given.split k₁)
  have k₃ := Given.right (Given.split k₂)
  have k₄ := Given.right (Given.split k₃)
  have k₅ := Given.right (Given.split k₄)
  have a := Given.left (Given.split k₃)
  have b := Given.left (Given.split k₅)
  rw [Premise.atIndex,Line.rename_comp] at a b
  exact ⟨pad (Given.pf (Given.right (Given.split a))) (by decide),
    pad (Given.pf (Given.right (Given.split b))) (by decide)⟩

theorem First.prompt (z : First Γ f g X U V h u)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) (hp : Pf Γ (.mem p (f 8)) 0)
    (hy : Pf Γ (.mem y (f 2)) 0) (edge : Pf Γ (entry (f 10) p y) 0)
    (cut : Pf Γ (cutF y (f 13) r) 0) :
    Prompt Γ g (f 12) (f 8) (f 2) (f 13) (f 15) X U u h (f 10) p y r := by
  have T := tables scope
  have a := (graphFacts scope).1
  exact ⟨⟨laws,T.u.carrier,T.v.carrier,.inl (pad (Five.gaps (j:=graphMap f) a).1 (by decide))⟩,
    z.chain.head,z.chain.middle,(limits (j:=graphMap f) a).1,z.spec,hp,hy,edge,cut⟩

theorem Second.prompt (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) (hp : Pf Γ (.mem p (f 4)) 0)
    (hy : Pf Γ (.mem y (f 0)) 0) (edge : Pf Γ (entry (f 10) p y) 0)
    (cut : Pf Γ (cutF y (f 15) r) 0) :
    Prompt Γ g (f 14) (f 4) (f 0) (f 15) (f 16) U V q u (f 10) p y r := by
  have T := tables scope
  have a := (graphFacts scope).1
  exact ⟨⟨laws,T.a.carrier,T.b.carrier,.inl (pad (Five.gaps (j:=graphMap f) a).2 (by decide))⟩,
    z.chain.middle,z.chain.top,(limits (j:=graphMap f) a).2,z.next,hp,hy,edge,cut⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

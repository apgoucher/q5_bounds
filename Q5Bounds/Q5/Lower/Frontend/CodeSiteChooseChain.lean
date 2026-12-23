import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCandidate

/-! Three levels of one common history, obtained by restricting its top level. -/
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

open private currentPair from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMono

structure Chain (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (g X U V : Fin n) : Prop where
  head : Stage Γ g (f 13) X
  middle : Stage Γ g (f 15) U
  top : Stage Γ g (f 16) V
  first : Pf Γ (.mem (f 13) (f 15)) 0
  last : Pf Γ (.mem (f 15) (f 16)) 0

theorem Chain.map {j : Fin n → Fin m} (z : Chain Γ f g X U V)
    (i : Force.extend j Γ Δ) : Chain Δ (j ∘ f) (j g) (j X) (j U) (j V) :=
  ⟨z.head.map i,z.middle.map i,z.top.map i,carry i z.first,carry i z.last⟩

theorem withChain (i : Force.extend f (context (setupTheory Ω)) Γ)
    (a : Ready Γ rules) (sz : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ g X U V, Chain Δ (j ∘ f) g X U V →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^228) := by
  have k := (groundAt Ω).map i
  have z := (graphFacts i).1
  obtain ⟨_,mid,last⟩ := threeCuts k z (tables i)
  have h : Ready Γ HistoryTable.rules := fun r hr => a r (.tail _ (.tail _ hr))
  apply pad (d:=d+4000+4000+2^227) _ (by omega)
  refine withTop (d:=d+4000+4000) (currentPair i) h k last.big
    (NameLevel.ofAnchor (a:=graphMap f) z) sz ?_
  intro m Δ j ix g V top
  have e := last.map ix
  refine top.lower (d:=d+4000) e.reg e.lt ((depth_rename ..).le.trans sz) ?_
  intro l Θ k iy U med upper
  have j₀ := Force.comp ix iy
  have e₀ := mid.map j₀
  refine med.lower (d:=d) e₀.reg e₀.lt ?_ ?_
  · rw [depth_rename,depth_rename]; exact sz
  intro r Λ z iz X head lower
  have j₁ := Force.comp j₀ iz
  rw [Line.rename_comp,Line.rename_comp]
  exact use j₁ (z (k g)) X (z U) (z (k V))
    ⟨head,med.map iz,top.map (Force.comp iy iz),lower,carry iz upper⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCandidate

/-! # The three levels accompanying the two actual mixes

Both lower frames are obtained by restricting V_b along the chain of
the retained graph. They share the history constructed at the top. -/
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

open private inRank from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
variable {h u q : Fin n}

structure First (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (g X U V h u : Fin n) :
    Prop where
  chain : Chain Γ f g X U V
  vacant : Pf Γ (empty h) 0
  spec : Pf Γ (Mixing.spec u U h (f 8) (f 2) (f 13) (f 10)) 0
  cut : Pf Γ (cutF u (f 13) h) 0

theorem First.map {j : Fin n → Fin m} (z : First Γ f g X U V h u)
    (i : Force.extend j Γ Δ) :
    First Δ (j ∘ f) (j g) (j X) (j U) (j V) (j h) (j u) := by
  have s := carry i z.spec
  have t := carry i z.cut
  rw [specMap] at s
  rw [renCut] at t
  exact ⟨z.chain.map i,carry i z.vacant,s,t⟩

structure Second (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (g X U V h u q : Fin n) :
    Prop extends First Γ f g X U V h u where
  valid : Pf Γ (.mem u (f 2)) 0
  next : Pf Γ (Mixing.spec q V u (f 4) (f 0) (f 15) (f 10)) 0
  last : Pf Γ (cutF q (f 15) u) 0

theorem Second.map {j : Fin n → Fin m} (z : Second Γ f g X U V h u q)
    (i : Force.extend j Γ Δ) :
    Second Δ (j ∘ f) (j g) (j X) (j U) (j V) (j h) (j u) (j q) := by
  have s := carry i z.next
  have t := carry i z.last
  rw [specMap] at s
  rw [renCut] at t
  exact ⟨z.toFirst.map i,carry i z.valid,s,t⟩

theorem firstMix (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Order.Compose.Joint.Ordinals.Inputs Γ) (a : Ready Γ rules)
    (sz : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ g X U V h u, First Δ (j ∘ f) g X U V h u →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^229) := by
  apply pad (d:=d+2^158+48+2^228) _ (by omega)
  refine withChain (d:=d+2^158+48) i a sz ?_
  intro m Δ j ix g X U V chain
  let P := empty (0 : Fin (m+1))
  let l := added P Δ
  have v : Hit Δ (ex P) 0 := ⟨vacant (a.map ix),of_decide_eq_true rfl⟩
  have h := chain.map l
  let z := Fin.succ ∘ j ∘ f
  have p := h.head.vacantRank v.opened.pf
  apply pad (d:=max 0 (d+2^158)+48) _ (by omega)
  refine v.elim (p:=rename j Q) (e:=d+2^158) ?_ ((depth_rename ..).le.trans sz)
  intro sm
  refine h.head.mix (d:=d) h.middle ((k.map ix).map l) ((a.map ix).map l)
    h.first p (z 8) (z 2) (z 10) sm ?_
  intro r Λ t iy u z' cut
  have e := Force.comp ix (Force.comp l iy)
  rw [Line.rename_comp,Line.rename_comp]
  exact use e (t g.succ) (t X.succ) (t U.succ) (t V.succ) (t 0) u
    ⟨h.map iy,carry iy v.opened.pf,z',cut⟩

theorem First.second (z : First Γ f g X U V h u)
    (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Order.Compose.Joint.Ordinals.Inputs Γ) (a : Ready Γ rules)
    (valid : Pf Γ (.mem u (f 2)) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ q,
      Second Δ (j ∘ f) (j g) (j X) (j U) (j V) (j h) (j u) q →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^158) := by
  have r := inRank (tables i).v.carrier valid
  refine z.chain.middle.mix z.chain.top k a z.chain.last (pad r (by decide))
    (f 4) (f 0) (f 10) sz ?_
  intro m Δ j ix q spec' cut
  exact use ix q ⟨z.map ix,carry ix valid,spec',cut⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

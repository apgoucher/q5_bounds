import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerStages

/-! # Power names at the graph's upper domain

Only the level and listing records use the projected index. Every use
of the graph, setup axioms and registered separation laws retains the
original assignment to the nineteen parameters. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (done bounded trans ordOfReg)
open Force (Pf T named get pad carry comp carryValid carryEdge)
open Decide
open CodeInduction.ForcedFinish
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Power.Recode (Uniform good)
namespace Upper

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U W L M u z β θ H γ J : Fin n}

/-- The level at slot 9 replaces the critical level in the listing data. -/
def index (α : Fin 19 → Fin n) (L : Fin n) (j : Fin 19) :=
  if j = 6 then α 9 else if j = 12 then L else α j

theorem index_map (f : Fin n → Fin m) (α : Fin 19 → Fin n) (L : Fin n) :
    f ∘ index α L = index (f ∘ α) (f L) := by
  funext j
  simp only [Function.comp_apply,index]
  split <;> first | rfl | split <;> rfl

theorem move (un : Universe Γ (index α L) U W M) (i : Force.extend f Γ Δ) :
    Universe Δ (index (f ∘ α) (f L)) (f U) (f W) (f M) := by
  rw [← index_map]
  exact un.map i

theorem stageMap (s : Union.Stage Γ (index α L) u θ H) (i : Force.extend f Γ Δ) :
    Union.Stage Δ (index (f ∘ α) (f L)) (f u) (f θ) (f H) := by
  rw [← index_map]
  exact s.map i

theorem eligible (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (st : Union.Stage Γ (index α L) u θ H)
    (rows : Live.Rows Γ (targetSite α) z) (sub : Pf Γ (Order.Compose.sub z H) 512) :
    Inside Γ (targetSite α) L z (2^243) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  have lo := CheckRank.subsetIn st.low un.data.low st.small sub
  have hi := CheckRank.memberIn un.data.low un.data.high un.data.rise lo
  have t := Live.ofRows un.data st.pair k.unions rows (pad hi (by decide))
  exact ⟨pad lo (by decide),pad t (by decide)⟩

/-- A single positive sheet witnesses the comparison at the new level. -/
theorem recode (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (paid : closedAtInput Power.Recode.rule.sentence ∈ Ω)
    (st : Union.Stage Γ (index α L) u θ H) (st' : Union.Stage Γ (index α L) u γ J)
    (rise : Pf Γ (.mem θ γ) 24) (run : Uniform Γ (targetSite α) u H) :
    Power.Local Γ (targetSite α) u J := by
  intro m Δ f i t y vt ly inc go
  refine run i t y vt ly ?_
  intro k Ξ g j q vq qt dec
  have a := comp i j
  have e' := comp e a
  refine pad (Power.Recode.withSheet (d:=2^248+1024) (BoundedName.receipt e' paid)
    (targetSite ((g ∘ f) ∘ α)) q (g y) (g (f u)) (g (f H)) ?_) (by decide)
  intro r Λ l I z table
  have b := comp a I
  have c := comp j I
  have ctx := comp e b
  have S := stageMap st b
  have E := S.low.ground.equality
  have O := Union.preorderAt ctx
  have A := basis ctx
  have R := move un b
  have lz := eligible ctx R S (table.live E) table.sub
  have lo := CheckRank.subsetIn S.low (st'.map b).low (carry b rise) table.sub
  have eQ := Power.Recode.Sheet.equal (α:=index ((l ∘ (g ∘ f)) ∘ α) (l (g (f L))))
    (p:=l (g t)) (q0:=l q) (y:=l (g y)) (z:=z) O table S R A (dec.map I)
    (fun k => inc (comp c k)) (carryValid c vt) (carryValid I vq)
    (carryEdge I qt) (carry c ly) lz.live
  exact go c (l q) z (carryValid I vq) (pad (carryEdge I qt) (by decide))
    (pad lo (by decide)) (pad lz.live (by decide)) (table.cover E O) eQ

/-- The caller keeps the actual filter as well as the semantic row law.
The filter certifies that every child of the new name has an empty tag. -/
theorem emit (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ (index α L) U W M)
    (paid : closedAtInput Power.rule.sentence ∈ Ω)
    (st : Union.Stage Γ (index α L) u γ J)
    (loc : Power.Local Γ (targetSite α) u J)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f L) z (2^243) →
      Power.Filtered Δ (targetSite (f ∘ α)) (f u) (f J) z →
      Power.Rows Δ (targetSite (f ∘ α)) (f u) z → Pf Δ .bot d) :
    Pf Γ .bot (d+96) := by
  refine BoundedName.withTable (P:=Power.plan) (BoundedName.receipt e paid)
    List.mem_cons_self (Power.powerSlots (targetSite α) u) J ?_
  intro m Δ f i z raw
  have h := Power.asFilter (targetSite α) u f raw
  have F := stageMap st i
  have low := eligible (comp e i) (move un i) F (h.live F.low.ground.equality) raw.subset
  exact go i z low h (h.rows F.low F.pair F.zero (Power.Local.map loc i))

end Upper
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end

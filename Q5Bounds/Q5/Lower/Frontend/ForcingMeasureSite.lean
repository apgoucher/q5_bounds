import Q5Bounds.Q5.Lower.Frontend.CodeForceBundle
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupport
import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueEquality

/-! # The twenty measure tests over a site supporting forced equality

The four equality sentences in the ordinary derivation use no slots.
Their forced proofs are uniform in the seven chosen names.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)
open Force (Pf tr T Site)
open Search.Reflection
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

def siteTests : List (HF.Formula 7) := normalTests ++ (test 1 3 4 5 6 :: rest)

theorem siteDepth : ∀ v ∈ siteTests, depth v ≤ 512 :=
  fun v i => reducedDepth v (List.mem_append_right _ i)

section
attribute [local irreducible] Force.tr

theorem trClosed (ρ : Fin m → Fin n) (v : HF.Formula 0) :
    tr w p ρ (Order.closed m v) = tr w p Fin.elim0 v := by
  rw [Order.closed, Force.trRename,
    show ρ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n) from funext (fun i => i.elim0)]

theorem siteEqualities (ρ : Fin 7 → Fin n) (A : Foundation.Data Γ w)
    (valid : Pf Γ (Force.valid w p) T) (enough : T+712 ≤ h) :
    ∀ v ∈ equality, Pf Γ (tr w p ρ v) h := by
  intro v i
  simp only [equality,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl | rfl <;> rw [trClosed]
  · exact Force.pad (ForcedUnique.refl A valid) (le_trans (by decide) enough)
  · exact Force.pad (ForcedUnique.symm A p) (le_trans (by decide) enough)
  · exact Force.pad (ForcedUnique.trans A p) (le_trans (by decide) enough)
  · exact Force.pad (ForcedUnique.mem A p) enough

end

open SetArithmetic (rename)
open Force (Bundle)
open CodeInduction
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {ρ : Fin 7 → Fin n}

theorem siteTestCount : siteTests.length = 20 := by rfl

private abbrev startHeight := T+80*2^220+80

/-- Supply the four closed equality laws without any test involving a fresh slot. -/
theorem siteRankBody (A : Foundation.Data Γ w) (b : Bundle.Ready Γ w p ρ siteTests 0) :
    Pf Γ (tr w p (fun _ => ρ 0) inRank) (2*T) := by
  have inputs : ∀ v ∈ reduced, Pf Γ (tr w p ρ v) startHeight := by
    intro v i
    rcases List.mem_append.mp i with e | e
    · exact siteEqualities ρ A b.live (by decide) v e
    exact Force.pad (b.lookup v e) (Nat.zero_le _)
  have t := Force.forceFromBound (cap:=2^220) (base:=startHeight) (by decide) (by decide)
    (Force.persistBound (by decide) (by decide)) (Force.dneBound (by decide) le_rfl)
    reducedAssembly le_rfl (fun v i => (reducedDepth v i).trans (by decide))
    A.order b.live b.names inputs le_rfl
  have eq : conclusion (0 : Fin 7) = rename (fun _ : Fin 1 => 0) inRank := by
    rw [inRank,← conclusion_exact,conclusion_map]
  rw [eq,Force.tr,Line.Ground.translateRename] at t
  exact Force.pad t (by decide)

theorem siteRankByCuts (A : Foundation.Data Γ w) (b : Bundle.Ready Γ w p ρ siteTests h)
    (enough : 2*T ≤ h) :
    Pf Γ (tr w p (fun _ => ρ 0) inRank) (h+60) := by
  have a : Foundation.Data (Bundle.scope Γ w p ρ siteTests) w :=
    A.map (Bundle.enter Γ w p ρ siteTests)
  have bound : depth (tr w p (fun _ => ρ 0) inRank) ≤ 2^253 := by
    have t := Line.Ground.depth_bound inRank p w.carrier w.order w.names (fun _ => ρ 0)
    exact t.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 rankDepth) 86).trans (by decide))
  have c := b.toBundle.cuts (fun v i => (siteDepth v i).trans (by decide)) bound
    (siteRankBody a b.inScope)
  rw [siteTestCount, max_eq_left enough] at c
  exact c

/-- Compatibility with the original bound. Use `siteRankByCuts` for the tighter cost. -/
theorem siteRank (ρ : Fin 7 → Fin n) (A : Foundation.Data Γ w)
    (valid : Pf Γ (Force.valid w p) T) (live : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (inputs : ∀ v ∈ siteTests, Pf Γ (tr w p ρ v) h) (enough : 2*T ≤ h) :
    Pf Γ (tr w p (fun _ => ρ 0) inRank) (h+20620) :=
  Force.pad (siteRankByCuts (ρ:=ρ) (p:=p) A ⟨⟨inputs⟩, valid, live⟩ enough) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end

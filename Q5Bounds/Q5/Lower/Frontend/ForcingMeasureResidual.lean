import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureMonotone
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureCardEdge
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSite

/-! # Eighteen independent tests for the rank conclusion

The head supplies the cardinal comparison on the actual two check names.
In the context of the remaining tests, derive upward closure from the
complement slice and reflection. The proofs use one condition throughout.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (Pf T Site tr checkAt pad Bundle)
open Pinned (targetSite)
open Prepared.Bearing CodeInduction
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open Superhuge (uncountableCardinal)
open Two (domain)

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {p : Fin n} {ρ : Fin 7 → Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

def residual : List (HF.Formula 7) :=
  normalTests ++ [test 1 3 4 5 6, uncountableCardinal 1, uncountableCardinal 2, domain 4 1 2]
  ++ cutInputs ++ [defines 3 4 5 6, hit 5 6 4, reflects 4 5 6, enumerates 5 6 2,
    slice .meet 4 5 6 2, slice .complement 4 5 6 2, slice .cone 4 5 6 2]

theorem residualCount : residual.length = 18 := by rfl

private theorem cover (v : HF.Formula 7) (i : v ∈ siteTests) :
    v = .mem 1 2 ∨ v = monotone 4 5 6 ∨ v ∈ residual := by
  simp only [siteTests,rest,cardInputs,laws,residual,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at i ⊢
  tauto

private theorem includeTests : residual ⊆ siteTests := by
  intro v i
  simp only [siteTests,rest,cardInputs,laws,residual,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at i ⊢
  tauto

private theorem upward : Pr residual (monotone 4 5 6) 232 := by
  apply monotoneOfComplement (l:=2)
  · exact take (List.mem_append_right _ (.tail _ (.tail _ List.mem_cons_self)))
  exact take (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

private def withEdge := HF.Formula.mem 1 2 :: residual

theorem residualRank (a : Foundation.Data Γ w)
    (b : Bundle.Ready Γ w p ρ residual h) (c : Pf Γ (tr w p ρ (.mem 1 2)) h)
    (enough : 2*T+4700 ≤ h) :
    Pf Γ (tr w p (fun _ => ρ 0) inRank) (h+57) := by
  let V := Bundle.scope Γ w p ρ withEdge
  have j := Bundle.enter Γ w p ρ withEdge
  have e : Foundation.Data V w := a.map j
  have size : ∀ v ∈ residual, depth v ≤ 512 := fun v i => siteDepth v (includeTests i)
  have big : Bundle.Ready Γ w p ρ withEdge h := by
    refine ⟨⟨fun v i => ?_⟩, b.live, b.names⟩
    rcases List.mem_cons.mp i with rfl | k
    · exact c
    exact b.lookup v k
  let low : Bundle.Ready V w p ρ residual (2*T) :=
    ⟨⟨fun v i => Force.pad (big.inScope.lookup v (.tail _ i)) (Nat.zero_le _)⟩, big.inScope.live, big.inScope.names⟩
  have mon := low.force upward le_rfl (fun v i => (size v i).trans (by decide)) e.order le_rfl

  have adj : Bundle.Ready V w p ρ siteTests (2*T+4640) := by
    refine ⟨⟨fun v i => ?_⟩, low.live, low.names⟩
    rcases cover v i with rfl | rfl | k
    · exact Force.pad (big.inScope.lookup _ List.mem_cons_self) (Nat.zero_le _)
    · exact mon
    exact Force.pad (low.lookup v k) (by omega)
  have bound : depth (tr w p (fun _ => ρ 0) inRank) ≤ 2^253 := by
    have t := Line.Ground.depth_bound inRank p w.carrier w.order w.names (fun _ => ρ 0)
    exact t.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 rankDepth) 86).trans (by decide))
  have r := big.toBundle.cuts (by
    intro v i
    rcases List.mem_cons.mp i with rfl | k
    · exact of_decide_eq_true rfl
    exact (size v k).trans (by decide)) bound (siteRankByCuts e adj (by decide))
  rw [max_eq_left enough] at r
  exact r

theorem rankAtHead (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (col : Atoms.Equation.Instances Ω)
    (b : Bundle.Ready Γ (targetSite α) p ρ residual h)
    (k : Pf Γ (checkAt (ρ 1) (α 6)) (h-12)) (l : Pf Γ (checkAt (ρ 2) (α 8)) (h-12))
    (enough : 2*T+4700 ≤ h) :
    Pf Γ (tr (targetSite α) p (fun _ => ρ 0) inRank) (h+57) :=
  residualRank (Pinned.siteAt i (setupSite col)) b
    (Force.pad (cardEdgeAtHead ρ i col b.live k l) (by unfold T at *; omega)) enough

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end

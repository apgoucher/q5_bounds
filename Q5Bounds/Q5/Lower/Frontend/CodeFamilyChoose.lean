import Q5Bounds.Q5.Lower.Frontend.CodeFamilyCheck
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyLive
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBounds
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraph
import Q5Bounds.Q5.Lower.Frontend.CodeFamilySite
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyDomain
import Q5Bounds.Q5.Lower.Frontend.CodeCheckFamily

/-! # Forming the auxiliary sets in one context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q b X : Fin n} {f : Fin n → Fin m}

namespace Family
open CheckSeparation
open private Line.rename_comp Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renNumbers from Q5Bounds.Q5.Lower.Frontend.CodeCheckFamily

variable {Ω : List (HF.Formula 1)} {W L κ M G S : Fin n}
attribute [local irreducible] checkAt

theorem smallFamily (g : Fin 16 → Fin n) : price (rename g family) + 64 ≤ K := by
  rw [price,depth_rename]
  have h := familyDepth
  unfold K; omega

theorem pack (g : Fin 16 → Fin n) (num : Pf Γ (numbers W) 48)
    (ck : Pf Γ (checkAt U W) (2^243+2^230))
    (live : Pf Γ (named (Atoms.site.map g) U) (2^243+2^232)) :
    Pf Γ (rename g family) (2^243+2^233) := by
  let τ : Fin 18 → Fin n := Fin.cases U (Fin.cases W g)
  have r : price (andF (numbers W) (checkAt U W)) ≤ K ∧
      price (andF (named (Atoms.site.map g) U) (andF (numbers W) (checkAt U W))) ≤ K := by
    have l := numbersDepth W
    have m := checkDepth U W
    simp only [price,depth_and,named,depth,K]; omega
  have b : Pf Γ (rename τ checked) (2^243+2^232+24) := by
    rw [checked,Line.rename_and,Line.rename_and,renNumbers,renCheck]
    exact live.andI (num.andI ck r.1) r.2
  have c : price family ≤ K := by
    have h := familyDepth
    unfold price K; omega
  exact pad (Prepared.closeBlock (m:=2) (r:=16) b c) (by decide)

/-- Open the range, graph, and tags in that order. Compute coverage in
    the final context so all four deductions use the same parameters. -/
theorem choose (g : Fin 16 → Fin n) (k : Laws Γ)
    (a : FamilySite.Data Γ (Atoms.site.map g) W κ L t M)
    (s : Inputs Ω) (c : Atoms.Equation.Closed Γ Ω) :
    Pf Γ (rename g family) (2^244-65536) := by
  refine pad (useFilter (e:=2^243+2^233+96) (s.valuesAt c L W) (smallFamily g) ?_)
    (by decide)
  intro _ i values
  rw [Line.rename_comp]
  refine useFilter (e:=2^243+2^233+48) (s.graphAt (c.map i) M.succ W.succ L.succ)
    (smallFamily _) ?_
  intro _ j graph
  rw [Line.rename_comp]
  refine useFilter (e:=2^243+2^233) (s.tagsAt (c.map (comp i j)) L.succ.succ 1)
    (smallFamily _) ?_
  intro _ l tags
  rw [Line.rename_comp]
  have m := comp (comp i j) l
  have A := a.map m
  have K' := k.map m
  have v := carryDescription (comp j l) values
  have u := carryDescription l graph
  have cov := coverage K' A.low A.nums s (c.map m)
  have bound : FamilyGraph.PairBound _ M.succ.succ.succ W.succ.succ.succ L.succ.succ.succ :=
    CheckRank.atFamily A
  have good := FamilyGraph.build K'.nums.eq K'.pair bound u (pad A.nums (by decide)) cov
  have ck := check K' A.low A.nums cov v tags good bound u
  exact pack (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ g) A.nums ck (live K' A cov v tags)

end Family

end Q5Bounds.Frontend.SetProof.Decide
end

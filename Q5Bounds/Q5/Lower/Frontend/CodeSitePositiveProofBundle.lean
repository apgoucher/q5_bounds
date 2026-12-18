import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofChecks

/-! # Simultaneous row laws for a single witness set

Project the law for any tag from one acceptance proof. The lookup cost
depends on the number of tags, independently of the numerical input
and of the size of the set of occupied addresses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf fit pad)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n d : Nat} {Γ : List (HF.Formula n)} {W : Fin n}
    {laws : List (HF.Formula 1)} {rest row : HF.Formula 1}

def bundle (laws : List (HF.Formula 1)) (rest : HF.Formula 1) :=
  laws.foldr andF rest

theorem bundleSize (each : ∀ p ∈ laws, depth p ≤ d) (last : depth rest ≤ d) :
    depth (bundle laws rest) ≤ d + 3 * laws.length := by
  induction laws with
  | nil => exact last
  | cons p ps ih =>
    have a := each p List.mem_cons_self
    have b := ih (fun q h => each q (.tail _ h))
    change depth (andF p (bundle ps rest)) ≤ _
    rw [depth_and,List.length_cons]
    omega

private theorem project (sm : depth (bundle laws rest) ≤ 1000)
    (has : row ∈ laws) (valid : Pf Γ (accepts (bundle laws rest) W) d) :
    Pf Γ (accepts row W) (d+24*laws.length) := by
  induction laws generalizing d with
  | nil => cases has
  | cons p ps ih =>
    change depth (andF p (bundle ps rest)) ≤ 1000 at sm
    change Pf Γ (rename (fun _ => W) (andF p (bundle ps rest))) d at valid
    have room := fit ((depth_rename (fun _ : Fin 1 => W) (andF p (bundle ps rest))).le.trans
      (sm.trans (by decide : 1000 ≤ 4000)))
    rw [Line.rename_and] at room valid
    rw [List.length_cons]
    rcases List.mem_cons.mp has with rfl|mem
    · exact pad (valid.left room) (by omega)
    · rw [depth_and] at sm
      exact pad (ih (by omega) mem (valid.right room)) (by omega)

theorem registered (sm : depth (bundle laws rest) ≤ 996) (count : laws.length ≤ 84)
    (has : row ∈ laws) : Clause (specification (bundle laws rest)) row := by
  intro n Γ W valid
  have s := specSize sm
  change depth (bundle (basic :: laws) rest) ≤ 1000 at s
  exact pad (project s (.tail _ has) valid) (by rw [List.length_cons];omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end

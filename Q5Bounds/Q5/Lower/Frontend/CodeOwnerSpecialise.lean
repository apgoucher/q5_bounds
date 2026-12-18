import Q5Bounds.Q5.Lower.Frontend.CodeGraph
import Q5Bounds.Q5.Lower.Frontend.CodeLocalPattern
import Q5Bounds.Q5.Lower.Frontend.CodeOwnerGuard

/-! # Specializing tests under two new raw variables -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open GraphSetup (names)
open private Q5Bounds.Frontend.lifts Q5Bounds.Frontend.Proof.reopen
  Q5Bounds.Frontend.Proof.reopen_cost from Q5Bounds.Q5.Lower.Frontend.Instantiate
open private Q5Bounds.Frontend.Source.Forcing.Realize.Critical.project
  bundleRank testRank from Q5Bounds.Q5.Lower.Frontend.CodeGraph

abbrev B : Ctx := .raw :: S
abbrev g : Cls B := (key.weakenFree Kind.raw).weakenFree Kind.raw
abbrev arc : Form B := edge g (old top) top
abbrev first : Form B := edge g (old (old start)) (old (old image))

abbrev stage (p q : Form B) := arc.imp (first.imp (p.iff q))
abbrev bothVars := liftHyps .raw (liftHyps .raw context)

variable {U : Ctx}

def plug₂ : {U : Ctx} → Actual U B → Actual (U ++ names) B
  | [], _ => fun j => .fvar (.there (.there (.there j)))
  | _ :: _, σ => fun j => match j with
    | .here => σ .here
    | .there k => plug₂ (fun i => σ (.there i)) k

private theorem restore₂ (Γ : Assumptions names) (σ : Actual U B) :
    (Q5Bounds.Frontend.lifts Γ U).map (fun a => a.substituteFree (plug₂ σ)) =
      liftHyps .raw (liftHyps .raw (liftHyps .num Γ)) := by
  induction U with
  | nil =>
    simp only [liftHyps,List.map_map]
    apply congrArg (fun f => List.map f Γ)
    funext a
    change inst a (plug₂ σ) = ((a.weakenFree Kind.num).weakenFree Kind.raw).weakenFree Kind.raw
    simp only [Formula.weakenFree,Renaming.weakenFree,Renaming.free,Formula.rename,Formula.renameMapped_comp]
    let ρ : VariableRenaming names B := fun j => .there (.there (.there j))
    exact Formula.substituteMapped_of_renaming ρ a
  | cons s U ih =>
    simp only [Q5Bounds.Frontend.lifts,liftHyps,List.map_map]
    have k := ih (fun i => σ (.there i))
    simp only [liftHyps,List.map_map] at k
    refine Eq.trans ?_ k
    apply congrArg (fun f => List.map f (Q5Bounds.Frontend.lifts Γ U))
    funext a
    change (a.weakenFree s).substituteFree (plug₂ σ) = _
    rw [show a.weakenFree s = inst a (VariableSubstitution.of_renaming (VariableRenaming.weaken s))
      from (Formula.substituteMapped_of_renaming (VariableRenaming.weaken s) a).symm,inst_subst]
    rfl

theorem underTwo {t : Test} (P : Form (U ++ names)) (σ : Actual U B)
    (ht : t ∈ standard requests) (eq : t.statement = quantify names U P) :
    Deduction bothVars (P.substituteFree (plug₂ σ)) 5961 (108 + 2 * U.length) := by
  obtain ⟨d,r,h⟩ := Q5Bounds.Frontend.Source.Forcing.Realize.Critical.project ⟨t,ht,eq⟩
  have rank := testRank bundleRank ht
  rw [eq,quantify_rank] at rank
  have lifted : Deduction (liftHyps .raw (liftHyps .raw (liftHyps .num (assumptions (standard requests)))))
      (P.substituteFree (plug₂ σ)) 5961 (106 + 2 * U.length) := by
    rw [← restore₂ _ σ]
    obtain ⟨hd,rd⟩ := Q5Bounds.Frontend.Proof.reopen_cost U P d
    refine ⟨.subst _ (Q5Bounds.Frontend.Proof.reopen U P d),rd.trans (max_le r (rank.trans (by decide))),?_⟩
    rw [Proof.height,hd]
    omega
  exact ((lifted.weaken _).weaken _).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner

import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicTree
import Q5Bounds.Q5.Lower.Frontend.CodeRowLayout

/-! # Assigning decoded propositional occurrences to their actual slots

Each non-variable occurrence in the twenty schemata has its own pattern.
Variables may repeat and always read their original registers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad)
open Trail (Fits Stage)
open Trail.Loaded (loaded)
open SetArithmetic (rename)
open GraphKit (depth depth_and)

open Source.Forcing.Arithmetic.Test (pairF)
open Propositional (Tree schema)
open private Propositional.nodes Propositional.comparePatterns
  from Q5Bounds.Q5.Lower.Frontend.CodeRowLayout

variable {n : Nat} {Γ : List (HF.Formula n)} {X Y Z W a : Fin n} {k : Nat}

def Wired (Γ : List (HF.Formula n)) (ρ : Pattern → Fin n) : Tree → Prop
  | .x | .y | .z => True
  | .const v => ∃ t r, Pf Γ (number t) 0 ∧ Pf Γ (number r) 0 ∧
      Pf Γ (numeralF t (if v then 1 else 0)) 0 ∧ Pf Γ (numeralF r 0) 0 ∧
      Pf Γ (pairF t r (ρ (Tree.const v).code)) 0
  | .neg u => ∃ t, Pf Γ (number t) 0 ∧ Pf Γ (number (ρ u.code)) 0 ∧
      Pf Γ (numeralF t 4) 0 ∧ Pf Γ (pairF t (ρ u.code) (ρ (Tree.neg u).code)) 0 ∧
      Wired Γ ρ u
  | .bin op u v => ∃ t r, Pf Γ (number (ρ u.code)) 0 ∧ Pf Γ (number (ρ v.code)) 0 ∧
      Pf Γ (numeralF t op) 0 ∧ Pf Γ (pairF t r (ρ (Tree.bin op u v).code)) 0 ∧
      Pf Γ (pairF (ρ u.code) (ρ v.code) r) 0 ∧ Wired Γ ρ u ∧ Wired Γ ρ v

local instance : DecidableEq Pattern := Propositional.comparePatterns

private theorem distinct : ∀ i : Fin 20, (Propositional.nodes (schema i)).Nodup := by
  decide +kernel

private theorem nonvariables (t : Tree) :
    Pattern.x ∉ Propositional.nodes t ∧ Pattern.y ∉ Propositional.nodes t ∧
    Pattern.z ∉ Propositional.nodes t := by
  induction t with
  | x | y | z => simp [Propositional.nodes]
  | const v => cases v <;> simp [Propositional.nodes,Tree.code]
  | neg t ih => simpa [Propositional.nodes,Tree.code] using ih
  | bin op p q a b =>
    simp [Propositional.nodes,Tree.code]
    exact ⟨⟨a.1,b.1⟩,⟨a.2.1,b.2.1⟩,⟨a.2.2,b.2.2⟩⟩

/-- Only the non-variable occurrences constrain the temporary slot map.
This permits either subtree to be embedded in the eventual full map. -/
private theorem assign (t : Tree) (hn : (Propositional.nodes t).Nodup)
    (h : Read Γ X Y Z W t.code a) :
    ∃ σ : Pattern → Fin n, ∀ ρ : Pattern → Fin n,
      ρ .x = X → ρ .y = Y → ρ .z = Z →
      (∀ p ∈ Propositional.nodes t, ρ p = σ p) →
      ρ t.code = a ∧ Wired Γ ρ t := by
  induction t generalizing a with
  | x =>
    rw [Tree.code] at h
    cases h
    exact ⟨fun _ => X,fun _ hx _ _ _ => ⟨hx,trivial⟩⟩
  | y =>
    rw [Tree.code] at h
    cases h
    exact ⟨fun _ => Y,fun _ _ hy _ _ => ⟨hy,trivial⟩⟩
  | z =>
    rw [Tree.code] at h
    cases h
    exact ⟨fun _ => Z,fun _ _ _ hz _ => ⟨hz,trivial⟩⟩
  | const v =>
    refine ⟨fun _ => a,?_⟩
    intro ρ _ _ _ g
    have atRoot : ρ (Tree.const v).code = a := g _ List.mem_cons_self
    refine ⟨atRoot,?_⟩
    rw [Wired,atRoot]
    rw [show (Tree.const v).code = .node (.lit (if v then 1 else 0)) (.lit 0)
      by cases v <;> rfl] at h
    cases h with
    | pair nt nr p left right =>
      cases left with
      | lit tag =>
        cases right with
        | lit zero => exact ⟨_,_,nt,nr,tag,zero,p⟩
  | neg u ih =>
    rw [Propositional.nodes,List.nodup_cons] at hn
    rw [Tree.code] at h
    cases h with
    | pair nt nu p left right =>
      cases left with
      | lit tag =>
        obtain ⟨σ,child⟩ := ih hn.2 right
        let root := (Tree.neg u).code
        refine ⟨fun i => if i = root then a else σ i,?_⟩
        intro ρ hx hy hz g
        have atRoot : ρ root = a := (g root List.mem_cons_self).trans (if_pos rfl)
        have w := child ρ hx hy hz (fun i hi =>
          (g i (.tail _ hi)).trans (if_neg (show i ≠ root by intro e; subst i; exact hn.1 hi)))
        refine ⟨atRoot,?_⟩
        unfold root at atRoot
        rw [Wired,atRoot,w.1]
        exact ⟨_,nt,nu,tag,p,w.2⟩
  | bin op u v l r =>
    rw [Propositional.nodes,List.nodup_cons,List.nodup_append] at hn
    rw [Tree.code] at h
    cases h with
    | pair _ _ p left right =>
      cases left with
      | lit tag =>
        cases right with
        | pair nu nv q a₁ a₂ =>
          obtain ⟨σ,lc⟩ := l hn.2.1 a₁
          obtain ⟨τ,rc⟩ := r hn.2.2.1 a₂
          let root := (Tree.bin op u v).code
          refine ⟨fun i => if i = root then a else if i ∈ Propositional.nodes u then σ i else τ i,?_⟩
          intro ρ hx hy hz g
          have atRoot : ρ root = a := (g root List.mem_cons_self).trans (if_pos rfl)
          have left := lc ρ hx hy hz (by
            intro i hi
            have m := List.mem_append_left (Propositional.nodes v) hi
            have ne : i ≠ root := by intro e; subst i; exact hn.1 m
            exact (g i (.tail _ m)).trans ((if_neg ne).trans (if_pos hi)))
          have right := rc ρ hx hy hz (by
            intro i hi
            have m := List.mem_append_right (Propositional.nodes u) hi
            have ne : i ≠ root := by intro e; subst i; exact hn.1 m
            have miss : i ∉ Propositional.nodes u := fun e => hn.2.2.2 i e i hi rfl
            exact (g i (.tail _ m)).trans ((if_neg ne).trans (if_neg miss)))
          refine ⟨atRoot,?_⟩
          unfold root at atRoot
          rw [Wired,atRoot,left.1,right.1]
          exact ⟨_,_,nu,nv,tag,p,q,left.2,right.2⟩

theorem wire (hk : k < 20) (h : Read Γ X Y Z W (schema k).code a) :
    ∃ ρ : Pattern → Fin n, ρ (schema k).code = a ∧ Wired Γ ρ (schema k) := by
  obtain ⟨σ,matchAll⟩ := assign (schema k) (distinct ⟨k,hk⟩) h
  let init : Pattern → Fin n := fun p => match p with
    | .x => X | .y => Y | .z => Z | _ => W
  let ρ := fun p => if p ∈ Propositional.nodes (schema k) then σ p else init p
  obtain ⟨nx,ny,nz⟩ := nonvariables (schema k)
  exact ⟨ρ,matchAll ρ (if_neg nx) (if_neg ny) (if_neg nz) (fun _ i => if_pos i)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end

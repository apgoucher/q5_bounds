import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagFixedCost
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStage

/-! # Fixed-code graph inversion without four placeholder registers

A closed literal tree never reads a metavariable. Redirecting every
unused register to the conclusion therefore preserves the expression
bounds and the graphs at every pair. This allows reuse of the ordinary
pattern reader with the conclusion in each placeholder slot. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Row.Rejection
open MatrixEval.RejectPath (Pattern)
open MatrixEval (Arg E)
open MatrixEval.Limited (graph wks bound)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename Slots)
open GraphKit (depth)
open Strong (Pf pad extra get)
open Probe.Logic (stage expr valid cost Read Args)
open Probe.Unread (Output)
open Row.MP.Witness.Reach (Base)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.matchesCode
  from Q5Bounds.Q5.Lower.TheoryReject
open MatrixEval.RejectPath.TheoryCode (matchesCode)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
  {f : Fin 17 → Fin n} {L Z l D M c : Fin n} {t : Pattern}

private def values (t : Pattern) :=
  t.read (E.lit 0) (.lit 0) (.lit 0) (.lit 0)

private theorem admissible (ok : literal t = true) : valid t = true := by
  induction t with
  | node a b ih jh =>
    rw [literal,Bool.and_eq_true] at ok
    rw [valid,ih ok.1,jh ok.2]; rfl
  | lit => exact ok
  | _ => cases ok

private theorem sameBound (ok : literal t = true) (ρ τ : Nat → Arg B) :
    bound ρ (values t) = bound τ (expr t) := by
  induction t with
  | node a b ih jh =>
    rw [literal,Bool.and_eq_true] at ok
    change bound ρ (.bin .pair (values a) (values b)) = bound τ (.bin .pair (expr a) (expr b))
    rw [bound,bound,ih ok.1,jh ok.2]
  | lit => rfl
  | _ => cases ok

private theorem sameGraph (ok : literal t = true) (ρ τ : Nat → Arg B) (z : Arg B) :
    graph ρ z (values t) = graph τ z (expr t) := by
  induction t generalizing B with
  | node a b ih jh =>
    rw [literal,Bool.and_eq_true] at ok
    change graph ρ z (.bin .pair (values a) (values b)) =
      graph τ z (.bin .pair (expr a) (expr b))
    rw [graph,graph,sameBound ok.1 ρ τ,sameBound ok.2 (wks ρ) (wks τ),
      ih ok.1 (wks ρ) (wks τ),jh ok.2 (wks (wks ρ)) (wks (wks τ))]
  | lit => rfl
  | _ => cases ok

theorem openFixed (p : HF.Formula 0) (good : safe p) (A : Base Γ)
    (na : Pf Γ (number (f 10)) 0)
    (a : Pf Γ (stage.view (Probe.Logic.slots f L Z l D M c)
      (matchesCode (WholenessProof.pureSentence p))) 0)
    (size : depth (stage.view (Probe.Logic.slots f L Z l D M c)
      (matchesCode (WholenessProof.pureSentence p))) ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      Read Δ (g (f 10)) (g (f 10)) (g (f 10)) (g (f 10)) (pattern p) (g (f 10)) →
      Pf Δ .bot d) :
    Pf Γ .bot (d+2^226*127000+2^230) := by
  obtain ⟨ok,comp,lim⟩ := good
  let F := Probe.Logic.slots f L Z l D M c
  refine Probe.Calc.readTest (s:=stage) (f:=F) (G:=f 10) (a:=values (pattern p))
    A 10 .here rfl rfl a size le_rfl ?_
  intro m Δ g e x z eq out small
  let R := fun _ : Nat => wks stage.reg 10
  let U : Fin 13 → Fin m := Fin.cases x (g ∘ F)
  let S := stage.slots.bind
  let ρ := wks stage.reg
  have nr := Row.MP.numMap e na
  have ar : Args Δ S U R (g (f 10)) (g (f 10)) (g (f 10)) (g (f 10)) :=
    ⟨⟨.there .here,rfl,rfl⟩,⟨.there .here,rfl,rfl⟩,⟨.there .here,rfl,rfl⟩,⟨.there .here,rfl,rfl⟩,
      nr,nr,nr,nr⟩
  rw [sameGraph ok (wks ρ) (wks R)] at out small
  refine pad (Probe.Logic.decode (pattern p) (admissible ok) (r:=z) (a:=g (f 10))
    (d:=d) (A.map e) ar nr (pad eq (by decide)) out small ?_) (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ lim) d)
  intro k Θ h j u _ _ parse atRoot
  have link := atRoot comp
  subst u
  exact body (Force.comp e j) parse

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end

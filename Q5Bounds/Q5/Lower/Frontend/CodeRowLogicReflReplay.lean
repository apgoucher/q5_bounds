import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflSubstitution
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSlots

/-! # Replaying the equality axiom in the substitution test

Separate the graph of the parsed implication from the two requested
instances. One set of intermediate pair values then gives the same
arithmetic comparison and bounds for both queries.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open MatrixEval (E P)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
open Special (querySlots queryStage Room)
variable {L O l M c o b w z : Fin n}

structure Replay (Γ : List (HF.Formula n)) (a X Y Z W t r i j u v k b : Fin n) : Prop where
  outer : Parts Γ t r a
  tag : AddSeed.Pf Γ (numeralF t 7) 24
  body : Parts Γ i j r
  left : Parts Γ u v i
  leftTag : AddSeed.Pf Γ (numeralF u 3) 24
  terms : Parts Γ X Y v
  right : Parts Γ k b j
  rightTag : AddSeed.Pf Γ (numeralF k 7) 24
  forms : Parts Γ Z W b

theorem replay (h : Read Γ X Y Z W (Pattern.logical 25) a) :
    ∃ t r i j u v k b, Replay Γ a X Y Z W t r i j u v k b := by
  change Read Γ X Y Z W (.node (.lit 7) (.node (.node (.lit 3) (.node .x .y))
    (.node (.lit 7) (.node .z .w)))) a at h
  cases h with
  | pair nt nr top hl hr =>
    cases hl with
    | lit tag =>
      cases hr with
      | pair ni nj mid h₁ h₂ =>
        cases h₁ with
        | pair nu nv lt h₃ h₄ =>
          cases h₃ with
          | lit ltag =>
            cases h₄ with
            | pair nx ny terms hx hy =>
              cases hx
              cases hy
              cases h₂ with
              | pair nk nb rt h₅ h₆ =>
                cases h₅ with
                | lit rtag =>
                  cases h₆ with
                  | pair nz nw forms hz hw =>
                    cases hz
                    cases hw
                    exact ⟨_,_,_,_,_,_,_,_,⟨nt.arithmetic,nr.arithmetic,top.arithmetic⟩,
                      tag.arithmetic,⟨ni.arithmetic,nj.arithmetic,mid.arithmetic⟩,
                      ⟨nu.arithmetic,nv.arithmetic,lt.arithmetic⟩,ltag.arithmetic,
                      ⟨nx.arithmetic,ny.arithmetic,terms.arithmetic⟩,
                      ⟨nk.arithmetic,nb.arithmetic,rt.arithmetic⟩,rtag.arithmetic,
                      ⟨nz.arithmetic,nw.arithmetic,forms.arithmetic⟩⟩

theorem Replay.bounds (h : Replay Γ a X Y Z W t r i j u v k b)
    (A : Base Γ) (nl : AddSeed.Pf Γ (number L) 0) (na : AddSeed.Pf Γ (number a) 48)
    (la : AddSeed.Pf Γ (.mem a L) (2^224)) :
    Small Γ L X (2^230) ∧ Small Γ L Y (2^230) ∧
    Small Γ L Z (2^230) ∧ Small Γ L W (2^230) := by
  have s := h.body.below A nl h.outer.right (h.outer.below A nl na la).2
  have p := h.terms.below A nl h.left.right (h.left.below A nl h.body.left s.1).2
  have q := h.forms.below A nl h.right.right (h.right.below A nl h.body.right s.2).2
  exact ⟨smallOf A nl h.terms.left p.1 (by decide),smallOf A nl h.terms.right p.2 (by decide),
    smallOf A nl h.forms.left q.1 (by decide),smallOf A nl h.forms.right q.2 (by decide)⟩

def pattern25 : E :=
  let J := fun u v => E.bin .pair u v
  J (.lit 7) (J (J (.lit 3) (J (.var 23) (.var 24)))
    (J (.lit 7) (J (.var 25) (.var 26))))

theorem Replay.check (h : Replay Γ (f 10) X Y Z W t r i j u v k b)
    (A : Base Γ) (na : AddSeed.Pf Γ (number (f 10)) 48) :
    Fits Γ (queryStage.view (querySlots f L O l D M c a o x y X Y Z W)
      (.eq (.var 10) pattern25)) (2^230) := by
  let σ := querySlots f L O l D M c a o x y X Y Z W
  have term : Tree Γ queryStage.slots σ queryStage.reg
      (.bin .pair (.var 23) (.var 24)) v 1 :=
    .node (AddSeed.pad h.left.right (by decide)) h.terms.eq
      (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ (AddSeed.pad h.terms.left (by decide)))
      (.reg ⟨.there (.there .here),rfl,rfl⟩ (AddSeed.pad h.terms.right (by decide)))
  have form : Tree Γ queryStage.slots σ queryStage.reg
      (.bin .pair (.var 25) (.var 26)) b 1 :=
    .node (AddSeed.pad h.right.right (by decide)) h.forms.eq
      (.reg ⟨.there .here,rfl,rfl⟩ (AddSeed.pad h.forms.left (by decide)))
      (.reg ⟨.here,rfl,rfl⟩ (AddSeed.pad h.forms.right (by decide)))
  have tree : Tree Γ queryStage.slots σ queryStage.reg pattern25 (f 10) 4 :=
    .node (AddSeed.pad na (by decide)) h.outer.eq
      (.lit (AddSeed.pad h.outer.left (by decide)) (by decide) h.tag)
      (.node (AddSeed.pad h.outer.right (by decide)) h.body.eq
        (.node (AddSeed.pad h.body.left (by decide)) h.left.eq
          (.lit (AddSeed.pad h.left.left (by decide)) (by decide) h.leftTag) term)
        (.node (AddSeed.pad h.body.right (by decide)) h.right.eq
          (.lit (AddSeed.pad h.right.left (by decide)) (by decide) h.rightTag) form))
  exact Tree.checkVar (t:=queryStage) (j:=10) A
    ⟨.there (.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩
    (AddSeed.pad na (by decide)) tree (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end

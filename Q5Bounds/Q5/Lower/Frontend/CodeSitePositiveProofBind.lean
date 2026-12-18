import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProof

/-! # Installing the universally tested fields of an answer table

Both numeric checks use registers 7 and 8 for the stack and proposed
output. The constructor fields, if present, occupy registers 5 and 6.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

/-- A proof after installing all the fields referenced by this rule. -/
def Values (good : HF.Formula 1) (p : P) (d : Nat) (j : Nat) : Prop :=
  ∀ {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {W L l M v c : Fin n},
    Frame Γ good W L l M v c t f → ∀ x y a b,
    (0 < j → Register t f 5 x) → (1 < j → Register t f 6 y) →
    Register t f 7 a → Register t f 8 b →
    Small Γ L x 0 → Small Γ L y 0 → Small Γ L a 0 → Small Γ L b 0 →
      Fits Γ (t.view f p) d

theorem under (u : Values good p d 0) : Check good (MatrixEval.Table.under p) (d+16) := by
  intro n m Γ C t f W L l M v c B
  refine Stage.twice (i:=7) (j:=8) B.lim ?_
  intro r Δ g e a b sa sb
  have b' := ((B.map e).push a (show 4 < 7 by decide)).push b (show 4 < 8 by decide)
  exact u b' a b a b (by intro h;omega) (by intro h;omega)
    ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩ sa sb sa sb

theorem unary (u : Values good p d 1) : Check good (MatrixEval.Table.unary p) (d+24) := by
  intro n m Γ C t f W L l M v c B
  refine Stage.bounded (p:=MatrixEval.Table.under p) (j:=5) (d:=d+16) B.lim ?_
  intro r Δ g e x sx
  let B' := (B.map e).push x (show 4 < 5 by decide)
  refine Stage.twice (i:=7) (j:=8) B'.lim ?_
  intro o Θ h i a b sa sb
  have b' := ((B'.map i).push a (show 4 < 7 by decide)).push b (show 4 < 8 by decide)
  exact u b' (h x) b a b (fun _ => ⟨.there (.there .here),rfl,rfl⟩) (by intro h;omega)
    ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩ (sx.map i) sb sa sb

theorem binary (u : Values good p d 2) : Check good (MatrixEval.Table.two p) (d+32) := by
  intro n m Γ C t f W L l M v c B
  refine Stage.twice (p:=MatrixEval.Table.under p) (i:=5) (j:=6) (d:=d+16) B.lim ?_
  intro r Δ g e x y sx sy
  let B' := ((B.map e).push x (show 4 < 5 by decide)).push y (show 4 < 6 by decide)
  refine Stage.twice (i:=7) (j:=8) B'.lim ?_
  intro o Θ h i a b sa sb
  have b' := ((B'.map i).push a (show 4 < 7 by decide)).push b (show 4 < 8 by decide)
  exact u b' (h x) (h y) a b (fun _ => ⟨.there (.there (.there .here)),rfl,rfl⟩)
    (fun _ => ⟨.there (.there .here),rfl,rfl⟩) ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩
    (sx.map i) (sy.map i) sa sb

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end

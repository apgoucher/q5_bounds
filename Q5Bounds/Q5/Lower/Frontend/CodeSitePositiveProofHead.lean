import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofRead
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofBind

/-! # The first term test

The variable at position zero must return the head of the stack.
Both occurrences of zero in its syntax use a single numeral witness.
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

open Prepared.Tag.Scheme (labelAt pairAt litTree)
open SetArithmetic (three)

def Clause (good law : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {W : Fin n},
    Pf Γ (accepts good W) 0 → Pf Γ (accepts law W) 2048

private def headBody : HF.Formula 7 :=
  .imp (numeralF 2 0) (.imp (pairF 2 2 1) (.imp (pairF 5 4 0)
    (.imp (entryF 0 6 1 0 3) (.eq 3 5))))

def headLaw := universals 1 6 headBody

theorem headSize : depth headLaw ≤ 205 := by
  have sm := entrySize (k:=0) (by decide) (6 : Fin 7) 1 0 3
  rw [headLaw,universalsDepth,headBody,depth,depth,depth,depth,depth,
    Row.MP.Tag.size,Row.MP.Tag.size]
  rw [numeralF]
  have e : depth (empty (2 : Fin 7)) ≤ 5 := of_decide_eq_true rfl
  omega

theorem useHead (h : Pf Γ (accepts headLaw W) 2048)
    (zz : AddSeed.Pf Γ (numeralF z 0) 0)
    (vr : AddSeed.Pf Γ (pairF z z y) 0)
    (st : AddSeed.Pf Γ (pairF x a w) 0)
    (src : Pf Γ (entryF 0 W y w b) 0) :
    Pf Γ (.eq b x) 2064 := by
  let ρ : Fin 7 → Fin n := Fin.cases w (Fin.cases y (Fin.cases z (Fin.cases b (three a x W))))
  have t := Deriv.specialiseBlock (n:=1) (m:=6) (ρ:=fun _ => W) (p:=headBody)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := headSize
      rw [headLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [headBody,rename,Line.rename_num,Line.rename_pair,entryMap] at t
  exact ap (ap (ap (ap t (zz.enlarge (by decide) le_rfl)) (vr.enlarge (by decide) le_rfl))
    (st.enlarge (by decide) le_rfl)) src

def headTest : P :=
  MatrixEval.Table.unary (.imp (MatrixEval.Table.t (MatrixEval.bvar MatrixEval.Table.z)
    (pair MatrixEval.Table.x MatrixEval.Table.a) MatrixEval.Table.b)
      (.eq MatrixEval.Table.b MatrixEval.Table.x))

theorem checkHead (cl : Clause good headLaw) :
    Check good headTest (2^237) := by
  refine Check.pad (unary (d:=2^236+80000) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x _ a b rx _ ra rb sx _ sa sb
  refine Fits.pad (labelAt (j:=0) (d:=2^236+30000) B.base (by decide) ?_) le_rfl
  intro n₁ Δ g e z nz zero
  refine Fits.pad (pairAt (x:=z) (y:=z) (d:=2^236+20000) (B.base.map e)
    (AddSeed.pad nz (by decide)) (AddSeed.pad nz (by decide)) ?_) (by decide)
  intro n₂ Θ h u y ny vr
  have j := Force.comp e u
  refine Fits.pad (pairAt (d:=2^236+10000) (B.base.map j)
    ((sx.map j).num.arithmetic) ((sa.map j).num.arithmetic) ?_) (by decide)
  intro n₃ Ξ r o w nw st
  have ext := Force.comp j o
  have rest := Force.comp u o
  let g' := r ∘ h ∘ g
  let f' := g' ∘ f
  have vx : Tree Ξ t.slots f' t.reg (.var 5) (g' x) 0 :=
    .reg ((rx (by decide)).map g') (sx.map ext).num.arithmetic
  have va : Tree Ξ t.slots f' t.reg (.var 7) (g' a) 16 :=
    .reg (ra.map g') (sa.map ext).num.arithmetic
  have vb : Tree Ξ t.slots f' t.reg (.var 8) (g' b) 0 :=
    .reg (rb.map g') (sb.map ext).num.arithmetic
  have vz : Tree Ξ t.slots f' t.reg (.lit 0) (r (h z)) 16 :=
    (litTree (st:=t) (ρ:=g ∘ f) (d:=16) nz zero (by decide)).map rest
  have vr₀ := DecoderArithmetic.Values.carry o vr
  rw [Line.rename_pair] at vr₀
  have vcode := Tree.node (AddSeed.pad (num o ny) (by decide))
    (AddSeed.pad vr₀ (by decide)) vz vz
  have vstack := Tree.node (AddSeed.pad nw (by decide))
    (AddSeed.pad st (by decide)) (vx.raise (by decide : 0 ≤ 16)) va
  refine Fits.pad ((B.map ext).require (d:=2^231) (by decide : 0 ≤ 1)
    vcode vstack (vb.raise (by decide : 0 ≤ 17)) ⟨trivial,trivial⟩ ⟨(by decide : 5 ≠ 11),(by decide : 7 ≠ 11)⟩ (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω i prem
  have h₀ := DecoderArithmetic.Values.carry (Force.comp rest i) zero
  have h₁ := DecoderArithmetic.Values.carry (Force.comp o i) vr
  have h₂ := DecoderArithmetic.Values.carry i st
  rw [Line.rename_num] at h₀
  rw [Line.rename_pair] at h₁ h₂
  have ans := useHead (cl ((B.map ext).map i).ready.valid) h₀ h₁ h₂ prem
  let D := HF.Formula.eq (g' b) (g' x)
  let k := Force.addContext Ω D
  have passed := Force.comp i k
  have lit := Tree.checkEq (t:=t) ((B.map ext).base.map passed)
    (vb.map passed) (vx.map passed)
    (AddSeed.get List.mem_cons_self) (by decide) (by decide)
  exact fun size => pad ((lit size).inlineProof ans) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end

import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofHead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBoolean

/-! # The constant term has output zero -/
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

open Prepared.Tag.Scheme (labelAt pairAt litTree zeroPair)
open SetArithmetic (three)

private def zeroBody : HF.Formula 6 :=
  .imp (numeralF 4 0) (.imp (numeralF 3 2)
    (.imp (pairF 3 4 2) (.imp (entryF 0 5 2 1 0) (.eq 0 4))))

def zeroLaw := universals 1 5 zeroBody

theorem zeroSize : depth zeroLaw ≤ 205 := by
  have sm := entrySize (k:=0) (by decide) (5 : Fin 6) 2 1 0
  have a : depth (numeralF (4 : Fin 6) 0) ≤ 40 := by decide +kernel
  have b : depth (numeralF (3 : Fin 6) 2) ≤ 40 := by decide +kernel
  rw [zeroLaw,universalsDepth,zeroBody,depth,depth,depth,depth,depth,Row.MP.Tag.size]
  omega

theorem useZero (h : Pf Γ (accepts zeroLaw W) 2048)
    (zz : AddSeed.Pf Γ (numeralF z 0) 0) (tag : AddSeed.Pf Γ (numeralF y 2) 0)
    (pair : AddSeed.Pf Γ (pairF y z x) 0)
    (src : Pf Γ (entryF 0 W x a b) 0) : Pf Γ (.eq b z) 2062 := by
  let ρ : Fin 6 → Fin n := Fin.cases b (Fin.cases a (Fin.cases x (three y z W)))
  have t := Deriv.specialiseBlock (n:=1) (m:=5) (ρ:=fun _ => W) (p:=zeroBody)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := zeroSize
      rw [zeroLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [zeroBody,rename,Line.rename_num,Line.rename_pair,entryMap] at t
  exact ap (ap (ap (ap t (zz.enlarge (by decide) le_rfl)) (tag.enlarge (by decide) le_rfl))
    (pair.enlarge (by decide) le_rfl)) src

def zeroTest : P :=
  MatrixEval.Table.under (.imp (MatrixEval.Table.t (MatrixEval.zero E)
    MatrixEval.Table.a MatrixEval.Table.b) (.eq MatrixEval.Table.b (.lit 0)))

theorem checkZero (cl : Clause good zeroLaw) :
    Check good zeroTest (2^237) := by
  refine Check.pad (under (d:=2^236+120000) ?_) (by decide)
  intro n m Γ C t f W L l M v c B _ _ a b _ _ ra rb _ _ sa sb
  refine Fits.pad (labelAt (j:=0) (d:=2^236+70000) B.base (by decide) ?_) le_rfl
  intro n₁ Δ g e z nz zero
  refine Fits.pad (labelAt (j:=2) (d:=2^236+20000) (B.base.map e) (by decide) ?_) le_rfl
  intro n₂ Θ h u y ny tag
  have j := Force.comp e u
  refine Fits.pad (pairAt (d:=2^236+10000) (B.base.map j)
    (AddSeed.pad ny (by decide)) (AddSeed.pad (num u nz) (by decide)) ?_) (by decide)
  intro n₃ Ξ r o x nx eq
  let g' := r ∘ h ∘ g
  let f' := g' ∘ f
  let P := pairF (r (h z)) (r (h z)) (r (h z))
  let i := Force.addContext Ξ P
  have ext := Force.comp j (Force.comp o i)
  have z₀ := Force.comp u o
  have vac := DecoderArithmetic.Values.carry z₀ zero
  rw [Line.rename_num] at vac
  have emptyPair := zeroPair (B.base.map (Force.comp j o)) (num z₀ nz) vac
  have va : Tree (P::Ξ) t.slots f' t.reg (.var 7) (g' a) 17 :=
    .reg (ra.map g') (sa.map ext).num.arithmetic
  have vb : Tree (P::Ξ) t.slots f' t.reg (.var 8) (g' b) 17 :=
    .reg (rb.map g') (sb.map ext).num.arithmetic
  have ty := (litTree (st:=t) (ρ:=h ∘ g ∘ f) (d:=16) ny tag (by decide)).map (Force.comp o i)
  have tz := (litTree (st:=t) (ρ:=g ∘ f) (d:=15) nz zero (by decide)).map (Force.comp z₀ i)
  have nz' := num z₀ nz
  have inner := Tree.node (x:=r (h z)) (y:=r (h z)) (z:=r (h z))
    (AddSeed.pad (AddSeed.extra P nz') (by decide)) (AddSeed.get List.mem_cons_self) tz tz
  have code := Tree.node (AddSeed.pad (AddSeed.extra P nx) (by decide))
    (AddSeed.pad (AddSeed.extra P eq) (by decide)) ty inner
  intro size
  refine pad ((show Fits (P::Ξ) (t.view f' (.imp (MatrixEval.Table.t (MatrixEval.zero E)
    MatrixEval.Table.a MatrixEval.Table.b) (.eq MatrixEval.Table.b (.lit 0)))) (max (2^234) (2^236)+6)
    from (B.map ext).require (d:=2^234) (by decide : 0 ≤ 1)
      code va vb ⟨trivial,trivial,trivial⟩ (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_)
        size |>.inlineProof emptyPair) (by decide)
  intro Ω k prem
  have h₀ := DecoderArithmetic.Values.carry k (AddSeed.extra P vac)
  have tag' := DecoderArithmetic.Values.carry (Force.comp o (Force.comp i k)) tag
  have h₂ := DecoderArithmetic.Values.carry k (AddSeed.extra P eq)
  rw [Line.rename_num] at h₀ tag'
  rw [Line.rename_pair] at h₂
  have ans := useZero (cl ((B.map ext).map k).ready.valid) h₀ tag' h₂ prem
  let D := HF.Formula.eq (g' b) (r (h z))
  let l' := Force.addContext Ω D
  let j' := Force.comp k l'
  have rr := (litTree (st:=t) (ρ:=g ∘ f) (d:=0) nz zero (by decide)).map
    (Force.comp z₀ (Force.comp i j'))
  have ll : Tree (D::Ω) t.slots f' t.reg (.var 8) (g' b) 0 :=
    .reg (rb.map g') (sb.map (Force.comp ext j')).num.arithmetic
  have lit := Tree.checkEq (t:=t) ((B.map ext).base.map j') ll rr
    (AddSeed.get List.mem_cons_self) (by decide) (by decide)
  exact fun size => pad ((lit size).inlineProof ans) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end

import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofHead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSlotsCore

/-! # Reading both truth constants. Only bit 1 means true. -/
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

def truthTag (value : Bool) : Nat := if value then 1 else 0

def sign (value : Bool) (b y : Fin n) : HF.Formula n :=
  if value then .eq b y else .imp (.eq b y) .bot

private def constBody (value : Bool) : HF.Formula 7 :=
  .imp (numeralF 5 0) (.imp (numeralF 4 1) (.imp (numeralF 3 (truthTag value))
    (.imp (pairF 3 5 2) (.imp (entryF 1 6 2 1 0) (sign value 0 4)))))

def constLaw (value : Bool) := universals 1 6 (constBody value)

theorem constSize (value : Bool) : depth (constLaw value) ≤ 205 := by
  have sm := entrySize (k:=1) (by decide) (6 : Fin 7) 2 1 0
  have e : depth (numeralF (5 : Fin 7) 0) ≤ 20 := by decide +kernel
  have h : depth (numeralF (4 : Fin 7) 1) ≤ 20 := by decide +kernel
  have a : depth (numeralF (3 : Fin 7) (truthTag value)) ≤ 20 := by cases value <;> decide +kernel
  have b : depth (sign value (0 : Fin 7) 4) ≤ 5 := by cases value <;> decide +kernel
  rw [constLaw,universalsDepth,constBody,depth,depth,depth,depth,depth,Row.MP.Tag.size]
  omega

theorem useConst {value : Bool} (h : Pf Γ (accepts (constLaw value) W) 2048)
    (zz : AddSeed.Pf Γ (numeralF z 0) 0)
    (one : AddSeed.Pf Γ (numeralF w 1) 0)
    (tag : AddSeed.Pf Γ (numeralF y (truthTag value)) 0)
    (pair : AddSeed.Pf Γ (pairF y z x) 0)
    (src : Pf Γ (entryF 1 W x a b) 0) :
    Pf Γ (sign value b w) 2065 := by
  let ρ : Fin 7 → Fin n := Fin.cases b (Fin.cases a (Fin.cases x (Fin.cases y (three w z W))))
  have t := Deriv.specialiseBlock (n:=1) (m:=6) (ρ:=fun _ => W) (p:=constBody value)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := constSize value
      rw [constLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [constBody,rename,Line.rename_num,Line.rename_pair,entryMap] at t
  have u := ap (ap (ap (ap (ap t (zz.enlarge (by decide) le_rfl)) (one.enlarge (by decide) le_rfl))
    (tag.enlarge (by decide) le_rfl)) (pair.enlarge (by decide) le_rfl)) src
  cases value <;> exact u

def yesTest (value : Bool) : P :=
  if value then MatrixEval.Table.yes MatrixEval.Table.b else .neg (MatrixEval.Table.yes MatrixEval.Table.b)

def constTest (value : Bool) : P :=
  MatrixEval.Table.under (.imp (MatrixEval.Table.f (pair (.lit (truthTag value)) (.lit 0))
    MatrixEval.Table.a MatrixEval.Table.b) (yesTest value))

theorem signedTest {value : Bool} (A : Base Γ) (reg : Register t f 8 b)
    (nb : AddSeed.Pf Γ (number b) 512) (nw : AddSeed.Pf Γ (number w) 0)
    (one : AddSeed.Pf Γ (numeralF w 1) 0)
    (u : Pf Γ (sign value b w) d) : Fits Γ (t.view f (yesTest value)) (max d (2^233)+8) := by
  have l : Tree Γ t.slots f t.reg (.var 8) b 3 := .reg reg nb
  have r := litTree (st:=t) (ρ:=f) (d:=4) nw one (by decide)
  cases value with
  | true =>
    let E := HF.Formula.eq b w
    let k := Force.addContext Γ E
    have z := Tree.checkEq (t:=t) (A.map k) (l.map k) (r.map k) (AddSeed.get List.mem_cons_self)
      (by decide) (by decide)
    intro size
    change Pf Γ (t.view f (.eq (.var 8) (.lit 1))) _ 
    have h := z size
    refine (u.cut h).enlarge (max_le (max_le le_rfl ?_) le_rfl) (by omega)
    change depth (t.view f (.eq (.var 8) (.lit 1))) ≤ _ at size
    change price (E.imp (t.view f (.eq (.var 8) (.lit 1)))) ≤ _
    simp only [price,K,E,depth]
    omega
  | false =>
    let P := t.view f (.eq (.var 8) (.lit 1))
    change Fits Γ (P.imp .bot) _
    intro size
    have k := Force.addContext Γ P
    have h := Prepared.Tag.Scheme.Offset.readEqual (st:=t) (A.map k)
      (l.map k) (r.map k) (get List.mem_cons_self) (by rw [depth] at size;change depth P ≤ _;omega)
    have no : Pf Γ ((HF.Formula.eq b w).imp .bot) d := u
    exact (ap (extra P no) h).impI.enlarge
      (max_le le_rfl (by unfold price K;omega)) (by omega)

theorem checkConst (value : Bool) (cl : Clause good (constLaw value)) :
    Check good (constTest value) (2^237) := by
  refine Check.pad (under (d:=2^236+200000) ?_) (by decide)
  intro n m Γ C t f W L l M v c B _ _ a b _ _ ra rb _ _ sa sb
  refine Fits.pad (labelAt (j:=0) (d:=2^236+150000) B.base (by decide) ?_) le_rfl
  intro n₁ Δ g e z nz zero
  refine Fits.pad (labelAt (j:=1) (d:=2^236+100000) (B.base.map e) (by decide) ?_) le_rfl
  intro n₂ Θ h u w nw one
  have j := Force.comp e u
  have tagBound : truthTag value ≤ 31 := by cases value <;> decide
  refine Fits.pad (labelAt (j:=truthTag value) (d:=2^236+50000) (B.base.map j) tagBound ?_) le_rfl
  intro n₃ Ξ r o y ny tag
  have tr := Force.comp j o
  have vz := Force.comp u o
  refine Fits.pad (pairAt (d:=2^236+10000) (B.base.map tr)
    (AddSeed.pad ny (by decide)) (AddSeed.pad (num vz nz) (by decide)) ?_) (by decide)
  intro n₄ Ψ l' a' x nx eq
  have ext := Force.comp tr a'
  have z₀ := Force.comp vz a'
  have w₀ := Force.comp o a'
  let g' := l' ∘ r ∘ h ∘ g
  let f' := g' ∘ f
  have va : Tree Ψ t.slots f' t.reg (.var 7) (g' a) 17 :=
    .reg (ra.map g') (sa.map ext).num.arithmetic
  have vb : Tree Ψ t.slots f' t.reg (.var 8) (g' b) 17 :=
    .reg (rb.map g') (sb.map ext).num.arithmetic
  have tx := (litTree (st:=t) (ρ:=r ∘ h ∘ g ∘ f) (d:=16) ny tag tagBound).map a'
  have tz := (litTree (st:=t) (ρ:=g ∘ f) (d:=16) nz zero (by decide)).map z₀
  have code := Tree.node (AddSeed.pad nx (by decide)) (AddSeed.pad eq (by decide)) tx tz
  refine Fits.pad ((B.map ext).require (d:=2^234) (by decide : 1 ≤ 1)
    code va vb ⟨trivial,trivial⟩ (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω i prem
  have h₀ := DecoderArithmetic.Values.carry (Force.comp z₀ i) zero
  have h₁ := DecoderArithmetic.Values.carry (Force.comp w₀ i) one
  have tag' := DecoderArithmetic.Values.carry (Force.comp a' i) tag
  rw [Line.rename_num] at h₀ h₁ tag'
  have ans := useConst (cl ((B.map ext).map i).ready.valid) h₀ h₁ tag' (show AddSeed.Pf Ω (pairF (l' y) (l' (r (h z))) x) 0 from by
    have u := DecoderArithmetic.Values.carry i eq
    rw [Line.rename_pair] at u
    exact u) prem
  exact (signedTest (t:=t) ((B.map ext).base.map i) (rb.map g')
    (sb.map (Force.comp ext i)).num.arithmetic (num (Force.comp w₀ i) nw) h₁ ans).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end

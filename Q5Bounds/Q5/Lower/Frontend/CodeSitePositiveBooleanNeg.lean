import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanRead
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanChild

/-! # Reading the negation row through its unique child -/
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

open GuardRewrite (Bi)
open Row.Propositional (law)
variable {U V : HF.Formula n} {u a' b' c' : Fin n}

def negResult (W x a b w : Fin n) :=
  ex (andF (entryF 1 W.succ x.succ a.succ 0)
    (law (.eq b.succ w.succ) (.imp (.eq 0 w.succ) .bot)))

private def negBody : HF.Formula 7 :=
  .imp (numeralF 0 1) (.imp (numeralF 5 4) (.imp (pairF 5 4 3)
    (.imp (entryF 1 6 3 2 1) (negResult 6 4 2 1 0))))

def negLaw := universals 1 6 negBody

theorem negSize : depth negLaw ≤ 215 := by
  have s := entrySize (k:=1) (by decide) (6 : Fin 7) 3 2 1
  have r := entrySize (k:=1) (by decide) (6 : Fin 7).succ (4 : Fin 7).succ (2 : Fin 7).succ 0
  have n₁ : depth (numeralF (0 : Fin 7) 1) ≤ 20 := by decide +kernel
  have n₄ : depth (numeralF (5 : Fin 7) 4) ≤ 100 := by decide +kernel
  rw [negLaw,universalsDepth,negBody,depth,depth,depth,depth,Row.MP.Tag.size,
    negResult,depth_ex,depth_and]
  have sm : depth (law (HF.Formula.eq (1 : Fin 7).succ (0 : Fin 7).succ) (.imp (.eq 0 (0 : Fin 7).succ) .bot)) ≤ 30 :=
    of_decide_eq_true rfl
  change _ + 6 ≤ _
  omega

theorem useNeg (h : Pf Γ (accepts negLaw W) 2048)
    (one : AddSeed.Pf Γ (numeralF w 1) 0) (tag : AddSeed.Pf Γ (numeralF z 4) 0)
    (link : AddSeed.Pf Γ (pairF z x i) 0) (src : Pf Γ (entryF 1 W i a b) 0) :
    Pf Γ (negResult W x a b w) 2064 := by
  let ρ : Fin 7 → Fin n :=
    Fin.cases w (Fin.cases b (Fin.cases a (Fin.cases i (three x z W))))
  have t := Deriv.specialiseBlock (n:=1) (m:=6) (ρ:=fun _ => W) (p:=negBody)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := negSize
      rw [negLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [negBody,rename,Line.rename_num,Line.rename_pair,entryMap,negResult,
    Line.rename_ex,Line.rename_and,law] at t
  exact ap (ap (ap (ap t (one.enlarge (by decide) le_rfl)) (tag.enlarge (by decide) le_rfl))
    (link.enlarge (by decide) le_rfl)) src

def negOut : P := MatrixEval.Table.out (.both
  (MatrixEval.Table.f (.var 5) (.var 7) (.var 9))
  (.iff (MatrixEval.Table.yes (.var 8)) (.neg (MatrixEval.Table.yes (.var 9)))))

theorem Frame.neg (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ra : Register t f 7 a) (rb : Register t f 8 b)
    (nx : Pf Γ (number x) 0) (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (one : AddSeed.Pf Γ (numeralF w 1) 0)
    (row : Pf Γ (negResult W x a b w) 2064) : Fits Γ (t.view f negOut) (2^236) := by
  refine Fits.pad (B.child (d:=2^235) (by decide : 1 ≤ 1) (pad nx (by decide))
    (pad na (by decide)) row (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ e entry truth su nu
  have B' := B.map e
  have C' := B'.push 0 (show 4 < 9 by decide)
  have vx := (rx.map Fin.succ).push (u:=9) 0 (by decide)
  have va := (ra.map Fin.succ).push (u:=9) 0 (by decide)
  have vb := (rb.map Fin.succ).push (u:=9) 0 (by decide)
  have vu : Register (t.push 9) (Fin.cases 0 (Fin.succ ∘ f)) 9 0 := ⟨.here,rfl,rfl⟩
  have write := C'.write (by decide : 1 ≤ 1)
    (.reg vx (Row.MP.numMap e nx).arithmetic) (.reg va (Row.MP.numMap e na).arithmetic)
    (.reg vu (AddSeed.pad nu (by decide))) (by decide : 5 ≠ 11) (by decide : 7 ≠ 11)
    (by decide : 9 ≠ 11) entry
  have label := Index.liftNum e one
  have lft := readYes B'.base vb (Row.MP.numMap e nb).arithmetic (num e nw) label
  have rgt := readYes B'.base vu (AddSeed.pad nu (by decide)) (num e nw) label
  have bit := (lft.iff rgt.neg).apply truth (of_decide_eq_true rfl)
  exact (Stage.pick (j:=9) B'.lim su (Stage.both (q:=.iff (MatrixEval.Table.yes (.var 8)) (.neg (MatrixEval.Table.yes (.var 9)))) write bit)).pad (by decide)

theorem checkNeg (cl : Clause good negLaw) : Check good notTest (2^242) := by
  refine Check.pad (unary (d:=2^237) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x _ a b rx _ ra rb sx _ sa sb
  refine Fits.pad (labelAt (j:=1) (d:=2^236+150000) B.base (by decide) ?_) (by decide)
  intro n₁ Δ g e w nw one
  refine Fits.pad (labelAt (j:=4) (d:=2^236+50000) (B.base.map e) (by decide) ?_) (by decide)
  intro n₂ Θ h u z nz tag
  have j := Force.comp e u
  refine Fits.pad (pairAt (d:=2^236+30000) (B.base.map j)
    (AddSeed.pad nz (by decide)) (sx.map j).num.arithmetic ?_) (by decide)
  intro n₃ Ξ r o i ni link
  have ext := Force.comp j o
  let g' := r ∘ h ∘ g
  let f' := g' ∘ f
  have tx : Tree Ξ t.slots f' t.reg (.var 5) (g' x) 16 :=
    .reg ((rx (by decide)).map g') (sx.map ext).num.arithmetic
  have va : Tree Ξ t.slots f' t.reg (.var 7) (g' a) 17 :=
    .reg (ra.map g') (sa.map ext).num.arithmetic
  have vb : Tree Ξ t.slots f' t.reg (.var 8) (g' b) 17 :=
    .reg (rb.map g') (sb.map ext).num.arithmetic
  have tz := (litTree (st:=t) (ρ:=h ∘ g ∘ f) (d:=16) nz tag (by decide)).map o
  have code := Tree.node (AddSeed.pad ni (by decide)) (AddSeed.pad link (by decide)) tz tx
  refine Fits.pad ((B.map ext).require (d:=2^236) (by decide : 1 ≤ 1)
    code va vb ⟨trivial,(by decide : 5 ≠ 11)⟩ (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω q prem
  have post := Force.comp o q
  have full := Force.comp u post
  have hp := DecoderArithmetic.Values.carry q link
  rw [Line.rename_pair] at hp
  have J := Force.comp ext q
  have ans := useNeg (cl (B.map J).ready.valid) (Index.liftNum full one)
    (Index.liftNum post tag) hp prem
  exact (B.map J).neg ((rx (by decide)).map g') (ra.map g') (rb.map g')
    (sx.map J).num (sa.map J).num (sb.map J).num (num full nw) (Index.liftNum full one) ans

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end

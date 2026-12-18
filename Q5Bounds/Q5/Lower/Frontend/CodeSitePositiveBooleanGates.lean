import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanBinary

/-! # Writing both rows at the same pair of output registers -/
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

namespace GateKind
def test (s : GateKind) : P :=
  s.expr (MatrixEval.Table.yes (.var 9)) (MatrixEval.Table.yes (.var 10))
def outcomes (s : GateKind) : P :=
  MatrixEval.Table.both (.both
    (MatrixEval.Table.f (.var 5) (.var 7) (.var 9))
    (.both (MatrixEval.Table.f (.var 6) (.var 7) (.var 10))
      (.iff (MatrixEval.Table.yes (.var 8)) s.test)))

theorem emit (s : GateKind) (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ry : Register t f 6 y) (ra : Register t f 7 a)
    (rb : Register t f 8 b) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (one : AddSeed.Pf Γ (numeralF w 1) 0)
    (src : Pf Γ (s.result W x y a b w) 2069) : Fits Γ (t.view f s.outcomes) (2^237) := by
  refine Fits.pad (B.child (d:=2^236) (by decide : 1 ≤ 1) (pad nx (by decide))
    (pad na (by decide)) src ((s.secondSize ..).trans (by decide)) ?_) (by decide)
  intro Θ e left next su nu
  refine Fits.pad ((B.map e).child (d:=2^235) (by decide : 1 ≤ 1)
    (Row.MP.numMap e (pad ny (by decide))) (Row.MP.numMap e (pad na (by decide)))
    next ((s.bitSmall ..).trans (by decide)) ?_) (by decide)
  intro Ξ j right truth sv nv
  have g := Force.comp e j
  have B' := B.map g
  have U := B'.push 1 (show 4 < 9 by decide)
  have V := U.push 0 (show 4 < 10 by decide)
  let f' := Fin.succ ∘ (Fin.succ ∘ f)
  let f'' : Fin (m+2) → Fin (n+2) := fun i => Fin.cases 0 (fun j => Fin.cases 1 f' j) i
  let t' := (t.push 9).push 10
  have old {k} {i : Fin n} (r : Register t f k i) (a₁ : k ≠ 9) (a₂ : k ≠ 10) :
      Register t' f'' k i.succ.succ :=
    ((r.map (Fin.succ ∘ Fin.succ)).push 1 a₁).push 0 a₂
  have ru : Register t' f'' 9 1 := ⟨.there .here,rfl,rfl⟩
  have rv : Register t' f'' 10 0 := ⟨.here,rfl,rfl⟩
  have ta : Tree Ξ t'.slots f'' t'.reg (.var 7) a.succ.succ 16 :=
    .reg (old ra (by decide) (by decide)) (Row.MP.numMap g na).arithmetic
  have l := carry j left
  rw [entryMap] at l
  have wa := V.write (by decide : 1 ≤ 1)
    (.reg (old rx (by decide) (by decide)) (Row.MP.numMap g nx).arithmetic) ta
    (.reg ru (num j (AddSeed.pad nu (by decide)))) (by decide : 5 ≠ 11) (by decide : 7 ≠ 11)
    (by decide : 9 ≠ 11) l
  have wb := V.write (by decide : 1 ≤ 1)
    (.reg (old ry (by decide) (by decide)) (Row.MP.numMap g ny).arithmetic) ta
    (.reg rv (AddSeed.pad nv (by decide))) (by decide : 6 ≠ 11) (by decide : 7 ≠ 11)
    (by decide : 10 ≠ 11) right
  have label := Index.liftNum g one
  have rb' := readYes B'.base (old rb (by decide) (by decide)) (Row.MP.numMap g nb).arithmetic
    (num g nw) label
  have ru' := readYes B'.base ru (num j (AddSeed.pad nu (by decide))) (num g nw) label
  have rv' := readYes B'.base rv (AddSeed.pad nv (by decide)) (num g nw) label
  have eq := (rb'.iff (s.read ru' rv')).apply truth ((s.bitSmall ..).trans (by decide))
  have body := Stage.both wa (Stage.both (q:=.iff (MatrixEval.Table.yes (.var 8)) s.test) wb eq)
  exact (Stage.pick (j:=9) B'.lim (su.map j) (Stage.pick (j:=10) U.lim sv body)).pad
    (by decide)

theorem check (s : GateKind) (cl : Clause good s.rowLaw) :
    Check good (MatrixEval.Table.connective s.tag s.test) (2^242) := by
  refine Check.pad (binary (d:=2^238) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x y a b rx ry ra rb sx sy sa sb
  refine Fits.pad (labelAt (j:=1) (d:=2^237+150000) B.base (by decide) ?_) (by decide)
  intro n₁ Δ g e w nw one
  refine Fits.pad (labelAt (d:=2^237+50000) (B.base.map e) s.small ?_) (by decide)
  intro n₂ Θ h u z nz tag
  have j := Force.comp e u
  refine Fits.pad (pairAt (d:=2^237+30000) (B.base.map j)
    (sx.map j).num.arithmetic (sy.map j).num.arithmetic ?_) (by decide)
  intro n₃ Ξ r o i ni link
  have k := Force.comp j o
  refine Fits.pad (pairAt (d:=2^237+10000) (B.base.map k)
    (AddSeed.pad (num o nz) (by decide)) (AddSeed.pad ni (by decide)) ?_) (by decide)
  intro n₄ Ψ l' a' out no code
  have ext := Force.comp k a'
  let g' := l' ∘ r ∘ h ∘ g
  let f' := g' ∘ f
  have tx : Tree Ψ t.slots f' t.reg (.var 5) (g' x) 15 :=
    .reg ((rx (by decide)).map g') (sx.map ext).num.arithmetic
  have ty : Tree Ψ t.slots f' t.reg (.var 6) (g' y) 15 :=
    .reg ((ry (by decide)).map g') (sy.map ext).num.arithmetic
  have va : Tree Ψ t.slots f' t.reg (.var 7) (g' a) 17 :=
    .reg (ra.map g') (sa.map ext).num.arithmetic
  have vb : Tree Ψ t.slots f' t.reg (.var 8) (g' b) 17 :=
    .reg (rb.map g') (sb.map ext).num.arithmetic
  have tz := (litTree (st:=t) (ρ:=h ∘ g ∘ f) (d:=16) nz tag s.small).map (Force.comp o a')
  have link' := DecoderArithmetic.Values.carry a' link
  rw [Line.rename_pair] at link'
  have sub := Tree.node (AddSeed.pad (num a' ni) (by decide)) (AddSeed.pad link' (by decide)) tx ty
  have whole := Tree.node (AddSeed.pad no (by decide)) (AddSeed.pad code (by decide)) tz sub
  refine Fits.pad ((B.map ext).require (d:=2^237) (by decide : 1 ≤ 1)
    whole va vb ⟨trivial,(by decide : 5 ≠ 11),(by decide : 6 ≠ 11)⟩
    (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω q prem
  have post := Force.comp o (Force.comp a' q)
  have full := Force.comp u post
  have hp := DecoderArithmetic.Values.carry q link'
  have hc := DecoderArithmetic.Values.carry q code
  rw [Line.rename_pair] at hp hc
  have J := Force.comp ext q
  have ans := s.useRow (cl (B.map J).ready.valid) (Index.liftNum full one)
    (Index.liftNum post tag) hp hc prem
  exact s.emit (B.map J) ((rx (by decide)).map g') ((ry (by decide)).map g') (ra.map g')
    (rb.map g') (sx.map J).num (sy.map J).num (sa.map J).num (sb.map J).num
    (num full nw) (Index.liftNum full one) ans

end GateKind
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end

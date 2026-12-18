import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofChecks
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofWidth

/-! # Lookup in the tail of a numeric assignment

The read and write use the same numeral witnesses. The checked test
therefore carries the body of the variable down one stack cell.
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

open Prepared.Tag.Scheme (labelAt pairAt litTree mapped)
open SetArithmetic (three)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private DecoderArithmetic.Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private theorem sumAt (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ z,
      AddSeed.Pf Θ (number z) 0 → AddSeed.Pf Θ (plus (g x) (g y) z) 0 →
      Fits Θ (t.view (g ∘ f) p) d) :
    Fits Γ (t.view f p) (d+3400) := by
  intro size
  let P := t.view f p
  let N := P.imp .bot
  let i := Force.addContext Γ N
  have no : Pf (N::Γ) .bot (d+1+3300) := by
    refine Probe.Logic.Special.Counter.add (d:=d+1) (A.map i)
      (DecoderArithmetic.Values.num i nx) (DecoderArithmetic.Values.num i ny) ?_
    intro Θ j nz sum
    let e := Force.comp i j
    have w := mapped (g:=Fin.succ) (ρ:=f) (go e 0 nz sum) size
    exact ap (carry j (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)) w
  apply no.impI.classical.enlarge _ (by omega)
  change depth P ≤ _ at size
  simp only [price,Strong.K,N,depth]
  omega

private def tailBody : HF.Formula 11 :=
  .imp (numeralF 9 0) (.imp (numeralF 8 1) (.imp (plus 7 8 6)
    (.imp (pairF 9 6 5) (.imp (pairF 9 7 4) (.imp (pairF 3 2 1)
    (.imp (entryF 0 10 5 1 0) (entryF 0 10 4 2 0)))))))

def tailLaw := universals 1 10 tailBody

theorem tailSize : depth tailLaw ≤ 220 := by
  have s := entrySize (k:=0) (by decide) (10 : Fin 11) 5 1 0
  have t := entrySize (k:=0) (by decide) (10 : Fin 11) 4 2 0
  have a : depth (numeralF (9 : Fin 11) 0) ≤ 12 := by decide +kernel
  have b : depth (numeralF (8 : Fin 11) 1) ≤ 24 := by decide +kernel
  rw [tailLaw,universalsDepth,tailBody,depth,depth,depth,depth,depth,depth,depth,
    Row.MP.Tag.size,Row.MP.Tag.size,Row.MP.Tag.size,DecoderArithmetic.Unpair.plusDepth]
  omega

theorem useTail {o s u v : Fin n} (h : Pf Γ (accepts tailLaw W) 2048)
    (zz : AddSeed.Pf Γ (numeralF z 0) 0)
    (oo : AddSeed.Pf Γ (numeralF o 1) 0)
    (ss : AddSeed.Pf Γ (plus x o s) 0)
    (first : AddSeed.Pf Γ (pairF z s u) 0)
    (second : AddSeed.Pf Γ (pairF z x v) 0)
    (stack : AddSeed.Pf Γ (pairF y a w) 0) :
    Pf Γ (.imp (entryF 0 W u w b) (entryF 0 W v a b)) 2080 := by
  let ρ : Fin 11 → Fin n := Fin.cases b (Fin.cases w (Fin.cases a (Fin.cases y
    (Fin.cases v (Fin.cases u (Fin.cases s (Fin.cases x (three o z W))))))))
  have t := Deriv.specialiseBlock (n:=1) (m:=10) (ρ:=fun _ => W) (p:=tailBody)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := tailSize
      rw [tailLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [tailBody,rename,Line.rename_num,Line.rename_pair,Line.rename_plus,entryMap] at t
  exact pad (ap (ap (ap (ap (ap (ap t (zz.enlarge (by decide) le_rfl))
    (oo.enlarge (by decide) le_rfl)) (ss.enlarge (by decide) le_rfl))
    (first.enlarge (by decide) le_rfl)) (second.enlarge (by decide) le_rfl))
    (stack.enlarge (by decide) le_rfl)) (by decide)

theorem checkTail (cl : Clause good tailLaw) :
    Check good tailTest (2^242) := by
  refine Check.pad (binary (d:=2^238) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x y a b rx ry ra rb sx sy sa sb
  refine Fits.pad (labelAt (j:=0) (d:=2^237+300000) B.base (by decide) ?_) (by decide)
  intro r1 Δ1 g1 e1 z nz zero
  have m1 := e1
  refine Fits.pad (labelAt (j:=1) (d:=2^237+250000) (B.base.map m1) (by decide) ?_) (by decide)
  intro r2 Δ2 g2 e2 o no one
  have m2 := Force.comp m1 e2
  refine Fits.pad (sumAt (d:=2^237+200000) (B.base.map m2)
    ((sx.map m2).num.arithmetic) (AddSeed.pad no (by decide)) ?_) (by decide)
  intro r3 Δ3 g3 e3 s ns sum
  have m3 := Force.comp m2 e3
  refine Fits.pad (pairAt (d:=2^237+150000) (B.base.map m3)
    (AddSeed.pad (num (Force.comp e2 e3) nz) (by decide)) (AddSeed.pad ns (by decide)) ?_) (by decide)
  intro r4 Δ4 g4 e4 h nh first
  have m4 := Force.comp m3 e4
  refine Fits.pad (pairAt (d:=2^237+100000) (B.base.map m4)
    (AddSeed.pad (num (Force.comp (Force.comp e2 e3) e4) nz) (by decide)) ((sx.map m4).num.arithmetic) ?_) (by decide)
  intro r5 Δ5 g5 e5 k nk second
  have m5 := Force.comp m4 e5
  refine Fits.pad (pairAt (d:=2^237+50000) (B.base.map m5)
    ((sy.map m5).num.arithmetic) ((sa.map m5).num.arithmetic) ?_) (by decide)
  intro r6 Δ6 g6 e6 w nw stack
  have m6 := Force.comp m5 e6
  let F := g6 ∘ g5 ∘ g4 ∘ g3 ∘ g2 ∘ g1
  let f' := F ∘ f
  have t1 := (Force.comp (Force.comp (Force.comp (Force.comp e2 e3) e4) e5) e6)
  have p1 := DecoderArithmetic.Values.carry t1 zero
  rw [Line.rename_num] at p1
  have t2 := (Force.comp (Force.comp (Force.comp e3 e4) e5) e6)
  have p2 := DecoderArithmetic.Values.carry t2 one
  rw [Line.rename_num] at p2
  have t3 := (Force.comp (Force.comp e4 e5) e6)
  have p3 := DecoderArithmetic.Values.carry t3 sum
  rw [Line.rename_plus] at p3
  have t4 := (Force.comp e5 e6)
  have p4 := DecoderArithmetic.Values.carry t4 first
  rw [Line.rename_pair] at p4
  have t5 := e6
  have p5 := DecoderArithmetic.Values.carry t5 second
  rw [Line.rename_pair] at p5
  have tx : Tree Δ6 t.slots f' t.reg (.var 5) (F x) 15 :=
    .reg ((rx (by decide)).map F) (sx.map m6).num.arithmetic
  have ty : Tree Δ6 t.slots f' t.reg (.var 6) (F y) 16 :=
    .reg ((ry (by decide)).map F) (sy.map m6).num.arithmetic
  have ta : Tree Δ6 t.slots f' t.reg (.var 7) (F a) 16 :=
    .reg (ra.map F) (sa.map m6).num.arithmetic
  have tb : Tree Δ6 t.slots f' t.reg (.var 8) (F b) 16 :=
    .reg (rb.map F) (sb.map m6).num.arithmetic
  have tz := litTree (st:=t) (ρ:=f') (d:=15) (num t1 nz) p1 (by decide)
  have to1 := litTree (st:=t) (ρ:=f') (d:=15) (num t2 no) p2 (by decide)

  have ts := Tree.add (AddSeed.pad (num t3 ns) (by decide)) (AddSeed.pad p3 (by decide)) tx to1
  have th := Tree.node (AddSeed.pad (num t4 nh) (by decide)) (AddSeed.pad p4 (by decide))
    (tz.raise (by decide : 15 ≤ 16)) ts
  have tk := Tree.node (AddSeed.pad (num t5 nk) (by decide)) (AddSeed.pad p5 (by decide)) tz tx
  have tw := Tree.node (AddSeed.pad nw (by decide)) (AddSeed.pad stack (by decide)) ty ta
  have rule := useTail (b:=F b) (cl (B.map m6).ready.valid) p1 p2 p3 p4 p5 stack
  refine Fits.pad ((B.map m6).require (d:=2^234) (by decide : 0 ≤ 1)
    th tw (tb.raise (by decide : 16 ≤ 17))
    ⟨trivial,(by decide : 5 ≠ 11),trivial⟩
    ⟨(by decide : 6 ≠ 11),(by decide : 7 ≠ 11)⟩ (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω i prem
  have use := carry i rule
  rw [renameId] at use
  exact Fits.pad (((B.map m6).map i).write (by decide : 0 ≤ 1)
    (tk.map i) (ta.map i) (tb.map i)
    ⟨trivial, (by decide : 5 ≠ 11)⟩ (by decide : 7 ≠ 11) (by decide : 8 ≠ 11)
    (ap use prem)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end

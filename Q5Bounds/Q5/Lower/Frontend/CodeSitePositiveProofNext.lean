import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofTail

/-! # Checking the successor row
A successor requires a row for its argument. The small-output lemma
locates the witness in the actual interval searched by the test.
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

def nextResult (W x a b o : Fin n) :=
  ex (andF (entryF 0 W.succ x.succ a.succ 0) (plus 0 o.succ b.succ))

theorem nextResultSize (W x a b o : Fin n) :
    depth (nextResult W x a b o) ≤ 198 := by
  have s := entrySize (k:=0) (by decide) W.succ x.succ a.succ 0
  rw [nextResult,depth_ex,depth_and,DecoderArithmetic.Unpair.plusDepth]
  omega

theorem nextResultMap (g : Fin n → Fin m) (W x a b o : Fin n) :
    rename g (nextResult W x a b o) = nextResult (g W) (g x) (g a) (g b) (g o) := by
  rw [nextResult,Line.rename_ex,Line.rename_and,entryMap,Line.rename_plus]
  rfl

private def nextBody : HF.Formula 10 :=
  .imp (numeralF 8 0) (.imp (numeralF 7 1) (.imp (numeralF 6 2)
    (.imp (pairF 5 8 4) (.imp (pairF 7 4 3) (.imp (pairF 6 3 2)
    (.imp (entryF 0 9 2 1 0) (nextResult 9 5 1 0 7)))))))

def nextLaw := universals 1 9 nextBody

theorem nextSize : depth nextLaw ≤ 220 := by
  have s := entrySize (k:=0) (by decide) (9 : Fin 10) 2 1 0
  have t := nextResultSize (9 : Fin 10) 5 1 0 7
  have a : depth (numeralF (8 : Fin 10) 0) ≤ 12 := by decide +kernel
  have b : depth (numeralF (7 : Fin 10) 1) ≤ 24 := by decide +kernel
  have c : depth (numeralF (6 : Fin 10) 2) ≤ 36 := by decide +kernel
  rw [nextLaw,universalsDepth,nextBody,depth,depth,depth,depth,depth,depth,depth,
    Row.MP.Tag.size,Row.MP.Tag.size,Row.MP.Tag.size]
  omega

theorem useNext {o s u v : Fin n} (h : Pf Γ (accepts nextLaw W) 2048)
    (zz : AddSeed.Pf Γ (numeralF z 0) 0)
    (oo : AddSeed.Pf Γ (numeralF o 1) 0)
    (ss : AddSeed.Pf Γ (numeralF s 2) 0)
    (first : AddSeed.Pf Γ (pairF x z u) 0)
    (second : AddSeed.Pf Γ (pairF o u v) 0)
    (code : AddSeed.Pf Γ (pairF s v w) 0) :
    Pf Γ (.imp (entryF 0 W w a b) (nextResult W x a b o)) 2080 := by
  let ρ : Fin 10 → Fin n := Fin.cases b (Fin.cases a (Fin.cases w (Fin.cases v
    (Fin.cases u (Fin.cases x (Fin.cases s (three o z W)))))))
  have t := Deriv.specialiseBlock (n:=1) (m:=9) (ρ:=fun _ => W) (p:=nextBody)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := nextSize
      rw [nextLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [nextBody,rename,Line.rename_num,Line.rename_pair,nextResultMap,entryMap] at t
  exact pad (ap (ap (ap (ap (ap (ap t (zz.enlarge (by decide) le_rfl))
    (oo.enlarge (by decide) le_rfl)) (ss.enlarge (by decide) le_rfl))
    (first.enlarge (by decide) le_rfl)) (second.enlarge (by decide) le_rfl))
    (code.enlarge (by decide) le_rfl)) (by decide)

private def nextOut :=
  MatrixEval.Table.out (.both (MatrixEval.Table.t (.var 5) (.var 7) (.var 9))
    (.eq (.var 8) (.bin .add (.var 9) (.lit 1))))

private theorem putNext {o u : Fin n}
    (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ra : Register t f 7 a) (rb : Register t f 8 b)
    (nx : Pf Γ (number x) 0) (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (no : AddSeed.Pf Γ (number o) 0) (one : AddSeed.Pf Γ (numeralF o 1) 0)
    (hit : Pf Γ (entryF 0 W x a u) 0) (sum : Pf Γ (plus u o b) 0) :
    Fits Γ (t.view f nextOut) (2^233) := by
  have su := B.smallOutput (by decide : 0 ≤ 1) (pad nx (by decide)) (pad na (by decide)) hit
  let i := Force.addContext Γ (number u)
  let t' := t.push 9
  let f' : Fin (m+1) → Fin n := Fin.cases u f
  let B' := B.push u (show 4 < 9 by decide)
  let Θ := number u :: Γ
  have tx : Tree Θ t'.slots f' t'.reg (.var 5) x 16 :=
    .reg (rx.push u (by decide : 5 ≠ 9)) (AddSeed.extra _ nx.arithmetic)
  have ta : Tree Θ t'.slots f' t'.reg (.var 7) a 16 :=
    .reg (ra.push u (by decide : 7 ≠ 9)) (AddSeed.extra _ na.arithmetic)
  have tu : Tree Θ t'.slots f' t'.reg (.var 9) u 0 :=
    .reg ⟨.here,rfl,rfl⟩ (AddSeed.get List.mem_cons_self)
  have to1 := litTree (st:=t') (ρ:=f') (d:=0) (AddSeed.extra (number u) no)
    (AddSeed.extra (number u) one) (by decide)
  have read := (B'.map i).write (by decide : 0 ≤ 1) tx ta (tu.raise (by decide : 0 ≤ 16))
    (by decide : 5 ≠ 11) (by decide : 7 ≠ 11) (by decide : 9 ≠ 11)
    (extra (number u) hit)
  have eq := Tree.checkVar (t:=t') (f:=f') (B'.base.map i)
    (rb.push u (by decide : 8 ≠ 9)) (AddSeed.extra _ nb.arithmetic)
    (Tree.add (AddSeed.extra _ nb.arithmetic) (AddSeed.extra _ sum.arithmetic) tu to1) (by decide)
  have out := Stage.pick (j:=9) B.lim (su.map i) (Stage.both read eq)
  exact fun s => pad ((out s).inlineProof su.num) (by decide)

private theorem emitNext {o : Fin n}
    (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ra : Register t f 7 a) (rb : Register t f 8 b)
    (nx : Pf Γ (number x) 0) (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (no : AddSeed.Pf Γ (number o) 0) (one : AddSeed.Pf Γ (numeralF o 1) 0)
    (ret : Pf Γ (nextResult W x a b o) 2081) :
    Fits Γ (t.view f nextOut) (2^234) := by
  intro size
  let P := t.view f nextOut
  let N := P.imp .bot
  let i := Force.addContext Γ N
  have no' : Pf (N::Γ) .bot (2081+(2^233+1)+100) := by
    refine Row.Unary.Alignment.takeBoth (d:=2^233+1) (extra N ret)
      ((nextResultSize ..).trans (by decide)) (by rw [depth];decide) ?_
    intro Δ j hit sum
    let ext := Force.comp i j
    have oo := DecoderArithmetic.Values.carry ext one
    rw [Line.rename_num] at oo
    have pay := putNext (B.map ext) (rx.map Fin.succ) (ra.map Fin.succ) (rb.map Fin.succ)
      (Row.MP.numMap ext nx) (Row.MP.numMap ext na) (Row.MP.numMap ext nb)
      (num ext no) oo hit sum
    exact ap (carry j (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self))
      (mapped (g:=Fin.succ) (ρ:=f) pay size)
  apply no'.impI.classical.enlarge _ (by decide)
  change depth P ≤ _ at size
  simp only [price,Strong.K,N,depth]
  omega

theorem checkNext (cl : Clause good nextLaw) :
    Check good nextTest (2^242) := by
  refine Check.pad (unary (d:=2^238) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x _ a b rx _ ra rb sx _ sa sb
  refine Fits.pad (labelAt (j:=0) (d:=2^237+300000) B.base (by decide) ?_) (by decide)
  intro r1 Δ1 g1 e1 z nz zero
  have m1 := e1
  refine Fits.pad (labelAt (j:=1) (d:=2^237+250000) (B.base.map m1) (by decide) ?_) (by decide)
  intro r2 Δ2 g2 e2 o no one
  have m2 := Force.comp m1 e2
  refine Fits.pad (labelAt (j:=2) (d:=2^237+200000) (B.base.map m2) (by decide) ?_) (by decide)
  intro r3 Δ3 g3 e3 s ns two
  have m3 := Force.comp m2 e3
  refine Fits.pad (pairAt (d:=2^237+150000) (B.base.map m3)
    ((sx.map m3).num.arithmetic) (AddSeed.pad (num (Force.comp e2 e3) nz) (by decide)) ?_) (by decide)
  intro r4 Δ4 g4 e4 h nh first
  have m4 := Force.comp m3 e4
  refine Fits.pad (pairAt (d:=2^237+100000) (B.base.map m4)
    (AddSeed.pad (num (Force.comp e3 e4) no) (by decide)) (AddSeed.pad nh (by decide)) ?_) (by decide)
  intro r5 Δ5 g5 e5 k nk second
  have m5 := Force.comp m4 e5
  refine Fits.pad (pairAt (d:=2^237+50000) (B.base.map m5)
    (AddSeed.pad (num (Force.comp e4 e5) ns) (by decide)) (AddSeed.pad nk (by decide)) ?_) (by decide)
  intro r6 Δ6 g6 e6 w nw code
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
  have p3 := DecoderArithmetic.Values.carry t3 two
  rw [Line.rename_num] at p3
  have t4 := (Force.comp e5 e6)
  have p4 := DecoderArithmetic.Values.carry t4 first
  rw [Line.rename_pair] at p4
  have t5 := e6
  have p5 := DecoderArithmetic.Values.carry t5 second
  rw [Line.rename_pair] at p5
  have tx : Tree Δ6 t.slots f' t.reg (.var 5) (F x) 14 :=
    .reg ((rx (by decide)).map F) (sx.map m6).num.arithmetic
  have ta : Tree Δ6 t.slots f' t.reg (.var 7) (F a) 16 :=
    .reg (ra.map F) (sa.map m6).num.arithmetic
  have tb : Tree Δ6 t.slots f' t.reg (.var 8) (F b) 16 :=
    .reg (rb.map F) (sb.map m6).num.arithmetic
  have tz := litTree (st:=t) (ρ:=f') (d:=14) (num t1 nz) p1 (by decide)
  have to1 := litTree (st:=t) (ρ:=f') (d:=15) (num t2 no) p2 (by decide)

  have ts := litTree (st:=t) (ρ:=f') (d:=16) (num t3 ns) p3 (by decide)
  have th := Tree.node (AddSeed.pad (num t4 nh) (by decide)) (AddSeed.pad p4 (by decide)) tx tz
  have tk := Tree.node (AddSeed.pad (num t5 nk) (by decide)) (AddSeed.pad p5 (by decide)) to1 th
  have tw := Tree.node (AddSeed.pad nw (by decide)) (AddSeed.pad code (by decide)) ts tk
  have rule := useNext (a:=F a) (b:=F b) (cl (B.map m6).ready.valid) p1 p2 p3 p4 p5 code
  refine Fits.pad ((B.map m6).require (d:=2^234) (by decide : 0 ≤ 1)
    tw (ta.raise (by decide : 16 ≤ 17)) (tb.raise (by decide : 16 ≤ 17))
    ⟨trivial,trivial,(by decide : 5 ≠ 11),trivial⟩
    (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω i prem
  have use := carry i rule
  rw [renameId] at use
  have e := Force.comp m6 i
  exact emitNext ((B.map m6).map i) ((rx (by decide)).map F) (ra.map F) (rb.map F)
    (sx.map e).num (sa.map e).num (sb.map e).num (num i (num t2 no))
    (by have o := DecoderArithmetic.Values.carry i p2;rw [Line.rename_num] at o;exact o)
    (ap use prem)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end

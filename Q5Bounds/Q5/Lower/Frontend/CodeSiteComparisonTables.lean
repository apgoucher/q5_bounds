import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonLink

/-! # Reading the row forced by either rejection test

The two tests share the allocation of a radius, length, coded product
and modulus. A table satisfying the local rules must contain the row
for the original question. Otherwise its negative literal completes
the very same bounded rejection test used when parsing the request.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Index
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.Rejection.Probe

open MatrixEval.RejectRoot.Numeric (rules missing)

variable {σ : Fin 6 → Fin n} {G : HF.Formula 1} {ν z p u R : Fin n}
   {B₀ : SortContext sig} {t : Stage B₀ m} {f : Fin m → Fin n}

def stage (t : Stage B₀ m) := (((t.push 14).push 2).push 3).push 4
def cells (f : Fin m → Fin n) (R l c M : Fin n) : Fin (m+4) → Fin n :=
  Fin.cases M (Fin.cases c (Fin.cases l (Fin.cases R f)))
def four (p : P) := P.ex 14 (.ex 2 (.ex 3 (.ex 4 p)))

structure Room (Γ : List (HF.Formula n)) (L R l c M : Fin n) : Prop where
  radius : Small Γ L R (2^230)
  len : Small Γ L l (2^230)
  val : Small Γ L c (2^230)
  mod : Small Γ L M (2^230)

theorem Room.map (q : Room Γ L R l c M) (e : Force.extend g Γ Δ) :
    Room Δ (g L) (g R) (g l) (g c) (g M) :=
  ⟨q.radius.map e, q.len.map e, q.val.map e, q.mod.map e⟩

theorem pack {p : P} (h : t.Limit f L) (r : Room Γ L R l c M)
    (q : Fits Γ ((stage t).view (cells f R l c M) p) d) :
    Fits Γ (t.view f (four p)) (max d (2^230)+240) := by
  have h₁ := h.push R 14
  have h₂ := h₁.push l 2
  have h₃ := h₂.push c 3
  have a := Stage.pick (j:=4) (p:=p) h₃ r.mod q
  have b := Stage.pick (j:=3) (p:=.ex 4 p) h₂ r.val a
  have v := Stage.pick (j:=2) (p:=.ex 3 (.ex 4 p)) h₁ r.len b
  exact (Stage.pick (j:=14) (p:=.ex 2 (.ex 3 (.ex 4 p))) h r.radius v).pad (by omega)

private theorem last {q r : P}
    (h : Fits Γ (t.view f q) d)
    (bad : Fits ((t.view f r).imp .bot :: Γ) (t.view f (.both q (.neg r))) (d+24) →
      Pf ((t.view f r).imp .bot :: Γ) .bot (max d (2^230)+1024)) :
    Fits Γ (t.view f r) (max d (2^230)+1034) := by
  let a := (t.view f r).imp .bot
  have p : Fits (a :: Γ) (t.view f q) d := fun i => Strong.extra a (h i)
  have b : Fits (a :: Γ) (t.view f (.neg r)) d := done (get List.mem_cons_self)
  have w := bad ((Stage.both (u:=t) (f:=f) (p:=q) (q:=.neg r) p b).pad (by omega))
  intro sz
  refine w.impI.classical.enlarge ?_ le_rfl
  simp only [price,depth,Strong.K]
  omega

def allowance := P.lt (MatrixEval.Table.plus (.lit 1) (.var 9)) (.var 14)
def valid := MatrixEval.Table.row 1 (.lit 1) (.lit 0) (.var 9)
def root := P.lt (MatrixEval.Table.plus (MatrixEval.Table.plus (.lit 0) (.var 9)) (.var 10)) (.var 14)
def oneIn := P.lt (.lit 1) (.var 14)
def matchRow := MatrixEval.Table.row 1 (.lit 0) (.var 9) (.var 10)
def compat := MatrixEval.RejectRoot.Numeric.Emit.check ArithmeticPath.canonical
def tested := stage inner
def matched := stage Root.linkStage

def index (X x r w L R l c M : Fin n) := cells (split X x r w L) R l c M
def link (X x b u w L R l c M : Fin n) := cells (Root.linkSlots X x b u w L) R l c M

theorem validity (B : Input Γ G σ x z p u a ν)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (sx : Small Γ L x (2^230)) (sr : Small Γ L (σ 5) (2^230))
    (room : Room Γ L R l c M)
    (wide : Fits Γ (tested.view (index (σ 1) x (σ 5) w L R l c M) allowance) (2^230))
    (test : Fits Γ (tested.view (index (σ 1) x (σ 5) w L R l c M) rules) d) :
    Fits Γ (tested.view (index (σ 1) x (σ 5) w L R l c M) valid) (max d (2^230)+1034) := by
  let f := index (σ 1) x (σ 5) w L R l c M
  let D := (tested.view f valid).imp .bot
  refine last (t:=tested) (f:=f) (q:=rules) (r:=valid) test ?_
  intro miss
  have i := Force.addContext Γ D
  let W := P.both allowance (.both rules (.neg valid))
  have all := Stage.both (u:=tested) (f:=f) (p:=allowance) (q:=.both rules (.neg valid))
    (Γ:=D::Γ) (d:=2^230) (fun sz => Strong.extra D (wide sz)) miss
  have limit : inner.Limit (split (σ 1) x (σ 5) w L) L :=
    ((start L w (σ 1)).push x 9).push (σ 5) 10
  have out := pack (p:=W) limit (room.map i) all
  let N := number (σ 1)
  let J := number (σ 5)
  have ctx := Force.comp i (Force.comp (Force.addContext (D :: Γ) N)
    (Force.addContext (N::D::Γ) J))
  have A := B.map ctx
  have w' : Fits (J::N::D::Γ) (inner.view (split (σ 1) x (σ 5) w L) missing)
      (max (max (2^230) (d+24)+24) (2^230)+240) :=
    fun sz => Strong.extra J (Strong.extra N (out sz))
  have fail := noMissing (x:=x) (r:=σ 5) (X:=σ 1) (w:=w) (L:=L)
    A.book.basis A.book.no (Row.MP.numMap ctx nw) (Row.MP.numMap ctx nL)
    (AddSeed.get (.tail _ List.mem_cons_self)) A.nx.arithmetic (AddSeed.get List.mem_cons_self)
    A.request.arithmetic (sx.map ctx) (sr.map ctx) w'
  exact pad ((fail.inlineProof (Strong.extra N (Strong.extra D B.book.root))).inlineProof
    (Strong.extra D B.book.num)) (by omega)

theorem agreement (B : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (Root.shell .x) a)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (sx : Small Γ L x (2^230)) (sb : Small Γ L b (2^230)) (su : Small Γ L u (2^230))
    (room : Room Γ L R l c M)
    (one : Fits Γ (matched.view (link (σ 1) x b u w L R l c M) oneIn) (2^230))
    (wide : Fits Γ (matched.view (link (σ 1) x b u w L R l c M) root) (2^230))
    (test : Fits Γ (matched.view (link (σ 1) x b u w L R l c M) compat) d) :
    Fits Γ (matched.view (link (σ 1) x b u w L R l c M) matchRow) (max d (2^230)+1034) := by
  let f := link (σ 1) x b u w L R l c M
  let D := (matched.view f matchRow).imp .bot
  refine last (t:=matched) (f:=f) (q:=compat) (r:=matchRow) test ?_
  intro miss
  have i := Force.addContext Γ D
  let W := P.both oneIn (.both root (.both compat (.neg matchRow)))
  have first := Stage.both (u:=matched) (f:=f) (p:=root) (q:=.both compat (.neg matchRow))
    (Γ:=D::Γ) (d:=2^230) (fun sz => Strong.extra D (wide sz)) miss
  have all := Stage.both (u:=matched) (f:=f) (p:=oneIn) (q:=.both root (.both compat (.neg matchRow)))
    (Γ:=D::Γ) (d:=2^230) (fun sz => Strong.extra D (one sz)) first
  have limit : Root.linkStage.Limit (Root.linkSlots (σ 1) x b u w L) L :=
    (((start L w (σ 1)).push x 9).push b 10).push u 11
  have out := pack (p:=W) limit (room.map i) all
  exact pad (Root.noLink (B.map i) (AddSeed.extra D zero) (tree.map i) (Strong.extra D nw)
    (Strong.extra D nL) (sx.map i) (sb.map i) (su.map i) out) (by omega)

end Index

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end

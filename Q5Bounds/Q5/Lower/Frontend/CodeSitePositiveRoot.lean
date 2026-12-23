import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRootSlots

/-! # Reading compatibility from the failure of the outer-root check

The five witnesses of badRoot are the tag and payload of the matrix,
the proof header and the rest of the proof, and the code which combines
the payload and that header. The final test therefore uses the very same
header as the positive decoder.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

structure Data (Γ : List (HF.Formula n)) (X x r i m h u b : Fin n) : Prop where
  nX : AddSeed.Pf Γ (number X) 512
  nx : AddSeed.Pf Γ (number x) 512
  nr : AddSeed.Pf Γ (number r) 512
  ni : AddSeed.Pf Γ (number i) 512
  nm : AddSeed.Pf Γ (number m) 512
  nh : AddSeed.Pf Γ (number h) 512
  nu : AddSeed.Pf Γ (number u) 512
  nb : AddSeed.Pf Γ (number b) 512
  req : AddSeed.Pf Γ (pairF x r X) 48
  tag : AddSeed.Pf Γ (pairF i m x) 48
  proof : AddSeed.Pf Γ (pairF h u r) 48
  body : AddSeed.Pf Γ (pairF m h b) 48

private theorem codes (A : Base Γ) (v : Data Γ X x r i m h u b) (L w : Fin n) :
    Fits Γ (stage.view (slots X w L i m h u b) proofCode) (2^230) ∧
    Fits Γ (stage.view (slots X w L i m h u b) bodyCode) (2^230) := by
  let f := slots X w L i m h u b
  have a : Tree Γ stage.slots f stage.reg (.var 1) X 0 :=
    .reg ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩ v.nX
  have x' : Tree Γ stage.slots f stage.reg (pair (.var 7) (.var 8)) x 1 :=
    .node v.nx v.tag (.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ v.ni)
      (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ v.nm)
  have r' : Tree Γ stage.slots f stage.reg (pair (.var 9) (.var 6)) r 1 :=
    .node v.nr v.proof (.reg ⟨.there (.there .here),rfl,rfl⟩ v.nh)
      (.reg ⟨.there .here,rfl,rfl⟩ v.nu)
  have l : Tree Γ stage.slots f stage.reg (.var 10) b 0 := .reg ⟨.here,rfl,rfl⟩ v.nb
  have y : Tree Γ stage.slots f stage.reg (pair (.var 8) (.var 9)) b 1 :=
    .node v.nb v.body (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ v.nm)
      (.reg ⟨.there (.there .here),rfl,rfl⟩ v.nh)
  have t (z : Fin n) : AddSeed.Pf Γ (.eq z z) 48 :=
    AddSeed.pad (A.facts.data.basis.env.refl z) (by decide)
  exact ⟨Tree.checkEq (t:=stage) A a (.node v.nX v.req x' r') (t X) (by decide) (by decide),
    Tree.checkEq (t:=stage) A l y (t b) (by decide) (by decide)⟩

private theorem reportBad
    (t : Fits Γ (Row.Rejection.Trail.initial.view (three L w X) badRoot) d) :
    Fits Γ (Row.Rejection.Trail.initial.view (three L w X) MatrixEval.reject) (d+78) := by
  let J := Row.Rejection.Trail.initial
  let f := three L w X
  have b := Stage.left (u:=J) (f:=f) (p:=badRoot) (report unannotated) t
  have c := Stage.left (u:=J) (f:=f) (p:=MatrixEval.RejectChecks.plain) (report Inst.bad) b
  have a := Stage.left (u:=J) (f:=f) (p:=Inst.combined) (report Unary.bad) c
  have e := Stage.left (u:=J) (f:=f) (p:=Unary.combined) (report TheoryCode.bad) a
  have o := Stage.left (u:=J) (f:=f) (p:=Unary.full) MatrixEval.RejectRoot.Numeric.bad e
  exact Stage.left (u:=J) (f:=f) (p:=MatrixEval.RejectRoot.Numeric.combined)
    MatrixEval.compareRoot o

private theorem assemble (si : Small Γ L i (2^230)) (sm : Small Γ L m (2^230))
    (sh : Small Γ L h (2^230)) (su : Small Γ L u (2^230)) (sb : Small Γ L b (2^230))
    (t : Fits Γ (stage.view (slots X w L i m h u b) final) (2^230+48)) :
    Fits Γ (Row.Rejection.Trail.initial.view (three L w X) MatrixEval.reject) (2^230+500) := by
  let k := start L w X
  have p := Stage.pick (j:=10) (p:=final)
    ((((k.push i 7).push m 8).push h 9).push u 6) sb t
  have q := Stage.pick (j:=6) (p:=.ex 10 final) (((k.push i 7).push m 8).push h 9) su p
  have z := Stage.pick (j:=9) (p:=.ex 6 (.ex 10 final)) ((k.push i 7).push m 8) sh q
  have y := Stage.pick (j:=8) (p:=.ex 9 (.ex 6 (.ex 10 final))) (k.push i 7) sm z
  have a := Stage.pick (j:=7) (p:=.ex 8 (.ex 9 (.ex 6 (.ex 10 final)))) k si y
  exact (reportBad (L:=L) (w:=w) (X:=X) a).pad (by decide)

private theorem finishFacts {p : HF.Formula n}
    (bad : Pf (p.imp .bot :: Γ) .bot (max (2^230+500) 512+73))
    (size : depth p ≤ 2^245) : Pf Γ p (2^234) ∧ depth p ≤ 2^245 := by
  refine ⟨?_,size⟩
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,Strong.K,depth]
  omega

private theorem codeFailure (C : P) (f : Fin 8 → Fin n)
    (l : Fits Γ (stage.view f proofCode) (2^230))
    (r : Fits Γ (stage.view f bodyCode) (2^230)) :
    Fits (((stage.view f C).imp .bot)::Γ)
      (stage.view f (.both proofCode (.both bodyCode (.neg C)))) (2^230+48) := by
  let R := (stage.view f C).imp .bot
  have a : Fits (R::Γ) (stage.view f proofCode) (2^230) := fun sz => extra R (l sz)
  have c : Fits (R::Γ) (stage.view f bodyCode) (2^230) := fun sz => extra R (r sz)
  have ref : Fits (R::Γ) (stage.view f (.neg C)) 0 := fun _ => get List.mem_cons_self
  have q := Stage.both (u:=stage) (f:=f) (p:=bodyCode) (q:=.neg C) c ref
  have p := Stage.both (u:=stage) (f:=f) (p:=proofCode) (q:=.both bodyCode (.neg C)) a q
  exact p.pad (by decide)

theorem facts (A : Base Γ) (v : Data Γ X x r i m h u b)
    (no : Pf Γ ((rejectAt X).imp .bot) 24) (nw : Pf Γ (number w) 512)
    (nL : Pf Γ (number L) 512)
    (si : Small Γ L i (2^230)) (sm : Small Γ L m (2^230))
    (sh : Small Γ L h (2^230)) (su : Small Γ L u (2^230)) (sb : Small Γ L b (2^230)) :
    Pf Γ (stage.view (slots X w L i m h u b) test) (2^234) ∧
    depth (stage.view (slots X w L i m h u b) test) ≤ 2^245 := by
  let f := slots X w L i m h u b
  let R := (stage.view f test).imp .bot
  let e := Force.addContext Γ R
  obtain ⟨l,r⟩ := codes A v L w
  have p := codeFailure test f l r
  have t := assemble (X:=X) (w:=w) (si.map e) (sm.map e) (sh.map e) (su.map e) (sb.map e) p
  have bad := noReport (extra R no) (extra R nw) (extra R nL) t
  exact finishFacts bad (testDepth f)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end

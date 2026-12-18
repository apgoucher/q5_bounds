import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleAtoms

/-! # Building the bounded rejection test from three local comparisons

The test for a matching context index is immaterial if even the
implication comparison on the right fails. We use conjunction
elimination under a refutation and introduce all seven witnesses
under one search limit, in their actual register order.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.RejectPath (badMP)
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits Small Stage)
open Trail.Loaded (loaded tag)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k v U A J B p G q H r s : Fin n}

open private Line.rename_and Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace Assembly

theorem rejectSecond {a b : HF.Formula n} (h : Fits Γ (b.imp .bot) d) :
    Fits Γ ((andF a b).imp .bot) (max d 24+3) := by
  intro s
  have t : depth (andF a b) ≤ 2^245 := by rw [depth] at s; omega
  have r : price (andF a b) ≤ Strong.K := by unfold price Strong.K; omega
  have v : Strong.Pf (andF a b :: Γ) (andF a b) 0 := Strong.get List.mem_cons_self
  have x := h (by rw [depth,depth];rw [depth_and] at t;omega)
  exact (Strong.ap (Strong.extra _ x) (v.right r)).impI.enlarge
    (max_le le_rfl (by unfold price Strong.K;omega)) le_rfl

theorem compare {f : Fin 17 → Fin n}
    (a : Fits Γ (stage.view f header) d)
    (b : Fits Γ (stage.view f payload) d)
    (r : Fits Γ ((stage.view f implication).imp .bot) d) :
    Fits Γ (stage.view f checks) (max d 24 + 51) := by
  have neg : Fits Γ (stage.view f (.neg (.both sameIndex implication))) (max d 24+3) :=
    rejectSecond (a:=stage.view f sameIndex) r
  exact (Stage.both a (Stage.both b neg)).pad (by omega)

theorem sevenAt {f : Fin 10 → Fin n} {t : P}
    (lim : loaded.Limit f L) (w : Limits Γ L U A J B p G q)
    (body : Fits Γ (stage.view (pushSeven f U A J B p G q) t) d) :
    Fits Γ (loaded.view f (seven t)) (max (2^230) d+420) := by
  have a := lim.push U 9
  have b := a.push A 10
  have c := b.push J 11
  have g := c.push B 12
  have h := g.push p 13
  have k := h.push G 14
  have p₇ := Stage.pick (j:=15) (p:=t) k w.rightPayload body
  have p₆ := Stage.pick (j:=14) (p:=.ex 15 t) h w.rightHead p₇
  have p₅ := Stage.pick (j:=13) (p:=.ex 14 (.ex 15 t)) g w.leftPayload p₆
  have p₄ := Stage.pick (j:=12) (p:=.ex 13 (.ex 14 (.ex 15 t))) c w.hypothesis p₅
  have p₃ := Stage.pick (j:=11) (p:=.ex 12 (.ex 13 (.ex 14 (.ex 15 t)))) b w.leftIndex p₄
  have p₂ := Stage.pick (j:=10) (p:=.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 t))))) a w.result p₃
  have p₁ := Stage.pick (j:=9) (p:=.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 t))))))
    lim w.index p₂
  exact p₁.pad (by omega)

theorem label (C : Base Γ) (g : AddSeed.Pf Γ (numeralF k 28) 20000) :
    Strong.Pf Γ (bad (Trail.Loaded.tag 28) L Z X l D M i h k v) (2^221) := by
  let T := Trail.Native.tag k 28
  have w : DecoderArithmetic.Build Γ T AddSeed.K 20036 := by
    apply DecoderArithmetic.Build.one (d:=20024) k
    rw [Line.rename_and,Line.rename_num]
    exact (DecoderArithmetic.done (C.facts.data.basis.env.refl k)).and (DecoderArithmetic.done g)
  have y : AddSeed.Pf Γ T 20036 := w (by
    unfold T Trail.Native.tag
    rw [price,depth_ex,depth_and,depth]
    have := literalSizeAll (0 : Fin (n+1)) 28
    unfold AddSeed.K GroundMatrix.Terms.Addition.cap
    omega)
  have a := Trail.Loaded.tagBefore (L:=L) (Z:=Z) (X:=X) (l:=l) (D:=D) (M:=M) (i:=i)
    (h:=h) (k:=k) (v:=v) (j:=28) (C.map (Force.addContext Γ T)) (by decide)
    (Strong.get List.mem_cons_self)
  exact Strong.pad (a.inlineProof (y.enlarge (by decide) le_rfl)) (by decide)

end Assembly

theorem MPAtoms.localMP (a : MPAtoms) : LocalMP := by
  intro n Γ L Z X l D M i h k v U A J B p G q H r s r'₁ r'₂ C f b g t w no
  let σ := pack v k h i M D l L Z X
  let τ := Assembly.slots L Z X l D M i h k v U A J B p G q
  have lim : loaded.Limit σ L :=
    ((((Trail.onPath L Z X l D M).push i 5).push h 6).push k 7).push v 8
  have z : Fits Γ (Assembly.stage.view τ Assembly.checks) (max (2^237) 24+51) :=
    Assembly.compare (f:=τ) (a.header C f.head t.head)
      (a.payload C f.payload t.top t.left t.first t.right) (a.reject C b.nl w no)
  have m := Assembly.sevenAt (t:=Assembly.checks) lim w z
  have g' : Fits Γ (loaded.view σ (Trail.Loaded.tag 28)) (2^221) :=
    Trail.done (Assembly.label (L:=L) (Z:=Z) (X:=X) (l:=l) (D:=D) (M:=M) (i:=i)
      (h:=h) (v:=v) C g)
  have test : Fits Γ (bad badMP L Z X l D M i h k v) (2^238) := by
    rw [Assembly.mpShape]
    exact (Stage.both g' m).pad (by decide)
  apply test
  have ready : Trail.Prepared loaded :=
    (((((((Trail.Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have small := Trail.mpLocal
  unfold Trail.Local at small
  exact (ready.bound σ badMP).trans (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end

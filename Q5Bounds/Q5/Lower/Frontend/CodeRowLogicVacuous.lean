import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicAccept

/-! # Successful vacuity checks at the two relevant quantifier axioms

The ordinary logical selector allows two different subformulas.  The
vacuity test instead selects the pattern with the repeated variable.
The branch receives its successful test at the scanner's own bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (badVacuity badLine Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad)
open Trail (Fits Stage)
open Trail.Loaded (loaded)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {L Z l D M c : Fin n} {j : Nat}

open MP.Witness.Mismatch (index indexMap short)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private replayHeader finishReport from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReport

def pattern (j : Nat) : Pattern := if j = 22 then Pattern.vacuous else Pattern.eliminate

def Case (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) (j d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ L Z l D M c, AddSeed.Pf Δ (number L) 0 → Parts Δ c (g (f 10)) (g (f 6)) →
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    Pf Δ (stage.view (slots (g ∘ f) L Z l D M c) (pattern j).accept) 0 →
    depth (stage.view (slots (g ∘ f) L Z l D M c) (pattern j).accept) ≤ 2^245 →
    Pf Δ .bot d

private def label (j : Nat) : P := .eq (.var 7) (.lit j)
private def checks : P :=
  .both (.imp (label 22) Pattern.vacuous.accept) (.imp (label 24) Pattern.eliminate.accept)
private def rest : P := .both header (.neg checks)

private theorem failureShape : badVacuity = P.ex 9 (.ex 10 rest) := rfl
private theorem vacLocal : Trail.Local badVacuity := by unfold Trail.Local; decide +kernel

private theorem replay (A : Base Γ) (nk : AddSeed.Pf Γ (number (f 5)) 0)
    (hj : j ≤ 31) (tag : Pf Γ (numeralF (f 5) j) 0) :
    Fits Γ (stage.view (slots f L Z l D M c) (label j)) (2^230) := by
  let T := numeralF (f 5) j
  have nk' := AddSeed.pad (e:=512) (AddSeed.extra T nk) (by decide)
  have t : Calc.Tree (T::Γ) stage.slots (slots f L Z l D M c) stage.reg (.lit j) (f 5) 0 :=
    .lit nk' hj (AddSeed.pad (d:=0) (AddSeed.get List.mem_cons_self) (by decide))
  have r := Calc.Tree.checkVar (t:=stage) (j:=7) (A.map (Force.addContext Γ T))
    (read7 ..) nk' t (by decide)
  intro sm
  exact (r sm).inlineProof tag

private theorem vacTemplate (C : P) (A : Base Γ)
    (b : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (r : LineData Γ (f 12) (f 16) (f 7) (f 11) (f 6) (f 5) (f 4))
    (a : Parts Γ c (f 10) (f 6))
    (no : Fits Γ ((stage.view (slots f L Z l D M c) C).imp .bot) (2^237+2^231)) :
    Fits Γ (bad (.ex 9 (.ex 10 (.both header (.neg C)))) L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^238) := by
  let tail : P := .both header (.neg C)
  let τ := slots f L Z l D M c
  let σ := pack (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)
  have lim : loaded.Limit σ L :=
    ((((Trail.onPath L Z (f 12) l D M).push (f 11) 5).push (f 6) 6).push (f 5) 7).push (f 4) 8
  have sizes := a.below A b.nl (AddSeed.pad r.head (by decide)) b.head
  have left := smallOf A b.nl a.left sizes.1 (by decide)
  have right := smallOf A b.nl a.right sizes.2 (by decide)
  have equality : Fits Γ (stage.view τ header) (2^230) := replayHeader A r.head a
  have denied : Fits Γ (stage.view τ (.neg C)) (2^237+2^231) := no
  have test := Stage.both equality denied
  have u := Stage.pick (j:=10) (p:=tail) (lim.push c 9) right test
  have v := Stage.pick (j:=9) (p:=.ex 10 tail) lim left u
  exact v.pad (by decide)

private theorem report (A : Base Γ)
    (b : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (r : LineData Γ (f 12) (f 16) (f 7) (f 11) (f 6) (f 5) (f 4))
    (a : Parts Γ c (f 10) (f 6))
    (no : Fits Γ ((stage.view (slots f L Z l D M c) checks).imp .bot) (2^237+2^231)) :
    Pf Γ (bad badVacuity L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^238) :=
  finishReport (p:=badVacuity) (f:=f) (vacTemplate checks (f:=f) A b r a no) vacLocal

private theorem inhibit {p q r w : HF.Formula n}
    (choose : p = r.imp w ∨ q = r.imp w)
    (run : Fits Γ r (2^230))
    (h : depth w ≤ 2^245 → Pf (w :: Γ) .bot (2^237)) :
    Fits Γ ((andF p q).imp .bot) (2^237+2^231) := by
  let T := andF p q
  intro sm
  have s : depth T ≤ 2^245 := by
    rw [depth] at sm
    unfold T; omega
  have cost : price T ≤ Strong.K := by unfold price Strong.K; omega
  have both : Pf (T :: Γ) T 0 := get List.mem_cons_self
  have pick : Pf (T :: Γ) (r.imp w) 24 := by
    rcases choose with eq|eq
    · rw [← eq]; exact pad (both.left cost) (by decide)
    · rw [← eq]; exact pad (both.right cost) (by decide)
  unfold T at s
  rw [depth_and] at s
  have sr : depth (r.imp w) ≤ 2^245 := by rcases choose with eq|eq <;> rw [← eq] <;> omega
  rw [depth] at sr
  have fired := Strong.ap pick (extra T (run (by omega)))
  have v : Pf (w :: T :: Γ) .bot (2^237) := by
    apply (h (by omega)).weaken
    intro a u
    rcases List.mem_cons.mp u with rfl|u
    · exact List.mem_cons_self
    exact .tail _ (.tail _ u)
  exact (v.inlineProof fired).impI.enlarge (max_le le_rfl (by unfold price Strong.K T; omega)) (by decide)

private theorem Case.localize (B : Case Γ f j (2^237))
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} (e : Force.extend g Γ Δ)
    {L Z l D M c : Fin m} (head : Parts Δ c (g (f 10)) (g (f 6)))
    (b : Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
    (A : Base Δ) (nk : AddSeed.Pf Δ (number (g (f 5))) 0)
    (hj : j = 22 ∨ j = 24) (tag : Pf Δ (numeralF (g (f 5)) j) 0) :
    Fits Δ ((stage.view (slots (g ∘ f) L Z l D M c) checks).imp .bot) (2^237+2^231) := by
  let τ := slots (g ∘ f) L Z l D M c
  let p := (stage.view τ (label 22)).imp (stage.view τ Pattern.vacuous.accept)
  let q := (stage.view τ (label 24)).imp (stage.view τ Pattern.eliminate.accept)
  let w := stage.view τ (pattern j).accept
  let i := Force.addContext Δ w
  refine inhibit (p:=p) (q:=q) (w:=w) (r:=stage.view τ (label j)) ?_
    (replay A nk (by omega) tag) ?_
  · rcases hj with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  intro hw
  exact B (Force.comp e i) L Z l D M c (b.map i).nl (head.map i) (b.map i)
    (get List.mem_cons_self) hw

private theorem atHeader (hf : Force.extend f seeded Γ) (hj : j = 22 ∨ j = 24)
    (tag : Pf Γ (numeralF (f 5) j) 0) (B : Case Γ f j (2^237))
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} (e : Force.extend g Γ Δ)
    (L Z l D M : Fin m)
    (b : Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
    (r : LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))) :
    Pf Δ (bad badVacuity L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
      (2^239) := by
  let U := andF (number 0) (pairF 0 (g (f 10)).succ (g (f 6)).succ)
  let Θ := U :: Δ.map (rename Fin.succ)
  let N := number (g (f 10)).succ
  have k := Strong.bind Δ U
  have u := Force.comp k (Force.addContext Θ N)
  have w : AddSeed.Pf (N :: Θ) U 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have sm : price U ≤ AddSeed.K := by
    simp only [U,price,depth_and,MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have a : Parts (N :: Θ) 0 (g (f 10)).succ (g (f 6)).succ :=
    ⟨AddSeed.pad (w.left sm) (by decide),AddSeed.get List.mem_cons_self,
      AddSeed.pad (w.right sm) (by decide)⟩
  have v := Force.comp e u
  have A := lookupBase.map (Force.comp hf v)
  have t := carry v tag
  rw [Line.rename_num] at t
  have denied : Pf (N :: Θ) (rename Fin.succ
      (bad badVacuity L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))) (2^238) := by
    rw [badMap]
    exact report (f:=((Fin.succ ∘ g) ∘ f)) (Z:=Z.succ) (l:=l.succ) (L:=L.succ) (D:=D.succ) (M:=M.succ) A (b.map u) (r.map u) a
      (B.localize (Z:=Z.succ) (l:=l.succ) (D:=D.succ) (M:=M.succ) v a (b.map u) A (r.map u).label hj t)
  have hd := carry (Force.comp hf e) decoderHeader
  rw [indexMap] at hd
  have num : Pf Θ N 512 := MP.numMap (f:=Fin.succ ∘ g ∘ f) (a:=10) (Force.comp (Force.comp hf e) k) rootNum
  have h := denied.inlineProof num
  exact pad (hd.exE (p:=U) (q:=bad badVacuity L Z (g (f 12)) l D M (g (f 11)) (g (f 6))
      (g (f 5)) (g (f 4))) h
    (Strong.room ((short ..).trans (by decide))) (localPrice vacLocal ..)) (by decide)

theorem eliminate (scan : Shared) (hf : Force.extend f seeded Γ) (hj : j = 22 ∨ j = 24)
    (tag : Pf Γ (numeralF (f 5) j) 0) (body : Case Γ f j (2^237)) :
    Pf Γ .bot (2^242) :=
  contradictLocal scan vacLocal (Expand.right badLine badVacuity) (by decide) hf (atHeader hf hj tag body)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end

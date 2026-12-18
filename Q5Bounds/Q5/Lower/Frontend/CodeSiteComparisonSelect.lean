import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicUse

/-! # Reading a selected root pattern in an arbitrary register stage

The arithmetic selector may choose different branches at different
assignments. We open the selected branch under its actual assignment.
The callback receives a parsed tree with four holes and the same root,
allowing one argument to handle all header tags.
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

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval.RejectPath (Pattern)
open Row.Rejection
open Row.Rejection.Probe.Logic (openPattern patternOutput patternRegisters
  patternStage bindFour valid cost compound Args decode emptyCase)
namespace Selector
open Row.Rejection.Probe
variable {B₀ : SortContext sig} {t : Stage B₀ m} {f : Fin m → Fin n}
  {k : Nat} {p : Pattern}

def Pass (Γ : List (HF.Formula n)) (p : Pattern) (a : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ x y z w, Logic.Read Δ x y z w p (g a) → Pf Δ .bot d

theorem openTree (A : Base Γ) (reg : Flag.Register t f 10 a)
    (na : Pf Γ (number a) 0) (h : Pf Γ (t.view f p.accept) 0)
    (sm : depth (t.view f p.accept) ≤ 2^245)
    (good : valid p = true ∧ compound p = true ∧ cost p ≤ 8192)
    (body : Pass Γ p a d) : Pf Γ .bot (d+2^240) := by
  refine pad (openPattern (s:=t) (f:=f) (p:=p) (d:=d+2^226*cost p) A reg h sm ?_)
    (by have := good.2.2; omega)
  intro n₁ Δ g e x y z w b r nx ny nz nw eq right size
  rw [patternOutput] at right size
  obtain ⟨rx,ry,rz,rw⟩ := patternRegisters t (g ∘ f) x y z w b
  have slots : Args Δ (patternStage t).slots.bind (Fin.cases b (bindFour (g ∘ f) x y z w))
      (MatrixEval.Limited.wks (patternStage t).reg) x y z w :=
    ⟨rx,ry,rz,rw,nx.enlarge (by decide) le_rfl,ny.enlarge (by decide) le_rfl,
      nz.enlarge (by decide) le_rfl,nw.enlarge (by decide) le_rfl⟩
  refine decode p good.1 (d:=d) (a:=g a) (r:=r) (A.map e) slots
    (Row.MP.numMap e na) (pad eq (by decide)) right size ?_
  intro n₂ Θ f' e' c nc ec read same
  have ok := same good.2.1
  subst c
  exact body (g:=f' ∘ g) (Force.comp e e') _ _ _ _ read

theorem select (A : Base Γ) (reg : Flag.Register t f 10 a) (na : Pf Γ (number a) 0)
    (u : Nat → Pattern) (h : Pf Γ (t.view f (Pattern.select u k)) 0)
    (sm : depth (t.view f (Pattern.select u k)) ≤ 2^245)
    (good : ∀ i < k, valid (u i) = true ∧ compound (u i) = true ∧ cost (u i) ≤ 8192)
    (body : ∀ i < k, Pass Γ (u i) a d) : Pf Γ .bot (d+2^240+64*k) := by
  induction k generalizing Γ with
  | zero => exact pad (emptyCase A h sm) (by omega)
  | succ k ih =>
    let p := t.view f (.eq (.var 7) (.lit k))
    let q := t.view f (u k).accept
    let r := t.view f (Pattern.select u k)
    let s := andF p q
    change Pf Γ (orF (andF p q) r) 0 at h
    change depth (orF (andF p q) r) ≤ _ at sm
    simp only [DecoderLookup.orDepth, GraphKit.depth_and] at sm
    have hq : depth q ≤ 2^245 := by omega
    have hr : depth r ≤ 2^245 := by omega
    have hs : price s ≤ Strong.K := by simp only [price,Strong.K,s,GraphKit.depth_and]; omega
    have b : Pf (s :: Γ) s 0 := get List.mem_cons_self
    have ext := Force.comp (Force.addContext Γ s) (Force.addContext (s :: Γ) q)
    have g : Pf (q :: s :: Γ) .bot (d+2^240) := by
      refine openTree (t:=t) (f:=f) (p:=u k) (A.map ext) reg (Row.MP.numMap ext na)
        (get List.mem_cons_self) hq (good k (by omega)) ?_
      intro m Δ g z
      exact body k (by omega) (g:=g) (Force.comp ext z)
    have l : Pf Γ (s.imp .bot) (24+(d+2^240)+2) := by
      apply (g.inlineProof (b.right hs)).impI.enlarge _ le_rfl
      simp only [price,depth,GraphKit.depth_and,s,Strong.K]
      omega
    have e := Force.addContext Γ r
    have st : Pf (r :: Γ) .bot (d+2^240+64*k) := by
      apply ih (A.map e) (Strong.extra r na) (get List.mem_cons_self) hr
        (fun i hi => good i (by omega))
      intro i hi m Δ g z
      exact body i (by omega) (g:=g) (Force.comp e z)
    have v : Pf Γ (r.imp .bot) (d+2^240+64*k+2) := by
      apply st.impI.enlarge _ le_rfl
      simp only [price,Strong.K,depth]
      omega
    exact pad (ap v (ap h l)) (by omega)

end Selector

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end

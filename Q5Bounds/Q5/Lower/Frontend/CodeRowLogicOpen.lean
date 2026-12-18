import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStage
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagCompare
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleCompare

/-! # Opening the four arguments of a logical pattern

The existential search assigns registers 11 through 14. Read the
equality with register 10 only after these assignments. The result of
the right graph is retained together with its equality to the root.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open MatrixEval (P E shift)
open MatrixEval.Limited (wks graph top)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra pad)
open Trail (Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Item1SchemaChallenge (sig)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {a : Fin n} {p : Pattern}

def patternStage (s : Stage B m) := (((s.push 11).push 12).push 13).push 14

def bindFour (f : Fin m → Fin n) (x y z w : Fin n) : Fin (m+4) → Fin n :=
  Fin.cases w (Fin.cases z (Fin.cases y (Fin.cases x f)))

def patternGraph (s : Stage B m) (f : Fin m → Fin n) (p : Pattern) (x y z w b r : Fin n) :=
  Calc.test (patternStage s).slots.bind.bind
    (Fin.cases r (Fin.cases b (bindFour f x y z w)))
    (graph (wks (wks (patternStage s).reg)) MatrixEval.Limited.top
      (p.read (E.var 11) (.var 12) (.var 13) (.var 14)))

private def extendSlots (f : Fin m → Fin n) : Fin (m+1) → Fin (n+1) :=
  Fin.cases 0 (Fin.succ ∘ f)

private theorem openOne {u : P} (h : Pf Γ (s.view f (.ex j u)) 0)
    (sm : depth (s.view f (.ex j u)) ≤ 2^245)
    (body : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → Pf Δ ((s.push j).view (extendSlots f) u) 0 →
      depth ((s.push j).view (extendSlots f) u) ≤ 2^245 → Pf Δ .bot d) :
    Pf Γ .bot (d+160) := by
  let g := SetArithmetic.formula ArithmeticPath.canonical s.slots.bind
    (RawEndpoint.lt MatrixEval.Limited.top (shift s.lim))
  let t := compiled (s.push j).slots (s.push j).lim (s.push j).reg u
  let Q := (s.push j).view (extendSlots f) u
  let N := number (0 : Fin (n+1))
  let T := andF N (andF (rename (extendSlots f) g) Q)
  have eq : s.view f (.ex j u) = ex T := by
    change rename f (ex (andF (number 0) (andF g t))) = _
    rw [Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and]
    rfl
  rw [eq] at h sm
  have w : price (ex T)+64 ≤ Strong.K := by unfold price Strong.K; omega
  rw [depth_ex] at sm
  let Δ := T :: Γ.map (rename Fin.succ)
  have v : Pf Δ T 0 := get List.mem_cons_self
  have low : price T ≤ Strong.K := by unfold price Strong.K; omega
  have num := v.left low
  have tail := v.right low
  unfold T at sm
  rw [depth_and] at sm
  have b := tail.right (by unfold price Strong.K; omega)
  rw [depth_and] at sm
  have i := Force.comp (Strong.bind Γ T)
    (Force.comp (Force.addContext Δ N) (Force.addContext (N::Δ) Q))
  have out := body i (AddSeed.get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (by change depth Q ≤ _; omega)
  have r := (out.inlineProof (extra N b)).inlineProof num
  exact pad (h.exE (q:=.bot) r w (of_decide_eq_true rfl)) (by omega)

theorem bindFourMap {n' : Nat} (g : Fin n → Fin n') (f : Fin m → Fin n) (x y z w : Fin n) :
    g ∘ bindFour f x y z w = bindFour (g ∘ f) (g x) (g y) (g z) (g w) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl

private def liftFour (i : Fin n) : Fin (n+4) := i.succ.succ.succ.succ

private theorem fourSlots (f : Fin m → Fin n) :
    extendSlots (extendSlots (extendSlots (extendSlots f))) =
    bindFour (liftFour ∘ f) 3 2 1 0 := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl

theorem openPattern (A : Base Γ) (reg : Flag.Read.Reg s.slots f s.reg 10 a)
    (h : Pf Γ (s.view f p.accept) 0) (sm : depth (s.view f p.accept) ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x y z w b r,
      AddSeed.Pf Δ (number x) 0 → AddSeed.Pf Δ (number y) 0 →
      AddSeed.Pf Δ (number z) 0 → AddSeed.Pf Δ (number w) 0 →
      Pf Δ (.eq r (g a)) 0 → Pf Δ (patternGraph s (g ∘ f) p x y z w b r) 0 →
      depth (patternGraph s (g ∘ f) p x y z w b r) ≤ 2^245 →
      Pf Δ .bot d) : Pf Γ .bot (d+2^231) := by
  unfold Pattern.accept at h sm
  refine pad (openOne (d:=d+2^230+160+160+160) h sm ?_) (by omega)
  intro Δ i₁ nx h₁ s₁
  refine openOne h₁ s₁ ?_
  intro Θ i₂ ny h₂ s₂
  refine openOne h₂ s₂ ?_
  intro Λ i₃ nz h₃ s₃
  refine openOne h₃ s₃ ?_
  intro Ξ i₄ nw h₄ s₄
  have i := Force.comp i₁ (Force.comp i₂ (Force.comp i₃ i₄))
  have q : Flag.Register s (liftFour ∘ f) 10 (liftFour a) :=
    Flag.Register.map liftFour reg
  have t := (((q.push 3 (by decide : 10 ≠ 11)).push 2
    (by decide : 10 ≠ 12)).push 1 (by decide : 10 ≠ 13)).push 0 (by decide : 10 ≠ 14)
  obtain ⟨j,hj,v⟩ := t
  rw [fourSlots] at h₄ s₄
  refine Calc.readTest (f:=bindFour (liftFour ∘ f) 3 2 1 0) (s:=patternStage s) (G:=liftFour a)
    (A.map i) 10 j hj v h₄ s₄ le_rfl ?_
  intro n' Ω k e b r eq read size
  rw [bindFourMap] at read size
  have x := Values.num (Force.comp i₂ (Force.comp i₃ (Force.comp i₄ e))) nx
  have y := Values.num (Force.comp i₃ (Force.comp i₄ e)) ny
  have z := Values.num (Force.comp i₄ e) nz
  exact body (g:=k ∘ liftFour) (Force.comp i e) (k 3) (k 2) (k 1) (k 0) b r
    x y z (Values.num e nw) eq read size

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end

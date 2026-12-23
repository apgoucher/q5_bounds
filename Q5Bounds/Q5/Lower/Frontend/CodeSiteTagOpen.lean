import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachProduct
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagOpen
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagCost
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTag

/-! # Opening a theory node into the scanner's actual operands

The literal 27 in the node test has a numerical witness. Keep that
witness as the scanner's tag register and reuse the two pair graphs
in a trace for the ordinary node shape. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Row.Rejection
open Row.MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_rename depth_and)
open Strong (Pf pad carry room fit)
open DecoderArithmetic (Trace Build)
open private Line.rename_comp Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {i h v k a b c z : Fin n}

private theorem recover (A : Base Γ) (node : Pf Γ (.eq b i) 24)
    (head : Pf Γ (.eq a h) 24) (tail : Pf Γ (.eq z v) 48)
    (outer : Pf Γ (pairF a c b) 48) (inner : Pf Γ (pairF k z c) 48) :
    Pf Γ (Row.Recognize.shape i h k v) 300 := by
  let ρ := Row.Recognize.layout i h k v
  have l : Trace Γ ρ Strong.K 48 (.var 3) b := .var 3 (pad node (by decide))
  have r : Trace Γ ρ Strong.K 48 (.pair (.var 2) (.pair (.var 1) (.var 0))) b :=
    .pair (.var 2 (pad head (by decide)))
      (.pair (.var 1 ((A.facts.data.basis.env.refl k).enlarge (by decide) (by decide)))
        (.var 0 tail) inner) outer
  have u : Build Γ (Row.Recognize.shape i h k v) Strong.K (48+180) := l.equal r
  exact pad (u (fit ((Row.Recognize.shapeDepth ..).trans (by decide)))) (by decide)

private theorem unpack {P : HF.Formula (n+m)} {e : Nat}
    (h : Pf Γ (telescope n m P) e) (s : depth (telescope n m P) ≤ 800)
    (sq : depth Q ≤ 800)
    (b : ∀ {Δ : List (HF.Formula (n+m))}, Force.extend (shiftSlots n m) Γ Δ →
      AddSeed.Pf Δ P 0 → Pf Δ (rename (shiftSlots n m) Q) d) :
    Pf Γ Q (max e (d+m*48) + 3) :=
  openBlock h (b (fun _ i => .tail _ (List.mem_map_of_mem i)) (AddSeed.get List.mem_cons_self))
    (Strong.room (s.trans (by decide))) (Strong.room (sq.trans (by decide)))

private theorem grow {p : HF.Formula n} (v : AddSeed.Pf Γ p d) : Pf Γ p d :=
  v.enlarge (by decide) le_rfl

theorem openTag (A : Base Γ) (h : Pf Γ (Children.theoryTag i) 0) (sq : depth Q ≤ 800)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h k v, Pf Δ (number h) 0 → Pf Δ (number k) 100000 → Pf Δ (number v) 0 →
      Pf Δ (numeralF k 27) 24 → Pf Δ (Row.Recognize.shape (f i) h k v) 300 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+500) := by
  let I : HF.Formula (n+7) := andF (numeralF 1 27) (andF (.eq 0 5) (pairF 1 0 2))
  let O : HF.Formula (n+5) := andF (.eq 1 4) (andF (ex (ex I)) (pairF 1 0 2))
  let N : HF.Formula (n+3) := andF (.eq 0 i.succ.succ.succ) (ex (ex O))
  have small : depth (Children.theoryTag i) ≤ 800 := by
    rw [Children.theoryTag,depth_rename]
    decide +kernel
  rw [Children.theoryTag,Children.renameFormula] at h small
  change Pf Γ (DecoderArithmetic.Path.guard (DecoderArithmetic.Path.guard (ex N))) 0 at h
  change depth (DecoderArithmetic.Path.guard (DecoderArithmetic.Path.guard (ex N))) ≤ 800 at small
  refine pad (Trail.Native.take (d:=d+380) h small (Strong.room (sq.trans (by decide))) ?_) (by omega)
  intro Δ a nh more
  have s₁ := Trail.Native.inside small
  have sq₁ : depth (rename Fin.succ Q) ≤ 800 := by rwa [depth_rename]
  refine pad (Trail.Native.take (d:=d+280) more s₁ (Strong.room (sq₁.trans (by decide))) ?_) (by omega)
  intro Θ b nv tag
  rw [Line.rename_comp]
  have sq₂ : depth (rename (Fin.succ ∘ Fin.succ) Q) ≤ 800 := by rwa [depth_rename]
  refine pad (unpack (P:=N) (m:=1) (d:=d+220) tag (Trail.Native.inside s₁) sq₂ ?_) (by omega)
  intro Ω c node
  have e := Force.comp (Force.comp a b) c
  rw [Line.rename_comp]
  have sq₃ : depth (rename (shiftSlots (n+2) 1 ∘ Fin.succ ∘ Fin.succ) Q) ≤ 800 := by
    rwa [depth_rename]
  have s₃ : depth (ex N) ≤ 800 := Trail.Native.inside s₁
  simp only [N,depth_ex,depth_and] at s₃
  have p₃ : price N ≤ AddSeed.K := DecoderArithmetic.Values.fit (by unfold N; rw [depth_and,depth_ex,depth_ex]; omega)
  refine pad (unpack (P:=O) (m:=2) (d:=d+112) (grow (node.right p₃))
    (by change depth (ex (ex O)) ≤ 800; rw [depth_ex,depth_ex]; omega) sq₃ ?_) (by omega)
  intro Λ j outer
  rw [Line.rename_comp]
  have sq₄ : depth (rename (shiftSlots (n+3) 2 ∘ shiftSlots (n+2) 1 ∘ Fin.succ ∘ Fin.succ) Q) ≤ 800 := by
    rwa [depth_rename]
  simp only [O,depth_ex,depth_and] at s₃
  have p₄ : price O ≤ AddSeed.K := DecoderArithmetic.Values.fit (by
    simp only [O,depth_and,depth_ex]; omega)
  have p₄' : price (andF (ex (ex I)) (pairF (1 : Fin (n+5)) 0 2)) ≤ AddSeed.K :=
    DecoderArithmetic.Values.fit (by simp only [depth_and,depth_ex]; omega)
  refine pad (unpack (P:=I) (m:=2) (d:=d) (grow ((outer.right p₄).left p₄'))
    (by change depth (ex (ex I)) ≤ 800; rw [depth_ex,depth_ex]; omega) sq₄ ?_) (by omega)
  intro Ξ l inner
  rw [Line.rename_comp]
  have p₅ : price I ≤ AddSeed.K := DecoderArithmetic.Values.fit (by omega)
  have p₅' : price (andF (.eq 0 5) (pairF (1 : Fin (n+7)) 0 2)) ≤ AddSeed.K :=
    DecoderArithmetic.Values.fit (by unfold I at s₃; rw [depth_and] at s₃; omega)
  have ctx := Force.comp (Force.comp e j) l
  have h₁ := carry (Force.comp (Force.comp (Force.comp b c) j) l) nh
  have h₂ := carry (Force.comp (Force.comp c j) l) nv
  rw [Line.rename_number] at h₁ h₂
  have lit := inner.left p₅
  have nk := grow (Probe.literalNumber (A.map ctx).facts (by decide : 27 ≤ 31) lit)
  have tree := recover (i:=shiftSlots (n+5) 2 (shiftSlots (n+3) 2 i.succ.succ.succ))
    (h:=6) (k:=1) (v:=5) (a:=3) (b:=4) (c:=2) (z:=0) (A.map ctx)
    (carry (Force.comp j l) (grow (node.left p₃))) (carry l (grow (outer.left p₄)))
    (grow ((inner.right p₅).left p₅')) (Row.MP.Tag.mapPair l (grow ((outer.right p₄).right p₄')))
    (grow ((inner.right p₅).right p₅'))
  exact body ctx 6 1 5 h₁ (pad nk (by decide)) h₂ (grow lit) tree

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end

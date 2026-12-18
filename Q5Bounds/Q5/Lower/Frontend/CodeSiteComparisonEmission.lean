import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonGrammar
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRadius

/-! # The selected translation row

The code for a shifted term stores two indices in the first coordinate.
That coordinate is bounded by pairing the radius with two. The other
coordinates are already below the original radius. Both bounds are
preserved together until lookup in the arithmetic product.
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
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open DecoderArithmetic.Values (num)
open DecoderArithmetic.Unpair (plusMap)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {σ : Fin 6 → Fin n} {G : HF.Formula 1} {ν z p u : Fin n}
    {F : HF.Formula 5} {η : Fin 4 → Fin n}

def Emission (Γ : List (HF.Formula n)) (F : HF.Formula 5) (η : Fin 4 → Fin n)
    (X x b u w : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ R K t l M c v L, AddSeed.Pf Δ (number R) 0 → AddSeed.Pf Δ (number t) 0 →
    AddSeed.Pf Δ (numeralF t 2) 0 → AddSeed.Pf Δ (pairF R t K) 0 →
    AddSeed.Pf Δ (.mem R K) 0 → Small Δ L R (2^230) →
    Sheet Δ F (g ∘ η) K l M c v → Window Δ L K l M c →
    Fits Δ (matched.view (link (g X) (g x) (g b) (g u) (g w) L R l c M) compat) (2^241)

theorem matchRowOf (C : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (Root.shell .x) a)
    (nb : Pf Γ (number b) 0) (nw : Pf Γ (number w) 0)
    (reg : Registered Γ F) (cls : Emission Γ F η (σ 1) x b u w)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ i h r Y, Address Δ 1 i (g z) (g x) (g b) h r Y →
      Pf Δ (Strong.test F (g ∘ η) i) (2^242) → Pf Δ .bot d) :
    Pf Γ .bot (d+2^235) := by
  refine pad (withMatchingGuard (d:=d+2^231+2^234+80000+2^230)
    C.book.basis C.nz.arithmetic zero C.nx.arithmetic nb.arithmetic ?_) (by omega)
  intro m Δ f e o R I J no nR _ _ one span lo lz lx lb
  refine withPairRadius (d:=d+2^231+2^234+80000) (C.book.basis.map e) nR ?_
  intro m₀ Θ₀ f₀ e₀ K t nK nt two pair rk
  have u₀ := Force.comp e e₀
  have C₁ := C.map u₀
  refine pad (allocate (d:=d+2^231+2^234) C₁.book.basis C₁.book.ground
    (reg.map u₀) ((f₀ ∘ f) ∘ η) nK ?_) (by omega)
  intro k Θ j y l M c v table
  have a₁ := Force.comp u₀ y
  have C₂ := C.map a₁
  let xs := [j (f₀ (f x)),j (f₀ (f b)),j (f₀ (f u)),j (f₀ R)]
  have nums : ∀ e ∈ xs, AddSeed.Pf Θ (number e) 0 := by
    simp only [xs,List.forall_mem_cons]
    exact ⟨C₂.nx.arithmetic,(Row.MP.numMap a₁ nb).arithmetic,C₂.nu.arithmetic,
      num y (num e₀ nR),by simp⟩
  refine table.limit (q:=.bot) (d:=d+2^231) C₂.book.basis xs (by simp [xs])
    nums (of_decide_eq_true rfl) ?_
  intro n' Γ' t' a₂ L win small
  have b₁ := Force.comp y a₂
  have u₁ := Force.comp e₀ b₁
  have C₃ := C.map (Force.comp e u₁)
  have low {z'} (lt : AddSeed.Pf Δ (.mem z' R) 0) :
      Pf Γ' (.mem (t' (j (f₀ z'))) (t' (j K))) (2^230) := by
    have h := DecoderArithmetic.Difference.trans C₁.book.basis.facts.data
      C₁.book.basis.facts.difference (AddSeed.pad (num e₀ nR) (by decide))
      (AddSeed.pad nK (by decide))
      (AddSeed.pad (DecoderArithmetic.Values.carry e₀ lt) (by decide)) (AddSeed.pad rk (by decide))
    exact (DecoderArithmetic.Values.carry b₁ h).enlarge (by decide) (by decide)
  refine (table.map a₂).located (k:=1) C₃.book.basis (by decide)
    C₃.nz.arithmetic C₃.nx.arithmetic (Row.MP.numMap (Force.comp e u₁) nb).arithmetic
    (low lz) (low lx) (low lb) ?_
  intro n₂ Γ₂ q a₃ i h r Y s u' B addr md il
  have y₂ := Force.comp a₂ a₃
  have j₂ := Force.comp y y₂
  have u₂ := Force.comp e₀ j₂
  have a₄ := Force.comp e u₂
  have sh := table.map y₂
  have wnd := win.map a₃
  have Q := C.map a₄
  have sr := (small _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))).map a₃
  have ok := cls a₄ _ _ _ _ _ _ _ _ (num u₂ nR) (num j₂ nt) (liftNum j₂ two)
    (Row.MP.Tag.mapPair j₂ (pair.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)).arithmetic (DecoderArithmetic.Values.carry j₂ rk)
    sr sh wnd
  have bit := forcedMatch Q (liftNum a₄ zero) (tree.map a₄) (pad (Row.MP.numMap a₄ nw) (by decide))
    (wnd.nL.enlarge (by decide) (by decide))
    ((small _ List.mem_cons_self).map a₃) ((small _ (.tail _ List.mem_cons_self)).map a₃)
    ((small _ (.tail _ (.tail _ List.mem_cons_self))).map a₃)
    ⟨sr,wnd.sl,wnd.sc,wnd.sm⟩ (AddSeed.pad (num u₂ no) (by decide))
    (AddSeed.pad (liftNum u₂ one) (by decide))
    (AddSeed.pad (DecoderArithmetic.Values.carry u₂ lo) (by decide)) (span.map u₂)
    sh.step addr md ok
  exact use a₄ i h r Y addr (pad (sh.packed.read md il bit) (by decide))

end Index

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end

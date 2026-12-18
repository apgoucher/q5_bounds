import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonAllocate
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveWidths

/-! # Forcing the start row of any internally closed grammar

Only closure under the arithmetic rules is needed. The caller supplies
the predicate, its Separation instances and the closure derivation.
The row and all of its arithmetic witnesses are then obtained by
instantiating non-rejection in one common extension.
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
open MatrixEval.RejectRoot.Numeric (rules)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open DecoderArithmetic.Values (num)
open DecoderArithmetic.Unpair (plusMap)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {σ : Fin 6 → Fin n} {G : HF.Formula 1} {ν z p u : Fin n}
    {F : HF.Formula 5} {η : Fin 4 → Fin n}

def Grammar (Γ : List (HF.Formula n)) (F : HF.Formula 5) (η : Fin 4 → Fin n)
    (X x r w : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ R l M c v L, Sheet Δ F (g ∘ η) R l M c v → Window Δ L R l M c →
    Fits Δ (tested.view (index (g X) (g x) (g r) (g w) L R l c M) rules) (2^241)

theorem liftNum {j : Nat} {o : Fin n} (e : Force.extend g Γ Δ)
    (label : AddSeed.Pf Γ (numeralF o j) 0) : AddSeed.Pf Δ (numeralF (g o) j) 0 := by
  have a := DecoderArithmetic.Values.carry e label
  rw [Line.rename_num] at a
  exact a

theorem grammarRow (C : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nr : Pf Γ (number (σ 5)) 0) (nw : Pf Γ (number w) 0)
    (reg : Registered Γ F) (cls : Grammar Γ F η (σ 1) x (σ 5) w)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ o i h r Y, AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (numeralF o 1) 0 →
      Address Δ 1 i o (g z) (g x) h r Y →
      Pf Δ (Strong.test F (g ∘ η) i) (2^242) → Pf Δ .bot d) :
    Pf Γ .bot (d+2^235) := by
  refine pad (withValidGuard (d:=d+2^231+2^234+80000)
    C.book.basis C.nz.arithmetic zero C.nx.arithmetic ?_) (by omega)
  intro m Δ f e o R I no nR ni one first high lx lo lz
  have C₁ := C.map e
  refine pad (allocate (d:=d+2^231+2^234) C₁.book.basis C₁.book.ground
    (reg.map e) (f ∘ η) nR ?_) (by omega)
  intro k Θ j y l M c v table
  have a₁ := Force.comp e y
  have C₂ := C.map a₁
  let xs := [j (f x),j (f (σ 5))]
  have nums : ∀ e ∈ xs, AddSeed.Pf Θ (number e) 0 := by
    simp only [xs,List.forall_mem_cons]
    exact ⟨C₂.nx.arithmetic,(Row.MP.numMap a₁ nr).arithmetic,by simp⟩
  refine table.limit (q:=.bot) (d:=d+2^231) C₂.book.basis xs (by simp [xs])
    nums (of_decide_eq_true rfl) ?_
  intro n' Γ' t a₂ L win small
  have b₁ := Force.comp y a₂
  have C₃ := C.map (Force.comp e b₁)
  refine (table.map a₂).located (k:=1) C₃.book.basis (by decide)
    (AddSeed.pad (num b₁ no) (by decide)) C₃.nz.arithmetic C₃.nx.arithmetic
    ((DecoderArithmetic.Values.carry b₁ lo).enlarge (by decide) (by decide))
    ((DecoderArithmetic.Values.carry b₁ lz).enlarge (by decide) (by decide))
    ((DecoderArithmetic.Values.carry b₁ lx).enlarge (by decide) (by decide)) ?_
  intro n₂ Γ₂ q a₃ i h r Y s u' B addr md il
  have y₂ := Force.comp a₂ a₃
  have j₂ := Force.comp y y₂
  have a₄ := Force.comp e j₂
  have sh := table.map y₂
  have wnd := win.map a₃
  have Q := C.map a₄
  have ok := cls a₄ _ _ _ _ _ _ sh wnd
  have tag := liftNum j₂ one
  have bit := forcedValid Q (pad (Row.MP.numMap a₄ nw) (by decide))
    (wnd.nL.enlarge (by decide) (by decide))
    ((small _ List.mem_cons_self).map a₃) ((small _ (.tail _ List.mem_cons_self)).map a₃)
    ⟨wnd.sr,wnd.sl,wnd.sc,wnd.sm⟩ (AddSeed.pad sh.nr (by decide))
    (AddSeed.pad (num j₂ no) (by decide)) (AddSeed.pad (num j₂ ni) (by decide))
    (AddSeed.pad tag (by decide)) (liftNum a₄ zero)
    (AddSeed.pad (plusMap j₂ first) (by decide))
    (AddSeed.pad (DecoderArithmetic.Values.carry j₂ high) (by decide))
    sh.step addr md ok
  exact use a₄ _ i h r Y (num j₂ no) tag addr (pad (sh.packed.read md il bit) (by decide))

end Index

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end

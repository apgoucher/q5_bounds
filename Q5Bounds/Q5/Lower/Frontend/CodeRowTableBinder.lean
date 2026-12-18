import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinderCell
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableRange

/-! # Reading the child and writing the two prefixed formulas for a binder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j op d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

open DecoderArithmetic.Values (num)
variable {μ : Mode n}

variable {k K H : Fin n}

private theorem lowerVar (r : Tree Γ t.slots f t.reg (.var j) a 3) :
    Tree Γ t.slots f t.reg (.var j) a 2 := by
  cases r with
  | reg i nx => exact .reg i nx

/-- Introduce the actual code of the new formula and its exact pair equation
as local hypotheses. The arithmetic graph and the semantic rule share this code. -/
private theorem atPair (A : Base Γ) (l : Tree Γ t.slots f t.reg (.var 20) k 3)
    (r : Tree Γ t.slots f t.reg (.var j) a 3)
    (body : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ b, Tree Δ t.slots (g ∘ f) t.reg (pair (.var 20) (.var j)) b 3 →
      Pf Δ (pairF (g k) (g a) b) 0 → Fits Δ (t.view (g ∘ f) p) d) :
    Fits Γ (t.view f p) (d+3400) := by
  intro size
  let R := t.view f p
  let N := R.imp .bot
  let s := Force.addContext Γ N
  have o : Pf (N::Γ) .bot (d+3301) := by
    refine join (d:=d+1) (A.map s) (AddSeed.extra N l.numeric) (AddSeed.extra N r.numeric) ?_
    intro Δ e nb eq
    let w := Force.comp s e
    have tr : Tree Δ t.slots ((Fin.succ ∘ id) ∘ f) t.reg (pair (.var 20) (.var j)) 0 3 :=
      .node (AddSeed.pad nb (by decide)) (AddSeed.pad eq (by decide))
        ((lowerVar l).map w) ((lowerVar r).map w)
    have q := body w 0 tr (eq.enlarge (by decide) le_rfl)
    have no := carry e (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N R at no
    rw [rename,rename,Stage.view,Line.rename_comp] at no
    exact ap no (q (by rw [Stage.view,depth_rename] at size ⊢; exact size))
  apply o.impI.classical.enlarge _ (by omega)
  change depth R ≤ _ at size
  simp only [price,Strong.K,N,depth]
  omega

private def binderResult := Stage.Clause.hit 1 (pair (.var 20) (.var 16)) (pair (.var 20) (.var 18))
private def binderTail := P.imp (row 1 (plus (.var 15) (.lit 1)) (.var 16) (.var 18)) binderResult
private def finishCost (μ : Mode n) := max μ.binderPrice (2^231)+2^224+2^220+12000

private theorem Live.emitBinder (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (stable : μ.Stable Γ ρ) (hk : op = 9 ∨ op = 10) (tag : Pf Γ (numeralF k op) 0)
    (step : Pf Γ (successor z w) 0)
    (child : Pf Γ (μ.cell ρ true w a x) 0)
    (b₀ : Tree Γ t.slots f t.reg (pair (.var 20) (.var 16)) b 3)
    (y₀ : Tree Γ t.slots f t.reg (pair (.var 20) (.var 18)) y 3)
    (left : Pf Γ (pairF k a b) 0) (right : Pf Γ (pairF k x y) 0) :
    Fits Γ (t.view f binderResult) (finishCost μ) := by
  have W := run.binderCell stable step tag hk
    (k₀.numeric.enlarge (by decide) le_rfl)
    (a₀.numeric.enlarge (by decide) le_rfl)
    (x₀.numeric.enlarge (by decide) le_rfl)
    (b₀.numeric.enlarge (by decide) le_rfl)
    (y₀.numeric.enlarge (by decide) le_rfl) left right child
  exact run.hit (form:=true) (d:=μ.binderPrice) b₀ y₀
    ⟨show 20 ≠ (11:Nat) by decide,show 16 ≠ (11:Nat) by decide⟩
    ⟨show 20 ≠ (11:Nat) by decide,show 18 ≠ (11:Nat) by decide⟩ W

private theorem Live.rightBinder (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (stable : μ.Stable Γ ρ) (hk : op = 9 ∨ op = 10) (tag : Pf Γ (numeralF k op) 0)
    (step : Pf Γ (successor z w) 0)
    (child : Pf Γ (μ.cell ρ true w a x) 0)
    (b₀ : Tree Γ t.slots f t.reg (pair (.var 20) (.var 16)) b 3)
    (left : Pf Γ (pairF k a b) 0) :
    Fits Γ (t.view f binderResult) (finishCost μ+3400) := by
  refine atPair (t:=t) (d:=finishCost μ) (p:=binderResult) run.base k₀ x₀ ?_
  intro u Δ g e y y₀ right
  have child' := carry e child
  rw [Mode.cellMap] at child'
  have step' : Pf Δ (successor (g z) (g w)) 0 := carry e step
  have act := (run.map e).emitBinder (a₀.map e) (x₀.map e) (k₀.map e)
    (stable.map e) hk (MP.Tag.mapLit e tag) step' child' (b₀.map e) y₀
    (MP.Tag.mapPair e left) right
  rw [finishCost,Mode.binderPrice_lift] at act
  exact act

private theorem Live.outputBinder (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (stable : μ.Stable Γ ρ) (hk : op = 9 ∨ op = 10) (tag : Pf Γ (numeralF k op) 0)
    (step : Pf Γ (successor z w) 0)
    (child : Pf Γ (μ.cell ρ true w a x) 0) :
    Fits Γ (t.view f binderResult) (finishCost μ+3400+3400) := by
  refine atPair (t:=t) (d:=finishCost μ+3400) (p:=binderResult) run.base k₀ a₀ ?_
  intro u Δ g e b b₀ left
  have child' := carry e child
  rw [Mode.cellMap] at child'
  have step' : Pf Δ (successor (g z) (g w)) 0 := carry e step
  have act := (run.map e).rightBinder (a₀.map e) (x₀.map e) (k₀.map e)
    (stable.map e) hk (MP.Tag.mapLit e tag) step' child' b₀ left
  rw [finishCost,Mode.binderPrice_lift] at act
  exact act

private def premiseCost (μ : Mode n) := max (finishCost μ+3400+3400) (2^232+25000)+6

private theorem Live.successorBinder (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (stable : μ.Stable Γ ρ) (hk : op = 9 ∨ op = 10) (tag : Pf Γ (numeralF k op) 0)
    (nw : AddSeed.Pf Γ (number w) 512) (step : Pf Γ (successor z w) 0) :
    Fits Γ (t.view f binderTail) (premiseCost μ) := by
  refine run.premise (p:=binderResult) (d:=finishCost μ+3400+3400) true
    (Input.next run.pos nw step) (Input.reg a₀ (by decide)) (Input.reg x₀ (by decide)) ?_
  intro Δ e child
  exact (run.keep e).outputBinder (a₀.map e) (x₀.map e) (k₀.map e)
    (stable.keep e) hk (MP.Tag.mapLit e tag) (carry e step) child

private theorem Live.tagBinder (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (stable : μ.Stable Γ ρ) (hk : op = 9 ∨ op = 10) (tag : Pf Γ (numeralF k op) 0) :
    Fits Γ (t.view f binderTail) (premiseCost μ+1600) := by
  intro size
  let i := Force.addContext Γ (number z)
  have h : Pf (number z :: Γ) (t.view f binderTail) (premiseCost μ+1000) := by
    refine Trail.nextNumber (d:=premiseCost μ) (run.base.map i)
      (AddSeed.get List.mem_cons_self) size ?_
    intro u Δ g e w nw step
    let E := Force.comp i e
    have act := (run.map E).successorBinder (a₀.map E) (x₀.map E) (k₀.map E)
      (stable.map E) hk (MP.Tag.mapLit E tag) (AddSeed.pad nw (by decide))
      (step.enlarge (by decide) le_rfl)
    simp only [premiseCost,finishCost,Mode.binderPrice_lift] at act
    rw [Stage.view,Line.rename_comp]
    exact act (by rw [Stage.view,depth_rename] at size ⊢; exact size)
  exact pad (h.inlineProof (run.pos.numeric.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl))
    (by omega)

theorem Live.binder (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (stable : μ.Stable Γ ρ) :
    Fits Γ (t.view f Stage.Clause.binder) μ.cap := by
  refine (rangeOf (t:=t) (p:=binderTail) (d:=premiseCost μ+1600) run.base k₀
    8 11 (by decide) (by decide) ?_).pad (by
      cases μ <;> simp only [premiseCost,finishCost,Mode.cap,Mode.binderPrice] <;> decide)
  intro Δ e m lo hi tag
  exact (run.keep e).tagBinder (a₀.map e) (x₀.map e) (k₀.map e)
    (stable.keep e) (by omega) tag

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

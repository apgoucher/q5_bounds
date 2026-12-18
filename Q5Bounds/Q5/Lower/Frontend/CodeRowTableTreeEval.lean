import Q5Bounds.Q5.Lower.Frontend.CodeRowTableTree
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingValues
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRoom

/-! # Constructing the scanner's arithmetic trees in a growing context

Choose a value for each binary node and expose its graph along with the
tree built from the transported children. Literals need no input slots.
Each step works for an arbitrary caller under the accumulated renaming.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get)
open SetArithmetic (rename Slots)
open GraphKit (depth)
open MatrixEval (E Arg)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open Trail (Fits Stage)
open private Line.rename_and Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Logic.Special.Counter.binary from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingValues
variable {B : SortContext sig} {n m d i j : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E} {t : Stage B m}

theorem Tree.numeric (u : Tree Γ s f ρ a x i) : Pf Γ (number x) 512 := by
  cases u with
  | reg _ nx => exact nx
  | lit nx _ _ => exact nx
  | binary nx _ _ _ => exact nx

theorem Tree.withPair (A : Base Γ) (l : Tree Γ t.slots f t.reg a x i)
    (r : Tree Γ t.slots f t.reg b y i)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, Tree Δ t.slots (g ∘ f) t.reg (MatrixEval.Coding.pair a b) z (i+1) →
      Pf Δ (pairF (g x) (g y) z) 48 → Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+2^225) := by
  refine Strong.pad (Logic.Special.Counter.join (d:=d) A l.numeric r.numeric ?_) (by omega)
  intro Δ e nz h
  have p := pad h (show 0 ≤ 48 by decide)
  exact run e 0 (Tree.node (pad nz (by decide)) p (l.map e) (r.map e)) p

theorem Tree.withAdd (A : Base Γ) (l : Tree Γ t.slots f t.reg a x i)
    (r : Tree Γ t.slots f t.reg b y i)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, Tree Δ t.slots (g ∘ f) t.reg (MatrixEval.Table.plus a b) z (i+1) →
      Pf Δ (plus (g x) (g y) z) 48 → Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+2^225) := by
  refine Strong.pad (Logic.Special.Counter.add (d:=d) A l.numeric r.numeric ?_) (by omega)
  intro Δ e nz h
  have p := pad h (show 0 ≤ 48 by decide)
  exact run e 0 (Tree.add (pad nz (by decide)) p (l.map e) (r.map e)) p

private theorem literalChoice (A : Base Γ) (hj : j ≤ 31)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, Pf Δ (number z) 0 → Pf Δ (numeralF z j) 0 →
      Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+2000*j+3300) := by
  induction j generalizing n d with
  | zero =>
    refine Logic.Special.Counter.binary (P:=empty 0) (pad (Values.zero A.facts.data) (by decide))
      (of_decide_eq_true rfl) ?_
    intro Δ e nz ez
    exact run e 0 nz (by rw [numeralF]; exact ez)
  | succ j ih =>
    refine Strong.pad (ih (d:=d+1100) A (by omega) ?_) (by omega)
    intro m Δ g e x nx hx
    refine Strong.pad (Trail.nextNumber (Q:=.bot) (d:=d+100) (A.map e) nx (of_decide_eq_true rfl) ?_) (by omega)
    intro l Θ f u y ny h
    let P := numeralF y (j+1)
    have t := Values.carry u hx
    rw [Line.rename_num] at t
    have w : Fits Θ P 36 := by
      unfold P
      rw [numeralF]
      apply Fits.some (f x)
      rw [Line.rename_and,Line.rename_num]
      exact (Trail.done (t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)).and
        (Trail.done (h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl))
    have i := Force.addContext Θ P
    have a := run (Force.comp (Force.comp e u) i) y (AddSeed.extra P ny) (get List.mem_cons_self)
    exact Strong.pad (a.inlineProof (w ((literalSizeAll ..).trans (by omega)))) (by omega)

theorem Tree.withLiteral (A : Base Γ) (hj : j ≤ 31)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, Tree Δ t.slots (g ∘ f) t.reg (.lit j) z 0 →
      Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+2^225) := by
  refine Strong.pad (literalChoice (j:=j) (d:=d) A (by omega) ?_) (by omega)
  intro m Δ g e z nz h
  exact run e z (.lit (pad nz (by decide)) (by omega) (pad h (by decide)))

theorem Tree.withLit (A : Base Γ) (hj : j ≤ 4)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, Tree Δ t.slots (g ∘ f) t.reg (.lit j) z 0 →
      Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+2^225) :=
  Tree.withLiteral (t:=t) (f:=f) (j:=j) A (by omega) run

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end

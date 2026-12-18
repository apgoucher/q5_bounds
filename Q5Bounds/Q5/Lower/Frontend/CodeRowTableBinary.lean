import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinaryCode
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableRange

/-! # The binary connective clause of every comparison scan

Read the two rows at their actual addresses. Both pairs of formula
codes are built in one extension, so the two semantic premises and
the operation label are available there when writing the parent.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad get carry extra ap)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {a b x y z k i r w q : Fin n}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
  {ρ : Fin 17 → Fin n} {μ : Mode n}

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private theorem Live.emitBinary (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (b₀ : Tree Γ t.slots f t.reg (.var 17) b 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (y₀ : Tree Γ t.slots f t.reg (.var 19) y 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3)
    (hj : j ∈ [5,6,7,8]) (tag : Pf Γ (numeralF k j) 0)
    (left : Pf Γ (μ.cell ρ true z a x) 0)
    (right : Pf Γ (μ.cell ρ true z b y) 0) :
    Fits Γ (t.view f (Stage.Clause.hit 1 (Binary.expr 16 17) (Binary.expr 18 19)))
      (2^232+2^224+2^220+40000) := by
  intro size
  let Q := t.view f (Stage.Clause.hit 1 (Binary.expr 16 17) (Binary.expr 18 19))
  let N := Q.imp .bot
  let cost := 2^232+2^224+2^220
  have w := Force.addContext Γ N
  suffices bad : Pf (N::Γ) .bot (cost+33000) by
    apply bad.impI.classical.enlarge _ (by unfold cost; decide)
    change depth Q ≤ 2^245 at size
    simp only [price,Strong.K,N,depth]
    omega
  refine pad (Binary.build (t:=t) (d:=cost+26000) (run.base.map w)
    (k₀.map w) (a₀.map w) (b₀.map w) ?_) (by unfold cost; decide)
  intro m Δ g e r i c₁ t₁
  have step := Force.comp w e
  refine pad (Binary.build (t:=t) (d:=cost+18801) (run.base.map step)
    (k₀.map step) (x₀.map step) (y₀.map step) ?_) (by unfold cost; decide)
  intro u Θ h l p q c₂ t₂
  have both := Force.comp e l
  have ext := Force.comp w both
  have v := run.map ext
  have lv := carry ext left
  have rv := carry ext right
  rw [Mode.cellMap] at lv rv
  have ok := Binary.compare v hj (MP.Tag.mapLit ext tag) (c₁.map l) c₂ lv rv
  have out := v.hit (form:=true) (t₁.map l) t₂
    ⟨show 20 ≠ (11:Nat) by decide,show 16 ≠ (11:Nat) by decide,show 17 ≠ (11:Nat) by decide⟩
    ⟨show 20 ≠ (11:Nat) by decide,show 18 ≠ (11:Nat) by decide,show 19 ≠ (11:Nat) by decide⟩ ok
  have no := carry both (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
  unfold N Q at no
  rw [rename,rename,Stage.view,Line.rename_comp] at no
  have ans := out (by rw [Stage.view,depth_rename] at size ⊢; exact size)
  exact pad (ap no ans) (by unfold cost;decide)

theorem Live.binary (run : Live Γ t f ρ μ z)
    (a₀ : Tree Γ t.slots f t.reg (.var 16) a 3)
    (b₀ : Tree Γ t.slots f t.reg (.var 17) b 3)
    (x₀ : Tree Γ t.slots f t.reg (.var 18) x 3)
    (y₀ : Tree Γ t.slots f t.reg (.var 19) y 3)
    (k₀ : Tree Γ t.slots f t.reg (.var 20) k 3) :
    Fits Γ (t.view f Stage.Clause.binary) remainingPrice := by
  let target := Stage.Clause.hit 1 (Binary.expr 16 17) (Binary.expr 18 19)
  let cost := 2^232+2^224+2^220+40000
  refine (rangeOf (t:=t) (p:=Stage.Clause.form2 target) (d:=cost+12) run.base k₀
    4 9 (by decide) (by decide) ?_).pad (by unfold remainingPrice cost; decide)
  intro Δ i j jl jh tag
  have op : j ∈ [5,6,7,8] := by simp; omega
  have v := run.keep i
  refine (v.premise (p:=.imp (Stage.Clause.check 1 (.var 17) (.var 19)) target)
    (d:=cost+6) true (Input.reg v.pos (by decide)) (Input.reg (a₀.map i) (by decide))
    (Input.reg (x₀.map i) (by decide)) ?_).pad (by unfold cost; decide)
  intro Θ e left
  have vs := v.keep e
  have both := Force.comp i e
  refine (vs.premise (p:=target) (d:=cost) true (Input.reg vs.pos (by decide))
    (Input.reg (b₀.map both) (by decide)) (Input.reg (y₀.map both) (by decide)) ?_).pad
    (by unfold cost; decide)
  intro Ξ l right
  have ext := Force.comp both l
  have w := carry l left
  rw [renameId] at w
  exact (run.keep ext).emitBinary (a₀.map ext) (b₀.map ext) (x₀.map ext) (y₀.map ext)
    (k₀.map ext) op (MP.Tag.mapLit (Force.comp e l) tag) w right
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

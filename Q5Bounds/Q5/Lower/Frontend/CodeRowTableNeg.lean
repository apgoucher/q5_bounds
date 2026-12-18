import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstGates
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableCompose
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftProp

/-! # Writing negation in the comparison table -/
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
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

variable {μ : Mode n}

theorem promote {p : HF.Formula n} (a : AddSeed.Pf Γ p 0) : Pf Γ p 0 :=
  a.enlarge (by decide) le_rfl

theorem Exact.asNeg (h : Exact Γ t f (pair (.lit 4) (.var j)) a 3)
    (v : Tree Γ t.slots f t.reg (.var j) i 3) :
    ∃ r, Pf Γ (VonNeumannArithmetic.number r) 512 ∧ Pf Γ (numeralF r 4) 0 ∧ Pf Γ (pairF r i a) 0 := by
  cases h with
  | node n eq l r =>
    rw [r.regEq v] at eq
    have nr := l.number
    cases l with
    | lit _ _ lit => exact ⟨_,nr,promote lit,promote eq⟩

theorem Live.negStep (run : Live Γ t f ρ μ z)
    (l : Tree Γ t.slots f t.reg (.var 16) x 3)
    (r : Tree Γ t.slots f t.reg (.var 18) y 3)
    (u : Exact Γ t f (pair (.lit 4) (.var 16)) a 3)
    (v : Exact Γ t f (pair (.lit 4) (.var 18)) b 3)
    (prem : Pf Γ (μ.cell ρ true z x y) 0) :
    Pf Γ (μ.cell ρ true z a b) codePrice := by
  obtain ⟨_,ni,tag,eq⟩ := u.asNeg l
  obtain ⟨_,nj,tag',eq'⟩ := v.asNeg r
  have nx := (Exact.reg (t:=t) l).number
  have ny := (Exact.reg (t:=t) r).number
  cases μ with
  | subst N V =>
    exact pad (Row.Unary.Subst.stepNeg (N:=N) (V:=V) run.base run.ground
      u.number ni nx tag eq v.number nj ny tag' eq' prem) (by decide)
  | one head N =>
    exact pad (Row.Unary.Alignment.scannedNeg (head:=head) run.base run.ground
      u.number ni nx tag eq v.number nj ny tag' eq' prem) (by decide)
  | inst erase insert w s c =>
    obtain ⟨_,_,_,_,_,_,_,_,data⟩ := run.table
    have proof := Alignment.stepNeg run.base run.ground
      u.number ni nx tag eq v.number nj ny tag' eq' (Alignment.entryRow prem)
    exact pad (Alignment.Directory.noTag data (contextAt run.scope)
      (k:=4) (by decide) (by decide) tag eq proof) (by decide)

theorem Live.negation (run : Live Γ t f ρ μ z)
    (l : Tree Γ t.slots f t.reg (.var 16) x 3)
    (r : Tree Γ t.slots f t.reg (.var 18) y 3) :
    Fits Γ (t.view f Stage.Clause.negation) remainingPrice := by
  let target := Stage.Clause.hit 1 (pair (.lit 4) (.var 16)) (pair (.lit 4) (.var 18))
  refine (run.premise (p:=target) (d:=writePrice) true (Input.reg run.pos (by decide))
    (Input.reg l (by decide)) (Input.reg r (by decide)) ?_).pad (by decide)
  intro Θ w child
  refine (run.keep w).byCodes true (Generate.neg (t:=t) (l.map w))
    (Generate.neg (t:=t) (r.map w)) (by decide) (by decide)
    ⟨trivial,show 16 ≠ (11:Nat) by decide⟩ ⟨trivial,show 18 ≠ (11:Nat) by decide⟩ ?_
  intro _ _ _ i a b u v
  have p := carry i child
  rw [Mode.cellMap] at p
  exact ((run.keep w).map i).negStep ((l.map w).map i) ((r.map w).map i) u v p

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

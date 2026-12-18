import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstGates
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableNeg
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftApp

/-! # Application preserves both term comparisons -/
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
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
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
open Source.Forcing.Arithmetic.Test (tagged)

theorem Exact.asApp {Q : HF.Formula n}
    (h : Exact Γ t f (Stage.Clause.app (.var j)) a 3)
    (v : Tree Γ t.slots f t.reg (.var j) i 3)
    (body : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Alignment.Application Θ a i → Pf Θ Q d) : Pf Γ Q (d+100) := by
  have parent := h.number
  have arg := (Exact.reg (t:=t) v).number
  cases h with
  | node n eq l r =>
    have nr := r.number
    cases l with
    | lit _ _ lit =>
      have tag := Rejection.Gate.taggedAt (k:=2) (by decide) (promote lit) (promote eq)
      cases r with
      | node _ eq' left right =>
        rw [left.regEq v] at eq'
        cases right with
        | lit _ _ o =>
          rw [numeralF] at o
          refine pad ((body (Force.addContext Γ _)
            ⟨_,_,extra _ parent,extra _ arg,extra _ nr,get List.mem_cons_self,
              extra _ (promote o),extra _ (promote eq')⟩).inlineProof tag) (by omega)

theorem Live.appStep (run : Live Γ t f ρ μ z)
    (l : Alignment.Application Γ a x) (r : Alignment.Application Γ b y)
    (prem : Pf Γ (μ.cell ρ false z x y) 0) :
    Pf Γ (μ.cell ρ false z a b) (2^232+5000) := by
  have terms := Refl.terms run.scope
  cases μ with
  | subst N V =>
    exact pad (Row.Unary.Subst.stepApplication (N:=N) (V:=V) run.base run.ground
      terms l r prem) (by decide)
  | one head N =>
    exact pad (Row.Unary.Alignment.scannedApplication (head:=head) run.base run.ground
      terms l r prem) (by decide)
  | inst erase insert w s c =>
    have proof := Alignment.stepApplication run.base run.ground terms l r (Alignment.entryRow prem)
    exact pad (Alignment.entryTerm proof) (by decide)

theorem Live.application (run : Live Γ t f ρ μ z)
    (l : Tree Γ t.slots f t.reg (.var 16) x 3)
    (r : Tree Γ t.slots f t.reg (.var 18) y 3) :
    Fits Γ (t.view f Stage.Clause.application) remainingPrice := by
  let target := Stage.Clause.hit 0 (Stage.Clause.app (.var 16)) (Stage.Clause.app (.var 18))
  refine (run.premise (p:=target) (d:=writePrice) false (Input.reg run.pos (by decide))
    (Input.reg l (by decide)) (Input.reg r (by decide)) ?_).pad (by decide)
  intro Θ w child
  refine (run.keep w).byCodes false (Generate.app (t:=t) (l.map w))
    (Generate.app (t:=t) (r.map w)) (by decide) (by decide)
    ⟨trivial,show 16 ≠ (11:Nat) by decide,trivial⟩ ⟨trivial,show 18 ≠ (11:Nat) by decide,trivial⟩ ?_
  intro _ _ _ i a b u v
  have p := carry i child
  rw [Mode.cellMap] at p
  refine pad (u.asApp (d:=2^232+5000+100) ((l.map w).map i) ?_) (by decide)
  intro Ξ e left
  refine (v.map e).asApp (d:=2^232+5000) (((r.map w).map i).map e) ?_
  intro Ω s right
  have p' := carry (Force.comp e s) p
  change Pf Ω (rename id _) 0 at p'
  rw [renameId] at p'
  exact (((run.keep w).map i).keep (Force.comp e s)).appStep (left.map s) right p'

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

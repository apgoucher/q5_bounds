import Q5Bounds.Q5.Lower.Frontend.CodeRowTableAtom

/-! # Reading the two term entries before writing relation or equality -/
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

theorem Live.relation (run : Live Γ t f ρ μ z)
    (l : Tree Γ t.slots f t.reg (.var 16) x 3)
    (l' : Tree Γ t.slots f t.reg (.var 17) y 3)
    (r : Tree Γ t.slots f t.reg (.var 18) v 3)
    (r' : Tree Γ t.slots f t.reg (.var 19) w 3) :
    Fits Γ (t.view f Stage.Clause.relation) remainingPrice := by
  let target := Stage.Clause.hit 1 (Stage.Clause.rel (.var 16) (.var 17))
    (Stage.Clause.rel (.var 18) (.var 19))
  refine (run.premise (p:=.imp (Stage.Clause.check 0 (.var 17) (.var 19)) target)
    (d:=writePrice+6) false (Input.reg run.pos (by decide))
    (Input.reg l (by decide)) (Input.reg r (by decide)) ?_).pad (by decide)
  intro Θ e first
  have u := run.keep e
  refine (u.premise (p:=target) (d:=writePrice) false (Input.reg u.pos (by decide))
    (Input.reg (l'.map e) (by decide)) (Input.reg (r'.map e) (by decide)) ?_).pad (by decide)
  intro Ξ j second
  have c := Force.comp e j
  refine (u.keep j).byCodes true (Generate.rel (t:=t) (l.map c) (l'.map c))
    (Generate.rel (t:=t) (r.map c) (r'.map c)) (by decide) (by decide)
    ⟨trivial,show 16 ≠ (11:Nat) by decide,show 17 ≠ (11:Nat) by decide,trivial⟩
    ⟨trivial,show 18 ≠ (11:Nat) by decide,show 19 ≠ (11:Nat) by decide,trivial⟩ ?_
  intro _ _ _ i a b left right
  have p := carry (Force.comp j i) first
  have q := carry i second
  rw [Mode.cellMap] at p q
  exact ((u.keep j).map i).atomStep (.inl rfl)
    (left.asRelation ((l.map c).map i) ((l'.map c).map i))
    (right.asRelation ((r.map c).map i) ((r'.map c).map i)) p q

theorem Live.equality (run : Live Γ t f ρ μ z)
    (l : Tree Γ t.slots f t.reg (.var 16) x 3)
    (l' : Tree Γ t.slots f t.reg (.var 17) y 3)
    (r : Tree Γ t.slots f t.reg (.var 18) v 3)
    (r' : Tree Γ t.slots f t.reg (.var 19) w 3) :
    Fits Γ (t.view f Stage.Clause.equality) remainingPrice := by
  let target := Stage.Clause.hit 1 (Stage.Clause.eq (.var 16) (.var 17))
    (Stage.Clause.eq (.var 18) (.var 19))
  refine (run.premise (p:=.imp (Stage.Clause.check 0 (.var 17) (.var 19)) target)
    (d:=writePrice+6) false (Input.reg run.pos (by decide))
    (Input.reg l (by decide)) (Input.reg r (by decide)) ?_).pad (by decide)
  intro Θ e first
  have u := run.keep e
  refine (u.premise (p:=target) (d:=writePrice) false (Input.reg u.pos (by decide))
    (Input.reg (l'.map e) (by decide)) (Input.reg (r'.map e) (by decide)) ?_).pad (by decide)
  intro Ξ j second
  have c := Force.comp e j
  refine (u.keep j).byCodes true (Generate.eq (t:=t) (l.map c) (l'.map c))
    (Generate.eq (t:=t) (r.map c) (r'.map c)) (by decide) (by decide)
    ⟨trivial,show 16 ≠ (11:Nat) by decide,show 17 ≠ (11:Nat) by decide⟩
    ⟨trivial,show 18 ≠ (11:Nat) by decide,show 19 ≠ (11:Nat) by decide⟩ ?_
  intro _ _ _ i a b left right
  have p := carry (Force.comp j i) first
  have q := carry i second
  rw [Mode.cellMap] at p q
  exact ((u.keep j).map i).atomStep (.inr rfl)
    (left.asEquality ((l.map c).map i) ((l'.map c).map i))
    (right.asEquality ((r.map c).map i) ((r'.map c).map i)) p q

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

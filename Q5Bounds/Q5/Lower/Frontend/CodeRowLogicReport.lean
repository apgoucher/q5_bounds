import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStage
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTreeCheck

/-! # The witnesses in a failed logical-axiom test

Replay the positive header and payload comparisons in the finite search.
These use the same bound as the path. Negating the remaining check is
therefore enough to report a failure at the current proof line.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (badLogic Pattern annotationCheck)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad)
open Trail (Fits Stage)
open Trail.Loaded (loaded)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {L Z l D M c : Fin n} {j : Nat}

open Calc (Tree)

def low : P := .lt (.var 7) (.lit 27)
def header : P := .eq (.var 6) (.bin .pair (.var 9) (.var 10))
def copy : P := .ex 15 (.eq (.var 15) (.var 8))
def checks : P := .both (Pattern.select Pattern.logical 27) annotationCheck
def rest : P := .both header (.both copy (.neg checks))

theorem failureShape : badLogic = P.both low (.ex 9 (.ex 10 rest)) := rfl

private theorem replayHeader (A : Base Γ) (nh : AddSeed.Pf Γ (number (f 6)) 0)
    (a : Parts Γ c (f 10) (f 6)) :
    Fits Γ (stage.view (slots f L Z l D M c) header) (2^230) := by
  have t : Tree Γ stage.slots (slots f L Z l D M c) stage.reg
      (.bin .pair (.var 9) (.var 10)) (f 6) 1 :=
    .node (AddSeed.pad nh (by decide)) a.eq
      (.reg (read9 ..) (AddSeed.pad a.left (by decide)))
      (.reg (read10 ..) (AddSeed.pad a.right (by decide)))
  exact Tree.checkVar (t:=stage) (j:=6) A
    ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ (AddSeed.pad nh (by decide)) t (by decide)

private theorem replayCopy (A : Base Γ) (nv : AddSeed.Pf Γ (number (f 4)) 0)
    (b : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4)) :
    Fits Γ (stage.view (slots f L Z l D M c) copy) (2^230+60) := by
  let σ := slots f L Z l D M c
  let τ := stage.push 15
  let ρ : Fin 13 → Fin n := Fin.cases (f 4) σ
  have s := Trail.Small.mkFrom A.facts (AddSeed.pad nv (by decide))
    (AddSeed.pad b.nl (by decide)) (AddSeed.pad b.payload (by decide))
  have t : Tree Γ τ.slots ρ τ.reg (.var 8) (f 4) 0 :=
    .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ (AddSeed.pad nv (by decide))
  have r := Tree.checkVar (t:=τ) (j:=15) A ⟨.here,rfl,rfl⟩
    (AddSeed.pad nv (by decide)) t (by decide)
  exact Stage.pick (j:=15) (p:=.eq (.var 15) (.var 8)) (limit ..) s r

private theorem reportTemplate (C : P) (A : Base Γ)
    (b : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (r : LineData Γ (f 12) (f 16) (f 7) (f 11) (f 6) (f 5) (f 4))
    (a : Parts Γ c (f 10) (f 6))
    (small : Fits Γ (bad low L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^232))
    (no : Fits Γ ((stage.view (slots f L Z l D M c) C).imp .bot) (2^237+64)) :
    Fits Γ (bad (.both low (.ex 9 (.ex 10 (.both header (.both copy (.neg C))))))
      L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^238) := by
  let tail : P := .both header (.both copy (.neg C))
  let τ := slots f L Z l D M c
  let σ := pack (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)
  have lim : loaded.Limit σ L :=
    ((((Trail.onPath L Z (f 12) l D M).push (f 11) 5).push (f 6) 6).push (f 5) 7).push (f 4) 8
  have sizes := a.below A b.nl (AddSeed.pad r.head (by decide)) b.head
  have left := smallOf A b.nl a.left sizes.1 (by decide)
  have right := smallOf A b.nl a.right sizes.2 (by decide)
  have equality : Fits Γ (stage.view τ header) (2^230) := replayHeader A r.head a
  have copied : Fits Γ (stage.view τ copy) (2^230+60) := replayCopy A r.payload b
  have denied : Fits Γ (stage.view τ (.neg C)) (2^237+64) := no
  have test := Stage.both equality (Stage.both copied denied)
  have u := Stage.pick (j:=10) (p:=tail) (lim.push c 9) right test
  have v := Stage.pick (j:=9) (p:=.ex 10 tail) lim left u
  have bounded : Fits Γ (loaded.view σ low) (2^232) := small
  exact (Stage.both bounded v).pad (by decide)

private theorem finishReport {p : P}
    (w : Fits Γ (bad p L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^238))
    (s : Trail.Local p) :
    Pf Γ (bad p L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^238) := by
  let σ := pack (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)
  apply w
  have ready : Trail.Prepared loaded :=
    (((((((Trail.Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  unfold Trail.Local at s
  exact (ready.bound σ p).trans (by omega)

theorem report (A : Base Γ)
    (b : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (r : LineData Γ (f 12) (f 16) (f 7) (f 11) (f 6) (f 5) (f 4))
    (a : Parts Γ c (f 10) (f 6))
    (small : Fits Γ (bad low L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^232))
    (no : Fits Γ ((stage.view (slots f L Z l D M c) checks).imp .bot) (2^237+64)) :
    Pf Γ (bad badLogic L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^238) :=
  finishReport (p:=badLogic) (f:=f)
    (reportTemplate checks (f:=f) A b r a small no) Trail.logicLocal

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end

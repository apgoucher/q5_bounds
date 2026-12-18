import Q5Bounds.Q5.Lower.Frontend.CodeInitialFour
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapPack
import Q5Bounds.Q5.Lower.Frontend.CodeComposeLogic

/-! # Two consequences of a strict critical edge

The empty set represents the result of the constantly false operation
on itself. Moving that result along four copies of the same edge rules
out emptiness of the critical point. For the limit property, the critical
point itself witnesses the existential at the image. Reflect the whole
existential using the fixed lower endpoint and the critical edge.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit
open Force (Pf get ap pad carry)
open Measure.Pinned (registered binary)
open Q5Bounds.DoughertyJech.Embeddings.Relations (resultF)
open Order.Compose (Hit done)
variable {n : Nat} {Γ : List (HF.Formula n)} {E κ l : Fin n}

private theorem falseResult (deny : Pf Γ ((ex (.mem 0 κ.succ)).imp .bot) 0) :
    Pf Γ (resultF .bot κ κ κ κ) 1200 := by
  let M := HF.Formula.mem 0 κ.succ
  let B := andF M .bot
  let Δ := Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ (M :: Δ) := fun _ h => .tail _ (List.mem_map_of_mem h)
  have no : Pf (M :: Δ) ((ex (.mem 0 κ.succ.succ)).imp .bot) 0 := carry j deny
  have low : Pf (M :: Δ) M 0 := get List.mem_cons_self
  have h : Pf (M :: Δ) (ex (.mem 0 κ.succ.succ)) 12 :=
    Deriv.exI 0 low (of_decide_eq_true rfl)
  have f := ((done low).leftRight (done (ap no h))).imp
  have rev : Pf (B :: Δ) B 0 := get List.mem_cons_self
  have r := (done (rev.left (of_decide_eq_true rfl))).imp
  exact pad ((f.leftRight r).all (of_decide_eq_true rfl)) (by decide)

theorem nonempty (kl : Pf Γ (entry E κ l) 1200) (crit : Pf Γ (.mem κ l) 3100)
    (law : Pf Γ (registered E (.move (resultF .bot 0 1 2 3 : HF.Formula 4))) 0) :
    Pf Γ (ex (.mem 0 κ.succ)) (2^238) := by
  let P := HF.Formula.imp (ex (.mem 0 κ.succ)) .bot
  have h : Pf (P :: Γ) (resultF .bot κ κ κ κ) 1200 :=
    falseResult (κ:=κ) (get List.mem_cons_self)
  have e := Order.extra P kl
  have r := moveResult .bot (Order.extra P law) e e e e (by decide) h
  have u : Hit (P :: Γ) (resultF .bot l l l l) 1322 := ⟨r,of_decide_eq_true rfl⟩
  have bad := ((u.atSlot κ).left.ap (Order.extra P crit)).right.pf
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem limit (kl : Pf Γ (entry E κ l) 1200) (crit : Pf Γ (.mem κ l) 3100)
    (law : Pf Γ (registered E (.move GraphKit.between)) 0)
    (fixed : Pf Γ (fixedOn E κ) 1000) :
    Pf Γ (.all (.imp (.mem 0 κ.succ) (binary GraphKit.between 0 κ.succ))) (2^238) := by
  let M := HF.Formula.mem 0 κ.succ
  let Δ := M :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have low : Pf Δ M 0 := get List.mem_cons_self
  have fix : Hit Δ (fixedOn E.succ κ.succ) 1000 := ⟨carry j fixed,of_decide_eq_true rfl⟩
  have arrow : Pf Δ (entry E.succ 0 0) 1200 := pad ((fix.atSlot 0).ap low).pf (by decide)
  have z : Pf Δ (entry E.succ κ.succ l.succ) 1200 := carry j kl
  have mv := applyTwo (by decide) (renLaw _ j law) arrow z
  have rev := mv.right (of_decide_eq_true rfl)
  have high : Pf Δ (.mem κ.succ l.succ) 3100 := carry j crit
  have w : Pf Δ (binary GraphKit.between 0 l.succ) 3136 :=
    Deriv.exI κ.succ (low.andI high (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact pad ((done (ap rev w)).imp.all (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end

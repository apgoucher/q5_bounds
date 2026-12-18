import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortSelect

/-! # Decoding a ground decision at the actual condition

The pair exposing entry R x y need not have been made by insertion.
Injectivity identifies both coordinates, so activation and the forced
entry are recovered at y itself. -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Origin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Order.Compose (Hit Goal done iffF)
open GroundRules (Ready Rule)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {W : Site n} {f : Fin n → Fin m} {rules : List Rule}
  {v z y j b x r c u I J F R B Y S : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Greatest.Permutation (pairInj changeTwo openAt openPair)

private theorem change (E : Order.EqEnv Γ) (pr : Pf Γ (op u v r) 24)
    (other : Pf Γ (op x y r) 24) (h : Pf Γ (decision W Y S u v) 24) :
    Pf Γ (decision W Y S x y) 13000 := by
  obtain ⟨first,last⟩ := pairInj E pr other
  let σ : Fin 4 → Fin n := Fin.cases W.carrier (three W.order Y S)
  let P := decision (n:=6) ⟨2,3,2⟩ 4 5 0 1
  have hit : Pf Γ (rename (Fin.cases u (Fin.cases v σ)) P) 24 := by
    unfold P
    rw [decisionMap]
    exact h
  have a := changeTwo E P ((decisionSize ..).trans (by decide)) σ first last hit
  unfold P at a
  rw [decisionMap] at a
  exact pad a (by decide)

private theorem readDecision (t : Table Γ W Y S I F B R) (E : Order.EqEnv Γ)
    (hi : Pf Γ (entry R x y) d) : Pf Γ (decision W Y S x y) (max d 13000+300) := by
  let A := andF (op x.succ y.succ 0) (.mem 0 R.succ)
  refine pad (openAt (Q:=decision W Y S x y) (A:=A) (e:=13100)
    hi (of_decide_eq_true rfl) ((decisionSize ..).trans (by decide)) ?_) (by omega)
  intro Δ k obs
  rw [decisionMap]
  have pair := Hit.mk obs (of_decide_eq_true rfl)
  unfold A at pair
  have val := (((t.map k).row 0).left.ap pair.right.pf).right
  have sz := val.size
  unfold selects at val sz
  rw [depth_ex,depth_ex] at sz
  refine pad (openPair (e:=13000) val.pf (by omega)
    ((decisionSize ..).trans (by decide)) ?_) (by omega)
  intro Ξ i cell
  rw [decisionMap]
  have row := Hit.mk cell (by omega)
  have p : Pf Ξ (op x.succ.succ.succ y.succ.succ.succ 2) 24 := carry i pair.left.pf
  exact change (E.map (comp k i)) row.left.pf p row.right.pf

theorem Table.read (t : Table Γ W Y S I F B R) (E : Order.EqEnv Γ)
    (hi : Pf Γ (entry R x y) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j b, Pf Δ (checkAt j (f x)) 512 → Pf Δ (Atoms.EqLogic.active (W.map f) (f y) b (f Y)) 512 →
        Pf Δ (Link (W.map f) (f y) (f S) j b) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d 13000) e + 400) := by
  have resp := readDecision t E hi
  unfold decision at resp
  refine pad (openPair (Q:=.bot) (e:=e) resp ((fieldsSize ..).trans (by decide))
    (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i h
  have u := Hit.mk h ((fieldsSize ..).trans (by decide))
  unfold fields at u
  exact go i 1 0 (pad u.left.pf (by decide)) (pad u.right.left.pf (by decide))
    (pad u.right.right.pf (by decide))

end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Origin
end

import Q5Bounds.Q5.Lower.Frontend.ForcingJointSetup

/-! # Reading a comparison at the earlier order without a terminal frame -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad comp)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF)
open Q5Bounds.Theory (ordinalFormula)
open Force (N carry)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
open Prepared Prepared.Bearing
open GraphKit.Orders (edgeF relationF dep_edge dep_relation dep_set)
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {a b c d R s z : Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
open private Order.readBody Order.elimR from Q5Bounds.Q5.Lower.Frontend.CodeSetOrder

theorem inputAt (i : Force.extend α (head Ω) Γ) :
    Order.Inputs (setupTheory (insert Ω)) Γ (α 18) := by
  let B := setupTheory (insert Ω)
  have j₁ : Force.extend (shiftSlots 1 5) B (localAt B HeadSite.R) :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem (.tail _ h)))
  have j₂ : Force.extend (shiftSlots 6 8) (localAt B HeadSite.R) (HeadSite.diagram B) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have j₃ : Force.extend (shiftSlots 14 5) (HeadSite.diagram B) (HeadSite.expanded B) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have j := comp j₁ (comp j₂ (comp j₃ i))
  intro u h
  have eq : ((α ∘ shiftSlots 14 5) ∘ shiftSlots 6 8) ∘ shiftSlots 1 5 =
      (fun _ : Fin 1 => α 18) := funext (Fin.cases rfl fun k => k.elim0)
  have t := j u h
  rw [eq] at t
  exact t

theorem earlySteps (Ω : List (HF.Formula 1)) : Order.Steps (setupTheory (insert Ω)) :=
  Order.fromOrdinary (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (setupOrder (insert Ω))

private theorem readEntry (h : Order.Rules Ω) (i : Order.Inputs Ω Γ z)
    (v : Pf Γ (Order.describes edgeF R s) 0) (j : Pf Γ (entry R d c) 0) :
    Pf Γ (relationF s d c) (2^230+147) := by
  let P := andF (VonNeumannArithmetic.ordered d.succ c.succ 0) (.mem 0 R.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  have t := carry (added P Γ) v
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at t
  have tab : Pf Δ (Order.describes edgeF R.succ s.succ) 128 := pad t (by decide)
  have u := (Order.spec tab 0 dep_edge).1
  rw [renameEdge] at u
  have g : Pf Δ P 0 := get List.mem_cons_self
  have f := g.left (of_decide_eq_true rfl)
  have e := ap u (g.right (of_decide_eq_true rfl))
  exact Order.elimR (p:=P) j (Order.readBody h (i.next P) f e) (of_decide_eq_true rfl)

theorem readEarly (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (Force.T+48))
    (dc : Pf Γ (entry R d c) Force.T) :
    Pf Γ (relationF (α 9) d c) (Force.T+49) := by
  let P := Order.describes edgeF R (α 9)
  let Q := entry R d c
  have l := ((inputAt i).push P).push Q
  have h := (earlySteps Ω).rules (orderInputs (insert Ω)).equality
  have r := readEntry (s:=α 9) (R:=R) (d:=d) (c:=c) h l
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply (desc.cut ((Order.extra P dc).cut r)).enlarge _ (by decide)
  have p : depth P ≤ 430 := (depth_rename ..).le.trans (dep_set _ dep_edge)
  have q : depth Q ≤ 40 := of_decide_eq_true rfl
  have k := dep_relation (α 9) d c
  simp only [P,Q,price,depth,K] at p q ⊢
  omega

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end

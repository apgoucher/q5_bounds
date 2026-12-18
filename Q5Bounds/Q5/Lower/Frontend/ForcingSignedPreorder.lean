import Q5Bounds.Q5.Lower.Frontend.ForcingSignedOrder

/-! # The earlier order is a preorder at the slots of the head -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T)
open SetArithmetic (rename two three)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (edgeF relationF dep_edge dep_relation dep_set carrierF regularF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {R : Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

open Prepared Prepared.Bearing
open Measure.Pinned (sourceSite)
open private readEntry from Q5Bounds.Q5.Lower.Frontend.ForcingJointEarly

private theorem chainAt {s u q p v : Fin n} (l : Steps Ω) (a : Order.Inputs Ω Γ v)
    (reg : Pf Γ (regularF s) 4483) (r : Pf Γ (relationF s u q) (2^230+147))
    (b : Pf Γ (relationF s q q) 155) (c : Pf Γ (relationF s q p) (2^230+147)) :
    Pf Γ (relationF s u p) (2^232) := by
  let A := relationF s u q
  let B := relationF s q q
  let C := relationF s q p
  have z := l.chain (x:=u) (y:=q) (z:=p) (((a.push A).push B).push C)
    (extra C (extra B (extra A reg)))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact pad (((z.inlineProof (extra B (extra A c))).inlineProof (extra A b)).inlineProof r)
    (by decide)

private theorem orderAtHead (i : Force.extend α (head Ω) Γ)
    (car : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) 0) (S : Fin n) :
    Force.OrderAt Γ (sourceSite α R S) := by
  have pair : Order.pairLaw n ∈ Γ := ((headClosed _).map i) _ (inputPairing _)
  constructor
  · intro p
    let P := HF.Formula.mem p (α 3)
    have d := diagonalAt (p:=p) (extra P car) (get List.mem_cons_self)
    exact (writeAt (extra P desc) (.tail _ pair) d d).impI.enlarge
      (of_decide_eq_true rfl) (by decide)
  · intro p q u
    let Ξ := entry R q p :: entry R u q :: .mem u (α 3) :: .mem q (α 3) :: .mem p (α 3) :: Γ
    have j : Force.extend id Γ Ξ :=
      Atoms.EqLogic.keep (fun _ k => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ k)))))
    have keep : ∀ X ∈ Γ, X ∈ Ξ := fun _ k => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ k))))
    have k := Force.comp i j
    have h := (earlySteps Ω).rules (orderInputs (insert Ω)).equality
    have w := inputAt k
    have y := desc.weaken keep
    have d := car.weaken keep
    have uq := readEntry (d:=u) (c:=q) h w y (get (.tail _ List.mem_cons_self))
    have qp := readEntry (d:=q) (c:=p) h w y (get List.mem_cons_self)
    have qq := diagonalAt (p:=q) d (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    have pp := diagonalAt (p:=p) d (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    have reg := carry k (heights Ω).1
    rw [renReg] at reg
    have up := chainAt (earlySteps Ω) w (pad reg (by decide)) uq qq qp
    have z := writeAt y (keep _ pair) up (pad pp (by decide))
    apply z.impI.impI.impI.impI.impI.enlarge _ (by decide)
    have e (x y : Fin n) : depth (entry R x y) = 24 := rfl
    simp only [price,K,depth,e]
    decide

/-- No terminal-stage premise is used at the early height. -/
theorem earlyPreorder (i : Force.extend α (head Ω) Γ)
    (car : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) 0) (S : Fin n) :
    Force.Preorder Γ (sourceSite α R S) := by
  refine ⟨orderAtHead i car desc S, ?_⟩
  intro m Δ f j
  have u := carry j car
  have v := carry j desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at u v
  exact orderAtHead (R:=f R) (Force.comp i j) u v (f S)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals

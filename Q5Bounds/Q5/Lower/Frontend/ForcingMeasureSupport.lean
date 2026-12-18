import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupportGraph
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRank

/-! # The rank conclusion from the slice equation and closed equality laws

No graph support hypothesis occurs in the reduced slice.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (mapOn)
open GraphKit (depth)
open SetArithmetic (rename)
open CodeInduction
variable {n : Nat} {Γ : List (HF.Formula n)} {k M D J s : Fin n}

def test (k M D J s : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ) (.all (.imp (mapOn 0 1 M.succ.succ)
    (ex (traced 0 D.succ.succ.succ 2 1 J.succ.succ.succ s.succ.succ.succ)))))

theorem Env.restore (h : Env Γ) (x : Pr Γ (test k M D J s) 0) :
    Pr Γ (intersection k M D J s) 751 := by
  let Δ := HF.Formula.mem 0 k.succ :: Γ.map (rename Fin.succ)
  have a : Pr Δ (.mem 0 k.succ) 0 := take List.mem_cons_self
  have f := x.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have y := ap (f.weaken (fun _ j => .tail _ j)) a
  let Θ := mapOn 0 1 M.succ.succ :: Δ.map (rename Fin.succ)
  have b : Pr Θ (mapOn 0 1 M.succ.succ) 0 := take List.mem_cons_self
  have t := y.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have u := ap (t.weaken (fun _ j => .tail _ j)) b
  have h' : Env Θ := (h.next (.mem 0 k.succ)).next (mapOn 0 1 M.succ.succ)
  have out := (h'.indices b).andI u (by intersection_bound)
  exact out.impI.allI.impI.allI.enlarge (by intersection_bound) le_rfl

def equality : List (HF.Formula 7) :=
  [Order.closed 7 Order.eqRefl, Order.closed 7 Order.eqSymm,
   Order.closed 7 Order.eqTrans, Order.closed 7 Order.eqMem]

def rest : List (HF.Formula 7) := (cardInputs ++ cutInputs) ++ laws 3 4 5 6 2
def reduced := equality ++ (normalTests ++ (test 1 3 4 5 6 :: rest))

theorem eqAtReduced : Env reduced :=
  ⟨List.mem_cons_self,.tail _ List.mem_cons_self,.tail _ (.tail _ List.mem_cons_self),
    .tail _ (.tail _ (.tail _ List.mem_cons_self))⟩

theorem reducedDepth : ∀ v ∈ reduced, depth v ≤ 512 := by
  intro v i
  rcases List.mem_append.mp i with e | e
  · have t : ∀ x ∈ equality, depth x ≤ 512 := by
      simp only [equality,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
        implies_true,and_true]
      decide +kernel
    exact t v e
  rcases List.mem_append.mp e with j | j
  · exact rankInputsDepth v (List.mem_append_left _ j)
  rcases List.mem_cons.mp j with rfl | b
  · unfold test
    intersection_bound
  exact rankInputsDepth v (List.mem_append_right _ (.tail _ b))

theorem reducedAssembly : Pr reduced (conclusion 0) 1031 := by
  have h := eqAtReduced.restore (k:=1) (M:=3) (D:=4) (J:=5) (s:=6)
    (take (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)))
  have i : ∀ v ∈ rankInputs, v ∈ intersection 1 3 4 5 6 :: reduced := by
    intro v hv
    rcases List.mem_append.mp hv with e | e
    · exact .tail _ (List.mem_append_right _ (List.mem_append_left _ e))
    rcases List.mem_cons.mp e with rfl | t
    · exact List.mem_cons_self
    exact .tail _ (List.mem_append_right _ (List.mem_append_right _ (.tail _ t)))
  exact (h.cut (rankAssembly.weaken i)).enlarge (by decide +kernel) le_rfl

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end

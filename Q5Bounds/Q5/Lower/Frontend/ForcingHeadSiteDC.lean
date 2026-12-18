import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSite

/-! # Reading the order and dependent choice at the intermediate head

The new slots 0 and 1 hold the carrier and relation. The original
head index is now at 9. Its checked coordinate need only be named
when specializing the dependent choice law. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private triplet room from Q5Bounds.Q5.Lower.Frontend.ForcingBearingRead

variable {Ω : List (HF.Formula 1)} {n d e : Nat}
    {Γ : List (HF.Formula n)} {a r u σ : Fin n}

/-- Slots are carrier, order and head. -/
def orderBody : HF.Formula 3 :=
  andF (rename (two 0 2) (Orders.setF Orders.carrierF))
    (andF (rename (two 1 2) (Orders.setF Orders.edgeF)) dcOrder)

def atOrder : HF.Formula 21 := rename (three 0 1 9) orderBody

def opened (Ω : List (HF.Formula 1)) :=
  atOrder :: (expanded Ω).map (rename (shiftSlots 19 2))

private theorem bounds : depth orderBody ≤ 550 ∧ depth dcOrder ≤ 550 := by
  have h := Critical.goodHeadDepth
  change depth (andF Orders.limitStage (ex (ex orderBody))) ≤ 550 at h
  rw [depth_and,depth_ex,depth_ex] at h
  have x : depth orderBody ≤ 550 := by omega
  refine ⟨x,?_⟩
  rw [orderBody,depth_and,depth_and] at x
  omega

theorem headOrder (Ω : List (HF.Formula 1)) :
    Pf (expanded Ω) (telescope 19 2 atOrder) 168 := by
  let f := fun _ : Fin 1 => (7 : Fin 19)
  have h := (facts Ω).middleHead
  have sm := (depth_rename f goodHead).le.trans Critical.goodHeadDepth
  change Pf (expanded Ω) (rename f (andF Orders.limitStage (ex (ex orderBody)))) 144 at h
  change depth (rename f (andF Orders.limitStage (ex (ex orderBody)))) ≤ 550 at sm
  rw [Line.rename_and] at sm h
  have k := h.right ((Nat.le_add_right _ 64).trans (room sm (by decide)))
  rw [Line.rename_ex,Line.rename_ex] at k
  have eq : Fin.cases (0 : Fin 21) (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ f)) =
      three 0 1 9 := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun x => x.elim0))) i
  rw [eq] at k
  exact k

theorem orderFacts (Ω : List (HF.Formula 1)) :
    Pf (opened Ω) (rename (two 0 9) (Orders.setF Orders.carrierF)) T ∧
    Pf (opened Ω) (rename (two 1 9) (Orders.setF Orders.edgeF)) T ∧
    Pf (opened Ω) (rename (three 0 1 9) dcOrder) T := by
  have h : atOrder ∈ opened Ω := List.mem_cons_self
  have d : depth atOrder ≤ 710 :=
    (depth_rename _ _).le.trans (bounds.1.trans (by decide))
  simp only [atOrder,orderBody,Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at h d
  exact triplet d h

/-- The head assertion forces DC in the whole head order. Its check
name is existentially linked to the specified coordinate. -/
theorem atCoordinate (h : Pf Γ (rename (three a r u) dcOrder) d)
    (lt : Pf Γ (.mem σ u) e) (coord : Pf Γ (Orders.coordinateF σ) e) :
    Pf Γ (ex (andF (inputAt 0 σ.succ)
      (rename (three a.succ r.succ 0) allForceDC))) (max d e+4) := by
  have sm := (depth_rename (three a r u) dcOrder).le.trans bounds.2
  rw [dcOrder,rename] at h sm
  have k := (h.allE σ).enlarge
    (max_le le_rfl ((Nat.le_add_right _ 64).trans (room sm (by decide)))) le_rfl
  simp only [rename,Orders.coordinateF,Line.rename_ex,Line.rename_and,
    Line.rename_comp,SetArithmetic.three_map] at k
  exact pad (ap (ap k lt) coord) (by omega)

theorem orderExtension (Ω : List (HF.Formula 1)) :
    Force.extend (shiftSlots 19 2) (expanded Ω) (opened Ω) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

theorem useOrder {w : HF.Formula 19}
    (sm : price w + 64 ≤ K)
    (body : Pf (opened Ω) (rename (shiftSlots 19 2) w) d) :
    Pf (expanded Ω) w (max 168 (d+96)+3) := by
  have a : depth (telescope 19 2 atOrder) ≤ 556 := by
    rw [telescopeDepth,atOrder,depth_rename]
    exact Nat.add_le_add_right bounds.1 _
  exact openBlock (n:=19) (m:=2) (u:=atOrder) (v:=w)
    (headOrder Ω) body (room a (by decide)) sm

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end

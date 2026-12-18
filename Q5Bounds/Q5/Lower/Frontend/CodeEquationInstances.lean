import Q5Bounds.Q5.Lower.Frontend.CodeEquationChoice
import Q5Bounds.Q5.Lower.Frontend.CodeSetTheory

/-! # Three closed Collection instances in the original verifier background -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Ω : List (HF.Formula 1)} {D : Fin n}

/-- Slots A,u,s,P,R. The argument set A is specialised to D. -/
def atV : HF.Formula 5 := collectV ⟨3,4,4⟩ 0 2 1

/-- Slots A,s,D,P,R. A remains independent of D in the closed sentence. -/
def atU : HF.Formula 5 :=
  (allIn 0 (rows ⟨4,5,5⟩ 3 2 0)).imp
    (ex (forEach 1 0 (row ⟨6,7,7⟩ 5 4 1 0)))

/-- Slots A,D,P,R. The outermost argument set A is specialised to P. -/
def atS : HF.Formula 4 :=
  (allIn 0 (blocks ⟨3,4,4⟩ 2 0)).imp
    (ex (forEach 1 0 (block ⟨5,6,6⟩ 4 1 0)))

def closeFive (p : HF.Formula 5) : HF.Formula 0 := .all (.all (.all (.all (.all p))))
def closeFour (p : HF.Formula 4) : HF.Formula 0 := .all (.all (.all (.all p)))

structure Instances (Ω : List (HF.Formula 1)) : Prop where
  inner : closedAtInput (closeFive atV) ∈ Ω
  middle : closedAtInput (closeFive atU) ∈ Ω
  outer : closedAtInput (closeFour atS) ∈ Ω

def Closed (Γ : List (HF.Formula n)) (Ω : List (HF.Formula 1)) : Prop :=
  ∀ p, closedAtInput p ∈ Ω → rename (Fin.elim0 : Fin 0 → Fin n) p ∈ Γ

theorem Closed.map (h : Closed Γ Ω) (i : Force.extend f Γ Δ) : Closed Δ Ω := by
  intro p hp
  have a := i _ (h p hp)
  rw [Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext (fun i => i.elim0)] at a
  exact a

theorem atBase (Ω : List (HF.Formula 1)) : Closed (context Ω) Ω := by
  intro p hp
  have a : last (closedAtInput p) ∈ raised Ω := List.mem_map_of_mem hp
  have b : rename old (last (closedAtInput p)) ∈ context Ω :=
    List.mem_map_of_mem (List.mem_cons_of_mem Prepare.site a)
  rw [last,closedAtInput,Line.rename_comp,Line.rename_comp] at b
  exact (congrArg (fun σ : Fin 0 → Fin 16 => rename σ p ∈ context Ω) (funext (fun i => i.elim0))).mp b

private theorem slot {σ : Fin m → Fin n} {p : HF.Formula (m+1)} {k : Nat}
    (a : Deriv Γ (rename σ (.all p)) k d) (i : Fin n) :
    Deriv Γ (rename (Fin.cases i σ) p) (max k (price (.all p))) (d+2) :=
  (a.enlarge (le_max_left ..) le_rfl).specialise i (le_max_right ..)

theorem fiveAt {p : HF.Formula 5} (h : Closed Γ Ω) (a : closedAtInput (closeFive p) ∈ Ω)
    (b : depth p ≤ 110) (v u s P R : Fin n) :
    Pf Γ (rename (Fin.cases v (Fin.cases u (Fin.cases s
      (Fin.cases P (Fin.cases R Fin.elim0))))) p) 10 := by
  have k := Deriv.hyp (h _ a)
  apply (slot (slot (slot (slot (slot k R) P) s) u) v).enlarge _ le_rfl
  simp only [price,depth,K]; omega

theorem fourAt {p : HF.Formula 4} (h : Closed Γ Ω) (a : closedAtInput (closeFour p) ∈ Ω)
    (b : depth p ≤ 110) (v u P R : Fin n) :
    Pf Γ (rename (Fin.cases v (Fin.cases u (Fin.cases P (Fin.cases R Fin.elim0)))) p) 10 := by
  have k := Deriv.hyp (h _ a)
  apply (slot (slot (slot (slot k R) P) u) v).enlarge _ (by decide)
  simp only [price,depth,K]; omega

theorem Closed.freshAt (h : Closed Γ Ω) : Closed (fresh Γ) Ω :=
  h.map (f:=Fin.succ) fun _ hi => List.mem_map_of_mem hi

set_option maxHeartbeats 560000 in
private theorem giveV (h : Closed Γ Ω) (a : Instances Ω) (w : Site n) (D : Fin n) :
    Pf (fresh (fresh Γ)) (collectV (w.map (Fin.succ ∘ Fin.succ)) D.succ.succ 1 0) 10 :=
  fiveAt h.freshAt.freshAt a.inner (by decide +kernel) D.succ.succ 0 1
    w.carrier.succ.succ w.order.succ.succ

set_option maxHeartbeats 560000 in
private theorem giveU (h : Closed Γ Ω) (a : Instances Ω) (w : Site n) (D : Fin n) :
    Pf (fresh Γ) (collectU (w.map Fin.succ) D.succ 0) 10 :=
  fiveAt h.freshAt a.middle (by decide +kernel) D.succ 0 D.succ
    w.carrier.succ w.order.succ

set_option maxHeartbeats 560000 in
private theorem giveS (h : Closed Γ Ω) (a : Instances Ω) (w : Site n) (D : Fin n) :
    Pf Γ (collectS w D) 10 :=
  fourAt h a.outer (by decide +kernel) w.carrier D w.carrier w.order

theorem instances (h : Closed Γ Ω) (a : Instances Ω) (w : Site n) (D : Fin n) :
    Collection Γ w D :=
  ⟨giveV h a w D,giveU h a w D,giveS h a w D⟩

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end

import Q5Bounds.Q5.Lower.Frontend.CodeRowInputPacket
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpair

/-! # The progress row uses the same unpairing successor as the parser

The background need only contain the set laws and the Separation instance
for representability. The book supplies an inductive set. Discharge that
temporary assumption at height 288 when importing the arithmetic proof
into the opened row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair Line.rename_comp
  Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Children (D cap)
open Quantified (ax ap push)
open Recognize (triple safe carry)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {x y z w : Fin n} {p : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open DecoderArithmetic (Closed unpair)
open DecoderArithmetic.Unpair (separation nextF byInduction firstFromSets)
open Recognize (fields packet whereAt)
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Line.omegaF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private closedPart omegaPart from Q5Bounds.Q5.Lower.Frontend.CodeRowInputBook
open AddAdvance (induct)

private theorem seedAt {u : Fin n} (a : D Γ (rename (fun _ => u) Line.omegaF) 240) :
    D Γ (Order.closed n NumberSetup.seed) 288 := by
  let M := andF (.mem (0 : Fin (n+1)) u.succ) (andF (induct 0) (domain 0))
  let Δ := M :: Γ.map (rename Fin.succ)
  have h : D Γ (ex M) 240 := by
    rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at a
    exact a
  have y : depth M ≤ 110 := of_decide_eq_true rfl
  have low : price M ≤ cap := by unfold price cap; omega
  have v : D Δ M 0 := ax List.mem_cons_self
  have s : D Δ (induct 0) 48 := (v.right low).left (of_decide_eq_true rfl)
  have t : D Δ (rename Fin.succ (ex (induct 0))) 60 :=
    s.exFresh (of_decide_eq_true rfl)
  have l : D Γ (ex (induct 0)) 288 :=
    h.exE t (by rw [price,depth_ex]; unfold cap; omega) (of_decide_eq_true rfl)
  exact l

theorem seedFromBook {f : Fin 5 → Fin n} (h : D Γ (rename f Line.bookF) 0) :
    D Γ (Order.closed n NumberSetup.seed) 288 := by
  have b : depth (rename f Line.bookF) ≤ 950 := (depth_rename f _).le.trans Line.book_depth
  unfold Line.bookF at h b
  simp only [Line.rename_and] at h b
  have t := closedPart h b
  rw [Line.rename_comp] at t
  exact seedAt (omegaPart (u:=f 1) t)

variable {Ξ : List (HF.Formula 5)}

def augmented (Ξ : List (HF.Formula 5)) := Order.closed 5 NumberSetup.seed :: Ξ

private theorem liftClosed {v : HF.Formula 0} (f : Fin n → Fin m) :
    rename f (Order.closed n v) = Order.closed m v := by
  rw [Order.closed,Line.rename_comp,show f ∘ Fin.elim0 = Fin.elim0
    from funext fun i => i.elim0]
  rfl

theorem openArithmetic (u : HF.Formula 0) (a : AddSeed.Pf (augmented Ξ) (Order.closed 5 u) d) :
    D (opened Ξ) (Order.closed 10 u) (288+d) := by
  rw [← liftClosed (n:=5) (Children.up 5)]
  apply a.supply (by decide)
  intro p i
  rcases List.mem_cons.mp i with rfl | h
  · rw [liftClosed]
    exact seedFromBook (f:=Atomic.five (placement 1) (placement 2) (placement 3)
      (placement 4) (placement 5)) (frame Ξ).valid
  exact (ax (openedAt Ξ _ h)).enlarge le_rfl (Nat.zero_le _)

theorem unpairAt (E : AddSeed.Env Ξ) (s : Order.closed 5 separation ∈ Ξ)
    (a : AddSeed.Pf (augmented Ξ) (Order.closed 5 nextF) (2^224)) :
    Closed (opened Ξ) unpair := by
  have b := firstFromSets (E.push (Order.closed 5 NumberSetup.seed))
  have z := byInduction (Γ:=augmented Ξ) (d:=2^224) List.mem_cons_self (.tail _ s)
    (AddSeed.pad b (by decide)) a
  exact (openArithmetic unpair z).enlarge le_rfl (by decide)

theorem fromStep (E : AddSeed.Env Ξ) (s : Order.closed 5 separation ∈ Ξ)
    (a : AddSeed.Pf (augmented Ξ) (Order.closed 5 nextF) (2^224)) :
    D (opened Ξ) packet Recognize.budget ∧
    D (whereAt Ξ) (Quantified.reflexive 17) Recognize.budget ∧
    D (whereAt Ξ) (Recognize.membershipLaw 17) Recognize.budget :=
  fromArithmetic E.toEqEnv (unpairAt E s a)

end Q5Bounds.Frontend.SetProof.Row.Input
end

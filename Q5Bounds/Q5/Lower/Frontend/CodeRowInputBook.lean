import Q5Bounds.Q5.Lower.Frontend.CodeRowInputLabels

/-! # Extracting the numerical rule witnesses from the actual decoder book -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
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

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Line.omegaF from Q5Bounds.Q5.Lower.Frontend.CodeRegion

private abbrev induct (w : Fin n) := LaverWA0.VonNeumannArithmetic.inductiveSet w

theorem labelsDepth : depth labels ≤ 980 := by decide +kernel

private theorem narrow (q : HF.Formula n) (i : D Γ (andF p q) d)
    (b : depth (andF p q) ≤ 950) :
    D Γ q (d+24) ∧ depth q ≤ 950 ∧ D Γ p (d+24) := by
  obtain ⟨u,v,x⟩ := Quantified.separate i b
  exact ⟨v,x,u⟩

private theorem closedPart {a b c e f g h : HF.Formula n}
    (t : D Γ (andF a (andF b (andF c (andF e (andF f (andF g h)))))) 0)
    (l : depth (andF a (andF b (andF c (andF e (andF f (andF g h)))))) ≤ 950) :
    D Γ g 144 := by
  obtain ⟨q,u,_⟩ := narrow _ t l
  obtain ⟨r,v,_⟩ := narrow _ q u
  obtain ⟨s,w,_⟩ := narrow _ r v
  obtain ⟨j,x,_⟩ := narrow _ s w
  obtain ⟨k,y,_⟩ := narrow _ j x
  exact (narrow _ k y).2.2

private theorem omegaPart {u : Fin n} (t : D Γ (rename (fun _ => u) Line.closedF) 144) :
    D Γ (rename (fun _ => u) Line.omegaF) 240 := by
  have b : depth (rename (fun _ => u) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and] at t b
  have k := (narrow _ t b).2.2
  have y : depth (rename (fun _ => u) Line.regionF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at k y
  obtain ⟨s,w,_⟩ := narrow _ k y
  obtain ⟨j,x,_⟩ := narrow _ s w
  exact (narrow _ j x).1

private theorem applyDomain {v : Fin n} (h : D Γ (andF (induct v) (domain v)) 24) :
    D Γ (rename Fin.elim0 labels) 4227 := by
  let R := andF (induct v) (domain v)
  have y : depth R ≤ 100 := of_decide_eq_true rfl
  have size : price R ≤ cap := by unfold price cap; omega
  have f : D (R :: Γ) R 0 := ax List.mem_cons_self
  have k := fromDomain (w:=v) (f.left size) (f.right size)
  have room : price (R.imp (rename (Fin.elim0 : Fin 0 → Fin n) labels)) ≤ cap := by
    rw [price,depth,depth_rename]
    have z := labelsDepth
    unfold cap
    omega
  exact (h.cut k).enlarge (max_le (max_le le_rfl room) le_rfl) (by decide)

private theorem fromOmega {u : Fin n} (a : D Γ (rename (fun _ => u) Line.omegaF) 240) :
    D Γ (rename Fin.elim0 labels) 4275 := by
  let M := andF (.mem (0 : Fin (n+1)) u.succ) (andF (induct 0) (domain 0))
  let Δ := M :: Γ.map (rename Fin.succ)
  have h : D Γ (ex M) 240 := by
    rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at a
    exact a
  have y : depth M ≤ 110 := of_decide_eq_true rfl
  have low : price M ≤ cap := by unfold price cap; omega
  have v : D Δ M 0 := ax List.mem_cons_self
  have g := applyDomain (v:=0) (v.right low)
  exact reduceLabels h g (by rw [price,depth_ex]; unfold cap; omega)

theorem bookAt {f : Fin 5 → Fin n} (h : D Γ (rename f Line.bookF) 0) :
    D Γ (rename Fin.elim0 labels) 4275 := by
  have b : depth (rename f Line.bookF) ≤ 950 := (depth_rename f _).le.trans Line.book_depth
  unfold Line.bookF at h b
  simp only [Line.rename_and] at h b
  have t := closedPart h b
  rw [Line.rename_comp] at t
  exact fromOmega (omegaPart (u:=f 1) t)

theorem fromBook (Ξ : List (HF.Formula 5)) :
    D (opened Ξ) (rename Fin.elim0 labels) 4275 :=
  bookAt (f:=Atomic.five (placement 1) (placement 2) (placement 3)
    (placement 4) (placement 5)) (frame Ξ).valid

end Q5Bounds.Frontend.SetProof.Row.Input
end

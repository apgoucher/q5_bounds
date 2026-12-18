import Q5Bounds.Q5.Lower.Frontend.CodeOrderTransport

/-! # Regularity from the sixth stage of the order witness -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open GraphKit
open GraphKit.Orders (regular regularF)
open private Link.height_depth from Q5Bounds.Q5.Lower.Frontend.CodeLinkData

theorem regularDepth : depth regular ≤ 200 := by
  have q := Orders.dep_coord (0 : Fin 1)
  rw [Orders.coordinateF,depth_rename,depth_and] at q
  omega

theorem lastDepth : depth Link.lastHeight ≤ 710 := Link.height_depth

private structure Given (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) : Prop where
  pf : Pf Γ p d
  size : depth p ≤ 710

private theorem space (r : depth p ≤ 710) : price p + 64 ≤ K :=
  (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 r) 24) 64).trans
    (by decide)

private theorem Given.left (a : Given Γ (andF p q) d) : Given Γ p (d+24) := by
  have r := a.size
  refine ⟨a.pf.left ((Nat.le_add_right _ 64).trans (space r)),?_⟩
  rw [depth_and] at r
  omega

private theorem Given.right (a : Given Γ (andF p q) d) : Given Γ q (d+24) := by
  have r := a.size
  refine ⟨a.pf.right ((Nat.le_add_right _ 64).trans (space r)),?_⟩
  rw [depth_and] at r
  omega

private theorem Given.split {P Q : HF.Formula m} {f : Fin m → Fin n}
    (a : Given Γ (rename f (andF P Q)) d) :
    Given Γ (andF (rename f P) (rename f Q)) d := by
  rw [Line.rename_and] at a
  exact a

private theorem sixth {laws : HF.Formula 1} {f : Fin 8 → Fin n}
    (a : Given Γ (rename f (Premise.data Orders.both laws)) d) :
    Pf Γ (regularF (f 6)) (d+192) := by
  have st := a.split.left
  have last := st.split.right.split.right.split.right.split.right.split.right
  rw [Premise.atIndex,Line.rename_comp] at last
  exact last.split.right.split.left.pf

private def Extract (p : HF.Formula n) (x : Fin n) (d : Nat) :=
  ∀ {Δ : List (HF.Formula n)}, EqEnv Δ → Given Δ p 0 → Pf Δ (regularF x) d

private theorem start {laws : HF.Formula 1} :
    Extract (andF (.eq (6 : Fin 9) 8)
      (rename Fin.castSucc (Premise.data Orders.both laws))) 8 4096 := by
  intro Δ a u
  have f := a.substitute regular (regularDepth.trans (by decide))
    (fun _ => 6) (fun _ => 8) (d:=24) (fun _ => u.left.pf)
  have g := pad f (Nat.add_le_add_left (Nat.mul_le_mul_left 12 regularDepth) (24+69))
  exact pad (ap g (sixth u.right)) (by decide)

private theorem openOne {P : HF.Formula (n+1)} (a : Extract P x.succ d) :
    Extract (ex P) x (d+48) := by
  intro Δ h u
  have r := u.size
  rw [depth_ex] at r
  have v : Given (P :: Δ.map (rename Fin.succ)) P 0 :=
    ⟨get List.mem_cons_self,(Nat.le_add_right _ 3).trans r⟩
  have t := a (h.next P) v
  have e : depth (regularF x) ≤ 710 := by
    rw [regularF,depth_rename]
    exact regularDepth.trans (by decide)
  have b : Pf (P :: Δ.map (rename Fin.succ)) (rename Fin.succ (regularF x)) d := by
    rw [regularF,Line.rename_comp]
    exact t
  exact pad (u.pf.exE (q:=regularF x) b (space u.size) (space e)) (by omega)

private theorem extract : Extract Link.lastHeight 0 4480 :=
  openOne (openOne (openOne (openOne (openOne (openOne (openOne (openOne start)))))))

private def theory : List (HF.Formula 1) :=
  [closed 1 eqRefl, closed 1 eqSymm, closed 1 eqTrans, closed 1 eqMem]

private theorem resultFrom (a : HF.Formula 1) (r : depth a ≤ 710)
    (u : Extract a 0 4480) : Pf theory (a.imp (regularF 0)) 4482 := by
  have h : EqEnv theory :=
    ⟨.head _,.tail _ (.head _),.tail _ (.tail _ (.head _)),.tail _ (.tail _ (.tail _ (.head _)))⟩
  have b : Pf (a :: theory) (regularF 0) 4480 :=
    u (h.push a) ⟨get List.mem_cons_self,r⟩
  apply b.impI.enlarge (max_le le_rfl ?_) le_rfl
  have h₂ := regularDepth
  simp only [price,depth,regularF,depth_rename,K]
  omega

theorem EqEnv.lastRegular (h : EqEnv Γ) (s : Fin n) :
    Pf Γ ((atHeight s).imp (regularF s)) 4482 := by
  have a : Force.extend (fun _ => s) theory Γ := by
    intro u hu
    simp only [theory,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact h.r
    · exact h.s
    · exact h.t
    · exact h.m
  have t := Force.carry a (resultFrom Link.lastHeight lastDepth extract)
  rw [rename,regularF,Line.rename_comp] at t
  exact t

end Q5Bounds.Frontend.SetProof.Order
end

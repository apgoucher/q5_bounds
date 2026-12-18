import Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionSupport
import Q5Bounds.Q5.Lower.Frontend.ForcingJointEarly
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureComponents
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinTests

/-! # Lifting a refinement of the early cut to a joint final condition -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Prepared.Bearing.HeadSite
open Measure.Pinned (joint)
open Force (T)
open GraphKit.Orders (relationF dep_relation dep_step dep_cut)
variable {α : Fin 19 → Fin n} {j : Fin n}

private theorem shortCut {P Q : HF.Formula n} (h : Pf Γ P d) (b : Pf (P :: Γ) Q e)
    (p : depth P ≤ 430) (q : depth Q ≤ 430) (cap : d ≤ e) : Pf Γ Q (e+3) := by
  apply (h.cut b).enlarge _ (by omega)
  simp only [price,depth,K]
  omega

private theorem transfer (i : Force.extend α (head Ω) Γ)
    (smallReg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (hist : Pf Γ (history g (α 11)) 24) (early : Pf Γ (history j (α 9)) 24)
    (lo : Pf Γ (stepF j (α 9) y c) 24) :
    Pf Γ (stepF g (α 9) y c) (2^225+4) := by
  let σ : Fin 6 → Fin n := Fin.cases (α 9) (Fin.cases g (Fin.cases j
    (Fin.cases y (Fin.cases c (fun _ => α 18)))))
  have t := carry ((inputAt i).fill σ rfl) (earlySteps Ω).changeHistory
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at t
  have h := PinBuild.historyCut (pad big (by decide)) lt hist
  exact ap (ap (ap (ap t smallReg) h) early) lo

private theorem twoRecords (i : Force.extend α (head Ω) Γ)
    (smallReg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (high : Hit Γ (Order.record g (α 11) x x) 0)
    (low : Hit Γ (Order.record j (α 9) y c) 0)
    (cut : Pf Γ (cutF x (α 9) c) 24) :
    Pf Γ (joint (finalSite α) x y) (2^245+105) := by
  let A := history g (α 11)
  let B := stepF g (α 11) x x
  let C := stepF g (α 9) y c
  let Ξ := C :: B :: A :: Γ
  have j₀ : Force.extend id Γ Ξ :=
    Force.comp (push Γ A) (Force.comp (push _ B) (push _ C))
  have t := transfer i smallReg big lt high.left.pf low.left.pf low.right.pf
  have p : Pf Ξ A 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have q : Pf Ξ B 0 := get (.tail _ List.mem_cons_self)
  have r : Pf Ξ C 0 := get List.mem_cons_self
  have a := jointByUnion (x:=x) (y:=y) (g:=g) (c:=c) (Force.comp i j₀) (extra C (extra B (extra A big)))
    (carry j₀ lt) p q r (extra C (extra B (extra A cut)))
  have sm : depth (joint (finalSite α) x y) ≤ 430 := of_decide_eq_true rfl
  have b := shortCut (extra B (extra A t)) a (small (dep_step ..)) sm (by decide)
  have h := shortCut (extra A high.right.pf) b high.right.size sm (by decide)
  exact shortCut high.left.pf h high.left.size sm (by decide)

private theorem openRecords (i : Force.extend α (head Ω) Γ)
    (smallReg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (high : Pf Γ (relationF (α 11) x x) (T+49))
    (low : Pf Γ (relationF (α 9) y c) (T+49))
    (cut : Pf Γ (cutF x (α 9) c) 24) :
    Pf Γ (joint (finalSite α) x y) (2^245+201) := by
  let P := Order.witness (α 11) x x
  let Q := Order.witness (α 9).succ y.succ c.succ
  have h : Hit Γ (ex P) (T+49) := ⟨high,small (dep_relation ..)⟩
  have j₁ := added P Γ
  have j₂ := added Q (P :: Γ.map (rename Fin.succ))
  have l := carry j₁ low
  rw [renameRelation] at l
  have l₁ : Hit (P :: Γ.map (rename Fin.succ)) (ex Q) (T+49) :=
    ⟨l,small (dep_relation ..)⟩
  have k := Force.comp j₁ j₂
  have reg := carry k smallReg
  have top := carry k big
  rw [renReg] at reg top
  have g₀ := h.opened.map j₂
  rw [show P = Order.record 0 (α 11).succ x.succ x.succ from rfl,renameRecord] at g₀
  have c₀ := (Hit.mk cut (small (dep_cut ..))).shiftCut k
  have z := twoRecords (g:=1) (j:=0) (x:=x.succ.succ) (y:=y.succ.succ) (c:=c.succ.succ)
    (Force.comp i k) reg top (carry k lt) g₀ l₁.opened c₀.pf
  have u := l₁.elim (p:=joint (finalSite (Fin.succ ∘ α)) x.succ y.succ)
    (e:=2^245+105) (done z) (of_decide_eq_true rfl)
  have w : Pf (P :: Γ.map (rename Fin.succ))
      (joint (finalSite (Fin.succ ∘ α)) x.succ y.succ) (2^245+153) :=
    pad u (by decide)
  have eq : rename Fin.succ (joint (finalSite α) x y) =
      joint (finalSite (Fin.succ ∘ α)) x.succ y.succ := by
    simp only [joint,Measure.Pinned.together,Line.rename_ex,Line.rename_and,Force.valid,
      Force.edge,renameEntry,rename]
    rfl
  refine pad (h.elim (p:=joint (finalSite α) x y) (e:=2^245+153)
    ?_ (of_decide_eq_true rfl)) (by decide)
  rw [eq]
  exact done w

theorem jointOfRelations (i : Force.extend α (head Ω) Γ)
    (high : Pf Γ (relationF (α 11) x x) (T+49))
    (low : Pf Γ (relationF (α 9) y c) (T+49))
    (cut : Pf Γ (cutF x (α 9) c) 24) :
    Pf Γ (joint (finalSite α) x y) (2^245+210) := by
  let A := regularF (α 9)
  let B := regularF (α 11)
  let C := HF.Formula.mem (α 9) (α 11)
  let Ξ := C :: B :: A :: Γ
  have j₀ : Force.extend id Γ Ξ :=
    Force.comp (push Γ A) (Force.comp (push _ B) (push _ C))
  have p : Pf Ξ A 24 := get (.tail _ (.tail _ List.mem_cons_self))
  have q : Pf Ξ B 24 := get (.tail _ List.mem_cons_self)
  have r : Pf Ξ C 0 := get List.mem_cons_self
  have v := openRecords (x:=x) (y:=y) (c:=c) (Force.comp i j₀) p q r
    (extra C (extra B (extra A high))) (extra C (extra B (extra A low)))
    (extra C (extra B (extra A cut)))
  have g := carry i (heights Ω).1
  have t := carry i (heights Ω).2.1
  rw [renReg] at g t
  have u := carry i (heights Ω).2.2
  have sm : depth (joint (finalSite α) x y) ≤ 430 := of_decide_eq_true rfl
  have z := shortCut (extra B (extra A u)) v (of_decide_eq_true rfl) sm (by decide)
  have h := shortCut (extra A t) z (small (regDepth ..)) sm (by decide)
  exact shortCut g h (small (regDepth ..)) sm (by decide)

open GraphKit.Orders (edgeF carrierF dep_set)
open Measure.Pinned (sourceSite targetSite liftLaw Refine)
variable {R S : Fin n}

private theorem readFinal (i : Force.extend α (head Ω) Γ)
    (vq : Pf Γ (Force.valid (targetSite α) x) T) :
    Pf Γ (relationF (α 11) x x) (T+49) := by
  let P := Order.describes carrierF (α 14) (α 11)
  let Q := HF.Formula.mem x (α 14)
  have a := carry i (Measure.Pinned.finalComponents (setupTheory (insert Ω))).1
  rw [Measure.Pinned.renBinary] at a
  have table : Pf Γ P (T+48) := a
  have valid : Pf Γ Q T := vq
  have law : Pf (Q :: P :: Γ) P 48 := get (.tail _ List.mem_cons_self)
  have h := ap (PinBuild.readCarrier (B:=α 14) (s:=α 11) law x).1
    (get (d:=0) List.mem_cons_self)
  apply (table.cut ((extra P valid).cut h)).enlarge _ (by decide)
  have p : depth P ≤ 430 :=
    (depth_rename ..).le.trans (dep_set _ ((dep_relation ..).trans (by decide)))
  have size := dep_relation (α 11) x x
  simp only [price,Q,depth,K]
  omega

theorem jointOfEdge (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (Force.valid (targetSite α) x) T)
    (cut : Pf Γ (cutF x (α 9) c) 24) (dc : Pf Γ (entry R y c) T) :
    Pf Γ (joint (targetSite α) x y) (2^245+210) :=
  jointOfRelations i (readFinal i vq) (readEarly i desc dc) cut

/-- The hypothesis on the early carrier is part of the published lifting
law. The early edge itself supplies the row support needed by the proof. -/
theorem liftAt (i : Force.extend α (head Ω) Γ) (S : Fin n)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (Force.valid (targetSite α) x) T) (cut : Pf Γ (cutF x (α 9) c) 24) :
    Pf Γ (liftLaw (sourceSite α R S) (targetSite α) x c) (2^245+218) := by
  let P := HF.Formula.mem 0 (α 3).succ
  let Q := entry R.succ 0 c.succ
  let Ξ := Q :: P :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Ξ := fun _ u =>
    .tail _ (.tail _ (List.mem_map_of_mem u))
  have t := carry j desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at t
  have u := (Hit.mk cut (small (dep_cut ..))).shiftCut j
  have r := jointOfEdge (x:=x.succ) (y:=0) (R:=R.succ) (c:=c.succ)
    (Force.comp i j) t (Force.carryValid j vq) u.pf (get List.mem_cons_self)
  exact (done r).imp.imp.all (of_decide_eq_true rfl)

theorem refineAt (i : Force.extend α (head Ω) Γ) (S : Fin n)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (Force.valid (targetSite α) x) T) (cut : Pf Γ (cutF x (α 9) c) 24) :
    Refine Γ (sourceSite α R S) (targetSite α) x c (2^245+222) :=
  Refine.ofLaw (liftAt i S desc vq cut) le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end

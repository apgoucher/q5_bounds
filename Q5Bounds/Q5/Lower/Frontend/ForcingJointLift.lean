import Q5Bounds.Q5.Lower.Frontend.ForcingJointCover

/-! # Extending the diagonal to the final stage -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

theorem byStage {P : HF.Formula n} (size : depth P ≤ 430)
    (l : Pf (HF.Formula.mem t a :: Γ) P d) (r : Pf (Force.N (.mem t a) :: Γ) P e) :
    Pf Γ P (max 2 (max d e)+20) := by
  let A := Force.N (HF.Formula.mem t a)
  have b : Hit Γ (orF (.mem t a) A) 2 :=
    ⟨(done (get (d:=0) (u:=A) (Γ:=A :: Γ) List.mem_cons_self)).imp
      (of_decide_eq_true rfl),of_decide_eq_true rfl⟩
  exact Decide.Graph.casesOr b size l r

theorem Bounds.stage (k : Bounds Γ x y a) (v : Pf Γ (coordinateF t) 0)
    (p : Pf Γ (fires g y t r i u) 0) : Pf Γ (.mem t a) H := by
  let P := andF (hasF y.succ t.succ i.succ u.succ 0) (tripleF g.succ t.succ r.succ 0)
  let Q := andF (.mem 0 y.succ.succ) (rowF 0 t.succ.succ i.succ.succ u.succ.succ 1)
  have j := Force.comp (added P Γ) (added Q _)
  have h := Hit.mk p (small (dep_fire ..))
  have c := Force.carry j v
  rw [renCoord] at c
  have m := h.opened.left.opened
  have f := k.late j 0 t.succ.succ i.succ.succ u.succ.succ 1 c m.left.pf m.right.pf
  apply pad (d:=max 0 (max 24 (2^155)+48)+48) _ (by decide)
  refine h.elim (e:=max 24 (2^155)+48) ?_ (of_decide_eq_true rfl)
  exact h.opened.left.elim (p:=.mem t.succ a.succ) (e:=2^155) (done f)

private theorem identity (p : HF.Formula n) : Goal Γ (p.imp p) 2 :=
  (done (get (d:=0) (Γ:=p :: Γ) List.mem_cons_self)).imp

/-- At a later coordinate the smaller set has no row, and hence
the uniqueness clause holds vacuously. -/
theorem Bounds.vacuous (k : Bounds Γ x y a) (v : Pf Γ (coordinateF t) 0)
    (no : Pf Γ (Force.N (.mem t a)) 0) (g r : Fin n) :
    Pf Γ (consistentF g y y t r) (H+128) := by
  let P := fires g.succ.succ y.succ.succ t.succ.succ r.succ.succ 1 0
  let U := (fires g.succ.succ.succ y.succ.succ.succ t.succ.succ.succ r.succ.succ.succ 2 0).imp
    (.eq 1 0)
  let A := HF.Formula.all U
  have j := Force.comp (Force.comp (up Γ) (up _)) (push _ P)
  have c := Force.carry j v
  rw [renCoord] at c
  have h := (k.map j).stage (g:=g.succ.succ) (r:=r.succ.succ) (i:=1) (u:=0)
    c (get List.mem_cons_self)
  have b : Pf (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) .bot (H+1) :=
    ap (Force.carry j no) h
  have smallA : depth A ≤ 128 := by
    have j := dep_fire g.succ.succ.succ y.succ.succ.succ t.succ.succ.succ r.succ.succ.succ 2 0
    simp only [A,U,depth]
    omega
  have z : Pf (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) A (H+11) := by
    apply (extra (Force.N A) b).impI.classical.enlarge _ le_rfl
    simp only [price,K,depth]
    omega
  exact pad (((done z).imp.leftRight (identity P)).all.all
    (small (dep_con g y y t r))) (by decide)

theorem Bounds.liftStep (k : Bounds Γ x y a) (h : Pf Γ (stepF g a y c) 0)
    (upper : Pf Γ (inLevelF y b) H) : Pf Γ (stepF g b y y) (2^200) := by
  apply pad (d:=H+256+86) _ (by decide)
  refine build (d:=H+256) (pad upper (by decide)) (pad upper (by decide))
    (pad (unpack h).right.right.left.pf (by decide)) ?_
  intro m Δ f j t r _ coord act
  let P := HF.Formula.mem t (f a)
  let Q := Force.N P
  have l := consSelf (evalAt (t:=t) (extra P (stepCarry j h)) (get List.mem_cons_self)
    (extra P coord) (extra P act))
  have u := (k.map (Force.comp j (push Δ Q))).vacuous (extra Q coord)
    (get List.mem_cons_self) (f g) r
  exact pad (byStage (small (dep_con ..)) l u) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end

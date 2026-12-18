import Q5Bounds.Q5.Lower.Frontend.ForcingJointCompare

/-! # An ordinal in a computed level belongs to its index -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF)
open Q5Bounds.Theory (ordinalFormula)
open Force (N carry)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

private theorem extractSub (ih : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) (oy : Pf Γ (ordinalFormula y) 0)
    (lt : Pf Γ (.mem b x) 24) (u : Hit Γ (bounded y b) 24) : Pf Γ (sub y b) 200 := by
  let P := HF.Formula.mem 0 y.succ
  have j := added P Γ
  have v : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m : Pf (P :: Γ.map (rename Fin.succ)) (ordinalFormula y.succ) 0 := carry j oy
  have f := (priorAt ih o lt).right.right.fresh.under P
  have q := (f.ap (ordinalDown m v)).ap u.fresh.start.pf
  exact pad ((done q.pf).imp.all (of_decide_eq_true rfl)) (by decide)

private theorem useBound (k : EqEnv Γ) (ih : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) (oy : Pf Γ (ordinalFormula y) 0)
    (lt : Pf Γ (.mem b x) 24) (u : Hit Γ (bounded y b) 24) : Pf Γ (.mem y x) 260 := by
  have l := (Hit.mk (extractSub ih o oy lt u) (of_decide_eq_true rfl)).atSlot b
  have h := priorAt ih o lt
  have v := h.right.left.atSlot y
  rw [renAgainst] at v
  have nob : Pf Γ (N (.mem b y)) 206 :=
    (done (ap (extra _ h.left.pf) l.start.pf)).imp (of_decide_eq_true rfl)
  let A := N (HF.Formula.mem y x)
  let B := HF.Formula.mem y b
  have l' := trans (extra B o) (extra B lt) (x:=y) (get (d:=0) List.mem_cons_self)
  have b₀ : Pf Γ (B.imp (.mem y x)) 56 := (done l').imp (of_decide_eq_true rfl)
  have p : Pf (A :: Γ) A 0 := get List.mem_cons_self
  have t := ap (extra B p) (ap (extra B (extra A b₀)) (get (d:=0) List.mem_cons_self))
  have z := ap (extra A ((v.ap oy).ap nob).pf) ((done t).imp (of_decide_eq_true rfl))
  have j := k.push A
  have hit := ap (j.mem z (j.refl x)) (extra A lt)
  exact (ap p hit).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

private theorem fromLevel (k : Ground Γ) (ih : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) (oy : Pf Γ (ordinalFormula y) 0)
    (m : Pf Γ (inLevelF y x) 0) : Pf Γ (.mem y x) (2^100+180) := by
  let P := andF (.mem 0 x.succ) (bounded y.succ 0)
  have j := added P Γ
  have h := Hit.mk (lowerOfIn (k.uniformAt o) m) (small (lowerDepth ..))
  have a := carry j ih
  rw [renPriorX] at a
  have t := useBound (k.equality.map j) a (carry j o) (y:=y.succ) (b:=0) (carry j oy)
    h.opened.left.pf h.opened.right
  exact pad (h.elim (p:=.mem y x) (e:=260) (done t) (of_decide_eq_true rfl)) (by decide)

private theorem accurate (k : Ground Γ) (ih : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) : Goal Γ (precise x) (2^100+188) := by
  let A := ordinalFormula (0 : Fin (n+1))
  let B := inLevelF 0 x.succ
  have j := Force.comp (added A Γ) (push _ B)
  have h := carry j ih
  rw [renPriorX] at h
  have a := fromLevel (k.map j) h (carry j o) (y:=0) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact (done a).imp.imp.all

private theorem noLoop (ih : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) : Goal Γ (N (.mem x x)) 156 := by
  let P := HF.Formula.mem x x
  have u : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have v := (priorAt (extra P ih) (extra P o) (pad u (by decide))).left
  exact (done (ap v.pf u)).imp

private theorem advance (k : Inputs Γ) (ih : Pf Γ (priorX x) 0) :
    Goal Γ (claim x) (2^100+256) := by
  let P := ordinalFormula x
  have u : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have j := k.map (push Γ P)
  have m := extra P ih
  have r := (noLoop m u).leftRight ((done (innerAll j m u)).leftRight
    (accurate j.ground m u))
  exact r.imp.raise (by decide)

theorem allOrdinals (k : Inputs Γ) : Pf Γ (.all (claim 0)) (2^110) := by
  let P := priorX (0 : Fin (n+1))
  have v := advance (x:=0) (k.map (added P Γ)) (get List.mem_cons_self)
  have h := claimDepth (0 : Fin (n+1))
  have i := priorDepth (0 : Fin (n+1))
  have z : Pf Γ (.all ((priorX 0).imp (claim 0))) (2^100+262) :=
    v.imp.all (by simp only [P,depth]; omega)
  have a : Pf Γ (closed n (inductionF outer)) 0 := get k.left
  simp only [closed,inductionF,progressiveF,beforeF,outer,rename,renClaim] at a
  have b : Pf Γ ((HF.Formula.all ((priorX 0).imp (claim 0))).imp (.all (claim 0))) 0 := a
  exact pad (ap b z) (by decide)

theorem Inputs.atOrdinal (k : Inputs Γ) (o : Pf Γ (ordinalFormula x) 512) :
    Hit Γ (andF (N (.mem x x)) (andF (comparable x) (precise x))) (2^110+3) := by
  have h := claimDepth (0 : Fin (n+1))
  have u := (Hit.mk (allOrdinals k) (by rw [depth]; omega)).atSlot x
  rw [renClaim] at u
  exact u.ap o

theorem Inputs.compare (k : Inputs Γ) (ox : Pf Γ (ordinalFormula x) 512)
    (oy : Pf Γ (ordinalFormula y) 512) : Pf Γ (gap x y) (2^110+54) := by
  have h := (k.atOrdinal ox).right.left.atSlot y
  rw [renAgainst] at h
  exact (h.ap oy).pf

theorem Inputs.reverse (k : Inputs Γ) (o : Pf Γ (ordinalFormula x) 512) :
    Reverse Γ x := by
  intro m Δ f j t ot m₀
  have a := ((k.map j).atOrdinal (x:=f x) (carry j o)).right.right.atSlot t
  rw [rename,renOrd,rename,renIn] at a
  exact pad ((a.ap ot).ap m₀).pf (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end

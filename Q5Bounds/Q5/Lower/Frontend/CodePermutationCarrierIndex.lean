import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierRanks

/-! # The index support uses only a bound on the index permutation

Given the old bound u, take r bounding all preimages of indices in u.
Reverse the condition edge and read the source row with the corresponding
swap. Its old index lies in u, so its image lies in r. No assumption about
the validity of the image condition enters this argument.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open Order.Compose (up renIdx indices idx renCoord)
open Q5Bounds.Choice.SetForcing.Term (hasF)
variable {q p t i j u r a : Fin n}

/-- Preimage of the initial segment u lies in r. -/
def encloses (S t u r : Fin n) := HF.Formula.all (.all
  ((swap S.succ.succ t.succ.succ 1 0).imp ((HF.Formula.mem 0 u.succ.succ).imp
    (.mem 1 r.succ.succ))))

def limitAt (S t u : Fin n) :=
  ex (andF (.mem 0 t.succ) (encloses S.succ t.succ u.succ 0))

theorem encloseDepth (S t u r : Fin n) : depth (encloses S t u r) ≤ 60 := by
  simp only [encloses,depth,Switch.swapDepth]; decide

theorem limitDepth (S t u : Fin n) : depth (limitAt S t u) ≤ 70 := by
  have h := encloseDepth S.succ t.succ u.succ 0
  simp only [limitAt,depth_ex,depth_and,depth]; omega

def Limited (Γ : List (HF.Formula n)) (S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t u, Pf Δ (coordinateF t) 0 → Pf Δ (.mem u t) 24 →
    Pf Δ (limitAt (f S) t u) (2^236)

private theorem inBound (k : Hit Γ (idx q t u) 24) (m : Pf Γ (.mem x q) 0)
    (v : Pf Γ (rowF x t j y a) 0) : Pf Γ (.mem j u) 49 := by
  have has : Goal Γ (hasF q t j y a) 36 := by
    apply Goal.witness (P:=andF (.mem 0 q.succ) (rowF 0 t.succ j.succ y.succ a.succ)) x
    rw [Line.rename_and,Order.Compose.renRow]
    exact (done m).leftRight (done v)
  have b : Hit Γ ((hasF q t j y a).imp (.mem j u)) 30 :=
    (((k.atSlot j).atSlot y).atSlot a)
  exact pad (b.ap (has b.assume.size)).pf (by decide)

private theorem indexAtRow (s : Swaps Γ S) (g : Pf Γ (graph .condition F M S) 0)
    (e : Pf Γ (entry F p q) 512) (k : Hit Γ (idx q t u) 24) (h : Hit Γ (encloses S t u r) 24)
    (m : Pf Γ (.mem x p) 24) (row : Pf Γ (rowF x t i y a) 24) :
    Pf Γ (.mem i r) (2^150+1000) := by
  refine byRow (d:=64) (Q:=.mem i r) s.eq g e m row (of_decide_eq_true rfl) ?_
  intro l Δ f z v j b mv rv sw _
  have k' := k.map z
  rw [renIdx] at k'
  have m' := inBound k' mv rv
  have h' : Hit Δ (encloses (f S) (f t) (f u) (f r)) 24 := h.map z
  have atJ : Hit Δ ((swap (f S) (f t) (f i) j).imp
      ((HF.Formula.mem j (f u)).imp (.mem (f i) (f r)))) 28 := (h'.atSlot (f i)).atSlot j
  exact pad ((atJ.ap sw).ap m').pf (by decide)

private theorem indexAtHas (s : Swaps Γ S) (g : Pf Γ (graph .condition F M S) 0)
    (e : Pf Γ (entry F p q) 512) (k : Hit Γ (idx q t u) 24) (h : Hit Γ (encloses S t u r) 24)
    (v : Hit Γ (hasF p t i y a) 0) : Pf Γ (.mem i r) (2^150+1048) := by
  let P := andF (.mem 0 p.succ) (rowF 0 t.succ i.succ y.succ a.succ)
  have j := Order.added P Γ
  have k' := k.map j
  rw [renIdx] at k'
  have h' : Hit (P :: Γ.map (rename Fin.succ)) (encloses S.succ t.succ u.succ r.succ) 24 :=
    h.map j
  have z := indexAtRow (s.map j) (carryGraph j g) (p:=p.succ) (q:=q.succ) (x:=0) (i:=i.succ)
    (y:=y.succ) (a:=a.succ) (carry j e) k' h' v.opened.left.pf v.opened.right.pf
  exact v.elim (p:=.mem i r) (e:=2^150+1000) (done z) (of_decide_eq_true rfl)

private theorem Data.indexAt (a : Data Γ b M F S) (e : Pf Γ (entry F q p) 0)
    (k : Hit Γ (idx q t u) 24) (h : Hit Γ (encloses S t u r) 24) :
    Goal Γ (idx p t r) (2^150+1062) := by
  let P := hasF p.succ.succ.succ t.succ.succ.succ 2 1 0
  let Θ := Γ.map (rename Fin.succ)
  let Ξ := Θ.map (rename Fin.succ)
  have f := comp (comp (up Γ) (up Θ)) (Order.added P Ξ)
  have k' := k.map f
  rw [renIdx] at k'
  have h' : Hit (P :: Ξ.map (rename Fin.succ))
      (encloses S.succ.succ.succ t.succ.succ.succ u.succ.succ.succ r.succ.succ.succ) 24 := h.map f
  have back : Pf Γ (Reverse.reverseAt F q) 2 :=
    (a.rev.allE q).enlarge (of_decide_eq_true rfl) le_rfl
  have edge := Reverse.reverseUse back e
  have w := indexAtHas (a.sw.map f) (carryGraph f a.desc)
    (p:=p.succ.succ.succ) (q:=q.succ.succ.succ) (i:=2) (y:=1) (a:=0) (pad (carry f edge) (by decide))
    k' h' ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  exact (done w).imp.all.all.all

theorem Data.indicesAt (a : Data Γ b M F S) (h : Limited Γ S) (i : Force.extend f Γ Δ)
    (q p t : Fin m) (e : Pf Δ (entry (f F) q p) 0) (_ : Pf Δ (raw q) 72)
    (c : Pf Δ (coordinateF t) 0) (k : Hit Δ (indices q t) 123) :
    Goal Δ (indices p t) (29*Force.T) := by
  let P := andF (.mem 0 t.succ) (idx q.succ t.succ 0)
  have l := Order.added P Δ
  have cc := carry l c
  rw [renCoord] at cc
  have d := h (comp i l) t.succ 0 cc k.opened.left.pf
  have b := Hit.mk d ((limitDepth ..).trans (by decide))
  let U := andF (.mem 0 t.succ.succ) (encloses (f S).succ.succ t.succ.succ 1 0)
  have j := Order.added U (P :: Δ.map (rename Fin.succ))
  have k' := k.opened.right.map j
  rw [renIdx] at k'
  have r := comp l j
  have z := (a.map (comp i r)).indexAt (p:=p.succ.succ) (q:=q.succ.succ) (r:=0)
    (carry r e) k' b.opened.right
  refine Goal.raise (k.elim (p:=indices p t) (e:=2^236+48) ?_) (by decide)
  rw [indices,Line.rename_ex,Line.rename_and,renIdx]
  refine b.elim (e:=2^150+1098) ?_
  rw [Line.rename_ex,Line.rename_and,renIdx]
  apply Goal.witness (P:=andF (.mem 0 t.succ.succ.succ) (idx p.succ.succ.succ t.succ.succ.succ 0)) 0
  rw [Line.rename_and,renIdx]
  exact (done b.opened.left.pf).leftRight z

theorem Data.boundsOfLimited (a : Data Γ b M F S) (h : Limited Γ S) : Bounds Γ F :=
  a.bounds (a.indicesAt h)

theorem Data.rawAt (a : Data Γ b M F S) (h : Limited Γ S)
    (i : Force.extend f Γ Δ) (q p : Fin m)
    (e : Pf Δ (entry (f F) q p) 0) (src : Pf Δ (raw q) 72) : Pf Δ (raw p) (30*Force.T) :=
  Carrier.rawAt a.keeps a.sw a.desc (a.boundsOfLimited h) i q p e src

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end

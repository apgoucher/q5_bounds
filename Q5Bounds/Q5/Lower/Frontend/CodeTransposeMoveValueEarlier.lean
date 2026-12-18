import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveRegular

/-! # Successors of the previous outputs

A witness for earlier(x) consists of a key a below i and an output v
with x ∈ v or x = v. Since v is in the ordinal r, x is in r, and
the same a,v witness earlier(y) for every y ∈ x. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Goal done renOrd ordinalDown iffF ordDepth)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G τ β i j x y a v r : Fin n}

namespace Value

theorem earlyDepth (G i x : Fin n) : depth (Table.earlier G i x) = 35 := by
  simp only [Table.earlier,depth_ex,depth_and,Switch.orDepth,depth,Table.depEntry]; rfl

theorem pointDepth (G i β x : Fin n) :
    depth (orF (.mem x β) (Table.earlier G i x)) ≤ 48 := by
  rw [Switch.orDepth,earlyDepth,depth]; decide

theorem valDepth (G β i j : Fin n) : depth (Table.value G β i j) ≤ 80 := by
  simp only [Table.value,iffF,depth_and,Switch.orDepth,depth,earlyDepth]; decide

private theorem inBound (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (b : Hit Γ (outputsBelow G i r) 24) (ai : Pf Γ (.mem a i) 24)
    (e : Pf Γ (entry G a v) 48) (xv : Hit Γ (orF (.mem x v) (.eq x v)) 48) :
    Pf Γ (.mem x r) 202 := by
  have z := ((((b.atSlot a).atSlot v).ap ai).ap e).pf
  let A := HF.Formula.mem x v
  let B := HF.Formula.eq x v
  have h := Order.Compose.trans (extra A o) (extra A z) (get (u:=A) (d:=0) List.mem_cons_self)
  have j := E.push B
  have w := ap (j.mem (j.symm (get (u:=B) (d:=0) List.mem_cons_self)) (j.refl r)) (extra B z)
  exact Decide.Graph.casesOr xv (of_decide_eq_true rfl) h w

theorem earlyIn (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (b : Hit Γ (outputsBelow G i r) 24) (a : Pf Γ (Table.earlier G i x) 0) :
    Pf Γ (.mem x r) 298 := by
  have sz := earlyDepth G i x
  rw [Table.earlier,depth_ex,depth_ex] at sz
  refine openPair (Q:=.mem x r) a (by omega) (of_decide_eq_true rfl) ?_
  intro Δ f z
  have h := Hit.mk z (by omega)
  have u : Hit Δ (outputsBelow G.succ.succ i.succ.succ r.succ.succ) 24 := b.map f
  exact inBound (a:=1) (v:=0) (x:=x.succ.succ) (r:=r.succ.succ) (E.map f)
    (carry f o) u h.left.pf h.right.left.pf h.right.right

private theorem lower (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (b : Hit Γ (outputsBelow G i r) 24) (ai : Pf Γ (.mem a i) 24)
    (e : Pf Γ (entry G a v) 48) (xv : Hit Γ (orF (.mem x v) (.eq x v)) 48)
    (yx : Pf Γ (.mem y x) 0) : Pf Γ (Table.earlier G i y) 394 := by
  have z := ((((b.atSlot a).atSlot v).ap ai).ap e).pf
  have u := ordinalDown o z
  let A := HF.Formula.mem x v
  let B := HF.Formula.eq x v
  have l := Order.Compose.trans (extra A u) (get (u:=A) (d:=0) List.mem_cons_self) (extra A yx)
  have j := E.push B
  have w := ap (j.mem (j.refl y) (get (u:=B) (d:=0) List.mem_cons_self)) (extra B yx)
  have p := Decide.Graph.casesOr xv (of_decide_eq_true rfl) l w
  have q := Switch.left (B:=.eq y v) p (of_decide_eq_true rfl)
  have t := (done ai).leftRight ((done e).leftRight (done q))
  have k : Goal Γ (ex (andF (.mem a.succ i.succ)
      (andF (entry G.succ a.succ 0) (orF (.mem y.succ 0) (.eq y.succ 0))))) 382 :=
    Goal.witness v t
  have h : Goal Γ (Table.earlier G i y) 394 := Goal.witness a k
  exact h ((earlyDepth ..).le.trans (by decide))

theorem earlyDown (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (b : Hit Γ (outputsBelow G i r) 24) (a : Pf Γ (Table.earlier G i x) 0)
    (yx : Pf Γ (.mem y x) 0) : Pf Γ (Table.earlier G i y) 490 := by
  have sz := earlyDepth G i x
  rw [Table.earlier,depth_ex,depth_ex] at sz
  refine openPair (Q:=Table.earlier G i y) a (by omega) ((earlyDepth ..).le.trans (by decide)) ?_
  intro Δ f z
  have h := Hit.mk z (by omega)
  have u : Hit Δ (outputsBelow G.succ.succ i.succ.succ r.succ.succ) 24 := b.map f
  exact lower (a:=1) (v:=0) (x:=x.succ.succ) (r:=r.succ.succ) (y:=y.succ.succ)
    (E.map f) (carry f o) u h.left.pf h.right.left.pf h.right.right (carry f yx)
end Value

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end

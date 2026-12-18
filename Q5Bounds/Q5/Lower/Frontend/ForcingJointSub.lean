import Q5Bounds.Q5.Lower.Frontend.CodeComposeFinish

/-! # Shrinking the right argument of a step along inclusion of the row sets -/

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

open private moveFire from Q5Bounds.Q5.Lower.Frontend.CodeComposeFire

theorem hasOfSub (inc : Pf Γ (sub x y) d) (h : Hit Γ (hasF x s i z a) 24) :
    Pf Γ (hasF y s i z a) (max d 24+90) := by
  let P := andF (.mem 0 x.succ) (rowF 0 s.succ i.succ z.succ a.succ)
  have l := (Hit.mk inc (of_decide_eq_true rfl)).fresh.under P
  have k := l.ap h.opened.left.pf
  apply pad (d:=max 24 (max (max (d+2) 24+1) 24+36)+48) _ (by omega)
  refine h.elim ?_ (of_decide_eq_true rfl)
  rw [renHas]
  apply Goal.witness (P:=andF (.mem 0 y.succ.succ)
    (rowF 0 s.succ.succ i.succ.succ z.succ.succ a.succ.succ)) 0
  rw [Line.rename_and,renRow]
  exact (done k.pf).leftRight (done h.opened.right.pf)

theorem fireOfSub (inc : Pf Γ (sub x y) d)
    (h : Pf Γ (fires g x s r i z) e) :
    Pf Γ (fires g y s r i z) (max e (max d 24+90)+108) := by
  apply moveFire h
  intro m Δ f ext a k
  exact hasOfSub (x:=f x) (y:=f y) (Force.carry ext inc) k

/-- An arbitrary refinement of y passes all of z's active rows when z ⊆ y. -/
theorem shrinkCons (inc : Pf Γ (sub z y) d) (h : Pf Γ (consistentF g x y t r) e) :
    Pf Γ (consistentF g x z t r) (max d e+300) := by
  let P := fires g.succ.succ z.succ.succ t.succ.succ r.succ.succ 1 0
  have f := Force.comp (up Γ) (up _)
  have k := (Hit.mk h (small (dep_con ..))).fresh.fresh
  have l : Pf (P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (sub z.succ.succ y.succ.succ) d := extra _ (Force.carry f inc)
  have m := fireOfSub l (g:=g.succ.succ) (s:=t.succ.succ) (r:=r.succ.succ)
    (i:=1) (z:=0) (get (u:=P) (d:=0) List.mem_cons_self)
  have b := (k.right.under P).ap m
  exact pad (((done k.left.pf).leftRight (done b.pf).imp).all.all
    (small (dep_con g x z t r))) (by omega)

theorem shrink (h : Pf Γ (stepF g s x y) 64)
    (inc : Pf Γ (sub z y) 512) (inside : Pf Γ (inLevelF z s) (2^120)) :
    Pf Γ (stepF g s x z) (2^120+86) := by
  refine build (d:=2^120) (pad (unpack h).left.pf (by decide))
    inside (pad (unpack h).right.right.left.pf (by decide)) ?_
  intro m Δ σ j t r i c b
  have u := evalAt (stepCarry j h) i c b
  exact pad (shrinkCons (z:=σ z) (Force.carry j inc) u) (by decide)

theorem cutSub (inc : Pf Γ (sub x y) 256) (a₀ : Hit Γ (cutF x t a) 24)
    (b₀ : Hit Γ (cutF y t b) 24) : Pf Γ (sub a b) 512 := by
  let p := HF.Formula.mem 0 a.succ
  have k := a₀.fresh.left.start
  have l := ((Hit.mk inc (of_decide_eq_true rfl)).fresh.under p).ap k.left.pf
  have j := (b₀.shiftCut (added p Γ)).put l.pf (pad k.right.pf (by decide))
  exact pad ((done j).imp.all (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end

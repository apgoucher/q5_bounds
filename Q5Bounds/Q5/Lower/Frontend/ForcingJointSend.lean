import Q5Bounds.Q5.Lower.Frontend.ForcingJointTrigger
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinBase

/-! # Transfer uniqueness by sending each firing to one of the two original conditions -/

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

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem push (Γ : List (HF.Formula n)) (p : HF.Formula n) : Force.extend id Γ (p :: Γ) := by
  intro u hu
  rw [renameId]
  exact .tail _ hu

def Sends (Γ : List (HF.Formula n)) (g t r x y : Fin n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i u : Fin m, Pf Δ (fires (f g) (f x) (f t) (f r) i u) 0 →
      Pf Δ (fires (f g) (f y) (f t) (f r) i u) d

theorem Sends.self (x : Fin n) : Sends Γ g t r x x d := fun _ _ _ h => pad h (Nat.zero_le _)

theorem Sends.map (l : Sends Γ g t r x y d) (i : Force.extend f Γ Δ) :
    Sends Δ (f g) (f t) (f r) (f x) (f y) d :=
  fun j => l (Force.comp i j)

private theorem identity (p : HF.Formula n) : Goal Γ (p.imp p) 2 :=
  (done (get (d:=0) (Γ:=p :: Γ) List.mem_cons_self)).imp

theorem Sends.unique (l : Sends Γ g t r x y d) (c : Pf Γ (consistentF g y z t r) e) :
    Pf Γ (consistentF g x x t r) (max d e+100) := by
  have j := (Hit.mk c (small (dep_con ..))).fresh.fresh
  let P := fires g.succ.succ x.succ.succ t.succ.succ r.succ.succ 1 0
  let Q := fires g.succ.succ.succ x.succ.succ.succ t.succ.succ.succ r.succ.succ.succ 2 0
  have k : Sends ((Γ.map (rename Fin.succ)).map (rename Fin.succ))
      g.succ.succ t.succ.succ r.succ.succ x.succ.succ y.succ.succ d :=
    l.map (Force.comp (up Γ) (up _))
  have a := k (push _ P) 1 0 (get List.mem_cons_self)
  have b := k (Force.comp (push _ P) (added Q _)) 2 0 (get List.mem_cons_self)
  have v := (((j.left.under P).ap a).fresh.under Q).ap b
  exact pad (((done v.pf).imp.all.imp.leftRight (identity P)).all.all
    (small (dep_con g x x t r))) (by omega)

theorem retain (k : Pf Γ (consistentF g y x t r) d) (v : Pf Γ (fires g x t r i u) e) :
    Pf Γ (fires g y t r i u) (max d e+30) := by
  have a := ((Hit.mk k (small (dep_con ..))).atSlot i).atSlot u
  exact pad (ap a.right.pf v) (by omega)

theorem makeFire (m : Pf Γ (.mem w x) d) (h : Pf Γ (rowF w t i u a) 24)
    (k : Pf Γ (tripleF g t r a) 24) : Pf Γ (fires g x t r i u) (max d 24+72) := by
  have v : Pf Γ (hasF x t i u a) (max d 24+36) := by
    refine Goal.witness (P:=andF (.mem 0 x.succ)
      (rowF 0 t.succ i.succ u.succ a.succ)) w ?_ (of_decide_eq_true rfl)
    rw [Line.rename_and,renRow]
    exact (done m).leftRight (done h)
  apply pad (d:=max (max d 24+36) 24+36) _ (by omega)
  refine Goal.witness (P:=andF (hasF x.succ t.succ i.succ u.succ 0)
    (tripleF g.succ t.succ r.succ 0)) a ?_ (small (dep_fire ..))
  rw [Line.rename_and,renHas,renTriple]
  exact (done v).leftRight (done k)

theorem sendByRows (g t r x y : Fin n)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i u w a : Fin m, Pf Δ (.mem w (f x)) 24 → Pf Δ (rowF w (f t) i u a) 24 →
      Pf Δ (tripleF (f g) (f t) (f r) a) 24 → Pf Δ (fires (f g) (f y) (f t) (f r) i u) d) :
    Sends Γ g t r x y (max d 24+96) := by
  intro m Δ f j i u h
  let P := andF (hasF (f x).succ (f t).succ i.succ u.succ 0)
    (tripleF (f g).succ (f t).succ (f r).succ 0)
  let Q := andF (.mem 0 (f x).succ.succ) (rowF 0 (f t).succ.succ i.succ.succ u.succ.succ 1)
  have k := added Q (P :: Δ.map (rename Fin.succ))
  have z := Hit.mk h (small (dep_fire ..))
  have v := z.opened.left.opened
  have w := use (Force.comp (Force.comp j (added P Δ)) k) i.succ.succ u.succ.succ 0 1
    v.left.pf v.right.pf (Force.carry k z.opened.right.pf)
  apply pad (d:=max 0 (max 24 d+48)+48) _ (by omega)
  refine z.elim (e:=max 24 d+48) ?_ (small (dep_fire ..))
  exact z.opened.left.elim (p:=rename Fin.succ (fires (f g) (f y) (f t) (f r) i u))
    (e:=d) (done w)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end

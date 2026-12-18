import Q5Bounds.Q5.Lower.Frontend.CodeComposeTyped

/-! # Transferring the firing and consistency clauses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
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

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

open Term (rowF hasF)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {i j : Fin n}
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
open GraphKit.Orders (dep_fire)
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF

theorem renFire (σ : Fin n → Fin m) (g x s r i y : Fin n) :
    rename σ (fires g x s r i y) =
      fires (σ g) (σ x) (σ s) (σ r) (σ i) (σ y) := rfl

private theorem moveFire (h : Pf Γ (fires g x s r i y) d)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a : Fin m, Hit Δ (hasF (f x) (f s) (f i) (f y) a) 24 →
        Pf Δ (hasF (f u) (f s) (f i) (f y) a) e) :
    Pf Γ (fires g u s r i y) (max d e+108) := by
  let P := andF (hasF x.succ s.succ i.succ y.succ 0) (tripleF g.succ s.succ r.succ 0)
  have a := Hit.mk h (small (dep_fire ..))
  have b := use (added P Γ) 0 a.opened.left
  apply pad (d:=max d (max e 24+36)+48) _ (by omega)
  refine a.elim (e:=max e 24+36) ?_ (small (dep_fire g u s r i y))
  rw [renFire]
  apply Goal.witness (P:=andF (hasF u.succ.succ s.succ.succ i.succ.succ y.succ.succ 0)
    (tripleF g.succ.succ s.succ.succ r.succ.succ 0)) 0
  rw [Line.rename_and,renHas,renTriple]
  exact (done b).leftRight (done a.opened.right.pf)

theorem includedFire (h : Hit Γ (cutF x t a) 24) (i : Pf Γ (fires g a c r j y) 0) :
    Pf Γ (fires g x c r j y) 270 := by
  apply moveFire (e:=162) i
  intro m Δ f ext b k
  let P := hasF (f a) (f c) (f j) (f y) b
  have z := ((h.shiftCut ext).under P).intoHas (c:=f c) (i:=f j) (y:=f y) (w:=b)
    ⟨get List.mem_cons_self,k.size⟩
  have d : depth P ≤ 60 := of_decide_eq_true rfl
  have v : depth (hasF (f x) (f c) (f j) (f y) b) ≤ 60 := of_decide_eq_true rfl
  exact ap ((done z).imp (by rw [depth]; omega)) k.pf

theorem Smaller.back (k : Smaller Γ x t a c) (rr : RowRank)
    (h : Pf Γ (fires g x c r i y) d) :
    Pf Γ (fires g a c r i y) (max d (2^148+415)+108) := by
  apply moveFire (e:=2^148+415) h
  intro m Δ f ext b h
  exact (k.map ext).returnHas rr h

private def unique (g x c r i y : Fin n) :=
  (fires g x c r i y).imp (.all ((fires g.succ x.succ c.succ r.succ i.succ 0).imp
    (.eq y.succ 0)))

private theorem one (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (unique g x c r i y) d) :
    Goal Γ (unique g a c r i y) (max d 270+14) := by
  let P := fires g a c r i y
  let Q := fires g.succ a.succ c.succ r.succ i.succ 0
  have v := includedFire (g:=g) (c:=c) (r:=r) (j:=i) (y:=y)
    (h.under P) (get List.mem_cons_self)
  have u := includedFire (g:=g.succ) (c:=c.succ) (r:=r.succ) (j:=i.succ) (y:=0)
    ((h.under P).shiftCut (added Q _)) (get List.mem_cons_self)
  have k := ((((l.under P).ap v).fresh.under Q).ap u)
  exact (done k.pf).imp.all.imp.raise (by omega)

private theorem includeAt (h : Smaller Γ x t a c) (b₀ : Hit Γ (cutF y t b) 24)
    (rr : RowRank)
    (l : Hit Γ ((fires g y c r i z).imp (fires g x c r i z)) (2^100+1500)) :
    Goal Γ ((fires g b c r i z).imp (fires g a c r i z)) (2^148+525) := by
  let P := fires g b c r i z
  have j := includedFire (g:=g) (c:=c) (r:=r) (j:=i) (y:=z)
    (b₀.under P) (get List.mem_cons_self)
  have e := (l.under P).ap j
  have f : Force.extend id Γ (P :: Γ) := by
    intro p i
    rw [renameId]
    exact .tail _ i
  exact (done ((h.map f).back rr e.pf)).imp

theorem Smaller.consistency (h : Smaller Γ x t a c) (b₀ : Hit Γ (cutF y t b) 24)
    (rr : RowRank) (l : Pf Γ (consistentF g x y c r) (2^100+1472)) :
    Pf Γ (consistentF g a b c r) (2^148+557) := by
  have f := Force.comp (up Γ) (up _)
  have j := (Hit.mk l (small (dep_con ..))).fresh.fresh
  have p := one (h.cut.shiftCut f) (g:=g.succ.succ) (c:=c.succ.succ)
    (r:=r.succ.succ) (i:=1) (y:=0) j.left
  have q := includeAt (h.map f) (b₀.shiftCut f) rr (g:=g.succ.succ)
    (r:=r.succ.succ) (i:=1) (z:=0) j.right
  exact (p.leftRight q).all.all (small (dep_con ..))

end Q5Bounds.Frontend.SetProof.Order.Compose
end

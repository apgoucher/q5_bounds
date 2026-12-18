import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachSyntax

/-! The endpoint case split, including the two compiled tests. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

theorem unequal (E : Order.EqEnv Γ) (h : Pf Γ (different a t) 0) :
    Pf Γ ((HF.Formula.eq a t).imp .bot) 256 := by
  let p := HF.Formula.eq a t
  have x : Pf (p :: Γ) (same a t) 38 := by
    have b : Build (p :: Γ) (same a t) Strong.K 38 := by
      apply Build.one (d:=26) a
      exact (done (Order.AtRank.refl (k:=Strong.K) (by decide) (E.push p) a)).and
        (done (get (p:=p) (d:=0) List.mem_cons_self))
    exact b (of_decide_eq_true rfl)
  let u : HF.Formula (n+2) := andF (empty 1) (andF (empty 0) (.mem 1 0))
  let Ξ := u :: (p :: Γ).map (rename (Prepared.shiftSlots n 2))
  have z : Pf Ξ u 0 := get List.mem_cons_self
  have b := z.right (of_decide_eq_true rfl)
  have no : Pf Ξ (.imp (.mem 1 0) .bot) 50 :=
    ((b.left (of_decide_eq_true rfl)).allE 1).enlarge (of_decide_eq_true rfl) le_rfl
  have k : Pf (p :: Γ) (Prepared.telescope n 2 u) 39 := ap (extra p h) x
  have l := Prepared.openBlock (n:=n) (m:=2) (v:=.bot) (u:=u) k
    (ap no (b.right (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact l.impI.enlarge (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem apart (E : Order.EqEnv Γ) (h : Pf Γ ((HF.Formula.eq a t).imp .bot) 0) :
    Pf Γ (different a t) 256 := by
  let u := andF (HF.Formula.eq 0 a.succ) (.eq 0 t.succ)
  let Ξ := u :: (same a t :: Γ).map (rename Fin.succ)
  have z : Pf Ξ u 0 := get List.mem_cons_self
  have e := (E.push (same a t)).next u
  have c := Order.AtRank.trans (by decide) e
    (Order.AtRank.symm (by decide) e (z.left (of_decide_eq_true rfl))) (z.right (of_decide_eq_true rfl))
  have k : Pf (same a t :: Γ) (same a t) 0 := get List.mem_cons_self
  have l := k.exE (p:=u) (q:=.eq a t) c (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have b := ap (extra (same a t) h) l
  have y : Pf (same a t :: Γ) (bad n) 200 :=
    (extra ((bad n).imp .bot) b).impI.classical.enlarge (of_decide_eq_true rfl)
      (of_decide_eq_true rfl)
  exact y.impI.enlarge (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem moveLink (E : Order.EqEnv Γ) (eq : Pf Γ (.eq a t) 0)
    (h : Pf Γ (link t y) 0) : Pf Γ (link a y) 12000 := by
  have b := linkSmall (0 : Fin 2) 1
  have g : Order.AtRank.Agree Strong.K Γ (two t y) (two a y) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))
    · exact ⟨Order.AtRank.symm (by decide) E eq,pad eq (by decide)⟩
    · have u := Order.AtRank.refl (k:=Strong.K) (by decide) E y
      exact ⟨pad u (by decide),pad u (by decide)⟩
  have s := Order.AtRank.congr E (link (0 : Fin 2) 1) (by unfold Strong.K; omega) _ _ g (by decide)
  rw [link,Children.renamePairAt,Children.renamePairAt] at s
  rw [link] at b
  exact pad (ap s h) (by omega)

theorem splitEq (u : Pf (HF.Formula.eq a t :: Γ) q d)
    (v : Pf ((HF.Formula.eq a t).imp .bot :: Γ) q d)
    (b : depth q ≤ 2200) : Pf Γ q (d+32) := by
  let p := HF.Formula.eq a t
  let s := q.imp .bot
  have k : Pf (s :: Γ) s 0 := get List.mem_cons_self
  have l := ((extra p k).mp (u.weaken (Θ:=p :: s :: Γ) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    exact .tail _ (.tail _ hr)))).impI
  have bad := k.mp ((v.impI.weaken (Θ:=s :: Γ) (fun _ i => .tail _ i)).mp l)
  apply bad.impI.classical.enlarge
  · simp only [s,p,price,depth,Strong.K]
    omega
  · omega

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach

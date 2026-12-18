import Q5Bounds.Q5.Lower.Frontend.CodeComposeCut

/-! # The coordinate of a coded row is unique -/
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

open Term (rowF)
variable {i j : Fin n}

/- Compare the outer pairs first. Their first components are equal, so the
   second inner pair law can be read at the first inner code as well. -/
private theorem firstOf (k : EqEnv Γ) (h : Pf Γ (ordered x y w) d)
    (l : Pf Γ (ordered u v w) e) : Pf Γ (.eq x u) (max (max 500 d) e + 2) := by
  have a := ((k.push (ordered u v w)).push (ordered x y w)).injective
    (x:=x) (y:=y) (u:=u) (v:=v) (w:=w) List.mem_cons_self (.tail _ List.mem_cons_self)
  have t : Pf Γ ((ordered u v w).imp ((ordered x y w).imp (.eq x u))) 500 :=
    a.1.impI.impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (ap t l) h) (by omega)

private theorem moveCode (k : EqEnv Γ) (h : Pf Γ (ordered x y u) 24)
    (i : Pf Γ (.eq u w) 502) : Pf Γ (ordered x y w) 2000 := by
  have r : ∀ j, Pf Γ (.eq (three x y u j) (three x y w j)) 502 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)))
    · exact pad (k.refl x) (by decide)
    · exact pad (k.refl y) (by decide)
    · exact i
  have a := k.substitute (ordered (0 : Fin 3) 1 2) (by decide)
    (three x y u) (three x y w) r
  exact pad (ap a h) (by decide)

private theorem compareRows (k : EqEnv Γ)
    (h : Pf Γ (ordered c i x) 24) (p : Pf Γ (ordered x y w) 48)
    (l : Pf Γ (ordered t j u) 24) (q : Pf Γ (ordered u v w) 48) :
    Pf Γ (.eq c t) 2002 :=
  firstOf k h (moveCode k l (firstOf k q p))

private theorem readRow (h : Hit Γ (rowF w c i y a) 24)
    (size : depth p ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l r : Fin m, Pf Δ (ordered (f c) (f i) l) 24 → Pf Δ (ordered l r (f w)) 48 →
        Pf Δ (rename f p) d) : Pf Γ p (d+120) := by
  let P := andF (ordered c.succ.succ i.succ.succ 1)
    (andF (ordered y.succ.succ a.succ.succ 0) (ordered 1 0 w.succ.succ))
  have u : Hit Γ (ex (ex P)) 24 := h
  have i := Force.comp (added (ex P) Γ) (added P _)
  have v := u.opened.opened
  have x := use i 1 0 v.left.pf v.right.right.pf
  rw [← Line.rename_comp] at x
  exact pad (u.elim (p:=p) (u.opened.elim (p:=rename Fin.succ p) (done x))
    size) (by omega)

theorem rowIndex (k : EqEnv Γ) (h : Hit Γ (rowF w c i y a) 24)
    (l : Hit Γ (rowF w t j z b) 24) : Pf Γ (.eq c t) (2^80) := by
  apply pad (d:=2242) _ (by decide)
  apply readRow (d:=2122) h (of_decide_eq_true rfl)
  intro m Δ f ext L R A B
  have s : Hit Δ (rowF (f w) (f t) (f j) (f z) (f b)) 24 := l.map ext
  apply readRow (d:=2002) s (of_decide_eq_true rfl)
  intro m' Δ' g ext' L' R' A' B'
  exact compareRows ((k.map ext).map ext') (x:=g L) (y:=g R) (w:=g (f w))
    (c:=g (f c)) (i:=g (f i)) (Force.carry ext' A) (Force.carry ext' B) A' B'

end Q5Bounds.Frontend.SetProof.Order.Compose
end

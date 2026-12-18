import Q5Bounds.Q5.Lower.Frontend.CodeComposeSlice
import Q5Bounds.Q5.Lower.Frontend.CodeRowIndex

/-! # The firing row survives restriction to a later coordinate -/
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
variable {i j : Fin n}

/-- The finite rank increase for an existing row of pairs. -/
def RowRank : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {t c w j y a : Fin n}, Ground Γ →
    Pf Γ (coordinateF t) 0 → Hit Γ (ex (level t.succ 0)) 296 →
    Pf Γ (.mem c t) 0 → Hit Γ (rowF w c j y a) 0 → Pf Γ (.mem j c) 0 →
    Pf Γ (inLevelF y c) 0 → Pf Γ (inLevelF a c) 0 →
    Pf Γ (inLevelF w t) (2^148)

private theorem rankAt (k : Scope Γ t) (rr : RowRank)
    (h : Hit Γ (typed w c j y a) 0) (m : Pf Γ (.mem c t) (2^80+11)) :
    Pf Γ (inLevelF w t) (2^148+15) := by
  let A := HF.Formula.mem c t
  let B := rowF w c j y a
  let C := HF.Formula.mem j c
  let D := inLevelF y c
  let E := inLevelF a c
  have f := ((((k.toGround.push A).push B).push C).push D).push E
  have r := extra E (extra D (extra C (extra B (extra A k.coord))))
  have l := ((((k.lev.under A).under B).under C).under D).under E
  have q := rr (w:=w) (c:=c) (j:=j) (y:=y) (a:=a) f r l
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    ⟨get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),h.left.size⟩
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z := (done q).imp.imp.imp.imp.imp
  have b := h.right.right

  have x := dep_in y c
  have s := dep_in a c
  have i := dep_in w t
  have u : depth B ≤ 64 := of_decide_eq_true rfl
  have v : depth E ≤ 60 := s
  have t₀ : depth D ≤ 60 := x
  have j := z (by simp only [A,C,depth]; omega)
  exact ap (ap (ap (ap (ap j m) h.left.pf) b.left.pf) b.right.left.pf) b.right.right.pf

private theorem readType (h : Hit Γ (hasType w) 99)
    (size : depth p ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c j y a : Fin m, Hit Δ (typed (f w) c j y a) 0 → Pf Δ (rename f p) d) :
    Pf Γ p (d+291) := by
  let P := typed w.succ.succ.succ.succ 3 2 1 0
  have i := Force.comp (Force.comp (Force.comp (added (ex (ex (ex P))) Γ)
    (added (ex (ex P)) _)) (added (ex P) _)) (added P _)
  have x := use i 3 2 1 0 h.opened.opened.opened.opened
  rw [← Line.rename_comp,← Line.rename_comp,← Line.rename_comp] at x
  have r := h.elim (p:=p) (h.opened.elim (p:=rename Fin.succ p)
    (h.opened.opened.elim (p:=rename Fin.succ (rename Fin.succ p))
      (h.opened.opened.opened.elim
        (p:=rename Fin.succ (rename Fin.succ (rename Fin.succ p))) (done x)))) size
  exact pad r (by omega)

theorem Smaller.returnRow (k : Smaller Γ x t a c) (rr : RowRank)
    (h : Hit Γ (rowF w c j y b) 24) (i : Pf Γ (.mem w x) 24) :
    Pf Γ (inLevelF w t) (2^148+306) := by
  apply readType (d:=2^148+15) (k.raw.typeAt i) (small (dep_in w t))
  intro m Δ f ext u j₀ y₀ v typed
  have r := k.map ext
  have s := rowIndex (c:=f c) (i:=f j) (y:=f y) (a:=f b) r.equality (h.map ext) typed.left
  have z := ap (r.equality.mem s (r.equality.refl (f t))) r.mem
  rw [renIn]
  exact rankAt r.toScope rr typed z

theorem Smaller.returnHas (k : Smaller Γ x t a c) (rr : RowRank)
    (i : Hit Γ (hasF x c j y b) 24) :
    Pf Γ (hasF a c j y b) (2^148+415) := by
  let P := andF (.mem 0 x.succ) (rowF 0 c.succ j.succ y.succ b.succ)
  have r := k.map (added P Γ)
  have t₀ := r.returnRow rr i.opened.right i.opened.left.pf
  have z := r.cut.put (pad i.opened.left.pf (by decide : 24 ≤ 2^148+306)) t₀
  refine i.elim (p:=hasF a c j y b) (e:=2^148+367) ?_ (of_decide_eq_true rfl)
  rw [renHas]
  apply Goal.witness (P:=andF (.mem 0 a.succ.succ)
    (rowF 0 c.succ.succ j.succ.succ y.succ.succ b.succ.succ)) 0
  rw [Line.rename_and,renRow]
  exact (done z).leftRight (done i.opened.right.pf)

end Q5Bounds.Frontend.SetProof.Order.Compose
end

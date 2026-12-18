import Q5Bounds.Q5.Lower.Frontend.CodeComposeCut

/-! # Monotonicity of computed levels -/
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

variable {l f : Nat}

theorem fromLower (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (lev : Hit Γ (ex (level t.succ 0)) e) (x : Pf Γ (lowerBound w t) f) :
    Pf Γ (inLevelF w t) (max (max (max d e) f) (2^100)+256) := by
  let P := level t.succ 0
  have h := (k.uniformAt o).push P
  rw [renUniform] at h
  have a := Force.carry (added P Γ) x
  rw [renLower] at a
  have q := lev.opened.pf
  have b := ((h.values q).character w.succ).right.ap a
  have i := inOfMem q b.pf
  apply pad (d:=max e (max (max d f) (2^100)+208)+48) _ (by omega)
  refine lev.elim (e:=max (max d f) (2^100)+208) ?_ (small (dep_in w t))
  rw [renIn]
  exact (done i).raise (by omega)

theorem liftBound (o : Pf Γ (ordinalFormula t) d) (i : Pf Γ (.mem c t) l)
    (x : Pf Γ (lowerBound w c) f) :
    Pf Γ (lowerBound w t) (max (max d l) f+150) := by
  let P := andF (.mem 0 c.succ) (bounded w.succ 0)
  have k := Force.carry (added P Γ) o
  rw [renOrd] at k
  have z := Hit.mk x (small (lowerDepth ..))
  have a := trans k (t:=c.succ) (Force.carry (added P Γ) i) z.opened.left.pf
  have b := lowerOfBound a z.opened.right.pf
  apply pad (d:=max f (max d l+102)+48) _ (by omega)
  refine z.elim (e:=max d l+102) ?_ (small (lowerDepth w t))
  rw [renLower]
  exact (done b).raise (by omega)

theorem mono (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (lev : Hit Γ (ex (level t.succ 0)) e) (i : Pf Γ (.mem c t) l)
    (x : Pf Γ (inLevelF w c) f) :
    Pf Γ (inLevelF w t) (max (max (max d e) (max l f)) (2^100)+1024) := by
  have h := k.uniformAt (ordinalDown o i)
  exact pad (fromLower k o lev (liftBound o i (lowerOfIn h x))) (by omega)

theorem Hit.shiftExists (h : Hit Γ (ex (level t.succ 0)) d) (f : Force.extend σ Γ Δ) :
    Hit Δ (ex (level (σ t).succ 0)) d := by
  have k := h.map f
  rw [Line.rename_ex,renLevel] at k
  exact k

end Q5Bounds.Frontend.SetProof.Order.Compose
end

import Q5Bounds.Q5.Lower.Frontend.CodeComposeCore

/-! # Using the level predicate at an ordinal -/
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

variable {P : HF.Formula (n+1)} {l : Nat}

theorem Hit.opened (a : Hit Γ (ex P) d) :
    Hit (P :: Γ.map (rename Fin.succ)) P 0 := by
  have r := a.size
  rw [depth_ex] at r
  exact ⟨get List.mem_cons_self,by omega⟩

theorem Hit.pad (a : Hit Γ p d) (h : d ≤ e) : Hit Γ p e :=
  ⟨Force.pad a.pf h,a.size⟩

theorem Hit.assume (a : Hit Γ (p.imp q) d) : Hit (p :: Γ) p 0 := by
  have h := a.size
  rw [depth] at h
  exact ⟨get List.mem_cons_self,by omega⟩

theorem Hit.start (a : Hit Γ (p.imp q) d) : Hit (p :: Γ) q (max d 0+1) :=
  (a.under p).ap a.assume.pf

theorem Hit.push (a : Hit Γ p d) (P : HF.Formula (n+1)) :
    Hit (P :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d :=
  a.map (added P Γ)

theorem renOrd (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (ordinalFormula s) = ordinalFormula (σ s) := rfl

theorem ordDepth (s : Fin n) : depth (ordinalFormula s) ≤ 40 := of_decide_eq_true rfl

theorem trans (h : Pf Γ (ordinalFormula s) d) (i : Pf Γ (.mem t s) e)
    (k : Pf Γ (.mem x t) l) : Pf Γ (.mem x s) (max (max d e) l+30) := by
  have a := (Hit.mk h (small (ordDepth ..))).left.atSlot t
  have b : Hit Γ ((HF.Formula.mem t s).imp (sub t s)) (d+26) := a
  have f := (b.ap i).atSlot x
  exact pad (ap f.pf k) (by omega)

theorem ordinalDown (h : Pf Γ (ordinalFormula s) d) (i : Pf Γ (.mem t s) e) :
    Pf Γ (ordinalFormula t) (max d e+104) := by
  have a := (Hit.mk h (small (ordDepth ..))).right
  have b : Hit Γ ((HF.Formula.mem t s).imp (transitiveFormula t)) (d+26) := a.atSlot t
  let p := HF.Formula.mem 0 t.succ
  have j : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have k := Force.carry (added p Γ) h
  rw [renOrd] at k
  have v := trans k (t:=t.succ) (Force.carry (added p Γ) i) j
  have w := (a.fresh.under p).ap v
  exact pad (((done (b.ap i).pf).leftRight (done w.pf).imp.all)
    (small (ordDepth t))) (by omega)

theorem inOfMem (h : Pf Γ (level s u) d) (i : Pf Γ (.mem x u) e) :
    Pf Γ (inLevelF x s) (max d e+36) := by
  have m : Goal Γ (inLevelF x s) (max d e+36) := by
    apply Goal.witness (P:=andF (level s.succ 0) (.mem x.succ 0)) u
    rw [Line.rename_and,renLevel]
    exact (done h).leftRight (done i)
  exact m (small (dep_in ..))

def uniform (s : Fin n) :=
  HF.Formula.all ((level s.succ 0).imp (levelLaw s.succ 0))

theorem renUniform (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (uniform s) = uniform (σ s) := by
  rw [uniform,rename,rename,renLevel,renLaw]
  rfl

theorem Hit.values (h : Hit Γ (uniform s) d) (a : Pf Γ (level s u) e) :
    Hit Γ (levelLaw s u) (max (d+2) e+1) := by
  have b := h.atSlot u
  rw [rename,renLevel,renLaw] at b
  exact b.ap a

theorem Hit.character (h : Hit Γ (levelLaw s u) d) (x : Fin n) :
    Hit Γ (iffF (.mem x u) (lowerBound x s)) (d+26) := by
  have a := h.right.atSlot x
  simp only [iffF,Line.rename_and,rename,renLower] at a
  exact a

theorem lowerOfIn (h : Hit Γ (uniform s) d) (i : Pf Γ (inLevelF x s) e) :
    Pf Γ (lowerBound x s) (max d e+128) := by
  let P := andF (level s.succ 0) (.mem x.succ 0)
  have a : Hit Γ (ex P) e := ⟨i,small (dep_in ..)⟩
  have b := h.push P
  rw [renUniform] at b
  have q := ((b.values a.opened.left.pf).character x.succ).left.ap a.opened.right.pf
  apply pad (e:=max d e+128) (d:=max e (d+78)+48) _ (by omega)
  refine a.elim (e:=d+78) ?_ (small (lowerDepth x s))
  rw [renLower]
  exact (done q.pf).raise (by omega)

theorem memOfIn (h : Hit Γ (uniform s) d) (a : Pf Γ (level s u) l)
    (i : Pf Γ (inLevelF x s) e) : Pf Γ (.mem x u) (max (max d l) e+130) := by
  have k := (h.values a).character x
  exact pad (ap k.right.pf (lowerOfIn h i)) (by omega)

theorem Ground.uniformAt (h : Ground Γ) (a : Pf Γ (ordinalFormula s) d) :
    Hit Γ (uniform s) (max (2^100+2) d+1) := by
  have z := levelAtDepth (0 : Fin (n+1))
  have m := (Hit.mk h.levels (by rw [depth]; omega)).atSlot s
  rw [renLevelAt] at m
  exact m.ap a

end Q5Bounds.Frontend.SetProof.Order.Compose
end

import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictTransfer
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupportGraph
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegress
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Restrict
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Seed.Support (Env)
open Order.AtRank (extra)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {r n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y z a b c : Fin n} {P Q : HF.Formula n}
  {σ : Fin r → Fin n} {i j l : Fin r} {p q : HF.Formula r} {v : HF.Formula (r+1)}

open private Seed.Support.openOrdered Seed.Support.partsOf Seed.Support.scope Seed.Support.witnesses
  from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupportPair
open Superhuge (subset mapOn)
open Seed.Support (orCases doubletonOut recordF)
variable {g t t' : Fin n}

private theorem doubleSubset (eq : Env Γ) (h : Pr Γ (doubleton x y z) 48)
    (l : Pr Γ (.mem x a) d) (r : Pr Γ (.mem y a) d) :
    Pr Γ (subset z a) (d+120) := by
  let H := HF.Formula.mem 0 z.succ
  let Θ := H::Γ.map (rename Fin.succ)
  have dt : Pr Θ (doubleton x.succ y.succ z.succ) 48 := extra H (h.subst Fin.succ)
  have q := doubletonOut dt (w:=0) (take (d:=0) List.mem_cons_self)
  have hl : Pr Θ (.mem x.succ a.succ) d := extra H (l.subst Fin.succ)
  have hr : Pr Θ (.mem y.succ a.succ) d := extra H (r.subst Fin.succ)
  have project (i : Fin (n+1)) (k : Pr Θ (.mem i a.succ) d) :
      Pr (.eq 0 i :: Θ) (.mem 0 a.succ) (d+32) := by
    have e := (eq.next H).push (.eq 0 i)
    have p : Pr (.eq 0 i :: Θ) (.eq 0 i) 0 := take List.mem_cons_self
    exact pad (ap (e.mem (e.symm p) (e.refl _)) (extra _ k)) (by omega)
  have u := orCases q (project _ hl) (project _ hr)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact u.impI.allI.enlarge (of_decide_eq_true rfl) (by omega)

private theorem rowStep (eq : Env Γ) (p : Pr Γ (power c t) 24)
    (s : Pr Γ (doubleton x y z) 48)
    (l : Pr Γ (.mem x c) 100) (r : Pr Γ (.mem y c) 100) :
    Pr Γ (.mem z t) 221 :=
  powerUse p (doubleSubset eq s l r)

private theorem rowMem (eq : Env Γ) (p : Pr Γ (power c t) 24)
    (q : Pr Γ (power t t') 24) (l : Pr Γ (.mem x c) 100) (r : Pr Γ (.mem y c) 100)
    (o : ordered x y z ∈ Γ) : Pr Γ (.mem z t') 600 := by
  let Θ := Seed.Support.scope Γ x y z
  let M := Seed.Support.witnesses x y z
  let e := (eq.next (ex M)).next M
  have lift {P : HF.Formula n} {d} (h : Pr Γ P d) :
      Pr Θ (rename Fin.succ (rename Fin.succ P)) d :=
    extra M ((extra (ex M) (h.subst Fin.succ)).subst Fin.succ)
  have parts := Seed.Support.partsOf (Γ:=Θ)
    (x:=x.succ.succ) (y:=y.succ.succ) (w:=z.succ.succ) (i:=1) (j:=0) List.mem_cons_self
  have pw : Pr Θ (power c.succ.succ t.succ.succ) 24 := lift p
  have qw : Pr Θ (power t.succ.succ t'.succ.succ) 24 := lift q
  have a := rowStep e pw parts.singleton (lift l) (lift l)
  have b := rowStep e pw parts.both (lift l) (lift r)
  have endrow := doubleSubset e parts.outer a b
  exact pad (Seed.Support.openOrdered (p:=.mem z t') o (powerUse qw endrow)
    (of_decide_eq_true rfl)) (by decide)

private theorem hit (eq : Env Γ) (p : Pr Γ (power c t) 24)
    (q : Pr Γ (power t t') 24) (h : Pr Γ (subset a c) 48) (k : Pr Γ (subset b c) 48)
    (o : Pr Γ (ex (ex (recordF z a b))) 51) : Pr Γ (.mem z t') 800 := by
  let M := recordF z a b
  let Δ := ex M::Γ.map (rename Fin.succ)
  let Θ := M::Δ.map (rename Fin.succ)
  have e := (eq.next (ex M)).next M
  have lift {P : HF.Formula n} {d} (w : Pr Γ P d) :
      Pr Θ (rename Fin.succ (rename Fin.succ P)) d :=
    extra M ((extra (ex M) (w.subst Fin.succ)).subst Fin.succ)
  have i : Pr Δ (ex M) 0 := take List.mem_cons_self
  have j : Pr Θ M 0 := take List.mem_cons_self
  have v := j.right (of_decide_eq_true rfl)
  have ord := v.right (of_decide_eq_true rfl)
  have la : Pr Θ (subset a.succ.succ c.succ.succ) 48 := lift h
  have lb : Pr Θ (subset b.succ.succ c.succ.succ) 48 := lift k
  have l : Pr Θ (.mem 1 c.succ.succ) 100 :=
    pad (ap (specialize la 1 (of_decide_eq_true rfl)) (j.left (of_decide_eq_true rfl))) (by decide)
  have r : Pr Θ (.mem 0 c.succ.succ) 100 :=
    pad (ap (specialize lb 0 (of_decide_eq_true rfl)) (v.left (of_decide_eq_true rfl))) (by decide)
  let O := ordered 1 0 z.succ.succ
  have u := rowMem (x:=1) (y:=0) (z:=z.succ.succ) (c:=c.succ.succ)
    (t:=t.succ.succ) (t':=t'.succ.succ) (e.push O) (extra O (lift p)) (extra O (lift q))
    (extra O l) (extra O r) List.mem_cons_self
  have b := i.exE (q:=.mem z.succ t'.succ) (u.inlineProof ord)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (o.exE (q:=.mem z t') b (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem graphSubset (eq : Env Γ) (p : Pr Γ (power c t) 24)
    (q : Pr Γ (power t t') 24) (h : Pr Γ (subset a c) 48) (k : Pr Γ (subset b c) 48)
    (o : Pr Γ (mapOn g a b) 0) : Pr Γ (subset g t') 806 := by
  let H := HF.Formula.mem 0 g.succ
  have lift {P : HF.Formula n} {d} (w : Pr Γ P d) :
      Pr (H::Γ.map (rename Fin.succ)) (rename Fin.succ P) d := extra H (w.subst Fin.succ)
  have m : Pr Γ (.all (.imp (.mem 0 g.succ)
      (ex (ex (recordF 0 a.succ b.succ))))) 48 :=
    (o.right (by intersection_bound)).right (by intersection_bound)
  have z := ap (extra H (m.fresh.enlarge (r:=R) (by unfold recordF; intersection_bound) le_rfl))
    (take (d:=0) List.mem_cons_self)
  have w := hit (z:=0) (a:=a.succ) (b:=b.succ) (c:=c.succ) (t:=t.succ) (t':=t'.succ)
    (eq.next H) (lift p) (lift q) (lift h) (lift k) z
  exact w.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem Assumptions.graph (s : Assumptions Γ U) (l : Pr Γ (.mem a U) 0)
    (r : Pr Γ (.mem b U) 0) (o : Pr Γ (mapOn g a b) 0) : Pr Γ (.mem g U) 1666 := by
  refine s.withCommon (d:=1466) l r (by rw [depth]; decide) ?_
  intro m Δ f i s' c hc la lb
  refine s'.withPower (d:=1286) hc (of_decide_eq_true rfl) ?_
  intro j Θ g' j' s'' t ht p
  refine s''.withPower (d:=1106) ht (of_decide_eq_true rfl) ?_
  intro v Ξ h h' s''' w hb q
  have m0 := move (Force.comp (Force.comp i j') h') o
  rw [Seed.mapOnRename] at m0
  exact s'''.subset (y:=h (g' (f g))) hb (graphSubset s'''.eq (g:=h (g' (f g))) (a:=h (g' (f a))) (b:=h (g' (f b))) (c:=h (g' c)) (t:=h t) (t':=w)
    (move h' p) q (move (Force.comp j' h') la) (move (Force.comp j' h') lb) m0)

theorem Guard.mapOn (a : k ≤ j.val) (b : k ≤ l.val) : Guard (mapOn i j l) i k := by
  intro n Γ U σ s v _ t
  rw [Seed.mapOnRename] at t
  exact pad (s.graph (v j a) (v l b) t) (by unfold guardCost; omega)

end Q5Bounds.Frontend.SetProof.Measure.Restrict
end

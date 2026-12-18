import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupportPair

/-! # Both coordinates of an entry of a map lie in the indicated sets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (mapOn)
open SetArithmetic (rename)
open Order.AtRank (extra)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {g i a j b w δ M : Fin n}

private theorem compare (h : Env Γ)
    (x : Pr Γ (ordered i a w) 24) (y : Pr Γ (ordered j b w) 48)
    (u : Pr Γ (.mem j δ) 24) (v : Pr Γ (.mem b M) 48) :
    Pr Γ (andF (.mem i δ) (.mem a M)) 537 := by
  let p := ordered i a w
  let q := ordered j b w
  have e := (h.push p).push q
  obtain ⟨ji,ba⟩ := e.injective (x:=j) (y:=b) (u:=i) (v:=a) (w:=w)
    List.mem_cons_self (.tail _ List.mem_cons_self)
  have k := ap (e.mem ji (e.refl δ)) (extra q (extra p u))
  have l := ap (e.mem ba (e.refl M)) (extra q (extra p v))
  have pair := k.andI l (by intersection_bound)
  exact (x.cut ((extra p y).cut pair)).enlarge (by intersection_bound) le_rfl

def recordF (w δ M : Fin n) : HF.Formula (n+2) :=
  andF (.mem 1 δ.succ.succ) (andF (.mem 0 M.succ.succ) (ordered 1 0 w.succ.succ))

private theorem recover (h : Env Γ) (x : Pr Γ (ordered i a w) 24)
    (t : Pr Γ (ex (ex (recordF w δ M))) 80) :
    Pr Γ (andF (.mem i δ) (.mem a M)) 633 := by
  let r := recordF w δ M
  let Δ := ex r :: Γ.map (rename Fin.succ)
  let Θ := r :: Δ.map (rename Fin.succ)
  have z : Pr Δ (ex r) 0 := take List.mem_cons_self
  have f : Pr Θ r 0 := take List.mem_cons_self
  unfold r recordF at f
  have v := f.right (by intersection_bound)
  have x' : Pr Θ (ordered i.succ.succ a.succ.succ w.succ.succ) 24 :=
    extra r ((extra (ex r) (x.subst Fin.succ)).subst Fin.succ)
  have p := compare (i:=i.succ.succ) (a:=a.succ.succ)
    (δ:=δ.succ.succ) (M:=M.succ.succ) (j:=1) (b:=0) ((h.next (ex r)).next r)
    x' (v.right (by intersection_bound)) (f.left (by intersection_bound))
    (v.left (by intersection_bound))
  have out : Pr Δ (andF (.mem i.succ δ.succ) (.mem a.succ M.succ)) 585 :=
    z.exE p (by unfold r recordF; intersection_bound) (by intersection_bound)
  exact t.exE (q:=andF (.mem i δ) (.mem a M)) out
    (by unfold recordF; intersection_bound) (by intersection_bound)

theorem Env.supported (h : Env Γ) (f : Pr Γ (mapOn g δ M) 0)
    (t : Pr Γ (entry g i a) 0) :
    Pr Γ (andF (.mem i δ) (.mem a M)) 681 := by
  let r := andF (ordered i.succ a.succ 0) (.mem 0 g.succ)
  let Δ := r :: Γ.map (rename Fin.succ)
  have b : Pr Δ r 0 := take List.mem_cons_self
  unfold r at b
  have m : Pr Γ (.all (.imp (.mem 0 g.succ)
      (ex (ex (recordF 0 δ.succ M.succ))))) 48 :=
    (f.right (by intersection_bound)).right (by intersection_bound)
  have z := m.fresh.enlarge (show _ ≤ R by unfold recordF; intersection_bound) le_rfl
  have c := ap (extra r z) (b.right (by intersection_bound))
  have out := recover (δ:=δ.succ) (M:=M.succ) (w:=0) (h.next r)
    (b.left (by intersection_bound)) (pad c (by decide))
  exact t.exE out (by intersection_bound) (by intersection_bound)

theorem Env.indices (h : Env Γ) (f : Pr Γ (mapOn g δ M) 0) :
    Pr Γ (indexed g δ) 715 := by
  let r := entry g.succ.succ 1 0
  let Δ := r :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have y : Env Δ := (h.fresh.fresh).push r
  have a : Pr Δ (mapOn g.succ.succ δ.succ.succ M.succ.succ) 0 :=
    extra r ((f.subst Fin.succ).subst Fin.succ)
  have v : Pr Δ (entry g.succ.succ 1 0) 0 := take List.mem_cons_self
  have z := (y.supported a v).left (by intersection_bound)
  exact z.impI.allI.allI.enlarge (by unfold r; intersection_bound) le_rfl

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end

import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureIntersection

/-! # Completeness of the seed measure

The separated set is first shown to lie in the measure by its image at
the seed. Its source equation gives a lower bound for every graph entry.
-/
noncomputable section

namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset both mapOn)
open SetArithmetic (rename)
open CodeInduction

variable {n m : Nat} {Γ : List (HF.Formula n)}
  {M D J s l k δ g c i a : Fin n}

private theorem underSlice (f : Pr Γ (sliced c D δ g) 24) :
    Pr (.mem 0 c.succ :: Γ.map (rename Fin.succ))
      (andF (.mem 0 D.succ) (inAll 0 δ.succ g.succ)) 51 := by
  have t := f.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have u := t.left (by intersection_bound)
  exact ap (u.weaken (fun _ j => .tail _ j)) (take (d:=0) List.mem_cons_self)

private theorem fromSlice (f : Pr Γ (sliced c D δ g) 24) : Pr Γ (subset c D) 81 := by
  have t := (underSlice f).left (by intersection_bound)
  exact t.impI.allI.enlarge (by intersection_bound) le_rfl

private theorem atEntry (f : Pr Γ (sliced c D δ g) 24) (y : Pr Γ (.mem i δ) 64)
    (v : Pr Γ (entry g i a) 0) : Pr Γ (subset c a) 87 := by
  let Δ := HF.Formula.mem 0 c.succ :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ r => .tail _ (List.mem_map_of_mem r)
  have t := (underSlice f).right (by intersection_bound)
  have u : Pr Δ (.imp (.mem i.succ δ.succ)
      (.all (.imp (entry g.succ.succ i.succ.succ 0) (.mem 1 0)))) 77 :=
    specialize t i.succ (by intersection_bound)
  have z := ap u (move j y)
  have b : Pr Δ (.imp (entry g.succ i.succ a.succ) (.mem 0 a.succ)) 80 :=
    specialize z a.succ (by intersection_bound)
  exact (ap b (move j v)).impI.allI.enlarge (by intersection_bound) le_rfl

private theorem allEntries (f : Pr Γ (sliced c D δ g) 24)
    (u : Pr Γ (indexed g δ) 48) : Pr Γ (belowEach c g) 97 := by
  let Δ := entry g.succ.succ 1 0 :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have e : Pr Δ (entry g.succ.succ 1 0) 0 := take List.mem_cons_self
  have s := u.fresh.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have b := ap (s.weaken (fun _ j => .tail _ j)) e
  have j : Pr Δ (sliced c.succ.succ D.succ.succ δ.succ.succ g.succ.succ) 24 :=
    ((f.subst Fin.succ).subst Fin.succ).weaken (fun _ i => .tail _ i)
  have y := atEntry (i:=1) (a:=0) j (pad b (by decide)) e
  exact y.impI.allI.allI.enlarge (by intersection_bound) le_rfl

private theorem Has.toBound (h : Has Γ M D J s l)
    (u : Pr Γ (indexed g δ) 48) (t : Pr Γ (atEach g δ J s) 166)
    (f : Pr Γ (ex (traced 0 D.succ δ.succ g.succ J.succ s.succ)) 48) :
    Pr Γ (lowerBound M g) 304 := by
  let r := traced 0 D.succ δ.succ g.succ J.succ s.succ
  let Δ := r :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ i => .tail _ (List.mem_map_of_mem i)
  have a : Pr Δ r 0 := take List.mem_cons_self
  unfold r at a
  have b := a.left (by intersection_bound)
  have z := a.right (by intersection_bound)
  have w := move j t
  rw [mapEach] at w
  have y := ap (ap z (h.map j).seed) w
  have mem := (h.map j).write (fromSlice b) y
  have ans := mem.andI (allEntries b (move j u)) (by intersection_bound)
  have out : Pr Δ (rename Fin.succ (lowerBound M g)) 256 :=
    pad (ans.exFresh (by intersection_bound)) (by decide)
  exact f.exE out (by intersection_bound) (by intersection_bound)

/-- Every genuine map to M on a member of k has a common lower bound in M. -/
theorem Has.complete (h : Has Γ M D J s l) (x : Pr Γ (intersection k M D J s) 0) :
    Pr Γ (Superhuge.complete M k) 1024 := by
  let Γ₁ := HF.Formula.mem 0 k.succ :: Γ.map (rename Fin.succ)
  have a : Pr Γ₁ (.mem 0 k.succ) 0 := take List.mem_cons_self
  have f := x.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have y := ap (f.weaken (fun _ j => .tail _ j)) a
  let Γ₂ := mapOn 0 1 M.succ.succ :: Γ₁.map (rename Fin.succ)
  have b : Pr Γ₂ (mapOn 0 1 M.succ.succ) 0 := take List.mem_cons_self
  have t := y.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have u := ap (t.weaken (fun _ j => .tail _ j)) b
  have v := ((h.fresh.push (.mem 0 k.succ)).fresh.push (mapOn 0 1 M.succ.succ))
  have z := v.toBound (g:=0) (δ:=1) (pad (u.left (by intersection_bound)) (by decide))
    (v.hitEach b) (pad (u.right (by intersection_bound)) (by decide))
  exact z.impI.allI.impI.allI.enlarge (by intersection_bound) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end

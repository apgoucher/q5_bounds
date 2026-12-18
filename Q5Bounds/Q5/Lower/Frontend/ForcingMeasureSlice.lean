import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSeed

/-! # Common proof of largeness for intersections, complements and cones -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset both notF)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open CodeInduction
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n d e : Nat} {Γ : List (HF.Formula n)} {M D J s l a b c : Fin n}
  {z : Slice} {p : HF.Formula n}

theorem Has.push (h : Has Γ M D J s l) (v : HF.Formula n) : Has (v :: Γ) M D J s l :=
  ⟨fun _ i => .tail _ (h.facts _ i)⟩

theorem Has.fresh (h : Has Γ M D J s l) :
    Has (Γ.map (rename Fin.succ)) M.succ D.succ J.succ s.succ l.succ :=
  h.map (f:=Fin.succ) (fun _ i => List.mem_map_of_mem i)

theorem selfSub (a : Fin n) (Γ : List (HF.Formula n)) : Pr Γ (subset a a) 6 := by
  have t : Pr (HF.Formula.mem 0 a.succ :: Γ.map (rename Fin.succ)) (.mem 0 a.succ) 0 :=
    take List.mem_cons_self
  exact t.impI.allI.enlarge (by measure_bound) le_rfl

theorem subTrans (x : Pr Γ (subset a b) d) (y : Pr Γ (subset b c) e) :
    Pr Γ (subset a c) (max d e+10) := by
  let Δ := HF.Formula.mem 0 a.succ :: Γ.map (rename Fin.succ)
  have z : Pr Δ (.mem 0 a.succ) 0 := take List.mem_cons_self
  have i := x.fresh.weaken (Θ:=Δ) (fun _ t => .tail _ t)
  have j := y.fresh.weaken (Θ:=Δ) (fun _ t => .tail _ t)
  exact (j.mp (i.mp z)).impI.allI.enlarge (by measure_bound) (by omega)

theorem Has.full (h : Has Γ M D J s l) : Pr Γ (.mem D M) 57 :=
  h.write (selfSub D Γ) h.seed

private theorem Has.sliceAt (h : Has Γ M D J s l) (z : Slice) (a b : Fin n)
    (aa : Pr Γ (subset a D) 128) (bb : Pr Γ (allowed z D l b) 128) :
    Pr Γ (ex (receipt z J.succ s.succ a.succ b.succ 0)) 132 := by
  have test : Pr Γ (slice z D J s l) 0 := by
    apply take
    apply h.facts
    refine .tail _ (.tail _ (.tail _ (.tail _ (.tail _ ?_))))
    cases z with
    | meet => exact List.mem_cons_self
    | complement => exact .tail _ List.mem_cons_self
    | cone => exact .tail _ (.tail _ List.mem_cons_self)
  have f := specialize test a (by cases z <;> measure_bound)
  simp only [rename,Line.rename_ex,mapReceipt,mapSub,mapAllowed] at f
  have g := specialize f b (by cases z <;> measure_bound)
  simp only [rename,Line.rename_ex,mapReceipt,mapSub,mapAllowed] at g
  exact pad (ap (ap g aa) bb) (by decide)

private theorem parts (f : Pr Γ (equation z c a b) 24) :
    Pr Γ (subset c a) 96 ∧ Pr Γ (every z c b) 96 := by
  let Δ := HF.Formula.mem 0 c.succ :: Γ.map (rename Fin.succ)
  have g : Pr (Γ.map (rename Fin.succ))
      (both (.mem 0 c.succ) (andF (.mem 0 a.succ) (literal z 0 b.succ))) 26 :=
    f.fresh.enlarge (by cases z <;> measure_bound) le_rfl
  have x : Pr Δ (.mem 0 c.succ) 0 := take List.mem_cons_self
  have u := ap ((g.left (by cases z <;> measure_bound)).weaken (fun _ i => .tail _ i)) x
  have i := u.left (by cases z <;> measure_bound)
  have j := u.right (by cases z <;> measure_bound)
  exact ⟨i.impI.allI.enlarge (by measure_bound) (by decide),
    j.impI.allI.enlarge (by cases z <;> measure_bound) (by decide)⟩

private theorem Has.fromReceipt (h : Has Γ M D J s l)
    (f : Pr Γ (receipt z J s a b c) 0)
    (xa : Pr Γ (subset a D) 128) (hitA : Pr Γ (hit J s a) 128)
    (hitB : Pr Γ (value z J s b) 128) :
    Pr Γ (.mem c M) 192 ∧ Pr Γ (subset c a) 96 ∧ Pr Γ (every z c b) 96 := by
  have p := parts (f.left (by cases z <;> measure_bound))
  have y := f.right (by cases z <;> measure_bound)
  have g := h.write (subTrans p.1 xa) (ap (ap y hitA) hitB)
  exact ⟨pad g (by decide),p⟩

/-- This stronger conclusion keeps the subset of the original argument
for all three slices. -/
def large (z : Slice) (M a b : Fin n) :=
  ex (andF (.mem 0 M.succ) (andF (subset 0 a.succ) (every z 0 b.succ)))

private theorem mapEvery (z : Slice) {m : Nat} (f : Fin n → Fin m) (c b : Fin n) :
    rename f (every z c b) = every z (f c) (f b) := by
  cases z <;> rfl

theorem Has.largeSlice (h : Has Γ M D J s l) (z : Slice) (a b : Fin n)
    (xa : Pr Γ (subset a D) 128) (hitA : Pr Γ (hit J s a) 128)
    (xb : Pr Γ (allowed z D l b) 128) (hitB : Pr Γ (value z J s b) 128) :
    Pr Γ (large z M a b) 304 := by
  have f := h.sliceAt z a b xa xb
  let r := receipt z J.succ s.succ a.succ b.succ 0
  let Δ := r :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ t => .tail _ (List.mem_map_of_mem t)
  have q := move i xa
  have u := move i hitA
  have v := move i hitB
  rw [mapSub] at q
  rw [mapHit] at u
  rw [mapValue] at v
  obtain ⟨hc,ca,cb⟩ := (h.map i).fromReceipt (z:=z) (c:=0) (take List.mem_cons_self) q u v
  have ans := hc.andI (ca.andI cb (by cases z <;> measure_bound)) (by cases z <;> measure_bound)
  have out : Pr Δ (rename Fin.succ (large z M a b)) 256 := by
    rw [large,Line.rename_ex]
    refine pad (Deriv.exI 0 (d:=216) ?_ ?_) (by decide)
    · simp only [Line.rename_and,rename,mapSub,mapEvery]
      exact ans
    · simp only [Line.rename_and,rename,mapSub,mapEvery]
      cases z <;> measure_bound
  exact f.exE out (by cases z <;> measure_bound)
    (by unfold large; cases z <;> measure_bound)

def witness (z : Slice) (M b : Fin n) :=
  ex (andF (.mem 0 M.succ) (every z 0 b.succ))

theorem forget (f : Pr Γ (large z M a b) 304) : Pr Γ (witness z M b) 352 := by
  let r := andF (.mem 0 M.succ) (andF (subset 0 a.succ) (every z 0 b.succ))
  let Δ := r :: Γ.map (rename Fin.succ)
  have v : Pr Δ r 0 := take List.mem_cons_self
  unfold r at v
  have h := v.left (by cases z <;> measure_bound)
  have w := (v.right (by cases z <;> measure_bound)).right (by cases z <;> measure_bound)
  have pair := h.andI w (by cases z <;> measure_bound)
  have out : Pr Δ (rename Fin.succ (witness z M b)) 96 := by
    rw [witness,Line.rename_ex]
    refine pad (Deriv.exI 0 (d:=72) ?_ ?_) (by decide)
    · simp only [Line.rename_and,rename,mapEvery]
      exact pair
    · simp only [Line.rename_and,rename,mapEvery]
      cases z <;> measure_bound
  exact f.exE out (by cases z <;> measure_bound)
    (by unfold witness; cases z <;> measure_bound)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end

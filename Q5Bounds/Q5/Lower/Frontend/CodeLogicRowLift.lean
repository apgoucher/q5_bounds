import Q5Bounds.Q5.Lower.Frontend.CodeRowTests

/-! # Lifting binary deductions through the assignment guards -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Quantified
open Children (D cap answer lift)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

def every (g p : HF.Formula (n+1)) : HF.Formula n := .all (g.imp p)

def existsIn (g p : HF.Formula (n+1)) : HF.Formula n := ex (andF g p)

structure Step (p q r : HF.Formula n) (j d : Nat) : Prop where
  first : depth p ≤ j
  second : depth q ≤ j
  out : depth r ≤ j
  run {Γ : List (HF.Formula n)} {h : Nat} : D Γ p h → D Γ q h → D Γ r (h+d)

theorem Step.applyAt (a : Step p q r j d) (x : D Γ p h) (y : D Γ q e) :
    D Γ r (max h e+d) :=
  a.run (x.enlarge le_rfl (le_max_left ..)) (y.enlarge le_rfl (le_max_right ..))

theorem applyImp (p q : HF.Formula n) (hp : depth p ≤ 805) (hq : depth q ≤ 805) :
    Step (p.imp q) p q 810 1 := by
  refine ⟨by rw [depth]; omega,by omega,by omega,?_⟩
  intro Γ h f x
  exact (f.mp x).enlarge (max_le le_rfl le_rfl) (by omega)

theorem useImp (p q : HF.Formula n) (hp : depth p ≤ 805) (hq : depth q ≤ 805) :
    Step p (p.imp q) q 810 1 := by
  obtain ⟨i,j,k,u⟩ := applyImp p q hp hq
  exact ⟨j,i,k,fun x f => u f x⟩

theorem room {p : HF.Formula n} (h : depth p ≤ 2000) : price p ≤ cap := by
  unfold price cap
  omega

private theorem room64 {p : HF.Formula n} (h : depth p ≤ 2000) : price p + 64 ≤ cap := by
  unfold price cap
  omega

theorem ax (i : p ∈ Γ) : D Γ p 0 := (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl

theorem push (q : HF.Formula n) (u : D Γ p h) : D (q :: Γ) p h :=
  u.weaken fun _ i => .tail _ i

theorem ap (u : D Γ (p.imp q) d) (v : D Γ p e) : D Γ q (max d e+1) :=
  (u.mp v).enlarge (max_le le_rfl le_rfl) le_rfl

theorem introAt (a : D (p :: Γ) q d) (hp : depth p ≤ 1000) (hq : depth q ≤ 1000) :
    D Γ (p.imp q) (d+2) := by
  exact a.impI.enlarge (max_le le_rfl (room (by rw [depth]; omega))) le_rfl

variable {g x y z : HF.Formula (n+1)}

theorem everyDepth (hg : depth g ≤ j) (hx : depth x ≤ j) :
    depth (every g x) ≤ j+2 := by
  simp only [every,depth]
  omega

theorem existsDepth (hg : depth g ≤ j) (hx : depth x ≤ j) :
    depth (existsIn g x) ≤ j+6 := by
  simp only [existsIn,depth_ex,depth_and]
  omega

private theorem fresh (a : D Γ (every g x) h) (hx : depth (every g x) ≤ 2000) :
    D (Γ.map (rename Fin.succ)) (g.imp x) (h+2) :=
  a.fresh.enlarge (max_le le_rfl (room hx)) le_rfl

theorem Step.everywhere (a : Step x y z j d) (hg : depth g ≤ j) (small : j ≤ 1000) :
    Step (every g x) (every g y) (every g z) (j+2) (d+9) := by
  have b := everyDepth hg a.first
  have c := everyDepth hg a.second
  have o := everyDepth hg a.out
  refine ⟨b,c,o,?_⟩
  intro Γ h u v
  have pick {t : HF.Formula (n+1)} (f : D Γ (every g t) h)
      (ht : depth (every g t) ≤ j+2) : D (g :: Γ.map (rename Fin.succ)) t (h+3) :=
    (ap (push g (fresh f (ht.trans (by omega)))) (ax List.mem_cons_self)).enlarge le_rfl (by omega)
  have t := a.run (pick u b) (pick v c)
  have k := introAt t (hg.trans small) (a.out.trans small)
  exact k.allI.enlarge (max_le le_rfl (room (o.trans (by omega)))) (by omega)

private theorem openPair (a : Step x y z j d) (hg : depth g ≤ j) (small : j ≤ 1000)
    (u : D Γ (every g x) h) :
    D (andF g y :: Γ.map (rename Fin.succ)) g 24 ∧
    D (andF g y :: Γ.map (rename Fin.succ)) z (h+27+d) := by
  have size : depth (andF g y) ≤ 2000 := by
    have := a.second
    rw [depth_and]
    omega
  have t : D (andF g y :: Γ.map (rename Fin.succ)) (andF g y) 0 := ax List.mem_cons_self
  have l := t.left (room size)
  have r := t.right (room size)
  have f := push (andF g y) (fresh u ((everyDepth hg a.first).trans (by omega)))
  exact ⟨l,a.run ((ap f l).enlarge le_rfl (by omega)) (r.enlarge le_rfl (by omega))⟩

theorem Step.mixed (a : Step x y z j d) (hg : depth g ≤ j) (small : j ≤ 1000) :
    Step (every g x) (existsIn g y) (existsIn g z) (j+6) (d+120) := by
  have b := existsDepth hg a.second
  have c := existsDepth hg a.out
  refine ⟨(everyDepth hg a.first).trans (by omega),b,c,?_⟩
  intro Γ h u v
  obtain ⟨l,r⟩ := openPair a hg small u
  have m : depth (andF g z) ≤ 2000 := by rw [existsIn,depth_ex] at c; omega
  have t := (l.andI r (room m)).exFresh (room (c.trans (by omega)))
  exact (v.exE (q:=existsIn g z) t (room64 (b.trans (by omega)))
    (room64 (c.trans (by omega)))).enlarge le_rfl (by omega)

theorem Step.finish (a : Step x y (rename Fin.succ r) j d)
    (hg : depth g ≤ j) (small : j ≤ 1000) :
    Step (every g x) (existsIn g y) r (j+6) (d+80) := by
  have b := existsDepth hg a.second
  have c := a.out
  rw [depth_rename] at c
  refine ⟨(everyDepth hg a.first).trans (by omega),b,c.trans (by omega),?_⟩
  intro Γ h u v
  have t := (openPair a hg small u).2
  exact (v.exE (q:=r) t (room64 (b.trans (by omega)))
    (room64 (c.trans (by omega)))).enlarge le_rfl (by omega)

theorem raise (g : HF.Formula (n+1)) (hg : depth g ≤ 800)
    (a : D Γ p d) (hp : depth p ≤ 800) :
    D Γ (every g (rename Fin.succ p)) (d+6) := by
  apply (push g (a.subst Fin.succ)).impI.allI.enlarge _ le_rfl
  simp only [price,cap,depth,depth_rename]
  omega

end Row.Quantified
end Q5Bounds.Frontend.SetProof
end

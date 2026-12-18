import Q5Bounds.Q5.Lower.Frontend.CodeAddSeedBase

/-! # Single-entry arithmetic graphs

Specialize the witness elimination in CodeOrderDecode to a pair of codes
for the same first coordinate. Membership in a singleton forces them equal,
so their second coordinates agree. The sole entry is then constructed by
the four uses of Pairing for {x}, {x,y}, {{x},{x,y}}, and its singleton.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact seedF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}

private def support (x y w i j : Fin n) :=
  andF (doubleton x x i) (andF (doubleton x y j) (doubleton i j w))

private def witnesses (x y w : Fin n) : HF.Formula (n+2) :=
  support x.succ.succ y.succ.succ w.succ.succ 1 0

private def scope (Γ : List (HF.Formula n)) (x y w : Fin n) :=
  witnesses x y w :: (ex (witnesses x y w) :: Γ.map (rename Fin.succ)).map (rename Fin.succ)

private theorem scopeEnv (h : Env Γ) (x y w : Fin n) : Env (scope Γ x y w) :=
  (h.next (ex (witnesses x y w))).next (witnesses x y w)

private theorem scopeMem (a : p ∈ Γ) (x y w : Fin n) :
    rename Fin.succ (rename Fin.succ p) ∈ scope Γ x y w :=
  .tail _ (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem a)))

private theorem openOrdered (a : Pf Γ (ordered x y w) 24)
    (b : Pf (scope Γ x y w) (rename Fin.succ (rename Fin.succ p)) d)
    (r : price p + 64 ≤ K) (room : 24 ≤ d) : Pf Γ p (d+96) := by
  have t : Pf Γ (ex (ex (witnesses x y w))) 24 := a
  have k : Pf (ex (witnesses x y w) :: Γ.map (rename Fin.succ))
      (ex (witnesses x y w)) 0 := get List.mem_cons_self
  have r' : price (rename Fin.succ p) + 64 ≤ K := by rw [price,depth_rename]; exact r
  exact pad (t.exE (q:=p) (k.exE (q:=rename Fin.succ p) b (of_decide_eq_true rfl) r')
    (of_decide_eq_true rfl) r) (by omega)

private theorem partsOf {i j : Fin n} (a : support x y w i j ∈ Γ) :
    Parts Γ x y w i j := by
  have t : Pf Γ (andF (doubleton x x i) (andF (doubleton x y j) (doubleton i j w))) 0 :=
    get a
  have b := t.right (of_decide_eq_true rfl)
  exact ⟨pad (t.left (of_decide_eq_true rfl)) (by decide),
    b.left (of_decide_eq_true rfl), b.right (of_decide_eq_true rfl)⟩

private theorem compare (h : Env Γ) (a : Pf Γ (ordered x y w) 24)
    (b : Pf Γ (ordered x z u) 24) (same : Pf Γ (.eq w u) 120) :
    Pf Γ (.eq y z) 432 := by
  let Δ := scope Γ x y w
  let Θ := scope Δ x.succ.succ z.succ.succ u.succ.succ
  have k : Env Θ := scopeEnv (scopeEnv h x y w) x.succ.succ z.succ.succ u.succ.succ
  have left : Parts Θ x.succ.succ.succ.succ y.succ.succ.succ.succ
      w.succ.succ.succ.succ 3 2 :=
    partsOf (scopeMem (Γ:=Δ) (p:=witnesses x y w) List.mem_cons_self
      x.succ.succ z.succ.succ u.succ.succ)
  have right : Parts Θ x.succ.succ.succ.succ z.succ.succ.succ.succ
      u.succ.succ.succ.succ 1 0 := partsOf List.mem_cons_self
  have eq₁ : Pf Δ (.eq w.succ.succ u.succ.succ) 120 := raise _ (raise _ same)
  have eq₂ : Pf Θ (.eq w.succ.succ.succ.succ u.succ.succ.succ.succ) 120 :=
    raise _ (raise _ eq₁)
  have i : Pf Δ (ordered x.succ.succ z.succ.succ u.succ.succ) 24 :=
    raise _ (raise _ b)
  refine openOrdered (p:=.eq y z) (d:=336) a ?_ (of_decide_eq_true rfl) (by decide)
  exact openOrdered (p:=.eq y.succ.succ z.succ.succ) (d:=240) i (left.right right k eq₂) (of_decide_eq_true rfl) (by decide)

private theorem compareMembers {g i j : Fin n} (h : Env Γ)
    (sing : Pf Γ (doubleton w w g) 48)
    (left : Pf Γ (andF (ordered x y i) (.mem i g)) 0)
    (right : Pf Γ (andF (ordered x z j) (.mem j g)) 0) : Pf Γ (.eq y z) 432 := by
  have l := singletonOut sing (left.right (of_decide_eq_true rfl))
  have r := singletonOut sing (right.right (of_decide_eq_true rfl))
  have eq : Pf Γ (.eq i j) 120 := pad (h.trans l (h.symm r)) (by decide)
  exact compare (x:=x) (y:=y) (z:=z) (w:=i) (u:=j)
    h (left.left (of_decide_eq_true rfl)) (right.left (of_decide_eq_true rfl)) eq

private theorem equalEntries {g : Fin n} (h : Env Γ)
    (sing : Pf Γ (doubleton w w g) 48)
    (a : Pf Γ (entry g x y) 0) (b : Pf Γ (entry g x z) 0) :
    Pf Γ (.eq y z) 528 := by
  let p := andF (ordered x.succ y.succ 0) (.mem 0 g.succ)
  let Δ := p :: Γ.map (rename Fin.succ)
  let q := andF (ordered x.succ.succ z.succ.succ 0) (.mem 0 g.succ.succ)
  let Θ := q :: Δ.map (rename Fin.succ)
  have e : Env Θ := (h.next p).next q
  have i : Pf Θ (doubleton w.succ.succ w.succ.succ g.succ.succ) 48 :=
    raise q (raise p sing)
  have left : Pf Θ (andF (ordered x.succ.succ y.succ.succ 1) (.mem 1 g.succ.succ)) 0 :=
    raise q (get (Γ:=Δ) (p:=p) (d:=0) List.mem_cons_self)
  have right : Pf Θ q 0 := get List.mem_cons_self
  have out := compareMembers (x:=x.succ.succ) (y:=y.succ.succ) (z:=z.succ.succ) (i:=1) (j:=0)
    e i left right
  have b' : Pf Δ (ex q) 0 := raise p b
  have body : Pf Δ (.eq y.succ z.succ) 480 :=
    Deriv.exE (p:=q) (q:=.eq y.succ z.succ) b' out (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact Deriv.exE (p:=p) (q:=.eq y z) a body (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem finish {m : Nat} {Δ : List (HF.Formula m)}
    {p q : HF.Formula (m+3)}
    (b : Pf (q :: p :: ((Δ.map (rename Fin.succ)).map (rename Fin.succ)).map
        (rename Fin.succ)) (.eq 1 0) 528)
    (hp : depth p ≤ 100) (hq : depth q ≤ 100) :
    Pf Δ (.all (.all (.all (.imp p (.imp q (.eq 1 0)))))) 544 := by
  apply b.impI.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price, depth, K, cap]
  omega

theorem Env.singleFunctional {g : Fin n} (h : Env Γ)
    (sing : Pf Γ (doubleton w w g) 48) : Pf Γ (functional g) 544 := by
  let p := entry g.succ.succ.succ 2 1
  let q := entry g.succ.succ.succ 2 0
  have e := ((h.fresh.fresh.fresh).push p).push q
  have i : Pf _ (doubleton w.succ.succ.succ w.succ.succ.succ g.succ.succ.succ) 48 :=
    extra q (extra p (((sing.subst Fin.succ).subst Fin.succ).subst Fin.succ))
  have a := equalEntries (x:=2) (y:=1) (z:=0) (g:=g.succ.succ.succ) (w:=w.succ.succ.succ)
    e i (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact finish (Δ:=Γ) (p:=p) (q:=q) a (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.AddSeed
end

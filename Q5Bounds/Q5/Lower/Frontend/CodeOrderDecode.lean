import Q5Bounds.Q5.Lower.Frontend.CodeOrderDoubleton

/-! # Decoding Kuratowski pairs in the set proof -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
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

private def support (x y w i j : Fin n) :=
  andF (doubleton x x i) (andF (doubleton x y j) (doubleton i j w))

private def witnesses (x y w : Fin n) : HF.Formula (n+2) :=
  support x.succ.succ y.succ.succ w.succ.succ 1 0

private def scope (Γ : List (HF.Formula n)) (x y w : Fin n) :=
  witnesses x y w :: (ex (witnesses x y w) :: Γ.map (rename Fin.succ)).map (rename Fin.succ)

private theorem scopeEnv (h : EqEnv Γ) (x y w : Fin n) : EqEnv (scope Γ x y w) :=
  (h.next (ex (witnesses x y w))).next (witnesses x y w)

private theorem scopeMem (a : p ∈ Γ) (x y w : Fin n) :
    rename Fin.succ (rename Fin.succ p) ∈ scope Γ x y w :=
  .tail _ (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem a)))

private theorem openOrdered (a : ordered x y w ∈ Γ)
    (b : Pf (scope Γ x y w) (rename Fin.succ (rename Fin.succ p)) d)
    (r : price p + 64 ≤ K) : Pf Γ p (d+96) := by
  have t : Pf Γ (ex (ex (witnesses x y w))) 0 := get a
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

theorem EqEnv.components (h : EqEnv Γ) (a : ordered x y w ∈ Γ) (b : ordered u v w ∈ Γ) :
    Pf Γ (andF (.eq x u) (.eq y v)) 472 := by
  let Δ := scope Γ x y w
  let Θ := scope Δ u.succ.succ v.succ.succ w.succ.succ
  have k : EqEnv Θ := scopeEnv (scopeEnv h x y w) u.succ.succ v.succ.succ w.succ.succ
  have left : Parts Θ x.succ.succ.succ.succ y.succ.succ.succ.succ
      w.succ.succ.succ.succ 3 2 :=
    partsOf (scopeMem (Γ:=Δ) (p:=witnesses x y w) List.mem_cons_self
      u.succ.succ v.succ.succ w.succ.succ)
  have right : Parts Θ u.succ.succ.succ.succ v.succ.succ.succ.succ
      w.succ.succ.succ.succ 1 0 := partsOf List.mem_cons_self
  have out := (left.first right k).andI (left.second right k) (of_decide_eq_true rfl)
  have i : ordered u.succ.succ v.succ.succ w.succ.succ ∈ Δ := scopeMem b x y w
  refine openOrdered (d:=376) a ?_ (of_decide_eq_true rfl)
  exact openOrdered (d:=280) i out (of_decide_eq_true rfl)

theorem EqEnv.injective (h : EqEnv Γ) (a : ordered x y w ∈ Γ) (b : ordered u v w ∈ Γ) :
    Pf Γ (.eq x u) 496 ∧ Pf Γ (.eq y v) 496 :=
  ⟨(h.components a b).left (of_decide_eq_true rfl),
    (h.components a b).right (of_decide_eq_true rfl)⟩

private theorem compareAt (s x y : Fin n) :
    rename (three s x y) (relationF (0 : Fin 3) 1 2) = relationF s x y :=
  renameRelation _ _ _ _

theorem EqEnv.decode (h : EqEnv Γ) (s : Fin n)
    (a : ordered x y w ∈ Γ) (b : ordered u v w ∈ Γ) :
    Pf Γ ((relationF s u v).imp (relationF s x y)) 5125 := by
  obtain ⟨ux,vy⟩ := h.injective b a
  have k : ∀ i, Pf Γ (.eq (three s u v i) (three s x y i)) 496 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact pad (h.refl s) (by decide)
    · exact ux
    · exact vy
  have t := dep_relation (0 : Fin 3) 1 2
  have c := h.substitute (relationF (0 : Fin 3) 1 2) (t.trans (by decide))
    (three s u v) (three s x y) k
  rw [compareAt,compareAt] at c
  exact pad c (Nat.add_le_add_left (Nat.mul_le_mul_left 12 t) (496+69))

theorem decodeBound (a : Equality Ω) :
    Pf (base 6 Ω) ((ordered 1 2 3).imp ((ordered 4 5 3).imp
      ((relationF 0 4 5).imp (relationF 0 1 2)))) 5129 := by
  have h := ((a.atBase 6).push (ordered 1 2 3)).push (ordered 4 5 3)
  have t := h.decode (w:=3) (x:=1) (y:=2) (u:=4) (v:=5) 0
    (.tail _ List.mem_cons_self) List.mem_cons_self
  apply t.impI.impI.enlarge _ le_rfl
  have p : depth (ordered (1 : Fin 7) 2 3) ≤ 60 := by decide
  have q : depth (ordered (4 : Fin 7) 5 3) ≤ 60 := by decide
  have r := dep_relation (0 : Fin 7) 4 5
  have s := dep_relation (0 : Fin 7) 1 2
  simp only [price,depth,K]
  omega

theorem decode (a : Equality Ω) :
    Pf (base 6 Ω) ((ordered 1 2 3).imp ((ordered 4 5 3).imp
      ((relationF 0 4 5).imp (relationF 0 1 2)))) (2^230) :=
  pad (decodeBound a) (by decide)

def Composition (Ω : List (HF.Formula 1)) :=
  Pf (base 4 Ω) ((atHeight 0).imp ((relationF 0 1 2).imp
    ((relationF 0 2 2).imp ((relationF 0 2 3).imp (relationF 0 1 3))))) (2^230)

theorem rules (a : Equality Ω) (c : Composition Ω) : Rules Ω := ⟨decode a,c⟩

end Q5Bounds.Frontend.SetProof.Order
end

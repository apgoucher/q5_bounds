import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryMember

/-! # Equivariance of the full restricted translation

Membership follows from equality and the action on active children. At an implication,
lift the condition that tests the target, reverse the comparison for
the premise, and use it in its original direction for the conclusion.
At a universal quantifier, lift the actual target name. A high name
can be moved even when all the initial parameters are fixed. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open Decide
variable {n m r d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q : Fin n}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
attribute [local irreducible] Force.tr

def cost (a : HF.Formula r) : Nat := 33*T + 2^220 * (depth a + 1)

private theorem small (w : Site n) (p : Fin n) (σ : Fin r → Fin n) (h : depth u ≤ 9000) :
    depth (tr w p σ u) ≤ 40000 := by
  have a : depth (tr w p σ u) ≤ 86+4*depth u := by
    unfold tr; exact Line.Ground.depth_bound ..
  omega

private theorem link (s : depth u ≤ 9000)
    (body : Pf (tr w p σ u :: Γ) (tr w q τ u) d) :
    Pf Γ ((tr w p σ u).imp (tr w q τ u)) (d+2) := by
  have a := small w p σ s
  have b := small w q τ s
  apply body.impI.enlarge _ le_rfl
  rw [price,depth]
  unfold Force.K; omega

private theorem reindex (w : Site n) (p : Fin n) (σ : Fin r → Fin n)
    (f : Fin n → Fin m) (u : HF.Formula r) :
    rename f (tr w p σ u) = tr (w.map f) (f p) (f ∘ σ) u := by
  rw [tr,Line.Ground.renameTranslate]
  unfold tr
  rfl

theorem transfer {R : Relation} (L : Incidence R) (a : R Γ w p q σ τ)
    (s : depth u ≤ 9000) :
    Pf Γ ((tr w p σ u).imp (tr w q τ u)) (cost u) := by
  induction u generalizing n with
  | bot =>
    apply pad (link (d:=0) s ?_) (by unfold cost T; omega)
    unfold tr
    exact get List.mem_cons_self
  | eq i j => exact pad (L.eq a i j) (by unfold cost; omega)
  | mem i j => exact pad (L.member a i j) (by unfold cost; omega)
  | imp b c ih jh =>
    rw [depth] at s
    have sm : depth (b.imp c) ≤ B+4 := by rw [depth]; unfold B; omega
    let z := max (cost b) (cost c) + 16
    let D := tr w p σ (b.imp c) :: Γ
    have i : Force.extend id Γ D := addContext _ _
    have g : Pf D (tr w p σ (b.imp c)) 0 := get List.mem_cons_self
    apply pad (link (d:=z+2^218+10) (by rw [depth]; omega) ?_)
      (by unfold z cost; rw [depth]; omega)
    apply belowI (d:=z+2^218) sm
    intro m Δ f j t vt tq h
    have e := comp i j
    refine L.below (d:=z) (L.reindex a e) vt tq
      (small _ _ _ (u:=c) (by omega)) (by unfold z cost; omega) ?_
    intro k Θ l k' y vy yp rel
    rw [reindex]
    have x := ap (ih (L.flip rel) (by omega)) (carryTr k' h)
    have y' := Force.mp (e:=cost b+2) sm (carryTr (comp j k') g)
      (pad vy (by unfold cost T; omega)) (pad yp (by unfold cost T; omega))
      (pad x (by unfold cost T; omega))
    exact pad (ap (jh rel (by omega)) y') (by unfold z; omega)
  | all b ih =>
    rw [depth] at s
    have sm : depth (.all b) ≤ B+4 := by rw [depth]; unfold B; omega
    let D := tr w p σ (.all b) :: Γ
    have i : Force.extend id Γ D := addContext _ _
    have g : Pf D (tr w p σ (.all b)) 0 := get List.mem_cons_self
    apply pad (link (d:=cost b+10+2^218+6) (by rw [depth]; omega) ?_)
      (by unfold cost; rw [depth]; omega)
    apply forallI (d:=cost b+10+2^218) sm
    intro m Δ f j y ly
    refine L.name (d:=cost b+10) (L.reindex a (comp i j)) ly
      (small _ _ _ (u:=b) (by omega)) (by unfold cost; omega) ?_
    intro k Θ l k' x lx rel
    rw [reindex,show l ∘ Fin.cases y (f ∘ τ) = Fin.cases (l y) (l ∘ (f ∘ τ))
      from funext (Fin.cases rfl fun _ => rfl)]
    have b' := Force.allE sm (carryTr (comp j k') g) lx
    exact pad (ap (ih rel (by omega)) b') (by unfold cost T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
end

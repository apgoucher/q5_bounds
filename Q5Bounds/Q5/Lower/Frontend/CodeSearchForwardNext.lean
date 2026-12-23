import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardNextBase
import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardAdvance

/-! # Using the ground predecessor in the forced advance

The only operation-specific ground step left here is to identify the
output of the final successor or sum. Its proof can use the ground
advance and uniqueness. The intermediate checks need no equality
assumptions beyond those already in CheckRules. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open Decide.Numericity (CheckRules)
open DecoderArithmetic.Values (value valueSize)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {i j u t : Fin n} {P : HF.Formula n} {G : HF.Formula 3}

open GroundMatrix.Terms
open GroundMatrix.Translation (S)

/-- Identify the final edge from the old graph, the new graph and the index step. -/
def Peel (Γ : List (HF.Formula n)) (R G : HF.Formula 3) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {a i b v c}, Pf Δ (number a) T → Pf Δ (number v) T →
      Pf Δ (rel R a i v) 24 → Pf Δ (VonNeumannArithmetic.successor i b) 512 → Pf Δ (rel R a b c) T →
      Pf Δ (rel G v a c) (2^250)

/-- Forward comparison for the final edge of the update. -/
def Transfer (Γ : List (HF.Formula n)) (w : Site n) (G : HF.Formula 3) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p σ τ}, Pf Δ (Force.valid (w.map f) p) T → Args Δ (w.map f) σ τ →
      Pf Δ (rename σ G) T → Pf Δ (tr (w.map f) p τ G) d

theorem Transfer.last (t : Transfer Γ w G d) (s : depth G ≤ 200) (l : 2^250 ≤ d)
    (e : Force.extend f Γ Δ) {p : Fin m} {σ τ : Fin 3 → Fin m}
    (vp : Pf Δ (Force.valid (w.map f) p) T) (a : Args Δ (w.map f) σ τ)
    (g : Pf Δ (rename σ G) (2^250)) : Pf Δ (tr (w.map f) p τ G) (d+3) := by
  have j := addContext Δ (rename σ G)
  have out : Pf (rename σ G :: Δ) (tr (w.map f) p τ G) d :=
    t (Force.comp e j) (Order.extra _ vp) (a.map j) (get List.mem_cons_self)
  apply (g.cut out).enlarge _ (by omega)
  have u := trDepth s (w.map f) p τ
  simp only [price,depth,K,depth_rename]; omega

private def Advance (Γ : List (HF.Formula n)) (w : Site n) (R G : HF.Formula 3)
    (p : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {x j u y z}, Pf Δ (Force.valid (w.map f) (f p)) T →
      Pf Δ (named (w.map f) x) T → Pf Δ (named (w.map f) j) T →
      Pf Δ (named (w.map f) u) T → Pf Δ (named (w.map f) y) T →
      Pf Δ (named (w.map f) z) T →
      Pf Δ (tr (w.map f) (f p) (three x j u) R) (d+3) →
      Pf Δ (tr (w.map f) (f p) (three j x y) Successor.R) (d+3) →
      Pf Δ (tr (w.map f) (f p) (three u x z) G) (d+3) →
      Pf Δ (tr (w.map f) (f p) (three x y z) R) (d+33)

private theorem applyNext (r : CheckRules Γ w) (s : depth R ≤ 200)
    (k : depth G ≤ 200) (l : 2^250 ≤ d) (peel : Peel Γ R G) (last : Transfer Γ w G d)
    (adv : Advance Γ w R G p d) (old : Pf Γ (value R a i) (2^250))
    (vp : Pf Γ (Force.valid w p) T) (ih : Pf Γ (earlier R w p a x b) 0)
    (args : Args Γ w (three a b c) (three x y z)) (g : Pf Γ (rel R a b c) T)
    (ib : Pf Γ (.mem i b) 512) (ni : Pf Γ (number i) 512) (sb : Pf Γ (VonNeumannArithmetic.successor i b) 512) :
    Pf Γ (tr w p (three x y z) R) (d+183) := by
  apply withPrior (d:=d+33) r s ni old (trDepth s _ _ _) (by omega)
  intro m Δ f e v j u graph ij vu
  have q := mapArgs e args
  have ax : Point Δ (w.map f) (f a) (f x) := ⟨q.num 0,q.live 0,q.check 0⟩
  have by' : Point Δ (w.map f) (f b) (f y) := ⟨q.num 1,q.live 1,q.check 1⟩
  have cz : Point Δ (w.map f) (f c) (f z) := ⟨q.num 2,q.live 2,q.check 2⟩
  have v₀ := carryValid e vp
  have e₀ := mapEarlier e ih
  have i₀ : Pf Δ (.mem (f i) (f b)) 512 := carry e ib
  have s₀ : Pf Δ (VonNeumannArithmetic.successor (f i) (f b)) 512 := carry e sb
  have prev := useEarlier s e₀ (pad i₀ (by decide)) (ax.args ij vu) (pad graph (by decide))
  have index := Successor.low (r.map e) v₀ (ij.args ax by') (pad s₀ (by decide))
  have edge := peel e ax.num vu.num graph s₀ (mapRel e g)
  rw [rel] at edge
  have out := last.last k l e v₀ (vu.args ax cz) edge
  have z₀ := adv e v₀ ax.live ij.live vu.live by'.live cz.live
    (pad prev (by unfold T; omega)) (pad index (by omega)) out
  rw [tr,Line.Ground.renameTranslate,SetArithmetic.three_map]
  unfold tr at z₀
  exact z₀

theorem nextAdd (r : CheckRules Γ w) (peel : Peel Γ S.add Successor.R)
    (law : Pf Γ (tr w p Fin.elim0 Addition.advanceF) (84*T))
    (old : Pf Γ (value S.add a i) (2^250))
    (vp : Pf Γ (Force.valid w p) T) (ih : Pf Γ (earlier S.add w p a x b) 0)
    (args : Args Γ w (three a b c) (three x y z)) (g : Pf Γ (rel S.add a b c) T)
    (ib : Pf Γ (.mem i b) 512) (ni : Pf Γ (number i) 512) (sb : Pf Γ (VonNeumannArithmetic.successor i b) 512) :
    Pf Γ (tr w p (three x y z) S.add) (86*T) := by
  have size : depth S.add ≤ 200 :=
    (AddAdvance.graphDepth (0 : Fin 3) 1 2).le.trans (by decide)
  have small : depth Successor.R ≤ 200 := of_decide_eq_true rfl
  have last : Transfer Γ w Successor.R (84*T) := by
    intro m Δ f e p σ τ v a t
    exact pad (Successor.low (r.map e) v a t) (by decide)
  have adv : Advance Γ w S.add Successor.R p (84*T) := by
    intro m Δ f e x j u y z v hx hj hu hy hz prev idx out
    have t := carryTr e law
    rw [show f ∘ Fin.elim0 = Fin.elim0 from funext (fun i => i.elim0)] at t
    exact pad (advanceAdd (r.map e).data.order v hx hj hu hy hz t prev idx out) (by decide)
  exact pad (applyNext r size small (by decide) peel last adv old vp ih args g ib ni sb) (by decide)

theorem nextMul (r : CheckRules Γ w) (peel : Peel Γ S.mul S.add)
    (last : Transfer Γ w S.add (90*T))
    (law : Pf Γ (tr w p Fin.elim0 Multiplication.advanceF) (84*T))
    (old : Pf Γ (value S.mul a i) (2^250))
    (vp : Pf Γ (Force.valid w p) T) (ih : Pf Γ (earlier S.mul w p a x b) 0)
    (args : Args Γ w (three a b c) (three x y z)) (g : Pf Γ (rel S.mul a b c) T)
    (ib : Pf Γ (.mem i b) 512) (ni : Pf Γ (number i) 512) (sb : Pf Γ (VonNeumannArithmetic.successor i b) 512) :
    Pf Γ (tr w p (three x y z) S.mul) (94*T) := by
  have size : depth S.mul ≤ 200 :=
    (MulAdvance.productDepth (0 : Fin 3) 1 2).le.trans (by decide)
  have small : depth S.add ≤ 200 :=
    (AddAdvance.graphDepth (0 : Fin 3) 1 2).le.trans (by decide)
  have adv : Advance Γ w S.mul S.add p (90*T) := by
    intro m Δ f e x j u y z v hx hj hu hy hz prev idx out
    have t := carryTr e law
    rw [show f ∘ Fin.elim0 = Fin.elim0 from funext (fun i => i.elim0)] at t
    exact pad (advanceMul (r.map e).data.order v hx hj hu hy hz t prev idx out) (by decide)
  exact pad (applyNext r size small (by decide) peel last adv old vp ih args g ib ni sb) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end

import Q5Bounds.Q5.Lower.Frontend.CodeSearchGroundAt
import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardSeed
import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardCases

/-! # Zero case for the ground induction on the two arithmetic graphs

The forced seed law uses the check of the left operand (for a sum) or
of zero (for a product). Ground uniqueness identifies that operand with
the given output. Congruence changes the name in the output position
alone, including when two of the three ground slots coincide. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_rename)
open SetArithmetic (rename two three)
open DecoderArithmetic.Values (Data rel renRel)
open GroundMatrix.Terms
open Atoms.EqLogic (eqAt)
open private CodeInduction.Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b c x y z u : Fin n} {R : HF.Formula 3}
attribute [local irreducible] Force.tr checkAt rel

open private Zero.compare from Q5Bounds.Q5.Lower.Frontend.CodeSearchZero

theorem moveOutput {i : Fin n}
    (r : CheckRules Γ w) (v : Pf Γ (Force.valid w p) T)
    (small : depth R ≤ 200) (args : Args Γ w (three a b c) (three x y z))
    (l : Pf Γ (named w u) T) (chk : Pf Γ (checkAt u i) T)
    (eq : Pf Γ (.eq i c) (T+4))
    (start₀ : Pf Γ (tr w p (three x y u) R) (max (80*T) (80*T)+16)) :
    Pf Γ (tr w p (three x y z) R) (85*T) := by
  have h := pad v (Nat.le_add_right T 64)
  have m := ap (Same.fromGround r v chk (show Pf Γ (checkAt z c) T from args.check 2)) eq
  have e : Congruence Γ w := r.data.congruence
  have l₂ : ∀ i, Pf Γ (named w (three x y z i)) (T+64) :=
    fun i => pad (args.live i) (by decide)
  have l₁ : ∀ i, Pf Γ (named w (three x y u i)) (T+64) :=
    Fin.cases (l₂ 0) (Fin.cases (l₂ 1) (Fin.cases (pad l (by decide)) fun i => i.elim0))
  have link : ∀ i, Pf Γ (eqAt w p (three x y u i) (three x y z i)) (2^248) :=
    Fin.cases (Congruence.refl e h (l₂ 0)) (Fin.cases (Congruence.refl e h (l₂ 1))
      (Fin.cases (pad m (by decide)) fun i => i.elim0))
  have a₀ := e.relate h l₁ l₂ link
  have q := a₀.transfer r.data.order e le_rfl h (u:=R) (small.trans (by decide))
  exact pad (ap q start₀) (by unfold T; omega)

theorem initialAdd (s : Iteration.Opening.Data Γ)
    (r : CheckRules Γ w) (h : Decide.Numericity.Facts Γ w) (v : Pf Γ (Force.valid w p) T)
    (args : Args Γ w (three a b c) (three x y z)) (out : Pf Γ (rel symbols.add a b c) T)
    (b₀ : Pf Γ (empty b) 0) (seed : Pf Γ (tr w p Fin.elim0 Addition.seedF) (80*T)) :
    Pf Γ (tr w p (three x y z) symbols.add) (85*T) := by
  have num := NumberLaws.readCheck h v (args.num 0) (args.check 0) (args.live 0)
  have cmp := Zero.compare (a:=b) (τ:=fun _ : Fin 1 => y) r h.closed v (args.live 1) (args.check 1)
  have emp := ap cmp.1 b₀
  have k := seedAdd (x:=x) (y:=y) r.data.order v (args.live 0) (args.live 1)
    seed num (pad emp (by decide))
  exact moveOutput (i:=a) (u:=x) r v DecoderArithmetic.Values.addSize args
    (args.live 0) (args.check 0) (zeroAdd s (args.num 0) b₀ out) k

theorem initialMul (s : Iteration.Opening.Data Γ)
    (r : CheckRules Γ w) (h : Decide.Numericity.Facts Γ w) (v : Pf Γ (Force.valid w p) T)
    (args : Args Γ w (three a b c) (three x y z)) (out : Pf Γ (rel symbols.mul a b c) T)
    (b₀ : Pf Γ (empty b) 0) (seed : Pf Γ (tr w p Fin.elim0 Multiplication.seedF) (80*T)) :
    Pf Γ (tr w p (three x y z) symbols.mul) (85*T) := by
  have num := NumberLaws.readCheck h v (args.num 0) (args.check 0) (args.live 0)
  have cmp := Zero.compare (a:=b) (τ:=fun _ : Fin 1 => y) r h.closed v (args.live 1) (args.check 1)
  have emp := ap cmp.1 b₀
  have k := seedMul (x:=x) (y:=y) r.data.order v (args.live 0) (args.live 1)
    seed num (pad emp (by decide))
  exact moveOutput (i:=b) (u:=y) r v DecoderArithmetic.Values.mulSize args
    (args.live 1) (args.check 1) (zeroMul s (args.num 0) b₀ out) k

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end

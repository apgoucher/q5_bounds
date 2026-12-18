import Q5Bounds.Q5.Lower.Frontend.ForcingSignedPoint
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedAt

/-! Results of linked set constructions are read uniformly at every point of the two boxes. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc

open Q5Bounds.Frontend.SetProof.Order (added extra)

variable {φ ψ σ τ : Fin r → Fin n} {a b : HF.Formula r}
    {t : HF.Formula (r+1)} {χ : Fin (r+1) → Fin n}

theorem relMap (p : HF.Formula r) (U : Fin n) (ρ : Fin r → Fin n) (g : Fin n → Fin m) :
    rename g (rel p U ρ) = rel p (g U) (g ∘ ρ) := by
  induction p generalizing m n with
  | bot | eq | mem => rfl
  | imp p q ih jh => rw [rel,rename,ih,jh,rel]
  | all p ih =>
    rw [rel,rename,rename,rename,ih,rel]
    refine congrArg HF.Formula.all (congrArg (HF.Formula.imp _) (congrArg (rel p (g U).succ) ?_))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

def Truth (Γ : List (HF.Formula n)) (U : Fin n) (φ : Fin r → Fin n)
    (a : HF.Formula r) (R : Fin n) : Prop :=
  ∀ {m k} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Absolute.Box Δ (f U) k → Order.pairLaw m ∈ Δ → ∀ x (σ : Fin r → Fin m),
    Pf Δ (.mem x (f U)) k → (∀ j, Pf Δ (.mem (σ j) (f U)) k) →
    (∀ j, Reads Δ (f (φ j)) x (σ j) k) →
    Reading Δ (rel a (f U) σ) (.mem x (f R)) (128+2*depth a) (k+2^18*(depth a+1))

theorem Truth.map (h : Truth Γ U φ a R) (j : Force.extend f Γ Δ) :
    Truth Δ (f U) (f ∘ φ) a (f R) :=
  fun i => h (Force.comp j i)

def Build : Prop :=
  ∀ {n m d h} {Γ : List (HF.Formula n)} {e H U V},
    Scope Γ e H U V h → ∀ (a : HF.Formula m) {φ ψ : Fin m → Fin n},
    depth a ≤ 1024 → m+depth a ≤ 2048 →
    (∀ j, Pf Γ (entry e (φ j) (ψ j)) h) →
    (∀ {r} {Δ : List (HF.Formula r)} {f : Fin n → Fin r}, Force.extend f Γ Δ →
      ∀ R R', Pf Δ (entry (f e) R R') h →
      Truth Δ (f U) (f ∘ φ) a R → Truth Δ (f V) (f ∘ ψ) a R' →
      Pf Δ .bot d) →
    Pf Γ .bot (max h d + mass a * 2^34)

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end

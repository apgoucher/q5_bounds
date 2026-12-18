import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterSupply
import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterExtract
import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveFilter
import Q5Bounds.Q5.Lower.Frontend.CodeJointClose

/-! # From low enough tags to a named forced separation witness

Only the choice of the bounding set L and the projection of active
instances to tags in that bound remain as predicate-specific input.
The bound may depend on the current five names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Decide
variable {W κ U b M : Fin n} {f : Fin n → Fin m}

def Targets (Γ : List (HF.Formula n)) (w : Site n) (M : Fin n) (P : HF.Formula 5) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ : Fin 5 → Fin m, (∀ i, Pf Δ (named (w.map f) (τ i)) 512) →
    (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
      ∀ L, Pf Θ (.mem L (g (f M))) (2^220) →
      Low Θ ((w.map f).map g) L (g (τ 0)) (g ∘ Select.tail τ) P →
      Pf Θ .bot (50*T)) → Pf Δ .bot (53*T)

theorem Targets.map (u : Targets Γ w M P) (i : Force.extend f Γ Δ) :
    Targets Δ (w.map f) (f M) P := fun j => u (comp i j)

theorem offersAt (a : FamilySite.Data Γ w W κ U b M)
    (pair : Order.pairLaw n ∈ Γ) (unions : Atoms.Equation.Unions Γ)
    (o : Force.Preorder Γ w) (d : Force.Laws Γ w) (s : depth P ≤ 9000)
    (back : Order.closed n (law P) ∈ Γ) (u : Targets Γ w M P)
    (i : Force.extend f Γ Δ) (τ : Fin 5 → Fin m)
    (live : ∀ j, Pf Δ (named (w.map f) (τ j)) 512)
    (k : ∀ {r} {Θ : List (HF.Formula r)} {g : Fin m → Fin r}, Force.extend g Δ Θ →
      ∀ h, Pf Θ (named ((w.map f).map g) h) (2^230) →
      Select.Filtered Θ ((w.map f).map g) (g (τ 0)) h (g ∘ Select.tail τ) P →
      Pf Θ .bot (49*T)) : Pf Δ .bot (54*T) := by
  apply pad (u i τ live ?_) (by decide)
  intro r Θ g j L l h
  let Y := (w.map f).map g
  let B := spec P (Y.map Fin.succ) L.succ (g (τ 0)).succ (Fin.succ ∘ g ∘ Select.tail τ) 0
  have e := Order.added B Θ
  have z : Pf (B :: Θ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have ij := comp i j
  have ijk := comp ij e
  have F := a.map ijk
  have y := Foundation.carryName (comp j e) (live 0)
  have m := Live.ofFilter F (Graph.carryPair ijk pair) (unions.map ijk)
    s z (rows F s y z) (carry e l)
  have t := filtered F.high.ground.equality (o.map ijk) (d.map ijk) s z (h.map e)
  have c := k (comp j e) 0 (pad m (by decide)) t
  have x := separate s (DecoderArithmetic.Values.closedMap ij back) Y L (g (τ 0))
    (g ∘ Select.tail τ)
  change Pf Θ (ex B) 18 at x
  apply pad (x.exE (q:=.bot) c ?_ (of_decide_eq_true rfl)) (by decide)
  have := chooseDepth s Y L (g (τ 0)) (g ∘ Select.tail τ)
  change price (choose P Y L (g (τ 0)) (g ∘ Select.tail τ)) + 64 ≤ K
  unfold price K; omega

theorem offers (a : FamilySite.Data Γ w W κ U b M)
    (pair : Order.pairLaw n ∈ Γ) (unions : Atoms.Equation.Unions Γ)
    (o : Force.Preorder Γ w) (d : Force.Laws Γ w) (s : depth P ≤ 9000)
    (back : Order.closed n (law P) ∈ Γ) (u : Targets Γ w M P) :
    Select.Offers Γ w P := by
  intro m Δ f i τ live k
  exact pad (offersAt a pair unions o d s back u i τ live k) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end

import Q5Bounds.Q5.Lower.Frontend.CodeJointHeadChoice
import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterOffers

/-! # The common level for all five slots of a separation instance

Both the level and the names are available before selecting any fresh
condition. The remaining operation is projection of an active row and
its predicate. It may use the limit-stage clause at the chosen level.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Order.Compose
open Force (T)
variable {r₀ k : Nat} {U h α β : Fin n}

open GraphKit.Orders (limitStage regularF edgeF)
open Source.Forcing.Realize (cofinalHeads goodHead)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {P : HF.Formula 5}

private theorem short (τ : Fin k → Fin n) (inside : ∀ i, Pf Γ (.mem (τ i) L) (2^120))
    (body : ∀ {Ξ : List (HF.Formula n)}, Force.extend id Γ Ξ →
      (∀ i, Pf Ξ (.mem (τ i) L) 0) → Pf Ξ .bot (50*T)) :
    Pf Γ .bot (2^120+50*T) := by
  let B := List.ofFn (fun i => HF.Formula.mem (τ i) L)
  have i : Force.extend id Γ (B ++ Γ) :=
    Atoms.EqLogic.keep (fun _ r => List.mem_append.mpr (.inr r))
  have e := body i (fun j => get (List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))))
  apply e.supplyAll le_rfl
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact inside j
  exact get h

theorem five (a : FamilySite.Data Γ w W κ U b M) (s : Family.Laws Γ)
    (p : Pf Γ (cofinal b) 48)
    (τ : Fin 5 → Fin n) (live : ∀ j, Pf Γ (named w (τ j)) 512)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c L, Level Δ (f b) (f M) c L →
      (∀ j, Pf Δ (.mem (f (τ j)) L) 0) → Pf Δ .bot (50*T)) :
    Pf Γ .bot (51*T+528) := by
  refine Atoms.Equation.openOne (q:=.bot) (e:=51*T+480) (NumberCases.obtainZero s.nums.seed)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ i e
  apply gather (d:=0) (z:=0) (a.map i) (s.map i).pair e (Fin.succ ∘ τ)
    (fun j => Foundation.carryName i (live j))
  intro l Θ f j h low old
  have k := comp i j
  apply choose (a.map k).high (carryCofinal k p) low
  intro r Ξ g t c L v rise
  refine short (L:=L) (g ∘ f ∘ Fin.succ ∘ τ) ?_ ?_
  · have h := (a.map (comp k t)).high.below v.small
    intro x
    have u := mono h.ground h.ordinal h.existsLevel rise (Rank.carryIn t (old x))
    exact pad (memOfIn (v.frame.ground.uniformAt (ordOfReg v.frame.reg)) v.frame.lev u)
      (by decide)
  · intro Ψ u hx
    exact body (comp (comp k t) u) c L (v.map u) hx

/-- The predicate-specific input at a common head. The level is fixed
before opening the `Low` continuation and extends over all its refinements. -/
def Project (Γ : List (HF.Formula n)) (w : Site n) (b M : Fin n) (P : HF.Formula 5) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ (c L : Fin m) (τ : Fin 5 → Fin m), Level Δ (f b) (f M) c L →
      (∀ j, Pf Δ (named (w.map f) (τ j)) 512) → (∀ j, Pf Δ (.mem (τ j) L) 0) →
      Filter.Low Δ (w.map f) L (τ 0) (Select.tail τ) P

theorem targets (a : FamilySite.Data Γ w W κ U b M) (s : Family.Laws Γ)
    (p : Pf Γ (cofinal b) 48) (u : Project Γ w b M P) : Filter.Targets Γ w M P := by
  intro m Δ f i τ live k
  apply pad (five (a.map i) (s.map i) (carryCofinal i p) τ live ?_) (by decide)
  intro l Θ g j c L lev inside
  exact k j L (pad lev.inside (by decide))
    (u (comp i j) c L (g ∘ τ) lev (fun t => Foundation.carryName j (live t)) inside)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
end

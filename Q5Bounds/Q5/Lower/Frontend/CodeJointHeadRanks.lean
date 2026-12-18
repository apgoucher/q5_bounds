import Q5Bounds.Q5.Lower.Frontend.CodeJointLive

/-! # A common rank for a finite family of live names

Start at the given κ below b. For a new name x open a bound α on the
ranks of its members. Regularity gives t below b strictly above α and
the previous rank. The level at t contains x by its defining equation.
It contains all the old names by monotonicity. Repeat once per name,
using two existential eliminations per step.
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

theorem addOne (a : FamilySite.Data Γ w W κ U b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (empty z) 0) (lx : Pf Γ (named w x) 512) (i : Pf Γ (.mem h b) 24)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t, Pf Δ (.mem t (f b)) 24 → Pf Δ (.mem (f h) t) 48 →
      Pf Δ (inLevelF (f x) t) (2^100+256) → Pf Δ .bot (51*T+d)) :
    Pf Γ .bot (51*T+d+96) := by
  let P := andF (.mem 0 b.succ) (bounded x.succ 0)
  let Q := andF (.mem 0 b.succ.succ) (andF (.mem h.succ.succ 0) (.mem 1 0))
  have j := Order.added P Γ
  have k := Order.added Q (P :: Γ.map (rename Fin.succ))
  have ij := comp j k
  have l := (a.high.values.character x).left.ap (Live.toHigh a lx)
  have p := Live.boundTwo (c:=z.succ) (a.map j) (Graph.carryPair j pair)
    (carry j e) (carry j i) l.opened.left.pf
  have r := Hit.mk p (of_decide_eq_true rfl)
  have old := carry k l.opened.right.pf
  rw [renBounded] at old
  have layer := (a.map ij).high.below r.opened.left.pf
  have u := fromLower layer.ground layer.ordinal layer.existsLevel
    (lowerOfBound r.opened.right.right.pf old)
  have q := body ij 0 r.opened.left.pf r.opened.right.left.pf u
  have w' := r.elim (p:=.bot) (e:=51*T+d) (done q) (of_decide_eq_true rfl)
  have j' := l.elim (p:=.bot) (e:=max (2^123+351) (51*T+d)+48)
    (done w') (of_decide_eq_true rfl)
  exact pad j' (by unfold T; omega)

def Gather (Γ : List (HF.Formula n)) (b : Fin n) (τ : Fin k → Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ h, Pf Δ (.mem h (f b)) 24 →
    (∀ j, Pf Δ (inLevelF (f (τ j)) h) (2^110+1024*k)) → Pf Δ .bot d

theorem gather (a : FamilySite.Data Γ w W κ U b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (empty z) 0) (τ : Fin k → Fin n) (live : ∀ i, Pf Γ (named w (τ i)) 512)
    (body : Gather Γ b τ (51*T+d)) : Pf Γ .bot (51*T+d+96*k) := by
  induction k generalizing d with
  | zero => exact body (Force.sameContext Γ) κ a.rise (fun j => j.elim0)
  | succ k ih =>
    apply pad (ih (d:=d+96) (τ ∘ Fin.succ) (fun i => live i.succ) ?_) (by omega)
    intro m Δ f i h small old
    apply addOne (z:=f z) (d:=d) (a.map i) (Graph.carryPair i pair) (carry i e)
      (Foundation.carryName i (live 0)) small
    intro l Θ g j t low rise new
    apply body (comp i j) t low
    intro r
    refine Fin.cases ?_ (fun v => ?_) r
    · exact pad new (by omega)
    have layer := (a.map (comp i j)).high.below low
    exact pad (mono layer.ground layer.ordinal layer.existsLevel rise
      (Rank.carryIn j (old v))) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
end

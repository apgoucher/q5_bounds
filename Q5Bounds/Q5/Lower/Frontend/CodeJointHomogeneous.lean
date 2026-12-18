import Q5Bounds.Q5.Lower.Frontend.CodeJointBounded
import Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
import Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedBase
import Q5Bounds.Q5.Lower.Frontend.CodeJointDense
import Q5Bounds.Q5.Lower.Frontend.CodeJointMember
import Q5Bounds.Q5.Lower.Frontend.CodeJointHeadTargets

/-! # Restricting the label to a common regular level

The arithmetic inputs are gone from the order problem. Comparison only
concerns a small label. Homogeneity only concerns forcing atoms,
extensions, and the two directions of the action on names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open private Select.useLive from Q5Bounds.Q5.Lower.Frontend.CodeJointMember
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {b M L U W κ q t r c : Fin n} {f : Fin n → Fin m}
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 5}

def Homogeneous (Γ : List (HF.Formula n)) (w : Site n) (b M : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ c L q r, Head.Level Δ (f b) (f M) c L → LowTag.Cut Δ q c L r →
      Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (Force.valid (w.map f) r) 512 →
      Pf Δ (.mem r L) (2^108) → Pf Δ (edge (w.map f) q r) (2^239) →
      ∀ τ : Fin 5 → Fin m, (∀ i, Pf Δ (named (w.map f) (τ i)) 512) →
        (∀ i, Pf Δ (.mem (τ i) L) (2^120)) → Symmetry.Dense Δ (w.map f) q r τ

theorem Homogeneous.map (h : Homogeneous Γ w b M) (j : Force.extend f Γ Δ) :
    Homogeneous Δ (w.map f) (f b) (f M) := fun i => h (comp j i)

theorem Homogeneous.project (h : Homogeneous Γ w b M)
    (a : CheckRank.Frame Γ b M) (o : Order.Frame Γ b w.carrier w.order)
    (pair : Order.pairLaw n ∈ Γ) (d : Force.Laws Γ w) (z : NameClosure Γ w)
    (j : Order.closed n LowTag.law ∈ Γ) (s : depth P ≤ 9000)
    (τ : Fin 5 → Fin n) (l : Head.Level Γ b M c L)
    (live : ∀ i, Pf Γ (named w (τ i)) 512) (low : ∀ i, Pf Γ (.mem (τ i) L) (2^120)) :
    Filter.Projected Γ w L (τ 0) (Select.tail τ) P := by
  intro m Δ f i q t v act tl X sm go
  have nt := z i q (f (τ 0)) t v (Foundation.carryName i (live 0)) act
  -- Save liveness once, before passing to the smaller order.
  have j' := Force.addContext Δ (named (w.map f) t)
  have i' := comp i j'
  have u := l.map i'
  have law := DecoderArithmetic.Values.closedMap i' j
  apply pad (Select.useLive (k:=40*T+2^108+48) nt (sm.trans (by decide)) (by decide) ?_)
    (by decide)
  apply pad (LowTag.withProjection (d:=40*T) (w:=w.map f) u.frame (a.map i') u.small
    (o.map i') (Graph.carryPair i' pair) law (Order.extra _ v) sm ?_) (by decide)
  intro k Θ g b' r cut small vr qr
  have bis := comp j' b'
  have e := comp i bis
  have fresh := carryValid bis v
  have comparison : Activity.Compare Θ (w.map (g ∘ f)) (g (f L)) (g q) r :=
    cut.compare (w:=w.map (g ∘ f)) (a.map e) (l.map e).small (o.map e) (Graph.carryPair e pair)
  have move := h e _ _ _ _ (l.map e) cut fresh vr small qr
  let σ : Fin 5 → Fin k := Fin.cases (g t) ((g ∘ f) ∘ Select.tail τ)
  have dense : Symmetry.Dense Θ (w.map (g ∘ f)) (g q) r σ := move σ
    (Fin.cases (Foundation.carryName b' (get List.mem_cons_self))
      (fun x => Foundation.carryName e (live x.succ)))
    (Fin.cases (pad (carry bis tl) (by decide)) (fun x => carry e (low x.succ)))
  exact go bis r (pad small (by decide)) vr qr comparison
    (Symmetry.descend (Force.Laws.map d e) dense vr (s.trans (by decide)))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end

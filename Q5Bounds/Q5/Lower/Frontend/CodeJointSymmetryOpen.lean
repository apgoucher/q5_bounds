import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryUse
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryOrder
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryOperate

/-! # Discharging the four witnesses after the common refinement test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}
open Order.Compose (Hit)
variable {L D z : Fin n}

theorem temporaryBounds (σ : Fin r → Fin n)
    (inside : ∀ i, Pf Γ (.mem (σ i) L) (2^120))
    (body : ∀ {Ξ : List (HF.Formula n)}, Force.extend id Γ Ξ →
      (∀ i, Pf Ξ (.mem (σ i) L) 0) → Pf Ξ .bot d) :
    Pf Γ .bot (2^120+d) := by
  let B := List.ofFn (fun i => HF.Formula.mem (σ i) L)
  have i : Force.extend id Γ (B ++ Γ) :=
    Atoms.EqLogic.keep (fun _ r => List.mem_append.mpr (.inr r))
  have e := body i (fun j => get (List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))))
  apply e.supplyAll le_rfl
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact inside j
  exact get h

def Produce (Γ : List (HF.Formula n)) (w : Site n) (M L p q : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (edge (w.map f) t (f q)) 512 →
    Pf Δ (witnesses (w.map f) (f M) (f L) (f p) t) (36*T)

theorem withWitnesses (a : Pf Γ (witnesses w M L p t) (36*T))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ F H q z, Hit Δ (jointFacts (w.map f) (f M) (f L) (f p) (f t) F H q z) 0 →
        Pf Δ .bot (36*T+20000)) : Pf Γ .bot (36*T+20200) := by
  let v := Prepared.shiftSlots n 4
  let P := jointFacts (w.map v) (v M) (v L) (v p) (v t) 3 2 1 0
  have i : Force.extend v Γ (P :: Γ.map (rename v)) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have h := body i 3 2 1 0 ⟨get List.mem_cons_self,factsSize ..⟩
  exact pad (Prepared.openBlock (n:=n) (m:=4) (u:=P) (v:=.bot)
    a h (witnessesPrice ..) (of_decide_eq_true rfl)) (by decide)

theorem produceWith
    (action : ∀ {k} {Θ : List (HF.Formula k)} {f : Fin n → Fin k}, Force.extend f Γ Θ →
      ∀ F H, Laws Θ (w.map f) (f M) F H → Action Θ (w.map f) (f M) F H)
    (s : Produce Γ w M L p q) (old : ∀ i, Pf Γ (.mem (σ i) L) (2^120)) :
    Compatible Γ w M p q σ := by
  intro m Δ f i t vt tq go
  apply pad (d:=2^120+(36*T+20200)) _ (by decide)
  apply temporaryBounds (L:=f L) (f ∘ σ) (fun j => carry i (old j))
  intro Ξ j small
  apply withWitnesses (s (comp i j) t (carryValid j vt) (carryEdge j tq))
  intro k Θ g h F H p' z a
  have pair := a.right.right.right.right.right.right
  have e := comp j h
  have z' := a.right.right
  refine go e F H p' z (action (comp i e) F H (allRules pair))
    (bounds pair.left (by decide) (pad a.left.pf (by decide))) ?_
    (pad a.right.left.pf (by decide)) (pad z'.left.pf (by decide))
    (pad z'.right.left.pf (by decide)) (pad z'.right.right.left.pf (by decide))
  intro l
  exact bounds pair.right.left (by decide)
    (fixAt a.right.right.right.right.right.left (by decide) (carry h (small l)))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end

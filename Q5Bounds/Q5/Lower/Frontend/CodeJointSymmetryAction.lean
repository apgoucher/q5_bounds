import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryEq
import Q5Bounds.Q5.Lower.Frontend.CodeJointDense

/-! # Using two involutions on an actual forcing site

The condition graph and the name graph are chosen together. Reversing
a matched pair uses the other entry of the same graph. A lifted name
adds one slot while all other entries remain unchanged. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}

/-- The entries in both directions are saved at the same cost. -/
structure Swap (Γ : List (HF.Formula n)) (M F x y : Fin n) : Prop where
  left : Pf Γ (.mem x M) (2^120)
  right : Pf Γ (.mem y M) (2^120)
  forward : Pf Γ (entry F x y) (2^225)
  back : Pf Γ (entry F y x) (2^225)

theorem Swap.flip (a : Swap Γ M F x y) : Swap Γ M F y x :=
  ⟨a.right,a.left,a.back,a.forward⟩

theorem Swap.map (a : Swap Γ M F x y) (i : Force.extend f Γ Δ) :
    Swap Δ (f M) (f F) (f x) (f y) :=
  ⟨carry i a.left,carry i a.right,carry i a.forward,carry i a.back⟩

structure Setup (Γ : List (HF.Formula n)) (w : Site n) (B M : Fin n) : Prop where
  frame : CheckRank.Frame Γ B M
  pair : Order.pairLaw n ∈ Γ
  zero : Pf Γ (ex (empty 0)) 512
  image : Order.closed n law ∈ Γ
  data : Foundation.Data Γ w
  closed : NameClosure Γ w

theorem Setup.map (a : Setup Γ w B M) (i : Force.extend f Γ Δ) :
    Setup Δ (w.map f) (f B) (f M) :=
  ⟨a.frame.map i,Graph.carryPair i a.pair,carry i a.zero,
   DecoderArithmetic.Values.closedMap i a.image,a.data.map i,NameClosure.map a.closed i⟩

/-- Only single refinements, names, active children and one side of a
certificate need to be considered. No forced formula is an input. -/
structure Action (Γ : List (HF.Formula n)) (w : Site n) (M F H : Fin n) : Prop where
  side : Side Γ w M F H
  child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p q x a y b, Swap Δ (f M) (f F) p q → Swap Δ (f M) (f H) x a →
    Swap Δ (f M) (f H) y b → Pf Δ (Force.valid (w.map f) p) 512 →
    Pf Δ (Force.valid (w.map f) q) 512 →
    Pf Δ ((Atoms.EqLogic.active (w.map f) p x y).imp (Atoms.EqLogic.active (w.map f) q a b)) (32*T)
  below : ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p q t, Swap Δ (f M) (f F) p q →
    Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (Force.valid (w.map f) q) 512 →
    Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (edge (w.map f) t q) 512 →
    ∀ X, depth X ≤ 40000 → 32*T ≤ d →
    (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
      ∀ s, Pf Θ (Force.valid (w.map (g ∘ f)) s) 512 →
      Pf Θ (edge (w.map (g ∘ f)) s (g p)) 512 →
      Swap Θ (g (f M)) (g (f F)) s (g t) → Pf Θ (rename g X) d) → Pf Δ X (d+2^218)
  name : ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ y, Pf Δ (named (w.map f) y) 512 → ∀ X, depth X ≤ 40000 → 32*T ≤ d →
    (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
      ∀ x, Pf Θ (named (w.map (g ∘ f)) x) 512 →
      Swap Θ (g (f M)) (g (f H)) x (g y) → Pf Θ (rename g X) d) → Pf Δ X (d+2^218)

theorem Action.map (s : Action Γ w M F H) (i : Force.extend f Γ Δ) :
    Action Δ (w.map f) (f M) (f F) (f H) :=
  ⟨Side.map s.side i,fun j => s.child (comp i j),fun j => s.below (comp i j),
    fun j => s.name (comp i j)⟩

structure Context (Γ : List (HF.Formula n)) (w : Site n) (B M F H p q : Fin n)
    (σ τ : Fin r → Fin n) : Prop where
  facts : Setup Γ w B M
  action : Action Γ w M F H
  cond : Swap Γ M F p q
  args : ∀ i, Swap Γ M H (σ i) (τ i)
  src : Pf Γ (Force.valid w p) 512
  dst : Pf Γ (Force.valid w q) 512
  fromName : ∀ i, Pf Γ (named w (σ i)) 512
  toName : ∀ i, Pf Γ (named w (τ i)) 512

theorem Context.flip (a : Context Γ w B M F H p q σ τ) :
    Context Γ w B M F H q p τ σ :=
  ⟨a.facts,a.action,a.cond.flip,fun i => (a.args i).flip,a.dst,a.src,a.toName,a.fromName⟩

theorem Context.map (a : Context Γ w B M F H p q σ τ) (i : Force.extend f Γ Δ) :
    Context Δ (w.map f) (f B) (f M) (f F) (f H) (f p) (f q) (f ∘ σ) (f ∘ τ) :=
  ⟨a.facts.map i,a.action.map i,a.cond.map i,fun j => (a.args j).map i,carryValid i a.src,
    carryValid i a.dst,fun j => Foundation.carryName i (a.fromName j),
    fun j => Foundation.carryName i (a.toName j)⟩

def paired : Relation := fun Γ w p q σ τ => ∃ B M F H, Context Γ w B M F H p q σ τ

theorem incidence : Incidence paired where
  reindex := by
    rintro n m r Γ Δ f w p q σ τ ⟨B,M,F,H,h⟩ i
    exact ⟨_,_,_,_,h.map i⟩
  flip := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩
    exact ⟨_,_,_,_,h.flip⟩
  below := by
    rintro n r d Γ w p q t σ τ X ⟨B,M,F,H,h⟩ v e s l go
    refine h.action.below (sameContext Γ) p q t h.cond h.src h.dst v e X s l ?_
    intro m Δ f i u a b c
    have k := h.map i
    exact go i u a b ⟨_,_,_,_,k.facts,k.action,c,k.args,a,carryValid i v,k.fromName,k.toName⟩
  name := by
    rintro n r d Γ w p q y σ τ X ⟨B,M,F,H,h⟩ vy s l go
    refine h.action.name (sameContext Γ) y vy X s l ?_
    intro m Δ f i x vx c
    have k := h.map i
    exact go i x vx ⟨_,_,_,_,k.facts,k.action,k.cond,Fin.cases c k.args,k.src,k.dst,
      Fin.cases vx k.fromName,Fin.cases (Foundation.carryName i vy) k.toName⟩
  validity := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩
    exact h.src
  live := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩
    exact h.fromName
  data := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩
    exact h.facts.data
  closed := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩
    exact h.facts.closed
  eq := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩ i j
    have t : Match Γ w B M F H p (σ i) (σ j) q (τ i) (τ j) :=
      ⟨h.facts.frame,h.facts.pair,h.facts.zero,h.facts.image,h.action.side,
        h.cond.forward,(h.args i).forward,(h.args j).forward,h.cond.right,(h.args i).right,(h.args j).right⟩
    exact Match.slots t
  active := by
    rintro n r Γ w p q σ τ ⟨B,M,F,H,h⟩ i j
    exact h.action.child (sameContext Γ) _ _ _ _ _ _ h.cond (h.args i) (h.args j) h.src h.dst

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end

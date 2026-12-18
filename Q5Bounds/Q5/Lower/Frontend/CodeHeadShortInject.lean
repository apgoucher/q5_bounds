import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortChecked

/-! # Dense reading of equal ordered pairs -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
namespace Inject
open Normal
open Decide (carryNotEq carryNotMem denyEq denyMem)
variable {v u r x c l : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open private Normal.Pair.extract from Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsPairSame

theorem unpack (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (pair : Pf Γ (pairAt w p x y z) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q u v, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
      Pf Δ (doubleAt (w.map f) q (f x) (f x) u) (2^248) →
      Pf Δ (doubleAt (w.map f) q (f x) (f y) v) (2^248) →
      Pf Δ (doubleAt (w.map f) q u v (f z)) (2^248) → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e (2^240))+120) := by
  have k := Force.addContext Γ (pairAt w p x y z)
  have step : Pf (pairAt w p x y z :: Γ) .bot (max e (2^240)+100) := by
    have v := carryValid k vp
    refine pad (Normal.Pair.extract (e:=max e (2^240)+8) (u:=x) (v:=y) (z:=z)
      (w:=w) (p:=p) (O.map k) v (get List.mem_cons_self) ?_) (by omega)
    intro m Δ f j q u t vq qp l r c
    let P := edge (w.map f) q (f p)
    have g : Force.extend f Γ (P :: Δ) := fun _ h => .tail _ (j _ (.tail _ h))
    have out := go g q u t (Order.extra P vq) (get List.mem_cons_self)
      (Order.extra P l) (Order.extra P r) (Order.extra P c)
    apply (qp.cut out).enlarge _ (by omega)
    exact of_decide_eq_true rfl
  apply (pair.cut step).enlarge _ (by omega)
  have sm := pairSize w p x y z
  simp only [price,depth,K]; omega

theorem inject (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Pf Γ (pairAt w p x y z) d) (right : Pf Γ (pairAt w p a b z) h)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^238+6) →
      Pf Δ (eqAt (w.map f) q (f x) (f a)) (2^248+30000) →
      Pf Δ (eqAt (w.map f) q (f y) (f b)) (2^248+30000) → Pf Δ .bot e) :
    Pf Γ .bot (max (max d h) (max e (2^240))+510) := by
  refine pad (unpack (e:=max h (max e (2^240))+380) O vp left ?_) (by omega)
  intro m Δ f j q s t vq qp one both outer
  have r' := carry j right
  rw [pairRename] at r'
  have down := pairBelow (O.map j) (carryValid j vp) vq (pad qp (by decide)) r'
  refine pad (unpack (e:=e) (O.map j) vq down ?_) (by omega)
  intro l Ξ g k r u v vr rq l' m' t'
  have jk := comp j k
  have op := O.map jk
  have q' := carryValid k vq
  have pq' := carryEdge k qp
  have rp := chainJoin op (carryValid jk vp) q' vr rq pq'
  have one' := dropDouble k (O.map j) vq vr rq one
  have both' := dropDouble k (O.map j) vq vr rq both
  have outer' := dropDouble k (O.map j) vq vr rq outer
  have h1 : Parts Ξ (w.map (g ∘ f)) r (g (f x)) (g (f y)) (g (f z)) (g s) (g t) :=
    ⟨pad one' (by decide),pad both' (by decide),pad outer' (by decide)⟩
  have h2 : Parts Ξ (w.map (g ∘ f)) r (g (f a)) (g (f b)) (g (f z)) u v :=
    ⟨pad l' (by decide),pad m' (by decide),pad t' (by decide)⟩
  obtain ⟨lq,rq'⟩ := unique (A.map jk) op vr h1 h2
  exact go jk r vr (pad rp (by decide)) lq rq'
end Inject
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end


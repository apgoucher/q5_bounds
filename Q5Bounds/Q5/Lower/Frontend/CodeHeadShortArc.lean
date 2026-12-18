import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortActive
import Q5Bounds.Q5.Lower.Frontend.CodeSearchSame

/-! # The comparison test on ground conditions

A common extension that reaches the later head also reaches the
earlier head. This makes a listed comparison persist. Two comparisons
compose after the equality test on checks identifies the middle value. -/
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
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W : Site n} {v u r x c l F : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

def Preserves (Γ : List (HF.Formula n)) (w W : Site n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p q, Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (edge (w.map f) q p) (2^240) → ∀ r, Pf Δ (Force.valid (W.map f) r) 512 →
        Pf Δ (edge (W.map f) r q) 512 → Pf Δ (edge (W.map f) r p) (2^243)

theorem Admits.down (u : Admits Γ w κ p x d) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^240)) : Admits Γ w κ q x (max d (2^243)+12) := by
  obtain ⟨z,c,v,e⟩ := u
  exact ⟨z,c,v,pad (chainJoin O v vp vq qp e) (by omega)⟩

theorem Arc.down (u : Arc Γ w W F κ p x y d) (O : Force.Preorder Γ w)
    (route : Preserves Γ w W)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^240)) : Arc Γ w W F κ q x y (max d (2^243)+12) := by
  refine ⟨u.left,u.right,u.first.down O vp vq qp,u.second.down O vp vq qp,?_⟩
  intro m Δ f j r vr rx rq
  have rp := route j (f p) (f q) (carryValid j vp) (carryValid j vq) (carryEdge j qp) r vr rq
  let P := edge (W.map f) r (f p)
  have k : Force.extend f Γ (P :: Δ) := fun _ h => .tail _ (j _ h)
  have z := u.below k r (Order.extra P vr) (Order.extra P rx) (get List.mem_cons_self)
  apply (rp.cut z).enlarge _ (by omega)
  have dep (s t : Fin m) : depth (edge (W.map f) s t) = 24 := rfl
  simp only [price,depth,K,dep]
  omega

private theorem changeRight (E : Order.EqEnv Γ) (eq : Pf Γ (.eq x y) d)
    (step : Pf Γ (edge W r x) h) : Pf Γ (edge W r y) (max d h + 1000) := by
  let a := max d 512
  have same : ∀ i, Pf Γ (.eq (three W.order r x i) (three W.order r y i)) a :=
    Fin.cases (pad (E.refl _) (by unfold a;omega)) (Fin.cases (pad (E.refl _) (by unfold a;omega))
      (Fin.cases (pad eq (by unfold a;omega)) fun i => i.elim0))
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 32 := by decide +kernel
  have mp := E.substitute (entry (0:Fin 3) 1 2) (sm.trans (by decide)) _ _ same
  exact pad (ap mp step) (by unfold a;omega)

theorem Arc.join (u : Arc Γ w W F κ p x y (2^245))
    (v : Arc Γ w W F κ p a z (2^245))
    (E : Order.EqEnv Γ) (same : Pf Γ (.eq y a) (2^248+100000)) :
    Arc Γ w W F κ p x z (2^248+1000000) := by
  obtain ⟨i,ci,vi,pi⟩ := u.first
  obtain ⟨j,cj,vj,pj⟩ := v.second
  refine ⟨u.left,v.right,⟨i,ci,vi,pad pi (by decide)⟩,⟨j,cj,vj,pad pj (by decide)⟩,?_⟩
  intro m Δ f k r vr rx rp
  have ry := u.below k r vr rx rp
  have ra := changeRight (W:=W.map f) (x:=f y) (y:=f a) (E.map k) (carry k same) ry
  let P := edge (W.map f) r (f a)
  have h : Force.extend f Γ (P :: Δ) := fun _ z => .tail _ (k _ z)
  have end' := v.below h r (Order.extra P vr) (get List.mem_cons_self) (Order.extra P rp)
  apply (ra.cut end').enlarge _ (by decide)
  have dep (s t : Fin m) : depth (edge (W.map f) s t) = 24 := rfl
  simp only [price,depth,K,dep]
  omega

open Search.Reflection
theorem sameMap (j : Force.extend f Γ Δ) (h : Pf Γ (Same.allChecks w) (2^246+31)) :
    Pf Δ (Same.allChecks (w.map f)) (2^246+31) := by
  have z := carry j h
  rw [Same.allChecks,rename,Same.renClaim] at z
  exact z
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end


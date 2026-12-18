import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLogic

/-! # Representatives for guarded arguments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt)
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
attribute [local irreducible] memAt eqAt

/-- If the guard holds, the new slot has a representative in the old
domain at a refinement. Use the representative by refutation. -/
def Guard (G : HF.Formula (r+1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p x : Fin n} {σ : Fin r → Fin n}
    {k : Nat}, 32*T ≤ k → State Γ α D S → Names Γ S σ →
    Pf Γ (Force.valid (targetSite α) p) 512 → Pf Γ (named (targetSite α) x) 512 →
    Pf Γ (tr (targetSite α) p (Fin.cases x σ) G) (2*T) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) q (f p)) (T+5) →
        Pf Δ (.mem y (f S)) T → Pf Δ (eqAt (targetSite (f ∘ α)) q (f x) y) 512 →
        Pf Δ .bot k) → Pf Γ .bot (k+5000)

theorem State.child (s : State Γ α D S) (m : Pf Γ (.mem x S) T)
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) p y x) 512) :
    Pf Γ (.mem y S) (2*T) := by
  obtain ⟨Ω,W,M,L,h,e,a⟩ := s.frame
  have t : Literal.Scope Γ (earlyTheory Ω) α D S x :=
    ⟨oldHead e,paidCollection Ω,a.carrier,s.desc,pad a.namesAt (by decide),m⟩
  exact t.activeName (A:=targetSite α) (p:=p) (pad act (by decide))

theorem guardMem (l : Fin r) : Guard (.mem 0 l.succ) := by
  intro n Γ α D S p x σ k hk s ns v _ yes go
  rw [atomicAt] at yes
  have refl := Force.self s.last.order (pad v (by decide))
  refine pad (Foundation.witness (k:=k+3) (x:=x) (y:=σ l) yes
    (pad v (by decide)) refl ?_) (by unfold T at *; omega)
  intro m Δ f i q y vq lq act eq
  have child := (s.map i).child (p:=q) (y:=y) (carry i (ns l)) act
  let P := HF.Formula.mem y (f S)
  have j := Force.addContext Δ P
  have bad := go (comp i j) q y (Order.extra P vq) (pad (Order.extra P lq) (by decide))
    (get List.mem_cons_self) (Order.extra P eq)
  exact (child.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T at *; omega)

theorem guardEither (i j : Fin r) : Guard (orF (.eq 0 i.succ) (.eq 0 j.succ)) := by
  intro n Γ α D S p x σ k hk s ns v _ yes go
  have no : Pf Γ (tr (targetSite α) p (Fin.cases x σ) (N (.eq 0 i.succ))) (k+10) := by
    refine belowI (d:=k) (of_decide_eq_true rfl) ?_
    intro m Δ f l q vq qp eq
    rw [Union.botAt]
    rw [eqTr] at eq
    exact go l q (f (σ i)) vq (pad qp (by decide)) (carry l (ns i)) eq
  have refl := Force.self s.last.order (pad v (by decide))
  have right := Force.mp (a:=N (.eq 0 i.succ)) (b:=.eq 0 j.succ)
    (e:=k+10) (of_decide_eq_true rfl) yes (pad v (by unfold T at hk; omega))
    (pad refl (by unfold T at hk ⊢; omega)) no
  rw [eqTr] at right
  let P := eqAt (targetSite α) p x (σ j)
  have l := Force.addContext Γ P
  have bad := go l p (σ j) (Order.extra P v) (pad (Order.extra P refl) (by decide))
    (Order.extra P (ns j)) (get List.mem_cons_self)
  apply (right.cut bad).enlarge _ (by unfold T at hk ⊢; omega)
  have sm : depth (eqAt (targetSite α) p (Fin.cases x σ 0)
      (Fin.cases x σ j.succ)) ≤ 86 := Atoms.EqLogic.eqDepth ..
  simp only [price,K,depth]
  omega

def Inclusion (α : Fin 19 → Fin n) (S : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 S.succ) (.mem 0 (α 16).succ))

theorem State.inclusion (s : State Γ α D S) : Pf Γ (Inclusion α S) (5*T+6) := by
  let P := HF.Formula.mem 0 S.succ
  have i := Order.added P Γ
  have t := (s.map i).live (x:=0) (get List.mem_cons_self)
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem nameOfInclusion (h : Pf Γ (Inclusion α S) 0)
    (m : Pf Γ (.mem x S) T) : Pf Γ (named (targetSite α) x) (T+64) := by
  have k := Hit.mk h (show depth (Inclusion α S) ≤ 430 from of_decide_eq_true rfl)
  exact pad ((k.atSlot x).ap m).pf (by decide)

theorem changed (s : State Γ α D S) (ns : Names Γ S σ) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) x) 512) (ny : Pf Γ (.mem y S) T)
    (eq : Pf Γ (eqAt (targetSite α) p x y) 512)
    {G : HF.Formula (r+1)} (sm : depth G ≤ 1000)
    (yes : Pf Γ (tr (targetSite α) p (Fin.cases y σ) G) d) :
    Pf Γ (tr (targetSite α) p (Fin.cases x σ) G) (max d (32*T)+34000) := by
  let P := Inclusion α S
  have i := Force.addContext Γ P
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have a := (s.map i).last
  have u : Pf (P :: Γ) (Force.valid (targetSite α) p) 512 := Order.extra P v
  have names : ∀ j, Pf (P :: Γ) (named (targetSite α) (σ j)) (T+64) :=
    fun j => nameOfInclusion h (Order.extra P (ns j))
  have l : Force.Related (P :: Γ) (targetSite α) p (Fin.cases x σ) (Fin.cases y σ) (2^249) := by
    apply Force.Congruence.relate a.congruence (pad u (by decide))
    · exact Fin.cases (pad (Order.extra P nx) (by decide)) names
    · exact Fin.cases (nameOfInclusion h (Order.extra P ny)) names
    · refine Fin.cases (pad (Order.extra P eq) (by decide)) ?_
      exact fun j => pad (ap (a.here.refl p (σ j)) u) (by decide)
  have r := l.flip.transfer a.order a.congruence le_rfl (pad u (by decide))
    (sm.trans (by decide))
  have z := ap r (Order.extra P yes)
  apply (s.inclusion.cut z).enlarge _ (by unfold T; omega)
  have sz : depth (tr (targetSite α) p (Fin.cases x σ) G) ≤ 86 + 4*depth G := by
    unfold tr
    exact Line.Ground.depth_bound ..
  have sp : depth (Inclusion α S) ≤ 430 := of_decide_eq_true rfl
  simp only [K,price,depth]
  omega

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end

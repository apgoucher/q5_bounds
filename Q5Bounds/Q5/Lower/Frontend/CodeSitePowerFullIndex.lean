import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier
import Q5Bounds.Q5.Lower.Frontend.CodeHeadLocal
import Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRowRank

/-! The history, restriction, returned value, and accepted transition
all hold at one common refinement of the original condition. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula)
open Order.Compose.Joint.GuardRow (cutHere)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {p : Fin n}

private theorem openTight {a b : HF.Formula 7} {σ : Fin 7 → Fin n}
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (guard : Guarded a) (size : depth (andF a b) ≤ 140)
    (yes : Pf Γ (tr p w.carrier w.order σ (andF a b)) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
      Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) a) (2^240) →
      Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) b) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max e (2^239)+30) := by
  refine pad (openBoth (e:=max e (2^239)+3) O vp guard size yes ?_) (by omega)
  intro m Δ f i q vq qp l r
  let A := edge (w.map f) q (f p)
  exact pad (cutHere qp (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (go (comp i (Force.addContext Δ A)) q (Order.extra A vq)
      (get List.mem_cons_self) (Order.extra A l) (Order.extra A r))) (by omega)

private theorem previousMember {s a i j : Fin n} (h : Pf Γ (Atoms.EqLogic.memAt w p j i) e) :
    Pf Γ (tr p w.carrier w.order (Fin.cases j (three s a i)) (.mem 0 3)) e := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def previous : HF.Formula 7 :=
  .all (.imp (.mem 0 3) (.all (.imp (entry 3 1 0) (entry 5 1 0))))

def previousIndex : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (.all (.imp (entry 2 1 0) (entry 3 1 0))))

abbrev Previous (w : Site n) (p s a i : Fin n) :=
  tr p w.carrier w.order (three s a i) previousIndex

theorem openFour {σ : Fin 7 → Fin n} (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (tr p w.carrier w.order σ atIndex) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
      Pf Δ (History (w.map f) q (f (σ 2)) (f (σ 5)) (f (σ 1))) (2^241) →
      Pf Δ (Previous (w.map f) q (f (σ 1)) (f (σ 3)) (f (σ 2))) (2^241) →
      Pf Δ (Link (w.map f) q (f (σ 3)) (f (σ 2)) (f (σ 0))) (2^241) →
      Pf Δ (Link (w.map f) q (f (σ 4)) (f (σ 1)) (f (σ 0))) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^240)+100) := by
  refine pad (openTight (e:=max d (2^239)+60) (a:=seqFormula 1 2 5)
    (b:=andF previous (andF (entry 3 2 0) (entry 4 1 0))) (σ:=σ)
    O vp .arrow (by decide +kernel) h ?_) (by omega)
  intro m Δ f i q vq qp seq tail₁
  refine pad (openTight (a:=previous) (b:=andF (entry 3 2 0) (entry 4 1 0)) (e:=max d (2^239)+30) (O.map i) (pad vq (by decide))
    (.every .arrow) (by decide +kernel) tail₁ ?_) (by omega)
  intro k Ξ g j r vr rq ext tail₂
  refine openTight (a:=entry 3 2 0) (b:=entry 4 1 0) (e:=d) (O.map (comp i j)) (pad vr (by decide))
    .arrow (by decide +kernel) tail₂ ?_
  intro l Θ a u v vv vrst obj act
  have ju := comp j u
  have z := comp i ju
  have o := O.map z
  have v₁ := carry ju (pad vq (by decide : 0 ≤ 512))
  have v₂ := carry u (pad vr (by decide : 0 ≤ 512))
  have v₃ := pad vv (by decide : 0 ≤ 512)
  have vq' := chainJoin o v₁ v₂ v₃ vrst (carry u rq)
  have vp' := chainJoin o (carryValid z vp) v₁ v₃ vq' (carry ju qp)
  have hist := descend o (a:=seqFormula (1:Fin 7) 2 5) .arrow (by decide +kernel)
    v₁ v₃ (pad vq' (by decide)) (carryAt ju seq)
  have prev := descend o (a:=previous) (.every .arrow) (by decide +kernel)
    v₂ v₃ (pad vrst (by decide)) (carryAt u ext)
  rw [show seqFormula (1:Fin 7) 2 5 = rename (three 1 2 5) (seqFormula 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at hist
  rw [show previous = rename (three 1 3 2) previousIndex by rfl,
    reindex,SetArithmetic.three_map] at prev
  rw [show entry (3:Fin 7) 2 0 = rename (three 3 2 0) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at obj
  rw [show entry (4:Fin 7) 1 0 = rename (three 4 1 0) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at act
  exact go z v vv (pad vp' (by decide)) (pad hist (by decide +kernel))
    (pad prev (by decide +kernel)) (pad obj (by decide)) act

open Atoms.EqLogic (memAt)
open Transition.Short (linkSlots)
variable {q s a i j z : Fin n} {h : Nat}

theorem Previous.map (k : Force.extend f Γ Δ) (l : Pf Γ (Previous w p s a i) d) :
    Pf Δ (Previous (w.map f) (f p) (f s) (f a) (f i)) d := by
  have t := carryAt k l
  rw [SetArithmetic.three_map] at t
  exact t

theorem Previous.below (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^239))
    (l : Pf Γ (Previous w p s a i) d) :
    Pf Γ (Previous w q s a i) (max d (2^239) + 1500) := by
  have sm : depth previousIndex ≤ 140 := by decide +kernel
  exact pad (descend (a:=previousIndex) O (.every .arrow) sm vp vq qp l) (by omega)

theorem Previous.use (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (Previous w p s a i) d) (m : Pf Γ (memAt w p j i) e)
    (hit : Pf Γ (Link w p s j z) h) :
    Pf Γ (Link w p a j z) (max (max (max d e) h) (2^238) + 50) := by
  have pp := ap (O.refl p) vp
  have large := everyAt (φ:=.imp (.mem (0:Fin 4) 3)
    (.all (.imp (entry 2 1 0) (entry 3 1 0)))) (by decide +kernel) l j
  have k := applyAt (by decide +kernel) large vp pp
    (previousMember (s:=s) (a:=a) m)
  have law := everyAt (by decide +kernel) k z
  have src : Pf Γ (tr p w.carrier w.order (Fin.cases z (Fin.cases j (three s a i))) (entry 2 1 0)) h := by
    rw [linkSlots (w:=w)]
    exact hit
  have out := applyAt (by decide +kernel) law vp pp src
  rw [linkSlots (w:=w)] at out
  exact pad out (by omega)

end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent
end

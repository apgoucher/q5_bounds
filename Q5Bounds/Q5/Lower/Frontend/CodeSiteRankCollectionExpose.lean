import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionPair

/-! # Membership guards inside an ordered pair -/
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
variable {w : Site n} {i j l : Fin r}

/-- An existential guard may expose its membership constraint only
after opening a conjunction or a second existential. -/
def ShowsMember (A : HF.Formula r) (i j : Fin r) (d : Nat) :=
  ∀ {n} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n} {σ : Fin r → Fin n},
    Foundation.Data Γ w → Pf Γ (Force.valid w p) 512 → Pf Γ (named w (σ i)) 512 →
    Pf Γ (tr w p σ A) (2*T) → Pf Γ (memAt w p (σ i) (σ j)) d

theorem memberShows (i j : Fin r) : ShowsMember (.mem i j) i j (2*T) := by
  intro n Γ w p σ _ _ _ h
  rw [atomicAt] at h
  exact h

theorem ShowsMember.right (v : ShowsMember B i j d)
    (sm : depth (andF A B) ≤ 1000) : ShowsMember (andF A B) i j (max d (3*T)+4) := by
  intro n Γ w p σ s vp n' h
  rw [GraphKit.depth_and] at sm
  have t := secondAt s.order vp (by omega) (by omega) h
  let P := tr w p σ B
  have a := Force.addContext Γ P
  have z := v (σ:=σ) (s.map a) (Order.extra P vp) (Order.extra P n') (get List.mem_cons_self)
  apply (t.cut z).enlarge _ (by unfold T; omega)
  have y : depth (tr w p σ B) ≤ 86 + 4*depth B := by
    unfold tr
    exact Line.Ground.depth_bound ..
  have l : depth (memAt (w.map id) p (σ i) (σ j)) ≤ 86 := by
    unfold memAt
    exact Atoms.Mem.memDepth (w.map id) p (σ i) (σ j)
  change max (max K (price ((tr w p σ B).imp (memAt (w.map id) p (σ i) (σ j))))) K ≤ K
  simp only [K,price,depth]
  omega

private theorem eitherAt (s : Foundation.Data Γ w) (_vp : Pf Γ (Force.valid w p) 512)
    (σ : Fin r → Fin n) (i j a : Fin r) (e : a = i ∨ a = j) :
    Pf Γ (tr w p (Fin.cases (σ a) σ) (orF (.eq 0 i.succ) (.eq 0 j.succ))) (2*T) := by
  refine pad (belowI (d:=T+500) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f k q v _ h
  have D := s.map k
  have z := ap (D.here.refl q (f (σ a))) v
  rcases e with e | e
  · subst i
    have no := Force.mp (a:=.eq 0 a.succ) (b:=.bot)
      (e:=T+100) (of_decide_eq_true rfl) h (pad v (by decide))
      (pad (Force.self D.order (pad v (by decide))) (by decide)) (by
        rw [eqTr]
        exact pad z (by decide))
    rw [Union.botAt] at no
    rw [eqTr]
    have sz := Atoms.EqLogic.eqDepth (w.map f) q (f (σ a)) (f (σ j))
    apply (Order.extra ((eqAt (w.map f) q (f (σ a)) (f (σ j))).imp .bot) no).impI.classical.enlarge _
      (by decide)
    simp only [K,price,depth]
    omega
  · subst j
    rw [eqTr]
    exact pad z (by decide)

theorem pairShows (i j l a : Fin r) (e : a = i ∨ a = j) :
    ShowsMember (doubleton i j l) a l (3*T) := by
  intro n Γ w p σ s vp n' h
  let A : HF.Formula (r+1) := .mem 0 l.succ
  let B : HF.Formula (r+1) := orF (.eq 0 i.succ) (.eq 0 j.succ)
  have g := Force.allE (u:=andF (A.imp B) (B.imp A)) (x:=σ a)
    (of_decide_eq_true rfl) h n'
  have t := secondAt s.order vp (of_decide_eq_true rfl) (of_decide_eq_true rfl) g
  have r := Force.mp (e:=2*T) (of_decide_eq_true rfl) t (pad vp (by decide))
    (pad (Force.self s.order (pad vp (by decide))) (by decide)) (eitherAt s vp σ i j a e)
  unfold A at r
  rw [atomicAt] at r
  exact pad r (by decide)

theorem ShowsMember.existsAt {G : HF.Formula (r+1)} (v : ShowsMember G i.succ j.succ d)
    (sm : depth (ex G) ≤ 1000) : ShowsMember (ex G) i j (max d (3*T)+81000) := by
  intro n Γ w p σ s vp n' h
  rw [← atomicAt w p σ i j]
  refine pad (smallStable s.order vp (of_decide_eq_true rfl)
    (belowI (d:=max d (3*T)+500) (of_decide_eq_true rfl) ?_)) (by unfold T; omega)
  intro m Δ f a q vq qp no
  have z : Pf Δ (tr (w.map f) q (f ∘ σ) (.all (N G))) (max d (3*T)+300) := by
    rw [GraphKit.depth_ex] at sm
    refine pad (forallI (d:=max d (3*T)+200)
      (by simp only [depth,Force.B]; omega) ?_) (by omega)
    intro k Θ g b y _
    refine pad (belowI (d:=max d (3*T)+100)
      (by simp only [depth,Force.B]; omega) ?_) (by omega)
    intro l Ξ r c t vt tq yes
    have bc := comp b c
    have ac := comp a bc
    have x := v (σ:=r ∘ Fin.cases (motive:=fun _ => Fin k) y (g ∘ f ∘ σ)) (s.map ac) vt
      (carry ac n') (pad yes (by decide))
    have now : Pf Ξ (tr (w.map (r ∘ g ∘ f)) t ((r ∘ g ∘ f) ∘ σ) (.mem i j)) d := by
      rw [atomicAt]
      exact x
    rw [Union.botAt]
    have denied := carryTr bc no
    exact pad (Decide.contradict (of_decide_eq_true rfl) vt tq denied now)
      (by unfold T; omega)
  exact pad (Force.mp (e:=max d (3*T)+300) (a:=.all (N G)) (b:=.bot)
    (sm.trans (by decide)) (carryTr a h) (pad vq (by unfold T;omega))
    (pad qp (by unfold T;omega)) z) (by unfold T; omega)

theorem guardShows {G : HF.Formula (r+1)} (v : ShowsMember G 0 j.succ d)
    (cost : d ≤ 32*T) : Guard G := by
  intro n Γ α D S p x σ k hk s ns vp nx yes go
  have m := v (σ:=Fin.cases (motive:=fun _ => Fin n) x σ) s.last vp nx yes
  have refl := Force.self s.last.order (pad vp (by decide))
  refine pad (Foundation.witness (k:=k+3) (x:=x) (y:=σ j) m
    (pad vp (by decide)) refl ?_) (by unfold T at hk cost ⊢; omega)
  intro l Δ f i q y vq lq act eq
  have child := (s.map i).child (p:=q) (y:=y) (carry i (ns j)) act
  let P := HF.Formula.mem y (f S)
  have o := Force.addContext Δ P
  have bad := go (comp i o) q y (Order.extra P vq) (pad (Order.extra P lq) (by decide))
    (get List.mem_cons_self) (Order.extra P eq)
  exact (child.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T at hk ⊢; omega)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end

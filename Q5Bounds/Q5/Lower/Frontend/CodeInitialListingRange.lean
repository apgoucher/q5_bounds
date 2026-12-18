import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingClean

/-! # Monotonicity in the range of the forced sequence formula -/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q η Y B F S T t x a i b : Fin n}

open SetArithmetic (two)
open Order.Compose (sub)
variable {r h j l : Nat} {α : Fin r → Fin n} {u v : Fin r} {P Q : HF.Formula r}

/-- Changing a positive range occurrence has a cost determined solely by
its path in the formula. A branch with no changes is shared verbatim. -/
inductive Enlarges : {r : Nat} → Fin r → Fin r → HF.Formula r → HF.Formula r → Nat → Prop
  | same {k : Nat} {x y : Fin k} {a : HF.Formula k} : Enlarges x y a a 0
  | test {k : Nat} {i x y : Fin k} : Enlarges x y (.mem i x) (.mem i y) 1
  | arrow {k : Nat} {x y : Fin k} {a b a' b' : HF.Formula k} {m n}
      (ha : Enlarges x y a' a m) (hb : Enlarges x y b b' n) :
      Enlarges x y (.imp a b) (.imp a' b') (m+n+1)
  | all {k : Nat} {x y : Fin k} {a b : HF.Formula (k+1)} {m}
      (ha : Enlarges x.succ y.succ a b m) : Enlarges x y (.all a) (.all b) (m+1)

theorem Enlarges.depthEq (law : Enlarges u v P Q h) : depth P = depth Q := by
  induction law with
  | same => rfl
  | test => rfl
  | all _ h => rw [depth,depth,h]
  | arrow _ _ h l => rw [depth,depth,h,l]

def contains (w : Site n) (p Y X : Fin n) := tr p w.carrier w.order (two Y X) (sub 0 1)

theorem carries {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {X : Fin n}
    (k : Force.extend f Γ Δ) (r : Pf Γ (contains w p Y X) d) :
    Pf Δ (contains (w.map f) (f p) (f Y) (f X)) d := by
  have g := carryAt k r
  rw [SetArithmetic.two_map] at g
  exact g

private theorem seen {i : Fin r} (vp : Pf Γ (Force.valid w p) 512)
    (pq : Pf Γ (edge w p q) j) (r : Pf Γ (contains w q (α u) (α v)) l)
    (h : Pf Γ (tr p w.carrier w.order α (.mem i u)) d) :
    Pf Γ (tr p w.carrier w.order α (.mem i v)) (max (max (max l j) d) (2^240) + 32) := by
  let σ : Fin 3 → Fin n := Fin.cases (α i) (two (α u) (α v))
  have t := everyAt (φ:=.imp (.mem (0:Fin 3) 1) (.mem 0 2)) (by decide) r (α i)
  exact pad (applyAt (σ:=σ) (a:=.mem 0 1) (b:=.mem 0 2) (e:=d)
    (by decide) t vp pq h) (by omega)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def bill (l j d : Nat) := max (max (max l j) d) (2^240)

private theorem billSpec (l j d : Nat) :
    l ≤ bill l j d ∧ j ≤ bill l j d ∧ d ≤ bill l j d ∧ 2^240 ≤ bill l j d :=
  ⟨(le_max_left l j).trans ((le_max_left _ d).trans (le_max_left _ _)),
   (le_max_right l j).trans ((le_max_left _ d).trans (le_max_left _ _)),
   (le_max_right _ d).trans (le_max_left _ _),le_max_right _ _⟩

private theorem limitBill {l j d u : Nat} (a : l ≤ u) (b : j ≤ u) (c : d ≤ u)
    (e : 2^240 ≤ u) : max (max (max l j) d) (2^240) ≤ u :=
  max_le (max_le (max_le a b) c) e

private theorem unitCharge (k m n : Nat) :
    k+32*(m+n)+22+10 ≤ k+32*(m+n+1) := by omega

theorem Enlarges.move (law : Enlarges u v P Q h)
    (O : Force.Preorder Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) j)
    (r : Pf Γ (contains w q (α u) (α v)) l) (sm : depth P ≤ 140)
    (h₁ : Pf Γ (tr p w.carrier w.order α P) d) :
    Pf Γ (tr p w.carrier w.order α Q) (max (max (max l j) d) (2^240) + 32*h) := by
  induction law generalizing n d j with
  | same => exact pad h₁ ((billSpec l j d).2.2.1)
  | @test k i x y => exact seen (i:=i) (α:=α) (u:=x) (v:=y) vp pq r h₁
  | @all k x y a b m ha ih =>
    have s : depth (.all b) ≤ 140 := by rw [depth,←ha.depthEq]; exact sm
    obtain ⟨bl,bj,bd,bk⟩ := billSpec l j d
    let K := bill l j d
    refine pad (introEvery (σ:=α) (φ:=b) (d:=K+2+32*m) s ?_) ?_
    · intro k₁ Δ f e z
      let ρ : Fin (k + 1) → Fin k₁ := Fin.cases z (f ∘ α)
      have input := everyAt sm (carryAt e h₁) z
      refine pad (ih (α:=ρ) (O.map e) (carryValid e vq)
        (carryValid e vp) (carryEdge e pq) (carries e r) (by rw [depth] at sm; omega) input) ?_
      exact Nat.add_le_add (limitBill (by omega) (by omega) (by omega) (by omega)) le_rfl
    change K+2+32*m+4 ≤ K+32*(m+1)
    omega
  | @arrow k x y a b a' b' m n₁ ha hb ia ib =>
    have s : depth (.imp a' b') ≤ 140 := by rw [depth,ha.depthEq,←hb.depthEq]; exact sm
    obtain ⟨bl,bj,bd,bk⟩ := billSpec l j d
    let K := bill l j d
    refine pad (introAt (a:=a') (b:=b') (σ:=α)
      (d:=K+32*(m+n₁)+22) p s ?_) (unitCharge K m n₁)
    intro k Δ f e z vz zp arg
    have o := O.map e
    have u' := carryValid e vq
    have live := pad vz (by decide : 0 ≤ 512)
    have zq := pad (chainJoin o u' (carryValid e vp) live zp (carryEdge e pq))
      (show _ ≤ K+6 from Nat.add_le_add (max_le (max_le (Nat.zero_le _) bj) (by omega)) le_rfl)
    have t := carries e r
    have aa := ia (α:=f ∘ α) o u' live zq t (by rw [depth] at s; omega) arg
    have aa' := pad aa (show _ ≤ K+6+32*m from Nat.add_le_add
      (limitBill (by omega) le_rfl (Nat.zero_le _) (by omega)) le_rfl)
    have bb := applyAt sm (carryAt e h₁) vz zp aa'
    have bb' := pad bb (show _ ≤ K+6+32*m+5 from Nat.add_le_add
      (max_le (max_le (max_le (by omega) (Nat.zero_le _)) (Nat.zero_le _)) le_rfl) le_rfl)
    refine pad (ib (α:=f ∘ α) o u' live zq t (by rw [depth] at sm; omega) bb') ?_
    apply Nat.le_trans (Nat.add_le_add
      (limitBill (u:=K+6+32*m+5) (by omega) (by omega) le_rfl (by omega)) le_rfl)
    omega

theorem Enlarges.both {A B : HF.Formula r} (ha : Enlarges u v P Q h)
    (hb : Enlarges u v A B d) :
    Enlarges u v (andF P A) (andF Q B) (h+(d+0+1)+1+0+1) :=
  .arrow (m:=h+(d+0+1)+1) (n:=0) (.arrow (m:=h) (n:=d+0+1) ha (.arrow (m:=d) (n:=0) hb .same)) .same

theorem Enlarges.some {P Q : HF.Formula (r+1)} (ha : Enlarges u.succ v.succ P Q h) :
    Enlarges u v (ex P) (ex Q) (h+0+1+1+0+1) :=
  .arrow (m:=h+0+1+1) (n:=0) (.all (m:=h+0+1) (.arrow (m:=h) (n:=0) ha .same)) .same

open Q5Bounds.Choice (seqFormula)
private theorem enlargeRange :
    Enlarges (2:Fin 4) 3 (seqFormula 0 1 2) (seqFormula 0 1 3) 30 :=
  .both (h:=0) (d:=27) .same (.both (h:=9) (d:=15)
    (.all (.arrow (m:=0) (n:=7) .same (.some (.both (h:=1) (d:=0) .test .same))))
    (.all (.arrow (m:=0) (n:=13) .same (.some (.some (.both (h:=0) (d:=4) .same
      (.both (h:=1) (d:=0) .test .same)))))))

private theorem seqSlots {s t X : Fin 4} :
    seqFormula s t X = rename (three s t X) (seqFormula 0 1 2) := rfl

theorem growHistory {X : Fin n} (O : Force.Preorder Γ w)
    (vq : Pf Γ (Force.valid w q) 512)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) j)
    (r : Pf Γ (contains w q Y X) l) (h₁ : Pf Γ (History w p t Y T) d) :
    Pf Γ (History w p t X T) (max (max (max l j) d) (2^240) + 960) := by
  let σ : Fin 4 → Fin n := Fin.cases T (three t Y X)
  have h : Pf Γ (tr p w.carrier w.order σ (seqFormula 0 1 2)) d := by
    rw [seqSlots,reindex,SetArithmetic.three_map]
    exact h₁
  have out := enlargeRange.move (α:=σ) O vq vp pq r (by decide +kernel) h
  rw [seqSlots,reindex,SetArithmetic.three_map] at out
  exact out

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

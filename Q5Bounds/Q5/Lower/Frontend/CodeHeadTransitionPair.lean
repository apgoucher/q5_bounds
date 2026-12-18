import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionAccept
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairLaw

/-! # Empty-tag Kuratowski names at the actual head condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open BoundedName (Table)
open Hierarchy.FirstHead (renameAtomic)
namespace Dependent.Transition
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {κ X U B T t R H p q b c r a y : Fin n}
  {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

open private PairRows.point from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairLaw
variable {x s z : Fin n}

abbrev doubleAt (w : Site n) (p x y z : Fin n) :=
  tr p w.carrier w.order (three x y z) (doubleton 0 1 2)

/-- The pointwise content of the ground pair proof has no quantifier.
Its restricted and unrestricted translations coincide definitionally.
Here the outer binder accepts every name. -/
theorem doubleFromRows (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (r : PairRows Γ x y z) :
    Pf Γ (doubleAt w p x y z) (2^248) := by
  unfold doubleAt doubleton
  refine pad (d:=2^247+9110+4) ?_ (by decide)
  apply introEvery (by decide +kernel)
  intro m Δ f j u
  let v : Fin 5 → Fin m := Fin.cases u (Fin.cases (f z) (three (f y) (f x) u))
  have q := carryValid j vp
  have a := A.map j
  have result := PairRows.point (a:=f x) (b:=f y) a (E.map j) v (r.map j) q
    (pad (ap (a.here.refl _ _) q) (by decide)) (pad (ap (a.here.refl _ _) q) (by decide))
  exact result

theorem indexDouble {k : Nat} (σ : Fin k → Fin n) (x u v : Fin k) :
    tr p w.carrier w.order σ (doubleton x u v) =
      doubleAt w p (σ x) (σ u) (σ v) := by
  rw [show doubleton x u v = rename (three x u v) (doubleton 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]

private def core : HF.Formula 5 :=
  andF (doubleton 2 2 1) (andF (doubleton 2 3 0) (doubleton 1 0 4))

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem pairFromRows (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (E : Order.EqEnv Γ) (vp : Pf Γ (Force.valid w p) 512)
    (one : PairRows Γ x x s) (both : PairRows Γ x y t) (outer : PairRows Γ s t z) :
    Pf Γ (pairAt w p x y z) (2^248+6200) := by
  let vec : Fin 5 → Fin n := Fin.cases t (Fin.cases s (three x y z))
  have h₁ : Pf Γ (tr p w.carrier w.order vec (doubleton 2 2 1)) (2^248) := by
    rw [indexDouble (w:=w)]
    exact doubleFromRows A E vp one
  have h₂ : Pf Γ (tr p w.carrier w.order vec (doubleton 2 3 0)) (2^248) := by
    rw [indexDouble (w:=w)]
    exact doubleFromRows A E vp both
  have h₃ : Pf Γ (tr p w.carrier w.order vec (doubleton 1 0 4)) (2^248) := by
    rw [indexDouble (w:=w)]
    exact doubleFromRows A E vp outer
  have tail := forceBoth (P:=doubleton (2:Fin 5) 3 0) (S:=doubleton 1 0 4)
    A O vp (.inl (.every .arrow)) (.every .arrow) (by decide +kernel) h₂ h₃
  have v := forceBoth (P:=doubleton (2:Fin 5) 2 1)
    (S:=andF (doubleton 2 3 0) (doubleton 1 0 4)) A O vp
    (.inl (.every .arrow)) .arrow (by decide +kernel) h₁ tail
  have a := forceEx (φ:=core) (σ:=Fin.cases s (three x y z)) (i:=t)
    O vp .arrow (by decide +kernel) v
  change Pf Γ (tr p w.carrier w.order (three x y z) (ex (ex core))) _
  have b := forceEx (φ:=ex core) (σ:=three x y z) (i:=s)
    O vp .arrow (by decide +kernel) a
  exact pad b (by decide)

/-- The legal-move formula ignores the pair-code slot. The actual code
can therefore be supplied after the move has been established. -/
theorem changePair (z : Fin n) {i : Fin n}
    (law : Pf Γ (moveAt w p i a y b κ X U B T t) d) :
    Pf Γ (moveAt w p i a y z κ X U B T t) d := by
  let skip : Fin 10 → Fin 10 := fun j => if j = 3 then 2 else j
  let v : Fin n → Fin 10 → Fin n := fun l => Fin.cases i (arguments a y l κ X U B T t)
  have h : v b ∘ skip = v z ∘ skip := by
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))))
  have same (l : Fin n) : tr p w.carrier w.order (v l) allowed =
      tr p w.carrier w.order (v l ∘ skip) allowed := by
    rw [←reindex]
    rfl
  change Pf Γ (tr p w.carrier w.order (v z) allowed) d
  rw [same z,←h,←same b]
  exact law

theorem carryMove {i : Fin n} (j : Force.extend f Γ Δ)
    (law : Pf Γ (moveAt w p i a y b κ X U B T t) d) :
    Pf Δ (moveAt (w.map f) (f p) (f i) (f a) (f y) (f b)
      (f κ) (f X) (f U) (f B) (f T) (f t)) d := by
  have h : f ∘ (Fin.cases i (arguments a y b κ X U B T t)) =
      Fin.cases (f i) (arguments (f a) (f y) (f b) (f κ) (f X) (f U) (f B) (f T) (f t)) := by
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))))
  have u := carryAt j law
  rw [h] at u
  exact u

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

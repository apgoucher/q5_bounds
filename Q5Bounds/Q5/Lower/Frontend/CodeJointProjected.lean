import Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedBase
import Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedRank

/-! # From a projected condition to retention by the ground filter

Cut the membership of the child in L before projection. Then keep
the projected condition fixed. The comparison for low conditions
retains activity and predicate descent supplies the translated test.
Open two applications of Pairing, use the rank bound, and discharge
both local assumptions after using the low-tag continuation. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {A j q r z t c L s : Fin n}
attribute [local irreducible] Force.tr Atoms.EqLogic.active
open Force (T)
open Atoms.Equation (openOne makeSet)
variable {x y u v α β : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem withRow (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem t L) 512) (k : Pf Γ (.mem r L) 512)
    (X : HF.Formula n) (s : depth X ≤ 430)
    (give : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z j, Pf Δ (doubleton (f r) (f r) z) 0 → Pf Δ (VonNeumannArithmetic.ordered (f t) z j) 0 →
        Pf Δ (.mem j (f L)) (2^220) → Pf Δ (rename f X) (39*T)) : Pf Γ X (39*T+96) := by
  let C := doubleton r.succ r.succ 0
  let B := VonNeumannArithmetic.ordered t.succ.succ 1 0
  have i := Order.added C Γ
  have j := Order.added B (C :: Γ.map (rename Fin.succ))
  have g := comp i j
  have b : Pf _ (doubleton r.succ.succ r.succ.succ 1) 0 :=
    carry j (get (u:=C) List.mem_cons_self)
  have o : Pf (B :: (C :: Γ.map (rename Fin.succ)).map (rename Fin.succ)) B 0 :=
    get List.mem_cons_self
  have m := rowAtLevel (x:=x.succ.succ) (a.map g) (Graph.carryPair g pair)
    (carry g e) (carry g l) (carry g k) b o
  have h := give g 1 0 b o m
  have p := Order.room s
  have q : price (rename Fin.succ X) + 64 ≤ K :=
    Order.room (by rw [depth_rename]; exact s)
  have y := (Order.makePairs (Graph.carryPair i pair) t.succ 0).exE
    (e:=39*T) (q:=rename Fin.succ X) (by rw [Line.rename_comp]; exact h)
    (of_decide_eq_true rfl) q
  exact (makeSet pair r r).exE (q:=X) y (of_decide_eq_true rfl) p

private theorem projectedAt (p : Projected Γ w L A ρ P) (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem A L) (2^120)) :
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q t, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) q t (f A)) 512 →
      Pf Δ (Select.At (w.map f) q t (f ∘ ρ) P) (36*T) →
      ∀ X : HF.Formula m, depth X ≤ 430 →
        (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
          ∀ r z j, Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 →
          Pf Ξ (Force.edge (w.map (g ∘ f)) (g q) r) (2^239) →
          Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) r (g t) (g (f A))) 512 →
          Pf Ξ (Select.At (w.map (g ∘ f)) r (g t) (g ∘ f ∘ ρ) P) (38*T) →
          Pf Ξ (doubleton r r z) 0 → Pf Ξ (VonNeumannArithmetic.ordered (g t) z j) 0 →
          Pf Ξ (.mem j (g (f L))) (2^220) → Pf Ξ (rename g X) (39*T)) →
        Pf Δ X (41*T+2^121) := by
  intro m Δ f i q t v u b X s give
  let B := HF.Formula.mem (f A) (f L)
  let S := HF.Formula.mem t (f L)
  have j := Force.addContext Δ B
  have k := Force.addContext (B :: Δ) S
  have jk := comp j k
  have ijk := comp i jk
  have low : Pf (B :: Δ) B 512 := get List.mem_cons_self
  have th := Activity.child (a.map (comp i j)) low (Order.extra B u)
  have t' : Pf (S :: B :: Δ) S 512 := get List.mem_cons_self
  have u' := Order.extra S (Order.extra B u)
  apply pad (((p ijk q t (carryValid jk v) u' t' X s ?_).inlineProof th).inlineProof
    (carry i l)) (by unfold T; omega)
  intro n Ξ g h r lr vr qr cmp tr
  have ih := comp ijk h
  have projected := Activity.project (a.map ih) cmp vr (carry h (Order.extra S low))
    (Atoms.EqLogic.carryActive h u')
  have test := tr (Select.carryAt (comp jk h) b)
  let U := HF.Formula.mem r (g (f L))
  let Y := Atoms.EqLogic.active (w.map (g ∘ f)) r (g t) (g (f A))
  have d₁ := Force.addContext Ξ U
  have d₂ := Force.addContext (U :: Ξ) Y
  have d := comp d₁ d₂
  have ℓ := comp ih d
  have a' : Pf (Y :: U :: Ξ) Y 512 := get List.mem_cons_self
  have m' : Pf (Y :: U :: Ξ) U 512 := get (.tail _ List.mem_cons_self)
  apply pad (((withRow (x:=g (f x)) (a.map ℓ) (Graph.carryPair ℓ pair)
    (carry ℓ e) (carry (comp h d) t') m' (rename g X)
    (by rw [depth_rename]; exact s) ?_).inlineProof (Order.extra U projected)).inlineProof lr)
    (by unfold T; omega)
  intro l Θ φ o z j b' e' m'
  have g' := comp d o
  rw [Line.rename_comp]
  have vf := carryValid g' vr
  have qf := Force.carryEdge g' qr
  have af := Atoms.EqLogic.carryActive o a'
  have tf := Select.carryAt g' test
  have fg : Force.extend (φ ∘ g) Δ Θ := comp (comp jk h) g'
  exact give fg (φ r) z j vf qf af tf b' e' m'

theorem Projected.low (p : Projected Γ w L A ρ P) (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem A L) (2^120)) : Low Γ w L A ρ P := by
  intro m Δ f i q t v u b X s give
  exact pad (projectedAt p a pair e l i q t v u b X s give) (by decide)

/-- The empty set needed for the rank argument can be opened locally. -/
theorem Projected.ofZero (p : Projected Γ w L A ρ P) (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (z : Pf Γ (ex (empty 0)) 512)
    (l : Pf Γ (.mem A L) (2^120)) : Low Γ w L A ρ P := by
  intro m Δ f i q t v u b X s give
  let E := empty (0 : Fin (m+1))
  have j := Order.added E Δ
  have g := comp i j
  have e : Pf (E :: Δ.map (rename Fin.succ)) E 0 := get List.mem_cons_self
  have h : Pf Δ (ex E) 512 := carry i z
  apply pad (h.exE (q:=X) (e:=41*T+2^121) ?_ (of_decide_eq_true rfl) (Order.room s))
    (by decide)
  have vf := carryValid j v
  have uf := Atoms.EqLogic.carryActive j u
  have bf := Select.carryAt j b
  apply projectedAt (x:=0) (p.map g) (a.map g) (Graph.carryPair g pair)
    e (carry g l) (Force.sameContext _) q.succ t.succ vf uf bf
    (rename Fin.succ X) (by rw [depth_rename]; exact s)
  intro k Ξ φ h r y d vr qr a' b' c' o' m'
  rw [Line.rename_comp]
  exact give (comp j h) r y d vr qr a' b' c' o' m'

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end

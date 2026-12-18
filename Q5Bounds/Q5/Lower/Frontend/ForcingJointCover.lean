import Q5Bounds.Q5.Lower.Frontend.ForcingJointSend

/-! # Splitting firing rows in the union at an arbitrary tested coordinate -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

abbrev H := 2^160

def cover (x y z : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 z.succ).imp (orF (.mem 0 x.succ) (.mem 0 y.succ)))

theorem Sends.applyAt (l : Sends Γ g t r x y d) (v : Pf Γ (fires g x t r i u) e) :
    Pf Γ (fires g y t r i u) (max (d+2) e + 1) := by
  let P := fires g x t r i u
  have a : Pf (P :: Γ) (fires g y t r i u) d := l (push Γ P) i u (get List.mem_cons_self)
  have h : depth P ≤ 120 := (dep_fire ..).trans (by decide)
  have k : depth (fires g y t r i u) ≤ 120 := (dep_fire ..).trans (by decide)
  exact ap ((done a).imp (by rw [depth]; omega)) v

theorem Sends.union (inc : Pf Γ (cover x y z) 256) (l : Sends Γ g t r x v H)
    (k : Sends Γ g t r y v H) : Sends Γ g t r z v (H+136) := by
  apply sendByRows (d:=H+40)
  intro m Δ f ext i u w a h row test
  let P := HF.Formula.mem w (f x)
  let Q := HF.Formula.mem w (f y)
  have c : Pf Δ (cover (f x) (f y) (f z)) 256 := Force.carry ext inc
  have s : Hit Δ (orF P Q) 259 := ((Hit.mk c (of_decide_eq_true rfl)).atSlot w).ap h
  have l₁ : Sends (P :: Δ) (f g) (f t) (f r) (f x) (f v) H := l.map (Force.comp ext (push _ P))
  have l₂ : Sends (Q :: Δ) (f g) (f t) (f r) (f y) (f v) H := k.map (Force.comp ext (push _ Q))
  have a₁ := l₁.applyAt (makeFire
    (x:=f x) (w:=w) (get (d:=0) List.mem_cons_self) (extra P row) (extra P test))
  have a₂ := l₂.applyAt (makeFire
    (x:=f y) (w:=w) (get (d:=0) List.mem_cons_self) (extra Q row) (extra Q test))
  exact pad (Decide.Graph.casesOr s (small (dep_fire ..)) a₁ a₂) (by decide)

structure Bounds (Γ : List (HF.Formula n)) (x y a : Fin n) : Prop where
  early : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ w t i u b : Fin m, Pf Δ (.mem t (f a)) 0 → Pf Δ (.mem w (f x)) 24 →
      Pf Δ (rowF w t i u b) 24 → Pf Δ (inLevelF w (f a)) (2^155)
  late : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ w t i u b : Fin m, Pf Δ (coordinateF t) 0 → Pf Δ (.mem w (f y)) 24 →
      Pf Δ (rowF w t i u b) 24 → Pf Δ (.mem t (f a)) (2^155)

theorem Bounds.map (l : Bounds Γ x y a) (i : Force.extend f Γ Δ) :
    Bounds Δ (f x) (f y) (f a) :=
  ⟨fun j => l.early (Force.comp i j),fun j => l.late (Force.comp i j)⟩

theorem Bounds.back (l : Bounds Γ x y a) (cut : Hit Γ (cutF x a c) 24)
    (lt : Pf Γ (.mem t a) 0) (h : Pf Γ (consistentF g y c t r) (2^145)) :
    Sends Γ g t r x y H := by
  have z : Sends Γ g t r x y (max (2^155+256) 24+96) := by
    apply sendByRows
    intro m Δ f ext i u w b hw row tr
    have k := l.early ext w (f t) i u b (Force.carry ext lt) hw row
    have m₀ := (cut.shiftCut ext).put (pad hw (by decide)) k
    have s := Force.carry ext h
    rw [renCons] at s
    exact pad (retain s (makeFire m₀ row tr)) (by decide)
  intro m Δ f i u v b
  exact pad (z i u v b) (by decide)

theorem Bounds.absent (l : Bounds Γ x y a) (coord : Pf Γ (coordinateF t) 0)
    (lt : Pf Γ (Force.N (.mem t a)) 0) (g r : Fin n) :
    Sends Γ g t r y x H := by
  have z : Sends Γ g t r y x (max (2^155+256) 24+96) := by
    apply sendByRows
    intro m Δ f ext i u w b hw row _
    have v := Force.carry ext coord
    rw [renCoord] at v
    have no : Pf Δ .bot (2^155+1) := ap (Force.carry ext lt) (l.late ext w (f t) i u b v hw row)
    let P := fires (f g) (f x) (f t) (f r) i u
    have d : depth P ≤ 120 := (dep_fire ..).trans (by decide)
    apply (extra (Force.N P) no).impI.classical.enlarge _ (by decide)
    simp only [price,K,depth]
    omega
  intro m Δ f i u v b
  exact pad (z i u v b) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end

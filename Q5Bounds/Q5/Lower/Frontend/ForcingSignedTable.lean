import Q5Bounds.Q5.Lower.Frontend.ForcingSignedPair
import Q5Bounds.Q5.Lower.GraphAtomic

/-! # Reading both atomic tests from the literal four-argument tables -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
open GraphKit.Table (specF specF_depth hasF)
open private Line.rename_comp Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private compose from Q5Bounds.Q5.Lower.Frontend.ForcingSignedPair

def spec (φ : HF.Formula 5) (E : Site n) (X : Fin n) :=
  rename (Fin.cases X (three E.carrier E.order E.names)) (specF φ)

theorem renameSpec (f : Fin n → Fin m) (φ : HF.Formula 5) (E : Site n) (X : Fin n) :
    rename f (spec φ E X) = spec φ (E.map f) (f X) := by
  rw [spec,spec,Line.rename_comp]
  congr 1
  exact funext (Fin.cases rfl (fun i => congrFun (SetArithmetic.three_map ..) i))

private theorem atOne {ρ : Fin m → Fin n} {v : Fin (m+1)} {A : HF.Formula (m+1)}
    (t : Pf Γ (rename ρ (.all (.imp (.mem 0 v) A))) h)
    (s : depth (.all (.imp (.mem 0 v) A)) ≤ 100)
    (p : Fin n) (pay : T+709 ≤ h)
    (vp : Pf Γ (.mem p (Fin.cases p ρ v)) (T+709)) :
    Pf Γ (rename (Fin.cases p ρ) A) (h+3) := by
  have g := t.specialise p (by unfold price K; omega)
  rw [rename] at g
  exact Force.pad (Force.ap g vp) (by omega)

private theorem atSpec {φ : HF.Formula 5} {x y : Fin n} (s : depth φ ≤ 86)
    (t : Pf Γ (spec φ E X) h) (pay : T+709 ≤ h)
    (vp : Pf Γ (valid E p) (T+709)) (vx : Pf Γ (named E x) (T+709))
    (vy : Pf Γ (named E y) (T+709)) :
    Pf Γ (Superhuge.both (hasF X p x y) (rename (five p x y E.carrier E.order) φ)) (h+9) := by
  have b : depth (specF φ) ≤ 100 := by rw [specF_depth]; omega
  unfold spec specF at t
  have l := atOne t b p pay vp
  simp only [specF,depth] at b
  have u := atOne l (by simp only [depth]; omega) x (by omega) vx
  have v := atOne u (by simp only [depth]; omega) y (by omega) vy
  simp only [Superhuge.both,Line.rename_and,rename,Line.rename_comp,mapFive] at v
  exact v

private theorem tableRead {φ : HF.Formula 5} {x y : Fin n} (s : depth φ ≤ 86)
    (t : Pf Γ (spec φ E X) h) (pay : T+709 ≤ h)
    (vp : Pf Γ (valid E p) (T+709)) (vx : Pf Γ (named E x) (T+709))
    (vy : Pf Γ (named E y) (T+709))
    (abs : Reading Γ (hasF X p x y) (rel (hasF X p x y) U id) 128 h) :
    Reading Γ (rename (five p x y E.carrier E.order) φ) (rel (hasF X p x y) U id) 128 (h+37) := by
  have z := atSpec s t pay vp vx vy
  unfold Superhuge.both at z
  have a : depth (rename (five p x y E.carrier E.order) φ) ≤ 86 := (depth_rename ..).le.trans s
  have c : depth (hasF X p x y) = 30 := rfl
  have m : price (Superhuge.both (hasF X p x y) (rename (five p x y E.carrier E.order) φ)) ≤ K := by
    simp only [price,K,Superhuge.both,depth_and,depth,c]; omega
  have l := compose (a.trans (by decide)) (abs.right.trans (by decide)) (z.right m) abs.read
  have r := compose (abs.right.trans (by decide)) (a.trans (by decide)) abs.write (z.left m)
  exact ⟨a.trans (by decide),abs.right,Force.pad l (by omega),Force.pad r (by omega)⟩

/-- The two tables need only absolute lookup, with no forcing relation
in the absoluteness hypotheses. -/
structure Lookups (Γ : List (HF.Formula n)) (E : Site n) (U X Y : Fin n) (h : Nat) : Prop where
  condition (p : Fin n) : Pf Γ (valid E p) (T+709) → Pf Γ (.mem p U) h
  name (p : Fin n) : Pf Γ (named E p) (T+709) → Pf Γ (.mem p U) h
  order (p q : Fin n) : Pf Γ (valid E p) (T+709) → Pf Γ (valid E q) (T+709) →
    Reading Γ (edge E q p) (rel (entry E.order q p) U id) 128 h
  triple (z : Fin n) : z = X ∨ z = Y → ∀ (p x y : Fin n),
    Pf Γ (valid E p) (T+709) → Pf Γ (named E x) (T+709) → Pf Γ (named E y) (T+709) →
    Reading Γ (hasF z p x y) (rel (hasF z p x y) U id) 128 h

theorem fromTables (pay : T+709 ≤ h)
    (eq : Pf Γ (spec atomic.equal E X) h) (mem : Pf Γ (spec atomic.member E Y) h)
    (look : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Lookups Δ (E.map f) (f U) (f X) (f Y) h) :
    Room Γ E U X Y (h+37) := by
  intro m Δ f j
  have e := carry j eq
  have b := carry j mem
  rw [renameSpec] at e b
  have w := look j
  refine ⟨fun p l => Force.pad (w.condition p l) (by omega), fun x l => Force.pad (w.name x l) (by omega),
    fun p q l r => (w.order p q l r).grow le_rfl (by omega), ?_, ?_⟩
  · intro p x y vp vx vy
    have s : depth atomic.equal ≤ 86 := by
      have t := GraphKit.Table.equal_depth
      rw [specF_depth] at t
      omega
    exact tableRead s e pay vp vx vy (w.triple _ (Or.inl rfl) p x y vp vx vy)
  · intro p x y vp vx vy
    have s : depth atomic.member ≤ 86 := by
      have t := GraphKit.Table.member_depth
      rw [specF_depth] at t
      omega
    exact tableRead s b pay vp vx vy (w.triple _ (Or.inr rfl) p x y vp vx vy)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end

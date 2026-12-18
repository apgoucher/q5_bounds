import Q5Bounds.Q5.Lower.Frontend.CodeTransposeAgreement
import Q5Bounds.Q5.Lower.Frontend.CodePermutationDiagonal

/-! # A low first coordinate excludes both orientations of a transposition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Table
open Order.Compose (regularAt ordOfReg renOrd)
open GraphKit.Orders (coordinateF inLevelF)
open Order.Compose.Joint.Ordinals (Inputs)
open Q5Bounds.Theory (ordinalFormula)
variable {M b c q t : Fin n}

/-- A triple at this address would prove both that its coordinate is an
ordinal outside c and that it lies in c. No regularity of an arbitrary
low object is presumed. The triple itself supplies the coordinate law. -/
private theorem noLowTriple (I : Inputs Γ) (o : Pf Γ (ordinalFormula c) 512)
    (h : Pf Γ (defines S M b c q t) 0) (l : Pf Γ (inLevelF τ c) (2^145))
    (a : Pf Γ (tripleF S τ i j) 0) : Pf Γ .bot (2^156) := by
  have u := projections I.ground.equality h a
  have f := Force.addContext Γ (coordinateF τ)
  have mem := I.reverse o f τ (ordOfReg (regularAt (get List.mem_cons_self))) (Order.Compose.Rank.carryIn f l)
  exact pad (ap u.2.1 (mem.inlineProof u.2.2.1)) (by decide)

private theorem noLowEdge (I : Inputs Γ) (o : Pf Γ (ordinalFormula c) 512)
    (h : Pf Γ (defines S M b c q t) 0) (l : Pf Γ (inLevelF τ c) (2^145))
    (a : Pf Γ (incident S τ i j) 0) : Pf Γ .bot (2^156+20) := by
  refine Switch.casesIncident (X:=.bot) a (of_decide_eq_true rfl) (e:=2^156) (r:=2^156) ?_ ?_
  · exact noLowTriple (I.map (Force.addContext _ _)) (extra _ o) (extra _ h)
      (extra _ l) (get (u:=tripleF S τ i j) List.mem_cons_self)
  · exact noLowTriple (I.map (Force.addContext _ _)) (extra _ o) (extra _ h)
      (extra _ l) (get (u:=tripleF S τ j i) List.mem_cons_self)

private theorem noMove (I : Inputs Γ) (o : Pf Γ (ordinalFormula c) 512)
    (h : Pf Γ (defines S M b c q t) 0) (l : Pf Γ (inLevelF τ c) (2^145))
    (i : Fin n) (a : Pf Γ (Switch.moved S τ i) 0) :
    Pf Γ .bot (2^156+68) := by
  refine pad (openAt (A:=incident S.succ τ.succ i.succ 0) (Q:=.bot) (e:=2^156+20)
    a ((Switch.incSmall ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ k e
  have g := carry k h
  have r := carry k o
  rw [renDefines] at g
  rw [renOrd] at r
  exact noLowEdge (i:=i.succ) (j:=0) (I.map k) r g (Order.Compose.Rank.carryIn k l) e

theorem lowSwap (I : Inputs Γ) (o : Pf Γ (ordinalFormula c) 512)
    (h : Pf Γ (defines S M b c q t) 0) (l : Pf Γ (inLevelF τ c) (2^145))
    (i : Fin n) : Pf Γ (swap S τ i i) (2^200) := by
  let A := Switch.moved S τ i
  have a := noMove (I.map (Force.addContext Γ A)) (extra A o) (extra A h)
    (extra A l) i (get List.mem_cons_self)
  have u : Pf Γ (N (Switch.moved S τ i)) (2^156+70) :=
    (Order.Compose.done a).imp (by simp only [A,depth,Switch.movedDepth]; decide)
  exact pad (Switch.identity (τ:=τ) (i:=i) I.ground.equality u) (by decide)

theorem fixesLow (I : Inputs Γ) (o : Pf Γ (ordinalFormula c) 512)
    (h : Pf Γ (defines S M b c q t) 0) :
    ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ τ i, Pf Δ (inLevelF τ (f c)) (2^145) →
        Pf Δ (swap (f S) τ i i) (2^200) := by
  intro m Δ f k τ i l
  have g := carry k h
  have r := carry k o
  rw [renDefines] at g
  rw [renOrd] at r
  exact lowSwap (I.map k) r g l i

end Table
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end

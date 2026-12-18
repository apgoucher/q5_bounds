import Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedKeys
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBounds

/-! # Closing a regular level under a singleton-labelled row

Choose a common bound h for child t and condition r. Enlarge h
twice inside c. The first new level contains t and {r}. The
second and c account for the two further levels of the pair. -/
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
variable {h : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

private theorem atLayers (a : CheckRank.Frame Γ c L)
    (lo : Rank.Layer Γ h) (mid : Rank.Layer Γ u) (hi : Rank.Layer Γ v)
    (hu : Pf Γ (.mem h u) 24) (uv : Pf Γ (.mem u v) 24) (vc : Pf Γ (.mem v c) 24)
    (lt : Pf Γ (inLevelF t h) (2^100+256)) (lr : Pf Γ (inLevelF r h) (2^100+256))
    (b : Pf Γ (doubleton r r z) 0) (o : Pf Γ (opair t z j) 0) :
    Pf Γ (.mem j L) (2^110) := by
  have mt := mono mid.ground mid.ordinal mid.existsLevel hu lt
  have mz := Rank.doubleRank lo mid hu (pad b (by decide)) lr lr
  have p := Rank.pairRank mid hi a.layer uv vc
    ⟨pad o (by decide),of_decide_eq_true rfl⟩ mt (pad mz (by decide))
  exact pad (memOfIn a.layer.unif a.lev p) (by decide)

private theorem atBound (a : CheckRank.Frame Γ c L) (i : Pf Γ (.mem h c) 24)
    (l : Pf Γ (.mem α h) 48) (k : Pf Γ (.mem β h) 48)
    (st : Pf Γ (bounded t α) 24) (sr : Pf Γ (bounded r β) 24)
    (b : Pf Γ (doubleton r r z) 0) (o : Pf Γ (opair t z j) 0) :
    Pf Γ (.mem j L) (2^110+96) := by
  have low := a.below i
  have x := fromLower low.ground low.ordinal low.existsLevel (lowerOfBound l st)
  have y := fromLower low.ground low.ordinal low.existsLevel (lowerOfBound k sr)
  refine openOne (q:=.mem j L) (e:=2^110+48)
    (a.limit i).pf (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ f U
  have p := Hit.mk U (of_decide_eq_true rfl)
  have m := (a.map f).below p.right.pf
  refine openOne (q:=.mem j.succ L.succ) (e:=2^110)
    ((a.map f).limit p.right.pf).pf (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ g V
  have q := Hit.mk V (of_decide_eq_true rfl)
  have z' := comp f g
  have F := a.map z'
  exact atLayers (j:=j.succ.succ) (z:=z.succ.succ) F (low.map z') (m.map g)
    (F.below q.right.pf) (carry g p.left.pf) q.left.pf q.right.pf
    (Rank.carryIn z' x) (Rank.carryIn z' y) (carry z' b) (carry z' o)

private theorem atIndices (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem α c) 24) (k : Pf Γ (.mem β c) 24)
    (st : Pf Γ (bounded t α) 24) (sr : Pf Γ (bounded r β) 24)
    (b : Pf Γ (doubleton r r z) 0) (o : Pf Γ (opair t z j) 0) :
    Pf Γ (.mem j L) (2^123+495) := by
  let P := andF (.mem 0 c.succ) (andF (.mem α.succ 0) (.mem β.succ 0))
  have p := Hit.mk (commonBelow a pair e l k) (of_decide_eq_true rfl)
  have i := Order.added P Γ
  have t' := carry i st
  have r' := carry i sr
  rw [renBounded] at t' r'
  have q := atBound (j:=j.succ) (z:=z.succ) (a.map i) p.opened.left.pf
    p.opened.right.left.pf p.opened.right.right.pf t' r' (carry i b) (carry i o)
  exact p.elim (p:=.mem j L) (done q) (of_decide_eq_true rfl)

theorem rowAtLevel (a : CheckRank.Frame Γ c L)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty x) 0)
    (l : Pf Γ (.mem t L) 512) (k : Pf Γ (.mem r L) 512)
    (b : Pf Γ (doubleton r r z) 0) (o : Pf Γ (opair t z j) 0) :
    Pf Γ (.mem j L) (2^220) := by
  let P := andF (.mem 0 c.succ) (bounded t.succ 0)
  let Q := andF (.mem 0 c.succ.succ) (bounded r.succ.succ 0)
  have i := Order.added P Γ
  have f := Order.added Q (P :: Γ.map (rename Fin.succ))
  have g := comp i f
  have left := (a.values.character t).left.ap l
  have right := ((a.map i).values.character r.succ).left.ap (carry i k)
  have p := carry f left.opened.right.pf
  rw [renBounded] at p
  have h := atIndices (x:=x.succ.succ) (j:=j.succ.succ) (z:=z.succ.succ)
    (a.map g) (Graph.carryPair g pair) (carry g e)
    (carry f left.opened.left.pf) right.opened.left.pf p right.opened.right.pf
    (carry g b) (carry g o)
  have y := right.elim (p:=.mem j.succ L.succ) (done h) (of_decide_eq_true rfl)
  exact pad (left.elim (p:=.mem j L) (done y) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end

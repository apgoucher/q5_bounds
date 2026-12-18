import Q5Bounds.Q5.Lower.Frontend.CodeMixedHigh
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes

/-! # Displacement from one bounded copy of a coordinate

The segment and the offset graph are local witnesses at τ. Totality
at τ includes an output at the segment bound itself. For movement,
only the output at the given used index is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

def copy (p t τ β G : Fin n) :=
  andF (Table.segment p t τ β) (andF (.mem β τ)
    (andF (Table.admissible G τ β) (Table.initial G τ)))

def copied (p t τ : Fin n) :=
  ex (ex (copy p.succ.succ t.succ.succ τ.succ.succ 1 0))

theorem copyDepth (p t τ β G : Fin n) : depth (copy p t τ β G) ≤ 100 := by
  simp only [copy,depth_and,Table.depSegment,Table.depGraph,Table.initial,depth_ex,
    Table.depEntry,depth]
  decide

theorem copiedDepth (p t τ : Fin n) : depth (copied p t τ) ≤ 106 := by
  rw [copied,depth_ex,depth_ex]
  have := copyDepth p.succ.succ t.succ.succ τ.succ.succ 1 0
  omega

theorem renCopy (f : Fin n → Fin m) :
    rename f (copy p t τ β G) = copy (f p) (f t) (f τ) (f β) (f G) := by
  simp only [copy,Line.rename_and,Table.renSeg,Table.renAdm]
  rfl

theorem renCopied (f : Fin n → Fin m) :
    rename f (copied p t τ) = copied (f p) (f t) (f τ) := by
  simp only [copied,Line.rename_ex,renCopy]
  rfl

/-- Access to one local copy under any extension of the ambient deductions. -/
def Copies (Γ : List (HF.Formula n)) (b c p t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ, Pf Δ (.mem τ (f b)) 0 → Pf Δ (N (.mem τ (f c))) 0 →
      Pf Δ (coordinateF τ) 0 → Pf Δ (copied (f p) (f t) τ) (2^220)

theorem Copies.map (a : Copies Γ b c p t) (i : Force.extend f Γ Δ) :
    Copies Δ (f b) (f c) (f p) (f t) := fun j => a (comp i j)

theorem offsetOfData (seg : Pf Γ (Table.segment p t τ β) 24)
    (lo : Pf Γ (.mem i β) 9600) (adm : Pf Γ (Table.admissible G τ β) 72)
    (e : Pf Γ (entry G i j) 0) : Pf Γ (Table.offset p t τ i j) 9700 := by
  have a : Goal Γ (Table.data p t τ i j β G) 9648 :=
    (done seg).leftRight ((done lo).leftRight ((done adm).leftRight (done e)))
  have sm := Table.depOffset p t τ i j
  unfold Table.offset at sm ⊢
  rw [depth_ex] at sm
  refine pad (Deriv.exI β (d:=9660) ?_ (by rw [price,depth_ex]; unfold K; omega)) (by decide)
  rw [Line.rename_ex]
  apply Deriv.exI G (d:=9648)
  · simp only [Line.rename_and,Table.renSeg,Table.renAdm]
    exact a ((Table.depData ..).trans (by decide))
  · rw [price,← Line.rename_ex,depth_rename]
    unfold K; omega

/-- No new input is needed for the three level bounds on a triple code. -/
private theorem atLevel (a : CheckRank.Frame Γ b M) (l : Pf Γ (.mem i b) 10000) :
    Pf Γ (.mem i M) (2^120) :=
  pad (Order.Compose.memOfIn a.layer.unif a.lev (a.layer.contains l)) (by decide)

open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (codes)

theorem moveOfOffset (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (emptyAt : Pf Γ (ex (empty 0)) 512) (table : Pf Γ (Table.defines S M b c p t) 0)
    (hi : Pf Γ (.mem τ b) 0) (out : Pf Γ (N (.mem τ c)) 0)
    (co : Pf Γ (coordinateF τ) 0) (o : Pf Γ (Table.offset p t τ i j) 9700) :
    Pf Γ (Switch.moved S τ i) (2^227) := by
  have facts := Hit.mk (Table.sides o) ((Table.depFacts ..).trans (by decide))
  have l := Order.Compose.trans a.layer.ordinal hi facts.left.pf
  have r := Order.Compose.trans a.layer.ordinal hi facts.right.left.pf
  have arrow : Pf Γ (Table.arrow b c p t τ i j) (2^198) := by
    have u := (done hi).leftRight ((done out).leftRight ((done co).leftRight (done o)))
    exact pad (u ((Table.depArrow ..).trans (by decide))) (by decide)
  refine codes a pair emptyAt (atLevel a (pad hi (by decide)))
    (atLevel a (pad l (by decide))) (atLevel a (pad r (by decide)))
    ((Switch.movedDepth ..).le.trans (by decide)) ?_
  intro m Δ f h v z x y code
  have d := carry h table
  have w := carry h arrow
  rw [Table.renDefines] at d
  rw [Table.renArrow] at w
  let P := HF.Formula.mem z (f M)
  have k := Table.write (extra P d) (extra P w) (extra P x) (extra P y)
    (get List.mem_cons_self)
  have q := Switch.some (Switch.left (B:=tripleF (f S) (f τ) (f j) (f i))
    k (Switch.incSmall ..))
  exact pad (cite code (of_decide_eq_true rfl) ((Switch.movedDepth ..).le.trans (by decide)) q)
    (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end

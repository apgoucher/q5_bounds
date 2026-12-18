import Q5Bounds.Q5.Lower.Frontend.CodeMixedBase
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeApply

/-! # A displaced index cannot be used at both ends of a swap. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open Table (noSelf)

/-- Every used element of τ belongs to the left segment, with itself as witness. -/
theorem sideOfUsed (E : EqEnv Γ) (ui : Pf Γ (used p t τ i) 0) (h : Pf Γ (.mem i τ) 9500) :
    Pf Γ (Table.side p t τ i) 9560 := by
  have q := Switch.right (A:=HF.Formula.mem i i) (E.refl i) (of_decide_eq_true rfl)
  have w := (done h).leftRight ((done ui).leftRight (done q))
  have x : Goal Γ (Table.under p t τ i) 9536 := by
    refine Goal.witness i ?_
    rw [Line.rename_and,Line.rename_and,renUsed]
    exact w
  exact (done h).leftRight x ((Table.depSide ..).le.trans (by decide))

private theorem excludes (E : EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (h : Pf Γ (Table.defines S M b c p t) 0) (j' : Pf Γ (used p t τ j) 0)
    (a : Pf Γ (tripleF S τ i j) 0) : Pf Γ .bot 9600 := by
  have l := Hit.mk (Table.sides (Table.projections E h a).2.2.2)
    ((Table.depFacts p t τ i j).trans (by decide))
  have u := sideOfUsed E j' (pad l.right.left.pf (by decide))
  have z : Hit Γ (.all (Force.N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  exact pad (ap (z.atSlot j).pf (ap l.right.right.right.pf u)) (by decide)

theorem displaced (E : EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (h : Pf Γ (Table.defines S M b c p t) 0)
    (l : Pf Γ (used p t τ i) 0) (r : Pf Γ (used p t τ j) 128)
    (move : Pf Γ (Switch.moved S τ i) (2^228)) (a : Pf Γ (swap S τ i j) 0) :
    Pf Γ .bot (2^228+21) := by
  have u : Pf (incident S τ i j :: Γ) .bot 9630 := by
    let R := incident S τ i j
    let A := tripleF S τ i j
    let B := tripleF S τ j i
    let C := used p t τ j
    have e := E.push R
    have x := excludes ((e.push A).push C) (.tail _ (.tail _ (.tail _ irr)))
      (extra C (extra A (extra R h))) (j:=j) (i:=i) (τ:=τ)
      (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    have y := excludes (e.push B) (.tail _ (.tail _ irr))
      (extra B (extra R h)) (extra B (extra R l)) (i:=j) (get List.mem_cons_self)
    have k := cite (Q:=.bot) (extra A (extra R r)) ((usedDepth ..).le.trans (by decide))
      (of_decide_eq_true rfl) x
    exact pad (Switch.casesIncident (X:=.bot) (get (d:=0) (u:=R) List.mem_cons_self)
      (of_decide_eq_true rfl) k y) (by decide)
  let B := Switch.fixed S τ i j
  have v : Pf (B :: Γ) (Switch.fixed S τ i j) 0 := get List.mem_cons_self
  have k := ap (v.right (Order.fits (Switch.fixSmall S τ i j))) (extra B move)
  exact Switch.split a (of_decide_eq_true rfl) u k

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end

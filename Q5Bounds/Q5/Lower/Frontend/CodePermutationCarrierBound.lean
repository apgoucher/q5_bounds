import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierIndex
import Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionIndex

/-! # Enlarging the old index bound by the bound on moved indices

For an incident pair use the second bound. Otherwise the index is fixed
and the original bound suffices. The ordinal maximum works in both cases.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open Order.Compose.Joint.Ordinals (Inputs Rise chooseBound)
open private Order.Compose.Joint.Ordinals.Rise.index
  from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionIndex
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (renOrd ordOfReg regularAt)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {t u v i j r : Fin n}

def movedBelow (S t v : Fin n) := HF.Formula.all (.all
  ((incident S.succ.succ t.succ.succ 1 0).imp (.mem 1 v.succ.succ)))

def boundedSupport (S t : Fin n) :=
  ex (andF (.mem 0 t.succ) (movedBelow S.succ t.succ 0))

theorem movedDepth (S t v : Fin n) : depth (movedBelow S t v) ≤ 60 := by
  simp only [movedBelow,depth,Switch.incidentDepth]; decide

theorem boundedDepth (S t : Fin n) : depth (boundedSupport S t) ≤ 70 := by
  have l := movedDepth S.succ t.succ 0
  simp only [boundedSupport,depth_ex,depth_and,depth]; omega

private theorem chooseIndex (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (l : Rise Γ u r) (a : Rise Γ v r) (m : Hit Γ (movedBelow S t v) 24)
    (h : Pf Γ (swap S t i j) 0) (j0 : Pf Γ (.mem j u) 0) :
    Pf Γ (.mem i r) 202 := by
  let A := incident S t i j
  let B := Switch.fixed S t i j
  have b : Hit Γ (A.imp (.mem i v)) 28 := (m.atSlot i).atSlot j
  have n := (b.under A).ap (get (d:=0) List.mem_cons_self)
  have z : Pf (B :: Γ) B 0 := get List.mem_cons_self
  have eq := z.left (Order.fits (Switch.fixSmall ..))
  have e := E.push B
  have y := ap (e.mem (e.symm eq) (e.refl u)) (extra B j0)
  exact Switch.split h (of_decide_eq_true rfl)
    (Order.Compose.Joint.Ordinals.Rise.index (a.map (plusHyp Γ A)) (E.push A) (extra A o) (pad n.pf (by decide)))
    (Order.Compose.Joint.Ordinals.Rise.index (l.map (plusHyp Γ B)) e (extra B o) (pad y (by decide)))

private theorem oldOrMoved (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (l : Rise Γ u r) (a : Rise Γ v r) (m : Hit Γ (movedBelow S t v) 24)
    (rt : Pf Γ (.mem r t) 24) : Pf Γ (limitAt S t u) (2^101) := by
  let P := swap S.succ.succ t.succ.succ 1 0
  let Q := HF.Formula.mem 0 u.succ.succ
  let Δ := Q :: P :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have f : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ := by
    have i := comp (Order.Compose.up Γ) (Order.added P _)
    have w := comp i (plusHyp _ Q)
    exact w
  have oo := carry f o
  rw [renOrd] at oo
  have h := chooseIndex (S:=S.succ.succ) (t:=t.succ.succ) (i:=1) (j:=0)
    (E.map f) oo (l.map f) (a.map f) (m.map f)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have k : Goal Γ (encloses S t u r) 214 := (done h).imp.imp.all.all
  have g : Goal Γ (limitAt S t u) 250 := by
    apply Goal.witness (P:=andF (.mem 0 t.succ) (encloses S.succ t.succ u.succ 0)) r
    exact (done rt).leftRight k
  exact pad (g ((limitDepth ..).trans (by decide))) (by decide)

theorem limitOfBound (o : Inputs Γ) (c : Pf Γ (coordinateF t) 0)
    (ut : Pf Γ (.mem u t) 24) (m : Pf Γ (boundedSupport S t) (2^234)) :
    Pf Γ (limitAt S t u) (2^236) := by
  have a := Hit.mk m ((boundedDepth ..).trans (by decide))
  let P := andF (.mem 0 t.succ) (movedBelow S.succ t.succ 0)
  have i := Order.added P Γ
  have org := carry i (ordOfReg (regularAt c))
  rw [renOrd] at org
  refine pad (a.elim (p:=limitAt S t u) (e:=2^110+74) ?_ ((limitDepth ..).trans (by decide)))
    (by decide)
  intro sm
  refine chooseBound (u:=u.succ) (v:=0) (o.map i) org (carry i ut) a.opened.left.pf sm ?_
  intro Ξ j r l b rt ro
  have k : Force.extend id (P :: Γ.map (rename Fin.succ)) Ξ := by
    intro v h
    rw [renameId]
    exact j _ h
  exact oldOrMoved (S:=S.succ) (t:=t.succ) ((o.map i).ground.equality.map k)
    ro l b (a.opened.right.map k) rt

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end

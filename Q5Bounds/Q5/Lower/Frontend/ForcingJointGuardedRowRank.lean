import Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRowBase

/-! # The union of two arbitrary elements of a regular level

Read a bound on all the members of each guard from its level
certificate. These are also bounds on the rows in that level,
so the rank part of the support calculation supplies a common bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.GuardRow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF dep_step dep_con)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice.SetForcing.Term (unionF rowF consistentF)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (join Unions makeSet)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g p i τ δ T V : Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}

open private Ordinals.allRows from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionSupport
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

theorem cutHere {P : HF.Formula n} (h : Pf Γ P d) (s : depth P ≤ 430)
    (t : depth Q ≤ 430) (q : Pf (P :: Γ) Q e) : Pf Γ Q (max d e + 3) := by
  apply (h.cut q).enlarge _ (by omega)
  simp only [price,depth,K]; omega

private theorem sizeRanks (x s : Fin n) : depth (ranks x s) ≤ 430 := by
  have a := dep_in (0 : Fin (n+2)) s.succ.succ
  have b := dep_in (0 : Fin (n+2)) (Fin.succ 0)
  simp only [ranks,rank,depth_ex,depth_and,depth]
  omega

private theorem restrictBound (v : Hit Γ (bounded x t) 24) (s : Fin n) :
    Goal Γ (rank x s t) 35 := by
  let p := HF.Formula.mem 0 x.succ
  have h := ((v.fresh.under p).ap (get (d:=0) List.mem_cons_self)).under (inLevelF 0 s.succ)
  exact (done h.pf).imp.imp.all

private theorem rootRanks (k : Ground Γ) (reg : Pf Γ (regularF s) 24)
    (h : Pf Γ (inLevelF x s) 0) : Pf Γ (ranks x s) (2^101) := by
  have l := Hit.mk (lowerOfIn (k.uniformAt (ordOfReg reg)) h) (small (lowerDepth x s))
  apply pad (d:=max (2^100+131) 71+48) _ (by decide)
  refine l.elim (e:=71) ?_ (sizeRanks x s)
  rw [ranks,Line.rename_ex,Line.rename_and,renRank]
  refine Goal.witness (d:=59) 0 ?_
  rw [Line.rename_and,renRank]
  exact (done l.opened.left.pf).leftRight (restrictBound l.opened.right s.succ)

private theorem joinedRanks (k : Ordinals.Inputs Γ) (reg : Pf Γ (regularF s) 24)
    (ax : Pf Γ (inLevelF x s) 0) (ay : Pf Γ (inLevelF y s) 0)
    (cv : Pf Γ (cover x y z) 256) : Hit Γ (ranks z s) (2^111) := by
  let P := ranks x s
  let Q := ranks y s
  let Ξ := Q :: P :: Γ
  have i : Force.extend id Γ Ξ := Force.comp (push Γ P) (push _ Q)
  have u : Pf Ξ (ranks z s) (2^110+170) := Ordinals.combineRank (k.map i)
    (extra _ (extra _ cv)) (ordOfReg (extra _ (extra _ reg)))
    ⟨get (.tail _ List.mem_cons_self),sizeRanks ..⟩ ⟨get List.mem_cons_self,sizeRanks ..⟩
    (sizeRanks ..)
  have a := cutHere (extra P (rootRanks k.ground reg ay)) (sizeRanks ..) (sizeRanks ..) u
  exact ⟨pad (cutHere (rootRanks k.ground reg ax) (sizeRanks ..) (sizeRanks ..) a)
    (by decide),sizeRanks ..⟩

theorem inside (k : Ordinals.Inputs Γ) (reg : Pf Γ (regularF s) 24)
    (ax : Pf Γ (inLevelF x s) 0) (ay : Pf Γ (inLevelF y s) 0)
    (cv : Pf Γ (cover x y z) 256) : Pf Γ (inLevelF z s) (2^112) := by
  have o := ordOfReg reg
  have h := joinedRanks k reg ax ay cv
  let P := andF (.mem 0 s.succ) (rank z.succ s.succ 0)
  have i := added P Γ
  have ord := carry i o
  rw [renOrd] at ord
  have u := Ordinals.allRows (u:=0) (z:=z.succ) (k.ground.map i) ord
    (Rank.carryIn i (pad ax (by decide)))
    (Rank.carryIn i (pad ay (by decide))) (carry i cv) h.opened.right
  have l := lowerOfBound h.opened.left.pf u
  have low : Pf Γ (lowerBound z s) (2^111+48) := by
    refine h.elim (e:=2^100+2287) ?_ (small (lowerDepth ..))
    rw [renLower]
    exact done l
  exact pad (fromLower k.ground o (Decide.NameChild.existsLevel ax) low) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.GuardRow
end

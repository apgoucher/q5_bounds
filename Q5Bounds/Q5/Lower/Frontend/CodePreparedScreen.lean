import Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

/-! # Screening the checked input by reflecting any forced rejection -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Line.Ground (premise readout)
open Force
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Search (matrix someNat)

namespace RejectSize
open MatrixEval RejectPath
open Line.ScreenDepth
open private Line.ScreenDepth.plainCost Line.ScreenDepth.instCost Line.ScreenDepth.unaryCost
  Line.ScreenDepth.numCost Line.ScreenDepth.coreCost Line.ScreenDepth.matchCost
  from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

theorem total : cost MatrixEval.reject ≤ 2^235 + 1000000000 := by
  rw [MatrixEval.reject, cost, RejectRoot.Numeric.combined, cost, Unary.full, cost,
    Unary.combined, cost, Inst.combined, cost]
  have a := Line.ScreenDepth.plainCost
  have b := Line.ScreenDepth.instCost
  have c := Line.ScreenDepth.unaryCost
  have d := Line.ScreenDepth.numCost
  have e := Line.ScreenDepth.coreCost
  have f := Line.ScreenDepth.matchCost
  omega

private theorem arithmetic {a b : Nat} (h : a ≤ 1020+400*b)
    (g : b ≤ 2^235+1000000000) : a+2048 ≤ 2^244 := by omega

theorem search : depth (Line.searchF MatrixEval.reject)+2048 ≤ 2^244 :=
  arithmetic (search_depth _) total

private theorem inner {r : Nat} (u : HF.Formula (r+1)) : depth u ≤ depth (someNat u) := by
  rw [someNat,depth_ex,depth_and]
  omega

private theorem two {u : HF.Formula 3} (h : depth (Search.bothNat u)+2048 ≤ 2^244) :
    depth (someNat u)+2048 ≤ 2^244 :=
  (Nat.add_le_add_right (inner (someNat u)) 2048).trans h

theorem searchEq (P : MatrixEval.P) : Line.searchF P = Search.bothNat (matrix P) := rfl

theorem first : depth (someNat (matrix MatrixEval.reject))+2048 ≤ 2^244 :=
  two (u:=matrix MatrixEval.reject)
    (Eq.mp (congrArg (fun x => depth x+2048 ≤ 2^244) (searchEq _)) search)

private theorem unSomeDepth (u : HF.Formula 3)
    (h : depth (someNat u)+2048 ≤ 2^244) : depth u+2048 ≤ 2^244 :=
  (Nat.add_le_add_right (inner u) 2048).trans h

theorem last : depth (matrix MatrixEval.reject)+2048 ≤ 2^244 :=
  unSomeDepth (matrix MatrixEval.reject) first

end RejectSize

variable {n r : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
    {σ : Fin r → Fin n}

/-- The two descents share the same stronger condition, so the height
charges only the larger of their two branches. -/
theorem bothForced {a b : HF.Formula r} (L : Laws Γ w)
    (v : Pf Γ (valid w p) T) (sa : depth a ≤ T) (sb : depth b ≤ T)
    (h : Pf Γ (tr w p σ a) (2^252+4096)) (g : Pf Γ (tr w p σ b) (2^252+4096)) :
    Pf Γ (tr w p σ (andF a b)) floorHeight := by
  have da : depth (a.imp (N b)) ≤ B+3 := by simp only [depth]; unfold B; unfold T at *; omega
  have db : depth (N b) ≤ B+3 := by simp only [depth]; unfold B; unfold T at *; omega
  have ι := intoBelow Γ w p σ (a.imp (N b))
  have laws : Laws (below Γ w p σ (a.imp (N b))) (w.map Fin.succ) := Force.Laws.map L ι
  have u := topValid Γ w p σ (a.imp (N b))
  have old := carryValid ι v
  have link := pad (topEdge Γ w p σ (a.imp (N b))) (Nat.le_add_right _ 5)
  have move {c : HF.Formula r} (sc : depth c ≤ T) (f : Pf Γ (tr w p σ c) (2^252+4096)) :
      Pf (below Γ w p σ (a.imp (N b))) (tr (w.map Fin.succ) 0 (Fin.succ ∘ σ) c)
        (2^252+4096+9*T+20) := by
    have t := down laws (sc.trans (by decide)) old u link (carryTr ι f)
    exact pad t (by unfold T at *; omega)
  have refl := Force.self laws u
  have neg := Force.mp (a:=a) (b:=N b) (da.trans (by omega))
    (topForced Γ w p σ (a.imp (N b))) (pad u (by decide : T ≤ 2^252+4096+9*T+20))
    (pad refl (by decide)) (move sa h)
  have bad := Force.mp (a:=b) (b:=.bot) (db.trans (by omega)) neg
    (pad u (by decide : T ≤ 2^252+4096+9*T+20)) (pad refl (by decide)) (move sb g)
  exact pad (impI (a:=a.imp (N b)) (b:=.bot) (Γ:=Γ) (p:=p) (σ:=σ) (w:=w)
    (by rw [depth,depth]; omega) bad) (by decide)

def denialScope (Γ : List (HF.Formula n)) (w : Site n) (p x : Fin n) :=
  below Γ w p (fun _ => x) (Line.searchF MatrixEval.reject)

private theorem negative {x z : Fin n} {u : HF.Formula 1} (L : Laws Γ w)
    (v : Pf Γ (valid w p) T) (sm : depth u+2048 ≤ T)
    (live : Pf Γ (tr w p (fun _ => x) (VonNeumannArithmetic.number (0 : Fin 1))) (2^252))
    (a : Pf Γ (rename (fun _ => z) (andF (VonNeumannArithmetic.number 0) (N u))) T)
    (back : Pf (below Γ w p (fun _ => x) u) (rename (fun _ => z.succ) u) (2^252+4000)) :
    Pf Γ (tr w p (fun _ => x) (andF (VonNeumannArithmetic.number 0) (N u))) floorHeight := by
  have na : depth (VonNeumannArithmetic.number (0 : Fin 1)) ≤ T := by decide +kernel
  have nb : depth (N u) ≤ T := by rw [N,depth,depth]; omega
  have room : price (rename (fun _ => z) (andF (VonNeumannArithmetic.number 0) (N u))) ≤ K := by
    rw [price,depth_rename,depth_and]
    unfold K
    unfold T at na nb
    omega
  rw [Line.rename_and] at a room
  have i := intoBelow Γ w p (fun _ => x) u
  have no := carry i (a.right room)
  rw [Line.rename_comp,N,rename] at no
  have bad := ap no back
  have neg := impI (a:=u) (b:=.bot) (Γ:=Γ)
    (p:=p) (σ:=fun _ => x) (w:=w) (nb.trans (by decide)) bad
  exact bothForced L v na nb (pad live (by decide)) (pad neg (by decide))

/-- The only matrix obligation is a return deduction for rejection on a
fresh stronger condition. The original input stays in the old slot. -/
theorem screened {x z : Fin n} (L : Laws Γ w) (v : Pf Γ (valid w p) T)
    (live : Pf Γ (tr w p (fun _ => x) (VonNeumannArithmetic.number (0 : Fin 1))) (2^252))
    (a : Pf Γ (rename (fun _ => z) Line.acceptable) T)
    (back : Pf (denialScope Γ w p x) (rename (fun _ => z.succ)
      (Line.searchF MatrixEval.reject)) (2^252+4000)) :
    Pf Γ (tr w p (fun _ => x) Line.acceptable) floorHeight :=
  negative (x:=x) (z:=z) L v RejectSize.search live a back

end Q5Bounds.Frontend.SetProof.Prepared
end

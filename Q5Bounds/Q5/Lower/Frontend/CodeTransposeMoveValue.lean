import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveValueEquation

/-! # The next output for a new key of the offset graph

Regularity gives a bound r below τ for all earlier outputs. Under this
same bound, the next Separation yields an ordinal j below τ with the
unrestricted value equation. Existence needs no entry at the new key.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Goal done renOrd ordinalDown iffF ordDepth)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G τ β i j x y a v r : Fin n}

open GraphKit.Orders (coordinateF)
open Order.Compose.Joint.Ordinals (Inputs)

namespace Value

private theorem member (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (o : Pf Γ (ordinalFormula τ) 48) (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) (d : Pf Γ (nextSet j τ G i β) 0)
    (v : Pf Γ (Table.value G β i j) 0) : Pf Γ (.mem j τ) (2^111) := by
  let A := ordinalFormula j
  have w := ordinal k.ground.equality o bt rt b d v
  let u := plusHyp Γ A
  have h : Pf (A :: Γ) (.mem j τ) (2^110+140) := by
    refine below (j:=j) (k.map u) (.tail _ irr) (extra A o) (extra A bt)
      (extra A rt) (get List.mem_cons_self) ?_
    intro x
    let B := HF.Formula.mem x j
    have m := (guardAt (extra A d) x).left.start.right
    exact pointBand ((k.ground.equality.push A).push B) (extra B (extra A (ordinalDown o rt)))
      ((b.under A).under B) (pad m.pf (by decide))
  exact pad (cite (Q:=.mem j τ) w ((ordDepth ..).trans (by decide)) (of_decide_eq_true rfl) h)
    (by decide)

private theorem point (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (o : Pf Γ (ordinalFormula τ) 48) (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) (d : Pf Γ (nextSet j τ G i β) 0) :
    Pf Γ (andF (.mem j τ) (Table.value G β i j)) (2^112) := by
  let A := Table.value G β i j
  have q := equation k.ground.equality o bt rt b d
  have m := member (k.map (plusHyp Γ A)) (.tail _ irr) (extra A o)
    (extra A bt) (extra A rt) (b.under A) (extra A d) (get List.mem_cons_self)
  have w := cite (Q:=.mem j τ) q ((valDepth ..).trans (by decide)) (of_decide_eq_true rfl) m
  have z := valDepth G β i j
  exact pad ((done w).leftRight (done q) (by rw [depth_and,depth]; omega)) (by decide)

theorem size (τ G β i : Fin n) :
    depth (ex (andF (.mem 0 τ.succ) (Table.value G.succ β.succ i.succ 0))) ≤ 430 := by
  have z := valDepth G.succ β.succ i.succ 0
  rw [depth_ex,depth_and,depth]; omega

theorem fromBound (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (law : Order.closed n nextLaw ∈ Γ)
    (o : Pf Γ (ordinalFormula τ) 48) (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) :
    Pf Γ (ex (andF (.mem 0 τ.succ) (Table.value G.succ β.succ i.succ 0))) (2^113) := by
  let P := nextSet 0 τ.succ G.succ i.succ β.succ
  have f := added P Γ
  have a : Hit Γ (ex P) 8 := ⟨nextAt law τ G i β, by
    have t := guardDepth 0 τ.succ G.succ i.succ β.succ
    rw [depth_ex]
    unfold P
    omega⟩
  have w := point (j:=0) (τ:=τ.succ) (G:=G.succ) (i:=i.succ) (β:=β.succ) (r:=r.succ)
    (k.map f) (f _ irr) (carry f o) (carry f bt) (carry f rt) (b.map f) a.opened.pf
  refine pad (a.elim (p:=ex (andF (.mem 0 τ.succ) (Table.value G.succ β.succ i.succ 0)))
    (e:=2^112+12) ?_ (size ..)) (by decide)
  refine Goal.witness (P:=andF (.mem 0 τ.succ.succ)
    (Table.value G.succ.succ β.succ.succ i.succ.succ 0)) 0 ?_
  exact done w

end Value

theorem nextValue (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (ext : Ext Γ) (agree : Order.closed n Table.equalAx ∈ Γ)
    (law : Order.closed n nextLaw ∈ Γ) (co : Pf Γ (coordinateF τ) 0)
    (bt : Pf Γ (.mem β τ) 24) (it : Pf Γ (.mem i τ) 24)
    (g : Pf Γ (Table.admissible G τ β) 0) :
    Pf Γ (ex (andF (.mem 0 τ.succ) (Table.value G.succ β.succ i.succ 0))) (2^115) := by
  have u := regularOutputs k.ground ext agree co it g
  have h := Hit.mk u ((outputsSize ..).trans (by decide))
  let P := andF (.mem 0 τ.succ) (outputsBelow G.succ i.succ 0)
  have f := added P Γ
  have o := Order.Compose.ordOfReg (Order.Compose.regularAt co)
  have w := Value.fromBound (τ:=τ.succ) (i:=i.succ) (β:=β.succ) (r:=0) (G:=G.succ)
    (k.map f) (f _ irr) (f _ law) (carry f o) (carry f bt) h.opened.left.pf h.opened.right
  exact pad (h.elim (p:=ex (andF (.mem 0 τ.succ) (Table.value G.succ β.succ i.succ 0)))
    (e:=2^113) (done w) (Value.size ..)) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end

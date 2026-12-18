import Q5Bounds.Q5.Lower.Frontend.CodeSitePureLogic

/-! # Induction on the complement of a set supplies Foundation in its rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Prepared.Tag (closedAt)
open Order.Compose (iffF)
open private Line.downF Line.powersF Line.omegaF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {n d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
  {P : HF.Formula (n+1)} {x y z c : Fin n}

open Line.Ground (inductionF beforeF progressiveF)

def avoids : HF.Formula 3 := .imp (.mem 0 1) .bot
def ambientInd : HF.Formula 1 := .all (inductionF avoids)
def minimal : HF.Formula 3 :=
  andF (.mem 0 1) (restrictAt 2 (.imp (.mem 0 2) (.imp (.mem 0 1) .bot)))

private theorem minimalAt {Δ : List (HF.Formula 3)}
    (i : Proof Δ (beforeF avoids) 0) (m : Proof Δ (.mem 0 1) 0) :
    Proof Δ minimal 48 := by
  let A := HF.Formula.mem (0 : Fin 4) 3
  let B := HF.Formula.mem (0 : Fin 4) 2
  let C := HF.Formula.mem (0 : Fin 4) 1
  let Ξ := C :: B :: A :: Δ.map (rename Fin.succ)
  have a : Proof Ξ B 0 := useHyp (.tail _ List.mem_cons_self)
  have b : Proof Ξ C 0 := useHyp List.mem_cons_self
  have t : Proof Ξ (C.imp (B.imp .bot)) 2 :=
    more C (more B (more A (i.fresh.enlarge (of_decide_eq_true rfl) le_rfl)))
  have v := ((t.mp b).mp a).impI.impI.impI.allI
  exact (m.andI (v.enlarge (r:=4096) (e:=14) (of_decide_eq_true rfl) le_rfl)
    (of_decide_eq_true rfl)).enlarge (of_decide_eq_true rfl) (by decide)

private theorem progress {Δ : List (HF.Formula 2)}
    (down : Proof Δ (downAt 1) 0) (m : Proof Δ (.mem 0 1) 0)
    (no : Proof Δ ((inside 1 minimal).imp .bot) 0) :
    Proof Δ (progressiveF avoids) 80 := by
  let A := beforeF avoids
  let B := HF.Formula.mem (0 : Fin 3) 1
  let Ξ := B :: A :: Δ.map (rename Fin.succ)
  have i : Proof Ξ A 0 := useHyp (.tail _ List.mem_cons_self)
  have j : Proof Ξ B 0 := useHyp List.mem_cons_self
  have l := descend (c:=2) (x:=1) (more B (more A (up down))) (more B (more A (up m))) j
  have a := insideI (c:=2) (P:=andF (.mem 0 2) (restrictAt 3 (.imp (.mem 0 3) (.imp (.mem 0 1) .bot))))
    0 l (minimalAt i j) (of_decide_eq_true rfl)
  have b := (more B (more A (up no))).mp a
  exact b.impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem foundation : Deduces ambientInd .foundation := by
  let A := HF.Formula.mem (0 : Fin 2) 1
  let B := inside (1 : Fin 2) (.mem 0 1)
  let N := (inside (1 : Fin 2) minimal).imp .bot
  let Ξ := N :: B :: A :: [Line.downF,ambientInd].map (rename Fin.succ)
  have no : Proof Ξ N 0 := useHyp List.mem_cons_self
  have witness : Proof Ξ B 0 := useHyp (.tail _ List.mem_cons_self)
  have m : Proof Ξ A 0 := useHyp (.tail _ (.tail _ List.mem_cons_self))
  have d : Proof Ξ (downAt 1) 0 := useHyp (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have t : Proof Ξ (inductionF avoids) 2 :=
    more N (more B (more A ((useHyp (p:=ambientInd) (.tail _ List.mem_cons_self)).fresh.enlarge
      (of_decide_eq_true rfl) le_rfl)))
  have r := restrictAll 1 (t.mp (progress d m no)) (of_decide_eq_true rfl)
  exact (witness.mp r).impI.classical.impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
end

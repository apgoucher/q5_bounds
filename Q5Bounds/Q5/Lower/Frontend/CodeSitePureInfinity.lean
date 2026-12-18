import Q5Bounds.Q5.Lower.Frontend.CodeSitePureLogic

/-! # Use the same inductive set and its same members for relativised Infinity -/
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

def startAt (c w : Fin n) :=
  inside c (andF (.mem 0 w.succ)
    (restrictAt c.succ ((HF.Formula.mem 0 (Fin.succ 0)).imp .bot)))

def nextAt (c w x : Fin n) :=
  inside c (andF (.mem 0 w.succ)
    (restrictAt c.succ (iffF (.mem 0 (Fin.succ 0))
      (orF (.mem 0 x.succ.succ) (.eq 0 x.succ.succ)))))

def steps (c w : Fin n) :=
  restrictAt c ((HF.Formula.mem 0 w.succ).imp (nextAt c.succ w.succ 0))

variable {w : Fin n}

theorem start (down : Proof Γ (downAt c) 0) (m : Proof Γ (.mem w c) 24)
    (a : Proof Γ (ex (andF (empty 0) (.mem 0 w.succ))) 72) :
    Proof Γ (startAt c w) 132 := by
  let P := andF (empty 0) (.mem 0 w.succ)
  have h : Proof (P :: Γ.map (rename Fin.succ)) P 0 := useHyp List.mem_cons_self
  have i := h.right (of_decide_eq_true rfl)
  have j := descend (x:=w.succ) (c:=c.succ) (more P (up down)) (more P (up m)) i
  have b := restrictAll c.succ (h.left (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have u := i.andI b (of_decide_eq_true rfl)
  have g : Proof (P :: Γ.map (rename Fin.succ)) (startAt c.succ w.succ) 68 :=
    insideI (e:=56) (P:=andF (.mem 0 w.succ.succ)
      (restrictAt c.succ.succ ((HF.Formula.mem 0 (Fin.succ 0)).imp .bot))) 0 j u (of_decide_eq_true rfl)
  exact (a.exE (q:=startAt c w) g (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)).enlarge le_rfl (by decide)

theorem next (down : Proof Γ (downAt c) 0) (m : Proof Γ (.mem w c) 24)
    (a : Proof Γ (ex (andF (VonNeumannArithmetic.successor x.succ 0) (.mem 0 w.succ))) 75) :
    Proof Γ (nextAt c w x) 132 := by
  let P := andF (VonNeumannArithmetic.successor x.succ 0) (.mem 0 w.succ)
  have h : Proof (P :: Γ.map (rename Fin.succ)) P 0 := useHyp List.mem_cons_self
  have i := h.right (of_decide_eq_true rfl)
  have j := descend (x:=w.succ) (c:=c.succ) (more P (up down)) (more P (up m)) i
  have b := restrictAll c.succ (h.left (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have u := i.andI b (of_decide_eq_true rfl)
  have g : Proof (P :: Γ.map (rename Fin.succ)) (nextAt c.succ w.succ x.succ) 68 :=
    insideI (e:=56) (P:=andF (.mem 0 w.succ.succ)
      (restrictAt c.succ.succ (iffF (.mem 0 (Fin.succ 0))
        (orF (.mem 0 x.succ.succ.succ) (.eq 0 x.succ.succ.succ))))) 0 j u (of_decide_eq_true rfl)
  exact (a.exE (q:=nextAt c w x) g (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)).enlarge le_rfl (by decide)

theorem inductiveWitness (down : Proof Γ (downAt c) 0) (m : Proof Γ (.mem w c) 24)
    (a : Proof Γ (LaverWA0.VonNeumannArithmetic.inductiveSet w) 48) :
    Proof Γ (inside c (andF (startAt c.succ 0) (steps c.succ 0))) 176 := by
  let P := HF.Formula.mem 0 w.succ
  let Q := HF.Formula.mem 0 c.succ
  have i : Proof (P :: Q :: Γ.map (rename Fin.succ)) P 0 := useHyp List.mem_cons_self
  have h := (more P (more Q (a.right (of_decide_eq_true rfl)).fresh)).mp i
  have n := next (w:=w.succ) (x:=0) (c:=c.succ) (more P (more Q (up down)))
    (more P (more Q (up m))) (h.enlarge (of_decide_eq_true rfl) le_rfl)
  have t : Proof Γ (steps c w) 140 := n.impI.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  have u := (start down m (a.left (of_decide_eq_true rfl))).andI t (of_decide_eq_true rfl)
  exact insideI (P:=andF (startAt c.succ 0) (steps c.succ 0)) w m u (of_decide_eq_true rfl)

theorem infinity : Deduces Line.omegaF .infinity := by
  let G := [Line.downF,Line.omegaF]
  let B := andF (LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin 2))
    (.all (iffF (.mem 0 (Fin.succ 0)) (number 0)))
  let P := andF (.mem 0 (Fin.succ 0)) B
  have a : Proof G (ex P) 0 := useHyp (.tail _ List.mem_cons_self)
  have h : Proof (P :: G.map (rename Fin.succ)) P 0 := useHyp List.mem_cons_self
  have d : Proof (P :: G.map (rename Fin.succ)) (downAt 1) 0 :=
    useHyp (.tail _ List.mem_cons_self)
  have t := inductiveWitness d (w:=0) (h.left (of_decide_eq_true rfl))
    ((h.right (of_decide_eq_true rfl)).left (of_decide_eq_true rfl))
  exact (a.exE (q:=closedAt (PureZFCore.sentence .infinity)) t
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
end

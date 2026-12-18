import Q5Bounds.Q5.Lower.Frontend.CodeSitePureLogic

/-! # Power Set in the chosen rank -/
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

def inSub (c z x : Fin n) :=
  restrictAt c ((HF.Formula.mem 0 z.succ).imp (.mem 0 x.succ))

def inPower (c b x : Fin n) :=
  restrictAt c (iffF (.mem 0 b.succ) (inSub c.succ 0 x.succ))

def fullPower (b x : Fin n) :=
  HF.Formula.all (iffF (.mem 0 b.succ) (Superhuge.subset 0 x.succ))

theorem absoluteSub (d : Proof Γ (downAt c) 0) (l : Proof Γ (.mem z c) 0)
    (h : Proof Γ (inSub c z x) 0) : Proof Γ (Superhuge.subset z x) 16 := by
  let P := HF.Formula.mem 0 z.succ
  have u : Proof (P :: Γ.map (rename Fin.succ)) P 0 := useHyp List.mem_cons_self
  have m := descend (c:=c.succ) (x:=z.succ) (more P (up d)) (more P (up l)) u
  have t := ((more P h.fresh).mp m).mp u
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem restrictPower {b : Fin n} (d : Proof Γ (downAt c) 0)
    (l : Proof Γ (.mem z c) 0) (h : Proof Γ (fullPower b x) 24) :
    Proof Γ (iffF (.mem z b) (inSub c z x)) 120 := by
  have a : Proof Γ (iffF (.mem z b) (Superhuge.subset z x)) 26 :=
    (h.allE z).enlarge (of_decide_eq_true rfl) le_rfl
  let M := HF.Formula.mem z b
  let S := inSub c z x
  have m : Proof (M :: Γ) M 0 := useHyp List.mem_cons_self
  have i : Proof (S :: Γ) S 0 := useHyp List.mem_cons_self
  have f := (more M (a.left (of_decide_eq_true rfl))).mp m
  have g := (more S (a.right (of_decide_eq_true rfl))).mp
    (absoluteSub (more S d) (more S l) i)
  have t := (restrictAll c f (of_decide_eq_true rfl)).impI
  exact (t.andI g.impI (of_decide_eq_true rfl)).enlarge (of_decide_eq_true rfl) (by decide)

theorem powerWitness {b : Fin n} (d : Proof Γ (downAt c) 0)
    (h : Proof Γ (andF (.mem b c) (fullPower b x)) 0) :
    Proof Γ (inside c (inPower c.succ 0 x.succ)) 144 := by
  let A := HF.Formula.mem 0 c.succ
  have m : Proof (A :: Γ.map (rename Fin.succ)) A 0 := useHyp List.mem_cons_self
  have u := restrictPower (x:=x.succ) (b:=b.succ) (c:=c.succ)
    (more A (up d)) m (more A (up (h.right (of_decide_eq_true rfl))))
  have v : Proof Γ (inPower c b x) 132 :=
    u.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
  exact insideI (P:=inPower c.succ 0 x.succ) b (h.left (of_decide_eq_true rfl)) v (of_decide_eq_true rfl)

theorem power : Deduces Line.powersF .powerSet := by
  let A := HF.Formula.mem (0 : Fin 2) 1
  let G := [Line.downF,Line.powersF]
  let Δ := A :: G.map (rename Fin.succ)
  let P := andF (.mem 0 (2 : Fin 3)) (fullPower 0 1)
  let Q := inside (1 : Fin 2) (inPower 2 0 1)
  have h : Proof G Line.powersF 0 := useHyp (.tail _ List.mem_cons_self)
  have m : Proof Δ A 0 := useHyp List.mem_cons_self
  have b : Proof Δ (ex P) 3 :=
    ((more A h.fresh).mp m).enlarge (of_decide_eq_true rfl) le_rfl
  have d : Proof (P :: Δ.map (rename Fin.succ)) (downAt 2) 0 :=
    useHyp (.tail _ (.tail _ List.mem_cons_self))
  have res : Proof Δ Q 192 :=
    b.exE (q:=Q) (powerWitness (b:=0) (x:=1) d (useHyp List.mem_cons_self))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact res.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
end

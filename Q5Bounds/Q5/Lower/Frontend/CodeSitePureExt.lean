import Q5Bounds.Q5.Lower.Frontend.CodeSitePureLogic

/-! # Extensionality in the chosen rank -/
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

def agrees (c x y : Fin n) :=
  restrictAt c (iffF (.mem 0 x.succ) (.mem 0 y.succ))

def ambientExt : HF.Formula 1 := rename Fin.elim0 (PureZFCore.sentence .extensionality)

theorem compare (down : Proof Γ (downAt c) 0) (a : Proof Γ (.mem x c) 0)
    (b : Proof Γ (.mem y c) 0) (r : Proof Γ (agrees c x y) 0) (z : Fin n) :
    Proof Γ (iffF (.mem z x) (.mem z y)) 60 := by
  have test : Proof Γ ((HF.Formula.mem z c).imp (iffF (.mem z x) (.mem z y))) 2 :=
    (r.allE z).enlarge (of_decide_eq_true rfl) le_rfl
  let X := HF.Formula.mem z x
  let Y := HF.Formula.mem z y
  have forward : Proof (X :: Γ) X 0 := useHyp List.mem_cons_self
  have back : Proof (Y :: Γ) Y 0 := useHyp List.mem_cons_self
  have l := (more X test).mp (descend (more X down) (more X a) forward)
  have h := (more Y test).mp (descend (more Y down) (more Y b) back)
  have f := ((l.left (of_decide_eq_true rfl)).mp forward).impI
  have g := ((h.right (of_decide_eq_true rfl)).mp back).impI
  exact (f.andI g (of_decide_eq_true rfl)).enlarge (of_decide_eq_true rfl) (by decide)

theorem ext : Deduces ambientExt .extensionality := by
  let A := HF.Formula.mem (0 : Fin 2) 1
  let B := HF.Formula.mem (0 : Fin 3) 2
  let C := agrees (2 : Fin 3) 1 0
  let Δ := C :: B :: (A :: [Line.downF,ambientExt].map (rename Fin.succ)).map (rename Fin.succ)
  have p : Proof Δ (agrees 2 1 0) 0 := useHyp List.mem_cons_self
  have b : Proof Δ (.mem 0 2) 0 := useHyp (.tail _ List.mem_cons_self)
  have a : Proof Δ (.mem 1 2) 0 := useHyp (.tail _ (.tail _ List.mem_cons_self))
  have d : Proof Δ (downAt 2) 0 := useHyp (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have e : Proof Δ (rename (fun _ => (2 : Fin 3)) ambientExt) 0 :=
    useHyp (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have t := compare (x:=2) (y:=1) (c:=3) (up d) (up a) (up b) (up p) 0
  have h := ((e.allE 1).allE 0).mp t.allI
  have j : Proof Δ (.eq 1 0) 80 := h.enlarge (of_decide_eq_true rfl) (by decide)
  exact j.impI.impI.allI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
end

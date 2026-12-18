import Q5Bounds.Q5.Lower.Frontend.ForcingCrossMember
import Q5Bounds.Q5.Lower.Frontend.CodeNameChild
import Q5Bounds.Q5.Lower.Frontend.CodeChainInput

/-! # Uniform comparison of equality with an early name suffices for both membership directions -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
variable {A E : Site n} {p q : Fin n}

namespace Literal

open Foundation.Chain (eval box)
open Atoms.EqLogic (renEq)

def atCut (A E : Site n) (a x y p c : Fin n) :=
  (cutF p a c).imp ((HF.Formula.mem c E.carrier).imp
    (iffF (eqAt A p x y) (eqAt E c x y)))

def atPoint (A E : Site n) (a x y p : Fin n) :=
  (HF.Formula.mem p A.carrier).imp (.all (atCut (A.map Fin.succ) (E.map Fin.succ)
    a.succ x.succ y.succ p.succ 0))

def against (A E : Site n) (a x y : Fin n) :=
  (HF.Formula.mem y E.names).imp (.all (atPoint (A.map Fin.succ) (E.map Fin.succ)
    a.succ x.succ y.succ 0))

def claim (A E : Site n) (a x : Fin n) :=
  (HF.Formula.mem x E.names).imp (.all (against (A.map Fin.succ) (E.map Fin.succ)
    a.succ x.succ 0))

theorem renameClaim (f : Fin n → Fin m) :
    rename f (claim A E a x) = claim (A.map f) (E.map f) (f a) (f x) := by
  simp only [claim,against,atPoint,atCut,iffF,Line.rename_and,rename,renCut,renEq]
  rfl

def P : HF.Formula 7 := claim ⟨2,3,1⟩ ⟨4,5,1⟩ 6 0

def params (α : Fin 19 → Fin n) (R S : Fin n) : Fin 6 → Fin n :=
  Fin.cases S (Fin.cases (α 14) (Fin.cases (α 15)
    (Fin.cases (α 3) (Fin.cases R (fun _ => α 9)))))

theorem paramsMap (f : Fin n → Fin m) :
    f ∘ params α R S = params (f ∘ α) (f R) (f S) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (fun _ => rfl))))) i

theorem evalP (α : Fin 19 → Fin n) (R S x : Fin n) :
    eval P (params α R S) x = claim (targetSite α) (sourceSite α R S) (α 9) x := by
  rw [eval,P,renameClaim]
  rfl

attribute [local irreducible] Force.tr

theorem claimDepth (A E : Site n) (a x : Fin n) : depth (claim A E a x) ≤ 100 := by
  have h := Atoms.EqLogic.eqDepth (((A.map Fin.succ).map Fin.succ).map Fin.succ)
    (Fin.succ 0) x.succ.succ.succ (Fin.succ 0).succ
  have l := Atoms.EqLogic.eqDepth (((E.map Fin.succ).map Fin.succ).map Fin.succ)
    0 x.succ.succ.succ (Fin.succ 0).succ
  have k := dep_cut (Fin.succ 0) a.succ.succ.succ 0
  simp only [claim,against,atPoint,atCut,iffF,depth_and,depth]
  omega

theorem smallP : depth P ≤ 100 := claimDepth _ _ _ _

theorem specializeP (i : Force.extend α (head Ω) Γ)
    (h : Pf Γ (eval P (params α R S) x) T)
    (nx : Pf Γ (.mem x S) (2*T)) (nz : Pf Γ (.mem z S) (2*T)) (pt : Point Γ α p c) :
    Hit Γ (iffF (eqAt (targetSite α) p x z) (eqAt (sourceSite α R S) c x z)) (2*T+11) := by
  rw [evalP] at h
  have l := ((Hit.mk h (small (claimDepth ..))).ap nx).atSlot z
  simp only [against,atPoint,atCut,iffF,Line.rename_and,rename,renCut,renEq] at l
  have u := (l.ap nz).atSlot p
  simp only [Line.rename_and,rename,renCut,renEq] at u
  have v := (u.ap pt.live).atSlot c
  simp only [Line.rename_and,rename,renCut,renEq] at v
  exact (v.ap pt.cut).ap (validCutAt i pt.live pt.cut)

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end

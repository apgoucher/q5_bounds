import Q5Bounds.Q5.Lower.Frontend.ForcingCrossMerge

/-! # Closing the condition and name binders in the comparison -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and)
open GraphKit.Orders (cutF edgeF carrierF dep_edge dep_relation dep_set)
open Force (Pf K get ap pad carry comp T Site)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private shortCut from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion
open Atoms.EqLogic (eqAt memAt included)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
open Foundation.Chain (eval box)
open Line.Ground (beforeF inductionF progressiveF)
attribute [local irreducible] Force.tr

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u p a b c : Fin n} {f : Fin n → Fin m} {A : Site n}
  {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}

/-- The open table data are independent of the subject of the induction. -/
structure Tables (Γ : List (HF.Formula n)) (Ω : List (HF.Formula 1))
    (α : Fin 19 → Fin n) (R S : Fin n) : Prop where
  introHead : Force.extend α (head Ω) Γ
  col : Atoms.Equation.Instances Ω
  car : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0
  desc : Pf Γ (Order.describes edgeF R (α 9)) 0
  names : Pf Γ (rename (two S (α 9)) nameSet) (T+48)

theorem Scope.tables (s : Scope Γ Ω α R S x) : Tables Γ Ω α R S :=
  ⟨s.introHead,s.col,s.car,s.desc,s.names⟩

theorem Tables.atName (t : Tables Γ Ω α R S) (h : Pf Γ (.mem x S) T) : Scope Γ Ω α R S x :=
  ⟨t.introHead,t.col,t.car,t.desc,t.names,h⟩

theorem Tables.map (t : Tables Γ Ω α R S) (i : Force.extend f Γ Δ) :
    Tables Δ Ω (f ∘ α) (f R) (f S) := by
  have c := carry i t.car
  have r := carry i t.desc
  have s := carry i t.names
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at c r
  rw [Line.rename_comp,SetArithmetic.two_map] at s
  exact ⟨comp t.introHead i,t.col,c,r,s⟩

private theorem provePoint (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (p : Fin n) :
    Goal Γ (atPoint (targetSite α) (sourceSite α R S) (α 9) x y p) (2*T+1041) := by
  let V := HF.Formula.mem p (α 14)
  have i := up (V :: Γ)
  have j := comp (push Γ V) i
  have v : Pf (V :: Γ) V 0 := get List.mem_cons_self
  have k := proveCut (p:=p.succ) (s.map j) (t.map j) (priorMap j ih) (carry i v) 0
  exact k.all.imp

private theorem proveAgainst (s : Scope Γ Ω α R S x)
    (ih : Pf Γ (priorAt α R S x) 0) (y : Fin n) :
    Goal Γ (against (targetSite α) (sourceSite α R S) (α 9) x y) (2*T+1047) := by
  let V := HF.Formula.mem y S
  have i := up (V :: Γ)
  have j := comp (push Γ V) i
  have v : Pf (V :: Γ) V T := get List.mem_cons_self
  have k := provePoint (s.map j) ((s.tables.map j).atName (x:=y.succ) (carry i v))
    (priorMap j ih) 0
  exact k.all.imp

/-- The progressive step holds uniformly for all further choices of names and conditions. -/
theorem stepP (t : Tables Γ Ω α R S) (ih : Pf Γ (priorAt α R S x) 0) :
    Pf Γ (eval P (params α R S) x) (2*T+1053) := by
  let V := HF.Formula.mem x S
  have i := up (V :: Γ)
  have j := comp (push Γ V) i
  have v : Pf (V :: Γ) V T := get List.mem_cons_self
  have k := proveAgainst ((t.map j).atName (x:=x.succ) (carry i v)) (priorMap j ih) 0
  rw [evalP]
  have h : Goal Γ (claim (targetSite α) (sourceSite α R S) (α 9) x) (2*T+1053) := k.all.imp
  exact h (small (claimDepth ..))

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal
end

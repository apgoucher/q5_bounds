import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinGraph

/-! # From two linked evaluation sets to signed transport

The argument of Realize.transport evaluates Table.run twice. In an open
deduction its last step needs only two sets X,Y, the graph entry e(X,Y),
and each evaluation law at one point. Take that point to be the carrier
of the corresponding site. Use the graph's membership clause on those
points, then eliminate X and Y. The short bound works with either sign,
including the syntactic forcing translation of a negation.

The construction of X and Y by operations on the two rooms is separate.
In particular, one cannot use a move clause indexed by the whole
translation, as it is not among the registered tests.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open GraphKit
open Source.Forcing.Realize (tests)
open SetArithmetic (two three)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {P : HF.Formula 2} {x z u v b j : Fin n}

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private twoMore from Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinTests

def truthAt (E : Site n) (d X : Fin n) (σ : Fin r → Fin n) (a : HF.Formula r) :=
  andF ((tr E d σ a).imp (.mem E.carrier X)) ((HF.Formula.mem E.carrier X).imp (tr E d σ a))

def readings (E F : Site n) (e d y X Y : Fin n) (σ τ : Fin r → Fin n) (a : HF.Formula r) :=
  andF (entry e X Y) (andF (truthAt E d X σ a) (truthAt F y Y τ a))

def evaluated (E F : Site n) (e d y : Fin n) (σ τ : Fin r → Fin n) (a : HF.Formula r) :=
  ex (ex (readings (E.map twoMore) (F.map twoMore) (twoMore e) (twoMore d) (twoMore y)
    1 0 (twoMore ∘ σ) (twoMore ∘ τ) a))

variable {X Y : Fin n}

theorem readingsDepth (E F : Site n) (e d y X Y : Fin n)
    (σ τ : Fin r → Fin n) (a : HF.Formula r) :
    depth (readings E F e d y X Y σ τ a) ≤ 96 + 4*depth a := by
  have s : depth (tr E d σ a) ≤ 86+4*depth a := Line.Ground.depth_bound ..
  have t : depth (tr F y τ a) ≤ 86+4*depth a := Line.Ground.depth_bound ..
  have u : depth (entry e X Y) = 24 := rfl
  simp only [readings,truthAt,depth_and,depth,u]
  omega

theorem Registry.useReadings (g : Registry Γ e)
    (large : 560 ≤ h) (car : Pf Γ (entry e E.carrier F.carrier) h)
    (sm : depth a ≤ 2^220+1) (sets : Pf Γ (readings E F e d y X Y σ τ a) 0)
    (yes : Pf Γ (tr E d σ a) 0) : Pf Γ (tr F y τ a) (h+75) := by
  have size := readingsDepth E F e d y X Y σ τ a
  simp only [readings,depth_and] at size
  unfold readings at sets
  have cost : price (readings E F e d y X Y σ τ a) ≤ K := by
    simp only [price,K,readings,depth_and]
    omega
  have both := sets.right cost
  have easy : price (andF (truthAt E d X σ a) (truthAt F y Y τ a)) ≤ K := by
    simp only [price,K,depth_and]
    omega
  have smallE : price (truthAt E d X σ a) ≤ K := by unfold price K; omega
  have smallF : price (truthAt F y Y τ a) ≤ K := by unfold price K; omega
  have l := (both.left easy).left smallE
  have r := (both.right easy).right smallF
  have onLeft := Force.ap l yes
  have member := g.member car (Force.pad (sets.left cost) (by omega))
    (Force.pad onLeft (by omega))
  exact Force.pad (Force.ap r member) (by omega)

theorem Registry.useEvaluated (g : Registry Γ e)
    (large : 560 ≤ h) (car : Pf Γ (entry e E.carrier F.carrier) h)
    (sm : depth a ≤ 2^220+1) (sets : Pf Γ (evaluated E F e d y σ τ a) h)
    (yes : Pf Γ (tr E d σ a) 0) : Pf Γ (tr F y τ a) (h+171) := by
  let s := readings (E.map twoMore) (F.map twoMore) (twoMore e) (twoMore d) (twoMore y)
    1 0 (twoMore ∘ σ) (twoMore ∘ τ) a
  let Δ := ex s :: Γ.map (rename Fin.succ)
  let Θ := s :: Δ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ m => .tail _ (List.mem_map_of_mem m)
  have j : Force.extend Fin.succ Δ Θ := fun _ m => .tail _ (List.mem_map_of_mem m)
  have ij := Force.comp i j
  have links : Pf Θ (entry (twoMore e) (twoMore E.carrier) (twoMore F.carrier)) h :=
    carry ij car
  have both : Pf Θ s 0 := Force.get List.mem_cons_self
  have here := (g.map ij).useReadings (E:=E.map twoMore) (F:=F.map twoMore)
    (X:=1) (Y:=0) (d:=twoMore d) (y:=twoMore y)
    (σ:=twoMore ∘ σ) (τ:=twoMore ∘ τ) large links sm both (carryTr ij yes)
  have out : Pf Θ (rename Fin.succ (rename Fin.succ (tr F y τ a))) (h+75) := by
    rw [tr,Line.Ground.renameTranslate,Line.Ground.renameTranslate]
    exact here
  have ds : depth s ≤ 96 + 4*depth a := readingsDepth ..
  have dt : depth (tr F y τ a) ≤ 86+4*depth a := Line.Ground.depth_bound ..
  have someY : Pf Δ (ex s) 0 := Force.get List.mem_cons_self
  have inner := someY.exE (q:=rename Fin.succ (tr F y τ a)) out
    (by rw [price,depth_ex]; unfold K; omega)
    (by rw [price,depth_rename]; unfold K; omega)
  have bothSets : Pf Γ (ex (ex s)) h := sets
  exact Force.pad (bothSets.exE (q:=tr F y τ a) inner
    (by rw [price,depth_ex,depth_ex]; unfold K; omega)
    (by unfold price K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end

import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveCeiling
import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierBound

/-! # Bounded support at high coordinates

A local copy covers β itself. Pick its image h and discharge the
two membership binders before introducing h, keeping a single bound
for every pair of incident indices.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

open Carrier (boundedSupport boundedDepth movedBelow)
variable {h : Fin n}

theorem Ceiling.support (a : Ceiling Γ p t τ β G h)
    (d : Pf Γ (Table.defines S M b c p t) 0) :
    Pf Γ (boundedSupport S τ) 14210 := by
  let P := incident S.succ.succ τ.succ.succ 1 0
  let i := comp (Order.Compose.up Γ) (Order.added P _)
  have w := carry i d
  rw [Table.renDefines] at w
  have q := (a.map i).incidentBound (i:=1) (j:=0) w (get List.mem_cons_self)
  have b : Goal Γ (movedBelow S τ h) 14174 := (done q).imp.all.all
  have g : Goal Γ (boundedSupport S τ) 14210 := by
    refine Goal.witness h ?_
    exact (done a.row.right.left.pf).leftRight b
  exact g ((boundedDepth ..).trans (by decide))

theorem supportAtCopy (E : EqEnv Γ) (ext : Ext Γ) (law : Order.closed n Table.equalAx ∈ Γ)
    (d : Pf Γ (Table.defines S M b c p t) 0) (a : Hit Γ (copy p t τ β G) 0) :
    Pf Γ (boundedSupport S τ) 14258 := by
  have v : Hit Γ (ex (entry G.succ β.succ 0)) 75 :=
    (a.right.right.right.atSlot β).ap a.right.left.pf
  refine openAt (e:=14210) (Q:=boundedSupport S τ) v.pf ((Table.depEntry ..).le.trans (by decide))
    ((boundedDepth ..).trans (by decide)) ?_
  intro Δ f r
  have u := a.map f
  have w := carry f d
  rw [renCopy] at u
  rw [Table.renDefines] at w
  have c' : Ceiling Δ p.succ t.succ τ.succ β.succ G.succ 0 :=
    ⟨E.map f,ext.map f,f _ law,u,r⟩
  exact c'.support w

theorem supportAtHigh (E : EqEnv Γ) (ext : Ext Γ) (law : Order.closed n Table.equalAx ∈ Γ)
    (d : Pf Γ (Table.defines S M b c p t) 0) (w : Copies Γ b c p t)
    (hi : Pf Γ (.mem τ b) 0) (lo : Pf Γ (N (.mem τ c)) 0) (co : Pf Γ (coordinateF τ) 0) :
    Pf Γ (boundedSupport S τ) (2^230) := by
  have c' := w (selfExtension Γ) τ hi lo co
  refine pad (openPair (Q:=boundedSupport S τ) c' (e:=14258)
    ((copyDepth ..).trans (by decide)) ((boundedDepth ..).trans (by decide)) ?_)
    (by decide)
  intro Δ f q
  have x := carry f d
  rw [Table.renDefines] at x
  exact supportAtCopy (β:=1) (G:=0) (τ:=τ.succ.succ) (E.map f) (ext.map f) (f _ law) x
    ⟨q,(copyDepth ..).trans (by decide)⟩

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end

import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonBridge
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageAssignment

/-! # Index the required decisions by one ordinal

An index pays for a ground row only once a stronger condition can
assign it to that row and decide the row. The resulting requirement
is dense even at an index that can never be assigned.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

def success (w : Site n) (u σ y i s : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 u.succ)
    (andF (assigned (w.map Fin.succ) σ.succ s.succ i.succ 0)
      (settled (w.map Fin.succ) 0 y.succ s.succ)))

def ready (w : Site n) (u σ y i s : Fin n) : HF.Formula n :=
  let W := w.map Fin.succ
  .all ((Force.valid W 0).imp ((edge W 0 s.succ).imp
    ((success W u.succ σ.succ y.succ i.succ 0).imp
      (success W u.succ σ.succ y.succ i.succ s.succ))))

theorem successMap (f : Fin n → Fin m) :
    rename f (success w u σ y i s) =
      success (w.map f) (f u) (f σ) (f y) (f i) (f s) := by
  simp only [success,Line.rename_ex,Line.rename_and,settledMap,assignedMap]
  rfl

theorem readyMap (f : Fin n → Fin m) :
    rename f (ready w u σ y i s) =
      ready (w.map f) (f u) (f σ) (f y) (f i) (f s) := by
  simp only [ready,rename,successMap]
  rfl

theorem successSize (w : Site n) (u σ y i s : Fin n) :
    depth (success w u σ y i s) ≤ 116 := by
  have x := assignedSize (w.map Fin.succ) σ.succ s.succ i.succ 0
  have b := settledSize (w.map Fin.succ) 0 y.succ s.succ
  simp only [success,depth_ex,depth_and,depth]
  omega

theorem readySize (w : Site n) (u σ y i s : Fin n) :
    depth (ready w u σ y i s) ≤ 128 := by
  have x := successSize (w.map Fin.succ) u.succ σ.succ y.succ i.succ 0
  have b := successSize (w.map Fin.succ) u.succ σ.succ y.succ i.succ s.succ
  simp only [ready,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

theorem successAt (j₀ : Pf Γ (.mem j u) 48)
    (mark : Pf Γ (assigned w σ s i j) d) (yes : Pf Γ (settled w j y s) e) :
    Pf Γ (success w u σ y i s) (max 48 (max d e+24)+36) := by
  have h : Goal Γ (success w u σ y i s) (max 48 (max d e+24)+36) := by
    unfold success
    refine Goal.witness (d:=max 48 (max d e+24)+24) j ?_
    simp only [Line.rename_and,settledMap,assignedMap]
    exact (done j₀).leftRight ((done mark).leftRight (done yes))
  exact h (small (successSize ..))

theorem succeeds (ok : Pf Γ (ready w u σ y i s) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rs : Pf Γ (edge w r s) d)
    (test : Pf Γ (success w u σ y i r) e) :
    Hit Γ (success w u σ y i s) (max (max 515 d + 1) e + 1) := by
  have z := Hit.mk ok (small (readySize ..))
  unfold ready at z
  have v := z.atSlot r
  simp only [rename,successMap] at v
  have k : Hit Γ ((Force.valid w r).imp ((edge w r s).imp
    ((success w u σ y i r).imp (success w u σ y i s)))) 514 := v
  exact ((k.ap vr).ap rs).ap test

private theorem writeReady
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ t, Pf Δ (Force.valid (w.map f) t) 512 →
      Pf Δ (edge (w.map f) t (f s)) 512 →
      Pf Δ (success (w.map f) (f u) (f σ) (f y) (f i) t) 0 →
      Pf Δ (success (w.map f) (f u) (f σ) (f y) (f i) (f s)) d) :
    Pf Γ (ready w u σ y i s) (d+10) := by
  let W := w.map Fin.succ
  let P := Force.valid W 0
  let Q := edge W 0 s.succ
  let R := success W u.succ σ.succ y.succ i.succ 0
  let Δ := R :: Q :: P :: Γ.map (rename Fin.succ)
  have k : Force.extend Fin.succ Γ Δ :=
    fun _ t => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem t)))
  have h := body k 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (done h).imp.imp.imp.all (small (readySize ..))

private theorem rightAway (yes : Pf Γ (success w u σ y i s) 0) :
    Pf Γ (ready w u σ y i s) 10 := by
  refine writeReady (d:=0) ?_
  intro m Δ f k _ _ _ _
  have h := carry k yes
  rw [successMap] at h
  exact h

theorem denseIndex (O : Force.Preorder Γ w) (vr : Pf Γ (Force.valid w r) 512)
    (u σ y i : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ s, Pf Δ (Force.valid (w.map f) s) 512 → Pf Δ (edge (w.map f) s (f r)) (2^239) →
      Pf Δ (ready (w.map f) (f u) (f σ) (f y) (f i) s) 10 → Pf Δ .bot d) :
    Pf Γ .bot (d+32) := by
  let P := ready w u σ y i r
  have a := Force.addContext Γ P
  have k := go a r (carryValid a vr) (pad (ap ((O.map a).refl r) (carryValid a vr)) (by decide))
    (get List.mem_cons_self)
  have yes : Pf Γ P (d+10+10) := by
    refine writeReady (d:=d+10) ?_
    intro m Δ f e t vt tr h
    have bad := go e t vt (pad tr (by decide)) (rightAway h)
    have size := successSize (w.map f) (f u) (f σ) (f y) (f i) (f r)
    apply (Order.extra ((success (w.map f) (f u) (f σ) (f y) (f i) (f r)).imp .bot)
      bad).impI.classical.enlarge _ (by omega)
    simp only [price,depth,K]
    omega
  apply (yes.cut k).enlarge _ (by omega)
  have := readySize w u σ y i r
  unfold P Force.K price
  rw [depth,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTag
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsRows

/-! # Reading the actual child at a checked index

After the totality clause has supplied a value, membership in Y chooses
an active child at a further refinement. Persist the forced entry and
replace its last argument by that very child before recording it. -/
set_option pp.maxSteps 900
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Origin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Order.Compose (Hit Goal done iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {W : Site n} {f : Fin n → Fin m}
  {v z y j b x r c u I J F R B Y S : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Normal.supplies from Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsRows
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

private theorem atIndex {σ : Fin 4 → Fin n}
    (h : Pf Γ (memAt W v (σ 0) (σ 2)) d) :
    Pf Γ (tr v W.carrier W.order σ (.mem 0 2)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt

theorem obtainValue (C : Rules Γ W) (vz : Pf Γ (Force.valid W z) 512)
    (hi : Pf Γ (memAt W z j J) (2^245))
    (law : Pf Γ (History W z J Y S) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y b, Pf Δ (Force.valid (W.map f) y) 512 → Pf Δ (edge (W.map f) y (f z)) (2^240) →
       Pf Δ (memAt (W.map f) y b (f Y)) (2^245) →
       Pf Δ (Link (W.map f) y (f S) (f j) b) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^246)) e + 200) := by
  change Pf Γ (tr z W.carrier W.order (three S J Y)
    (andF (functional 0) (andF Normal.supplies Normal.noStrays))) _ at law
  refine pad (Normal.takeRight (e:=max (2^246) e+150) C.O vz
    (by decide +kernel) law ?_) (by omega)
  intro m Δ f i q vq qz both
  have vq' := pad vq (by decide : 0 ≤ 512)
  refine pad (openBoth (a:=Normal.supplies) (b:=Normal.noStrays)
    (e:=max (2^246) e+125) (C.O.map i)
    vq' (.every .arrow) (by decide +kernel) both ?_) (by omega)
  intro l Ξ g k r vr rq total _
  have ik := comp i k
  have vr' := pad vr (by decide : 0 ≤ 512)
  have rz := chainJoin (C.O.map ik) (carryValid ik vz) (carry k vq') vr' rq (carry k qz)
  have mem := lower (C.A.map ik) (carryValid ik vz) vr' rz (carryMem ik hi)
  unfold Normal.supplies at total
  rw [SetArithmetic.three_map,SetArithmetic.three_map] at total
  have next := everyAt (by decide +kernel) total (g (f j))
  have ans := applyAt (by decide +kernel) next vr (ap ((C.O.map ik).refl r) vr)
    (atIndex (W:=W.map (g ∘ f)) (v:=r)
      (σ:=Fin.cases (g (f j)) (three (g (f S)) (g (f J)) (g (f Y)))) mem)
  refine pad (openEx (a:=andF (.mem (0:Fin 5) 4) (entry 2 1 0))
    (e:=max (2^245) e+44) (C.O.map ik) vr'
    (by decide +kernel) ans ?_) (by unfold Force.T; omega)
  intro o Θ t a h b vh hr row
  have ika := comp ik a
  have vh' := pad vh (by decide : 0 ≤ 512)
  have hz := chainJoin (C.O.map ika) (carryValid ika vz) (carry a vr') vh' hr (carry a rz)
  refine pad (Normal.takeMember (e:=e) (j:=(0:Fin 5)) (u:=4) (b:=entry 2 1 0)
    (C.A.map ika) (C.O.map ika) vh'
    (by decide +kernel) row ?_) (by omega)
  intro o' Λ α s y vy yh got link
  have all := comp ika s
  have vy' := pad vy (by decide : 0 ≤ 512)
  have yz := chainJoin (C.O.map all) (carryValid all vz) (carry s vh') vy' yh (carry s hz)
  rw [show entry (2:Fin 5) 1 0 = rename (three 2 1 0) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at link
  exact go all y (α b) vy' (pad yz (by decide)) (pad got (by decide)) link

end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Origin
end

import Q5Bounds.Q5.Lower.Frontend.CodeHeadDC
import Q5Bounds.Q5.Lower.Frontend.CodeHeadEquality

/-! # A dependent choice step at a refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula dcFormula solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

namespace Dependent
variable {R X κ u i : Fin n} {l l' k : Nat} {σ : Fin k → Fin n}
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Source.Forcing Source.Forcing.Realize Q5Bounds.Choice.SetForcing
open Hierarchy.FirstHead (renameAtomic success)

theorem atHead (h : Pf Γ (rename (three w.carrier w.order κ) allForceDC) d)
    (hp : Pf Γ (Force.valid w p) 512) :
    Pf Γ (dcAt w.carrier w.order p κ) (max (d+2) 512+1) := by
  have g : depth (rename (three w.carrier w.order κ) allForceDC) ≤ 500 :=
    (depth_rename ..).le.trans (by
      have u := Hierarchy.FirstHead.successDepth
      rwa [success,depth_rename] at u)
  rw [allForceDC,rename] at h g
  have t := (h.allE p).enlarge (max_le le_rfl
    (Hierarchy.FirstHead.fits (g.trans (by decide)))) le_rfl
  rw [rename,rename,rename,rename,renameAtomic,renameAtomic] at t
  have z : atSlot p ∘ Fin.cases 0 (Fin.succ ∘ three w.carrier w.order κ) ∘ Atomic.slots =
      (fun _ : Fin 1 => κ) := funext (Fin.cases rfl fun i => i.elim0)
  rw [z] at t
  exact ap t hp

abbrev History (w : Site n) (p i X s : Fin n) :=
  F p w.carrier w.order (three s i X) (seqFormula 0 1 2)

abbrev Link (w : Site n) (p R s y : Fin n) :=
  F p w.carrier w.order (three R s y) (entry 0 1 2)

theorem answer (A : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    (hp : Pf Γ (Force.valid w p) 512) {σ : Fin 6 → Fin n}
    (hx : Pf Γ (memAt w p (σ 0) (σ 4)) d)
    (he : Pf Γ (Link w p (σ 3) (σ 1) (σ 0)) e) :
    Pf Γ (F p w.carrier w.order σ (andF (.mem 0 4) (entry 3 1 0)))
      (max (max d e) (2^245)+2000+10) := by
  apply introAt _ (by decide +kernel)
  intro m Δ f i q hq qp no
  have v := pad hq (by decide : 0 ≤ 512)
  have j := carryValid i hp
  have a := lower (A.map i) j v qp (carryMem i hx)
  have b := descend (a:=entry (0 : Fin 3) 1 2) (o.map i) .arrow (by decide +kernel) j v (pad qp (by decide)) (carryAt i he)
  have qq := ap ((o.map i).refl q) hq
  have k := applyAt (by decide +kernel) no hq qq a
  exact pad (applyAt (by decide +kernel) k hq qq b) (by
    have cost : depth (entry (0 : Fin 3) 1 2) ≤ 140 := by decide +kernel
    unfold Force.T
    omega)

end Dependent

end Q5Bounds.Frontend.SetProof.HeadForcing
end

import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransition

/-! # From a forced ordered pair to the entry given to dependent choice -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open BoundedName (Table)
open Hierarchy.FirstHead (renameAtomic)
namespace Dependent.Transition
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {κ X U B T t R H p q b c r a y : Fin n}
  {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

open Atoms.EqLogic (memAt)
open Foundation (carryMem)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {h : Nat}

abbrev pairAt (w : Site n) (p a y b : Fin n) :=
  tr p w.carrier w.order (three a y b) (op 0 1 2)

theorem indexPair {k : Nat} (σ : Fin k → Fin n) (x u v : Fin k) :
    tr p w.carrier w.order σ (op x u v) =
      pairAt w p (σ x) (σ u) (σ v) := by
  rw [show op x u v = rename (three x u v) (op 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]

theorem pairBelow (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239)) (v : Pf Γ (pairAt w p a y b) d) :
    Pf Γ (pairAt w q a y b) (max d (2^239)+218) := by
  have z := descend (a:=op (0:Fin 3) 1 2) (σ:=three a y b) O .arrow
    (by decide +kernel) vp vq qp v
  have sz : depth (op (0:Fin 3) 1 2) = 19 := by decide +kernel
  exact pad z (by omega)

/-- The forced relation entry has a single witness b, shared by the
ordered-pair equation and the membership test. -/
theorem link (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (o : Pf Γ (pairAt w p a y b) d)
    (m : Pf Γ (memAt w p b R) e) :
    Pf Γ (Link w p R a y) (max (max d e) (2^244)+512) := by
  let k := max (max d e) (2^244)
  unfold Link entry
  refine pad (d:=k+260+10) ?_ (by unfold k; omega)
  apply introAt _ (by decide +kernel)
  intro j Δ f i q vq qp no
  let σ : Fin 4 → Fin j := Fin.cases (f b) (f ∘ three R a y)
  have u : Pf Δ (tr q (f w.carrier) (f w.order) σ
      (andF (op 2 3 0) (.mem 0 1))) (k+229+10) := by
    apply introAt _ (by decide +kernel)
    intro j' Ξ g s r vr rq denied
    have z := comp i s
    have o' := O.map z
    have u := carryValid z vp
    have v := pad (carry s vq) (by decide : 0 ≤ 512)
    have l := pad vr (by decide : 0 ≤ 512)
    have rp := chainJoin o' u v l rq (carry s qp)
    have pp := carryAt z o
    rw [SetArithmetic.three_map] at pp
    have first : Pf Ξ (tr r (w.map (g ∘ f)).carrier (w.map (g ∘ f)).order
        (g ∘ σ) (op 2 3 0)) (max d (2^239)+218) := by
      rw [indexPair (w:=w.map (g ∘ f))]
      exact pairBelow o' u l (pad rp (by decide)) pp
    have second := lower (A.map z) u l rp (carryMem z m)
    have rr := ap (o'.refl _) vr
    have bad := applyAt (by decide +kernel) denied vr rr first
    exact pad (applyAt (a:=.mem (0:Fin 4) 1) (b:=.bot) (by decide +kernel) bad vr rr second)
      (by unfold k Force.T; omega)
  have c := everyAt (by decide +kernel) no (f b)
  exact pad (applyAt (a:=andF (op (2:Fin 4) 3 0) (.mem 0 1)) (b:=.bot)
    (by decide +kernel) c vq (ap ((O.map i).refl _) vq) u)
    (by unfold k; omega)

/-- This is the entry expected by Steps.ofLocal, with the same history and
output as the tagged transition. -/
theorem writeLink (table : Table Γ test (params w κ X U B T t) H R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (pair : Order.pairLaw n ∈ Γ)
    (vp : Pf Γ (Force.valid w p) 512) (o : Pf Γ (pairAt w p a y b) h)
    (law : Pf Γ (forces w p a y b κ X U B T t) d)
    (room : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c r, Pf Δ (doubleton (f p) (f p) c) 0 → Pf Δ (op (f b) c r) 0 →
        Pf Δ (.mem r (f H)) e) :
    Pf Γ (Link w p R a y) (max (max (max d e) h) (2^244)+1024) := by
  have v := write table A pair vp vp (pad (ap (O.refl _) vp) (by decide)) law room
  exact pad (link A O vp o v) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

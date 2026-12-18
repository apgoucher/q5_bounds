import Q5Bounds.Q5.Lower.Frontend.CodeSetFacts
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixFire
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortState

/-! # Every admitted projection is covered by the mixed condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded small level ordOfReg)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Prepared.Bearing.HeadSite.Five.Mixing (spec specMap)

open GraphKit.Orders (carrierF edgeF cutF relationF stepF regularF)
open HeadForcing.Dependent.Transition.Short (Admits)
namespace MixedHistory.Projected
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
  {b g z h i σ C R κ N X D B T Y G E L K₀ F o : Fin n}

private theorem compareFixed (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (desc : Pf Γ (spec z M v C (α 14) θ E) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (Force.valid (targetSite α) x) 0)
    (hit : Pf Γ (entry E q x) 0) (cut : Pf Γ (cutF x θ b) 0)
    (qb : Pf Γ (relationF (α 11) q b) 0) :
    Pf Γ (covers (targetSite α) z q x) (2^238+500) := by
  let W := (targetSite α).map Fin.succ
  let Δ := edge W 0 q.succ :: edge W 0 z.succ :: Force.valid W 0 :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ h =>
    .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have d := carry i desc
  have c := carry i cut
  have e := carry i qb
  rw [specMap] at d
  rw [Order.Compose.renCut] at c
  rw [Order.renameRelation] at e
  have a := fireAt (r:=0) (q:=q.succ) (x:=x.succ) (E:=E.succ) (h.map i)
    d (carry i vq) (carryValid i vx) (carry i hit) c
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) e
  exact pad ((done a).imp.imp.imp.all ((coversSize ..).trans (by decide))) (by decide)

private theorem compareAdmitted (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (desc : Pf Γ (spec z M v C (α 14) θ E) 0)
    (vq : Pf Γ (.mem q C) 512) (vx : Pf Γ (Force.valid (targetSite α) x) 512)
    (hit : Pf Γ (entry E q x) (2^240+900))
    (allowed : Admits Γ ⟨C,R,α 16⟩ θ q x 512) :
    Pf Γ (covers (targetSite α) z q x) (2^240+2^239) := by
  obtain ⟨b,cut,vb,link⟩ := allowed
  have rel := h.raiseRelation vq vb link
  exact pad (with_facts i keep [left := vq, right := vx, row := hit, bound := cut, link := rel] =>
    compareFixed (x:=x) (q:=q) (b:=b) (h.map i) (keep desc)
      (get left) (get right) (get row) (get bound) (get link)) (by decide)

theorem coversAll : CoversAll Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z h _
    m Δ f j q x vq vx hit
  let P := covers (targetSite (f ∘ α)) (f z) q x
  let N := P.imp .bot
  have k := Force.addContext Δ N
  have hn : Pf (N :: Δ) N 0 := get List.mem_cons_self
  have no : Pf (N :: Δ) .bot (max (2^240+900) (2^240+2^239+1) + 2^240) := by
    refine (h.map (comp j k)).admitsAt (q:=q) (x:=x) (Order.extra N hit) ?_
    intro l Ξ g e admissible
    have b := comp k e
    have a := h.map (comp j b)
    have u := carry b hit
    rw [Order.renameEntry] at u
    have ok := compareAdmitted (q:=g q) (x:=g x) a.query a.spec
      (carry b vq) (carryValid b vx) u admissible
    have p := carry e hn
    unfold N P at p
    rw [rename,coversMap] at p
    exact ap p ok
  have sm : depth P ≤ 90 := coversSize ..
  refine no.impI.classical.enlarge ?_ (by decide)
  simp only [N,price,depth,K]
  omega

end MixedHistory.Projected
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

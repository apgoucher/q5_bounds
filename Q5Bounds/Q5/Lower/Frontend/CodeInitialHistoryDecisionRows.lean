import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionFinish
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionRun
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionLinks
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryProject
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsRoute

/-! # The last mix is at the entire prescribed length
The same checked ordinal is used as the length of the run and as
the final index passed to the mixing operation.
-/
set_option pp.maxSteps 900
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
open GraphKit.Orders (cutF)
open Force (Site Pf K get ap pad comp carry carryValid carryEdge checkAt edge)
open GroundRules (Ready Rule)
open HeadForcing.Dependent (History Link Run)
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
  {p t η r x C B T C' B' r' x' q h z i j k a b c I J Y U A X F R κ l s y : Fin n}

open HeadForcing.Dependent.Transition.Short
open DC.First (chainJoin)
open HeadForcing (withCheck)
open Decide (carryCheck)
open Atoms.EqLogic (eqAt carryEq)
open Search.Reflection
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite
open Decide.Graph (carryPair)
open Atoms.EqLogic (memAt)
namespace Resolve

variable {Z H : Fin n}

private theorem fromFact (C : Rules Γ w) (agree : Pf Γ (Same.allChecks w) (2^246+31))
    (route : Preserves Γ w v)
    (cone : Cone Γ v s F) (table : Origin.Table Γ v Y U I F H R)
    (read : Read Γ w v F κ B)
    (cz : Pf Γ (checkAt Z z) 512) (vh : Pf Γ (Force.valid w h) 512)
    (vk : Pf Γ (Force.valid w k) 512) (kh : Pf Γ (edge w k h) (2^240+6))
    (cj : Pf Γ (checkAt J j) 512)
    (ci : Pf Γ (checkAt a i) 512) (cx : Pf Γ (checkAt b x) 512)
    (ix : Pf Γ (eqAt w k J a) (2^248+30000))
    (ox : Pf Γ (eqAt w k y b) (2^248+30000))
    (row : Pf Γ (entry R i x) 512)
    (linkB : Pf Γ (Link w k B Z y) (2^249+1500))
    (end' : Ask Γ w v z h j Y U d) : Pf Γ .bot (max d (2^249)+2^243+5000) := by
  refine pad (Read.decode (e:=max d (2^249)+5000) read C route vk linkB ?_) (by omega)
  intro m Δ f t p i' o a' b' vp pq pair
  have D := C.map t
  have v₁ := carryValid t vk
  have ph := chainJoin D.O (carryValid t vh) v₁ vp pq (carryEdge t kh)
  have eq₁ := D.A.lowerEq v₁ vp pq (carryEq t ix)
  have eq₂ := D.A.lowerEq v₁ vp pq (carryEq t ox)
  exact pad (finish (d:=d) D (sameMap t agree) (cone.map t) (table.map t) vp
    (pad ph (by decide)) (carryCheck t cz) (carryCheck t cj)
    (carryCheck t ci) (carryCheck t cx) eq₁ eq₂ (carry t row) pair (end'.map t)) (by omega)

theorem links (C : Rules Γ w) (agree : Pf Γ (Same.allChecks w) (2^246+31))
    (route : Preserves Γ w v)
    (cone : Cone Γ v s F) (table : Origin.Table Γ v Y U I F H R)
    (lookup : Projected.Lookup Γ w I F R κ T) (read : Read Γ w v F κ B)
    (cz : Pf Γ (checkAt Z z) 512) (vh : Pf Γ (Force.valid w h) 512)
    (vk : Pf Γ (Force.valid w k) 512) (kh : Pf Γ (edge w k h) (2^240))
    (cj : Pf Γ (checkAt J j) 512)
    (linkT : Pf Γ (Link w k T J y) (2^249)) (linkB : Pf Γ (Link w k B Z y) (2^249))
    (end' : Ask Γ w v z h j Y U d) : Pf Γ .bot (max d (2^249)+2^244) := by
  refine pad (decode (e:=max d (2^249)+2^243+5000) lookup C vk linkT ?_) (by omega)
  intro m Δ f l q i x a b vq qk ci cx left right _ row
  have C' := C.map l
  have qh := chainJoin C'.O (carryValid l vh) (carryValid l vk) vq qk (carryEdge l kh)
  exact fromFact C' (sameMap l agree) (route.map l) (cone.map l) (table.map l) (read.map l)
    (carryCheck l cz) (carryValid l vh) vq qh (carryCheck l cj) ci cx left right row
    (belowLink C'.O (carryValid l vk) vq qk (carryLink l linkB)) (end'.map l)

variable {δ : Fin n}

/-- Only one ground row table is separated. Its projection and
the comparison table use exactly the same carrier. -/
theorem allocate (ready : Ready Γ decisionRules) (laws : Ready Γ PathName.rules)
    (cw : Rules Γ w) (cv : Rules Γ v) (route : Preserves Γ w v)
    (low : SiteAt Γ w.carrier w.order κ) (high : SiteAt Γ v.carrier v.order δ)
    (lt : Pf Γ (.mem κ δ) (2^249)) (vs : Pf Γ (Force.valid v s) 512)
    (ci : Pf Γ (checkAt J I) 512) (hist : Pf Γ (History v s J Y U) (2^248+2^247+10214))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ F X t H R T B, Cone Δ (v.map f) (f s) F → Pf Δ (.mem (f s) F) 0 →
      Pf Δ (checkAt X F) 512 → Pf Δ (checkAt t (f s)) 512 →
      Origin.Table Δ (v.map f) (f Y) (f U) (f I) F H R →
      Projected.Lookup Δ (w.map f) (f I) F R (f κ) T →
      Density Δ (w.map f) (v.map f) (f I) F T (f κ) →
      Read Δ (w.map f) (v.map f) F (f κ) B → Write Δ (w.map f) (v.map f) F (f κ) B →
      Pf Δ .bot d) : Pf Γ .bot (max d (2^239)+2200) := by
  refine pad (Cone.withCone (w:=w) (W:=v) (d:=max d 626+2000) ready
    (.tail _ (.tail _ (.tail _ List.mem_cons_self))) low high lt vs ?_) (by omega)
  intro m Δ f i F cone first proj
  refine pad (withCheck (Q:=.bot) (d:=max d 626+1940) ((cw.map i).checks) F
    (of_decide_eq_true rfl) ?_) (by omega)
  intro l Ξ g j X cx
  have ij := comp i j
  refine pad (withCheck (Q:=.bot) (d:=max d 626+1880) ((cw.map ij).checks) (g (f s))
    (of_decide_eq_true rfl) ?_) (by omega)
  intro k Θ a b t ct
  have k₁ := comp j b
  have k₂ := comp i k₁
  have r := ready.map k₂
  have l₁ := laws.map k₂
  refine pad (Origin.withRows (d:=max d 626+1600) r
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (cv.map k₂)
    (PathName.unions l₁) (PathName.pwr l₁) (cone.map k₁) (carryValid k₂ vs)
    (carryCheck k₂ ci) (carryHistory k₂ hist) ?_) (by omega)
  intro o Λ c p H R tab rows
  have k₃ := comp k₁ p
  have k₄ := comp i k₃
  have l₂ := laws.map k₄
  refine pad (Projected.withName (d:=max d 626+900) (ready.map k₄)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))) (cw.map k₄)
    (PathName.unions l₂) (PathName.pwr l₂) rows (fun k => proj (comp k₃ k)) ?_) (by omega)
  intro l' Υ e u T look dense
  have k₅ := comp k₄ u
  have l₃ := laws.map k₅
  refine pad (Comparison.withName (d:=d) (ready.map k₅)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (e (c (a (g F)))) (e (c (a (g (f κ))))) (cw.map k₅)
    (PathName.unions l₃) (PathName.pwr l₃) (route.map k₅) ?_) (by omega)
  intro n' Θ₂ β z B read write
  have u' := comp u z
  have p' := comp p u'
  have b' := comp b p'
  have j' := comp j b'
  have cx' := carryCheck b' cx
  have ct' := carryCheck p' ct
  exact go (comp i j') (β (e (c (a (g F))))) (β (e (c (a X)))) (β (e (c t)))
    (β (e H)) (β (e R)) (β T) B (cone.map j') (carry j' first)
    (pad cx' (by decide)) (pad ct' (by decide))
    (tab.map u') (fun k => look (comp z k)) (fun k => dense (comp z k)) read write

end Resolve

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end

import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixRegion
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryStage
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReply

/-! # Ground rank witnesses for the two stages of the history transfer -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Transversal (assigned assignedMap assignedSize)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Coverage.stageRegular from Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryStage
open Power.Recode.Common.GeneralMix (Region)
open Order.Compose (level renReg)
variable {α : Fin 7 → Fin n}
  {η C B T C' B' r' x' : Fin n}

/-- Restore level sets for both ordinals and retain the description of
the actual forcing used at the upper site. -/
theorem Scope.withArea (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H M, Region Δ ((⟨C',B',q⟩:Site n).map f) (f (α 5)) H (f (α 6)) M →
        Pf Δ .bot d) : Pf Γ .bot (max d (2^230)+2^221) := by
  have a := s.graph.upper.total (α 5)
  have i := Order.added (level (α 5).succ 0) Γ
  have b := (s.map i).graph.upper.total (α 6).succ
  let Ξ := level (α 5).succ 0 :: Γ.map (rename Fin.succ)
  let Θ := level (α 6).succ.succ 0 :: Ξ.map (rename Fin.succ)
  have j := Order.added (level (α 6).succ.succ 0) Ξ
  have ij := comp i j
  have k := Force.addContext Θ (.mem (α 5).succ.succ (α 6).succ.succ)
  have l := comp ij k
  have low := carry l (Coverage.stageRegular s.low)
  have high := carry l (Coverage.stageRegular s.high)
  rw [renReg] at low high
  have aa := carry (comp j k) a.opened.pf
  have bb := carry k b.opened.pf
  rw [Order.Compose.renLevel] at aa bb
  have base := (Short.Projected.siteGround s.high).map l
  have env := comparisonInputs s.high s.laws (Coverage.resources s.aux).2.2.2
  have z : Region _ ((⟨C',B',q⟩:Site n).map (Fin.succ ∘ Fin.succ))
      (α 5).succ.succ 1 (α 6).succ.succ 0 :=
    ⟨⟨base,low,pad aa (by decide)⟩,⟨base,high,pad bb (by decide)⟩,env.map l,
      (s.map l).graph.upper.pairs,(unions s.laws).map l,s.high.map l,get List.mem_cons_self⟩
  have rr := go l 1 0 z
  have o := rr.inlineProof (carry ij s.graph.toCore.critical)
  refine pad (a.elim (p:=.bot) (e:=max d (2^227)+4000) ?_ (of_decide_eq_true rfl)) (by omega)
  exact done (pad (b.elim (p:=.bot) (done o) (of_decide_eq_true rfl)) (by omega))

def lowRule : Rule :=
  Rule.induct (LowTag.claim (0:Fin 1)) (by decide) ((LowTag.size _).trans (by decide))

theorem Scope.withMixRegion (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (paid : Ready Γ [lowRule])
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ H M, Region Δ ((⟨C',B',q⟩:Site n).map f) (f (α 5)) H (f (α 6)) M →
       Pf Δ (.all (LowTag.claim 0)) (2^101) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^245)+2^241) := by
  refine pad (s.withArea (d:=d) ?_) (by omega)
  intro m Δ f k H M Z
  exact go k H M Z (LowTag.proveAll Z.env.ground ((paid.map k) _ (.head _)))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end

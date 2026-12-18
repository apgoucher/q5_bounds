import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRegion
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStage
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortProjectOrder

/-! # A coordinate for literal children of the original name

The later limit stage admits a coordinate strictly above the given
rank bound. The later level and its order descriptions suffice for
insertion at this coordinate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open HeadForcing.Dependent.Transition
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open GraphKit.Orders (regularF limitStage coordinateF inLevelF)
open Q5Bounds.Theory (ordinalFormula)
open Force (Pf Site pad comp carry)
open GroundRules (Ready)
open Order.Compose (ordOfReg ordinalDown level mono renReg done)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n d : Nat} {Γ : List (HF.Formula n)} {C' B' E W R L Y κ l β x : Fin n}

private theorem stageRegular (high : SiteAt Γ C' B' l) :
    Pf Γ (regularF l) 24 := by
  have h := high.limit
  rw [atIndex,limitStage,Line.rename_and] at h
  exact h.left (capGap (by rw [← Line.rename_and,depth_rename]; decide +kernel))

theorem atStage (c : Initial.Context Γ E W R L Y κ l) (high : SiteAt Γ C' B' l)
    (q : Fin n) (h : Ready Γ PathName.rules) (aux : Ready Γ auxiliary)
    (paid : Ready Γ [Transversal.coordinateRule])
    (lt : Pf Γ (.mem β l) 24) (ix : Pf Γ (inLevelF x β) (2^150))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M σ, Region Δ ((⟨C',B',q⟩ : Site n).map f) (f l) M →
      Pf Δ (coordinateF σ) 0 → Pf Δ (.mem σ (f l)) 0 →
      Pf Δ (inLevelF (f x) σ) (2^200) → Pf Δ (ordinalFormula σ) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2^242) := by
  have lev := c.upper.total l
  have i := Order.added (level l.succ 0) Γ
  have r := carry i (stageRegular high)
  rw [renReg] at r
  have k := comparisonInputs high h (resources aux).2.2.2
  have S : Region _ ((⟨C',B',q⟩ : Site n).map Fin.succ) l.succ 0 :=
    ⟨⟨(Short.Projected.siteGround high).map i,r,pad lev.opened.pf (by decide)⟩,
      k.map i,(c.map i).upper.pairs,(unions h).map i,high.map i⟩
  refine pad (lev.elim (p:=.bot) (e:=d+512) ?_ (of_decide_eq_true rfl)) (by omega)
  refine done (Transversal.withCoordinate (paid.map i) (ordOfReg r)
    (high.map i).limit (carry i lt) ?_)
  intro m Δ f j σ lo hi co
  have p := comp i j
  have Z := S.map j
  have o := ordinalDown (ordOfReg Z.lo.reg) hi
  have u := mono Z.lo.ground o ((c.map p).upper.total σ) lo (Order.Compose.Rank.carryIn (σ:=f ∘ Fin.succ) (x:=x) (t:=β) p ix)
  exact go p (f 0) σ Z co hi (pad u (by decide)) (pad o (by decide))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end

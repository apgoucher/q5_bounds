import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryStage
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexLower

/-! # A coordinate above the old range

The bounding set T belongs to W, hence also to Y. Lowering the rank
of Y along this membership gives an index below the second stage.
At that index the cumulative level contains every element of T, in
particular the old range name. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {d : Nat} {E W R L κ l x r C T C' B' β : Fin n}

open Order.Compose
open GraphKit (depth_ex depth_and)
open GraphKit.Orders (coordinateF inLevelF dep_in)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing

def boundRule : Rule := Rule.induct Enclose.Q (by decide)
  ((Enclose.holdDepth ..).trans (by decide))

def regionRules : List Rule := [boundRule, Transversal.coordinateRule]

private theorem containsRange (c : Initial.Context Γ E W R L Y κ l)
    (paid : Ready Γ regionRules) (rank : Pf Γ (Rho.rank T β) 24)
    (xt : Pf Γ (.mem x T) 48) : Pf Γ (inLevelF x β) (2^150) := by
  have a := Enclose.general c.upper.eq (paid _ (.head _))
  have b := Hit.mk a (by have := Enclose.holdDepth (0 : Fin (n+1)); rw [depth]; omega)
  have u := b.atSlot T
  rw [Enclose.renHolds] at u
  let P := level β.succ 0
  have j := Order.added P Γ
  have v := u.map j
  rw [Enclose.renHolds] at v
  have rk := carry j rank
  rw [Rho.renRank] at rk
  have h := c.upper.total β
  have z := Enclose.use v rk (pad h.opened.pf (by decide))
  have inside := ((Hit.mk z (of_decide_eq_true rfl)).atSlot x.succ).ap (carry j xt)
  have enter := inOfMem h.opened.pf inside.pf
  refine pad (h.elim (p:=inLevelF x β) (e:=1000) ?_ (small (dep_in ..))) (by decide)
  rw [renIn]
  exact done (pad enter (by decide))

theorem withRegion (c : Initial.Context Γ E W R L Y κ l)
    (z : LocalFailure Γ W κ p t η r x C B T) (high : SiteAt Γ C' B' l) (q : Fin n)
    (h : Ready Γ PathName.rules) (aux : Ready Γ auxiliary) (paid : Ready Γ regionRules)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M σ, Region Δ ((⟨C',B',q⟩ : Site n).map f) (f l) M →
      Pf Δ (coordinateF σ) 0 → Pf Δ (.mem σ (f l)) 0 →
      Pf Δ (inLevelF (f x) σ) (2^200) → Pf Δ (ordinalFormula σ) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2^244) := by
  have t' : Pf Γ ((HF.Formula.mem T W).imp (.mem T Y)) 2 :=
    (c.part.includeW.allE T).enlarge (of_decide_eq_true rfl) le_rfl
  have w := Rho.lower (s:=Y) (u:=l) (t:=T) (c.upper.eq.push (.mem T Y))
    (Order.extra _ c.second) (Force.get List.mem_cons_self)
  have size : depth (Rho.gain T l) ≤ 430 := by
    have := Rho.rankSize T.succ 0
    simp only [Rho.gain,depth_ex,depth_and,depth]; omega
  have g := Hit.mk (w.inlineProof (Force.ap t' z.low)) size
  let P := andF (Rho.rank T.succ 0) (.mem 0 l.succ)
  have j := Order.added P Γ
  have ix := containsRange (c.map j) (paid.map j) g.opened.left.pf (carry j z.range)
  have fund : Ready Γ [Transversal.coordinateRule] :=
    paid.restrict (fun _ a => .tail _ a)
  refine pad (g.elim (p:=.bot) (e:=max d (2^247)+2^242) ?_ (of_decide_eq_true rfl)) (by omega)
  refine done (atStage (c.map j) (high.map j) q.succ (h.map j) (aux.map j)
    (fund.map j) g.opened.right.pf ix ?_)
  intro m Δ f k M σ Z co lt inX ord
  exact go (comp j k) M σ Z co lt inX ord

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end

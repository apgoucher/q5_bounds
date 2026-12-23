import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionTrace
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMoves
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCard
import Q5Bounds.Q5.Lower.Frontend.CodeSiteAfterPowers
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFirst

/-! # From the graph tests to the pinned rank conclusion

Choose the check of κ in the upper listing and retain the given check
of λ. Freeze the trace, the seed and the restriction. Cut the three
liveness deductions into the context so both selections see the original
names at small cost. The checked cardinal test and the rank obstruction
then discharge the remaining premises of atPowers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Measure (down cut low first next)
open Measure.Seed (defines hit reflects enumerates regression transferRegression fiber slice)
open Measure.Seed.Support (test)
open Measure.Seed.Support.Pick (Selections assign afterHeight ordinals ordinalCuts)
open Superhuge (uncountableCardinal subset bijective)
open Two (domain)
open Q5Bounds.Theory (transitiveFormula)
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

private theorem firstNames {l} (a : Head ps Γ α W M L H t B k)
    (nl : Pf Γ (named (targetSite α) l) 512) :
    ∀ i, Pf Γ (named (targetSite α) (slots B k l B B i)) 512 := by
  have b := pad a.un.name (show 0 ≤ 512 by decide)
  exact Fin.cases b (Fin.cases (pad a.left.live (by decide))
    (Fin.cases nl (Fin.cases b (Fin.cases b
    (Fin.cases b (Fin.cases b (fun i => i.elim0)))))))

theorem Moves.ofLift (jump : Checked.Card.Lift (Funded.inputs ps)) : Moves ps := by
  intro n Γ α W M L H t B k a l f nl
  exact Checked.Card.movesAt (ρ:=slots B k l B B) jump a.origin a.un a.high
    a.cl a.chain (pad a.right.live (by decide)) f (firstNames a nl) (pad a.ck (by decide))

theorem Moves.ofAction (act : Collection.Action (Funded.inputs ps))
    (test : Checked.Card.Bijection (Funded.inputs ps)) : Moves ps :=
  Moves.ofLift (Checked.Card.ofAction act test)

theorem Head.card (a : Head ps Γ α W M L H t B k) (move : Moves ps) :
    Pf Γ (tr (targetSite α) (α 13) (slots B k (t 0) J s) (uncountableCardinal 1)) (319*T) := by
  let P := (tr (targetSite α) (α 13) (slots B k (t 0) J s) (uncountableCardinal 1)).imp .bot
  have i := Force.addContext Γ P
  have no : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have bad : Pf (P :: Γ) .bot (max (318*T+12201) T + 2^121) := by
    refine (a.map i).firstCheck ?_
    intro m Δ f e l first live
    have y := comp i e
    have b := a.map y
    have nl := pad live.live (show 0 ≤ 512 by decide)
    have h := move b l first nl
    obtain ⟨θ,_,_,kl,_,ck⟩ := first
    have c := Checked.cardAt (ρ:=slots (f B) (f k) l (f B) (f B)) b.origin b.un
      (firstNames b nl) (pad b.ck (by decide)) kl ck h
    have neg : Pf Δ ((tr (targetSite (f ∘ α)) (f (α 13)) (f ∘ slots B k (t 0) J s)
        (uncountableCardinal 1)).imp .bot) 0 := by
      have r := carry e no
      change Pf Δ ((rename f (tr (targetSite α) (α 13) (slots B k (t 0) J s)
        (uncountableCardinal 1))).imp .bot) 0 at r
      rw [tr,Line.Ground.renameTranslate] at r
      rw [tr]
      exact r
    rw [show uncountableCardinal (1 : Fin 7) =
      rename (two 0 1) (uncountableCardinal 1) from rfl,Force.trRename,SetArithmetic.two_map] at c neg
    exact Force.ap neg c
  have sm : depth (uncountableCardinal (1 : Fin 7)) ≤ 1000 := by decide +kernel
  have d : depth (tr (targetSite α) (α 13) (slots B k (t 0) J s) (uncountableCardinal 1))
      ≤ 86 + 4 * depth (uncountableCardinal (1 : Fin 7)) := by
    unfold tr
    exact Line.Ground.depth_bound ..
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,Force.K,P,depth]
  omega

private theorem rank (a : Head ps Γ α W M L H t B k) (move : Moves ps)
    (nJ : Pf Γ (named (targetSite α) J) 512) (ns : Pf Γ (named (targetSite α) s) 512)
    (nj : Pf Γ (named (targetSite α) j) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ Z D, Frame ps Δ (f ∘ α) (f W) (f M) (f L) (f H) (f ∘ t)
        (assign (f ∘ slots B k (t 0) J s) Z D) (f j) →
        Tests Δ (f ∘ α) (assign (f ∘ slots B k (t 0) J s) Z D) (f j)) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => B) Measure.inRank) (320*T+12000) := by
  let σ := slots B k (t 0) J s
  have names := a.names nJ ns
  have card := a.card (J:=J) (s:=s) move
  have ck := pad a.ck (show 0 ≤ 512 by decide)
  have cl := pad a.cl (show 0 ≤ 318*T by decide)
  obtain ⟨lower,height⟩ := Checked.ordinalsAt (ρ:=σ) a.origin Funded.checkLowPaid
    Funded.comparisonPaid a.un names ck cl card a.fixed
  refine atPowers (ρ:=σ) a.origin a.un a.chain rfl names ck cl card a.fixed ?_
  intro m Δ f i Z D sel ready
  let τ := assign (f ∘ σ) Z D
  have c : Frame ps Δ (f ∘ α) (f W) (f M) (f L) (f H) (f ∘ t) τ (f j) := by
    refine ⟨a.map i,rfl,carry i nJ,carry i ns,carry i nj,sel,ready,?_,?_,?_⟩
    · have y := Force.carryTr i card
      rw [show uncountableCardinal (1 : Fin 7) =
        rename (two 0 1) (uncountableCardinal 1) from rfl,Force.trRename,SetArithmetic.two_map] at y ⊢
      exact y
    · have y := Force.carryTr i lower
      rw [show transitiveFormula (0 : Fin 7) =
        rename (two 0 1) (transitiveFormula 0) from rfl,Force.trRename,SetArithmetic.two_map] at y ⊢
      exact y
    · have y := Force.carryTr i height
      rw [show ordinals (0 : Fin 7) 1 =
        rename (two 0 1) (ordinals 0 1) from rfl,Force.trRename,SetArithmetic.two_map] at y ⊢
      exact y
  exact (go i Z D c).bundle c

private theorem labels (nJ : Pf Γ (named (targetSite α) J) (320*T))
    (ns : Pf Γ (named (targetSite α) s) (320*T))
    (nj : Pf Γ (named (targetSite α) j) (320*T))
    (go : ∀ {Δ}, Force.extend id Γ Δ →
      Pf Δ (named (targetSite α) J) 512 → Pf Δ (named (targetSite α) s) 512 →
      Pf Δ (named (targetSite α) j) 512 → Pf Δ .bot (320*T+12001)) :
    Pf Γ .bot (320*T+12010) := by
  let P := named (targetSite α) J
  let Q := named (targetSite α) s
  let R := named (targetSite α) j
  have i : Force.extend id Γ (R::Q::P::Γ) :=
    Atoms.EqLogic.keep fun _ p => .tail _ (.tail _ (.tail _ p))
  have bad := go i (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply (nJ.cut ((Order.extra P ns).cut ((Order.extra Q (Order.extra P nj)).cut bad))).enlarge
    _ (by decide)
  simp only [price,Force.named,depth,Force.K]
  omega

theorem Trace.afterPowers (trace : Trace ps) (move : Moves ps) : AfterPowers ps := by
  intro n Γ α e B W M un L H high t check chain
  let q := tr (targetSite α) (α 13) (fun _ => B) Measure.inRank
  let P := q.imp .bot
  have i := Force.addContext Γ P
  have no : Pf (P::Γ) P 0 := get List.mem_cons_self
  have bad : Pf (P::Γ) .bot (max (320*T+2^241) T + 2^121) := by
    refine withHead (d:=320*T+2^241) (comp e i) (un.map i) (Upper.move high i)
      (Decide.carryCheck i check) (Checked.Card.mapChain chain i) ?_
    intro m Δ f b k a
    refine trace a ?_
    intro l Ξ g h J s j nJ ns nj tests
    refine labels (α:=g ∘ f ∘ α) nJ ns nj ?_
    intro Θ u p r w
    have v := comp h u
    have yes := rank (a.map v) move p r w (fun ext => tests (comp u ext))
    have denied := carry (comp b v) no
    unfold P q at denied
    rw [rename,tr,Line.Ground.renameTranslate] at denied
    unfold tr at yes
    exact Force.ap denied yes
  apply bad.impI.classical.enlarge _ (by decide)
  have dep : depth q ≤ 86 + 4 * depth Measure.inRank := by
    unfold q tr
    exact Line.Ground.depth_bound ..
  have bound := Measure.rankDepth
  simp only [P,price,Force.K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end

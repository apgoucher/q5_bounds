import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphTable

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Order.Compose (Hit Goal done)
open Force (Pf T K get ap pad carry comp named)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (active)
open private Line.rename_and Line.rename_comp Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M G L δ S B x y z t e r p c N : Fin n}

open Decide
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private Family.readTag from Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanTag
namespace GraphTable
open BoundedName
variable {Q : HF.Formula n} {C : Fin n} {P : BoundedName.Test 3}
local notation "op" => VonNeumannArithmetic.ordered

open private Graph.activatePair from Q5Bounds.Q5.Lower.Frontend.CodeCheckRealiseTag
open Atoms.Equation (openOne)

private def lastRow (U e N r x y z : Fin n) :=
  andF (Child U x) (andF (entry e x y) (andF (PairName.pair x y z)
    (andF (.mem z N) (Graph.tag z r))))

private theorem renameLastRow (f : Fin n → Fin m) (U e N r x y z : Fin n) :
    rename f (lastRow U e N r x y z) = lastRow (f U) (f e) (f N) (f r) (f x) (f y) (f z) := by
  simp only [lastRow,Line.rename_and,renChild,PairName.renPair]
  rfl

private def leftTwo (U e N r x y : Fin n) :=
  ex (lastRow U.succ e.succ N.succ r.succ x.succ y.succ 0)

private theorem renameLeftTwo (f : Fin n → Fin m) (U e N r x y : Fin n) :
    rename f (leftTwo U e N r x y) = leftTwo (f U) (f e) (f N) (f r) (f x) (f y) := by
  rw [leftTwo,Line.rename_ex,renameLastRow]
  rfl

private def leftOne (U e N r x : Fin n) :=
  ex (leftTwo U.succ e.succ N.succ r.succ x.succ 0)

private theorem renameLeftOne (f : Fin n → Fin m) (U e N r x : Fin n) :
    rename f (leftOne U e N r x) = leftOne (f U) (f e) (f N) (f r) (f x) := by
  rw [leftOne,Line.rename_ex,renameLeftTwo]
  rfl

private theorem last (ch : Pf Γ (Child U x) 512) (xy : Pf Γ (entry e x y) 512)
    (pr : Pf Γ (PairName.pair x y z) 512) (nz : Pf Γ (.mem z N) 0)
    (tag : Pf Γ (Graph.tag z r) 36) :
    Goal Γ (lastRow U e N r x y z) 608 := by
  exact ((done ch).leftRight ((done xy).leftRight ((done pr).leftRight
    ((done nz).leftRight (done tag))))).raise (by decide)

private theorem takeZ (h : Goal Γ (lastRow U e N r x y z) 608) :
    Goal Γ (leftTwo U e N r x y) 620 := by
  unfold leftTwo
  refine Goal.witness (d:=608) z ?_
  rw [renameLastRow]
  exact h

private theorem takeY (h : Goal Γ (leftTwo U e N r x y) 620) :
    Goal Γ (leftOne U e N r x) 632 := by
  unfold leftOne
  refine Goal.witness (d:=620) y ?_
  rw [renameLeftTwo]
  exact h

private theorem takeX (h : Goal Γ (leftOne U e N r x) 632) :
    Goal Γ (edgeRow U e N r) 644 := by
  change Goal Γ (ex (leftOne U.succ e.succ N.succ r.succ 0)) 644
  refine Goal.witness (d:=632) x ?_
  rw [renameLeftOne]
  exact h

private theorem size (U e N r : Fin n) : depth (edgeRow U e N r) ≤ 430 := by
  change depth (rename (Fin.cases r (three U e N)) edge.code) ≤ 430
  rw [GraphKit.depth_rename]
  exact edge.size.trans (by decide)

private theorem write (ch : Pf Γ (Child U x) 512) (xy : Pf Γ (entry e x y) 512)
    (pr : Pf Γ (PairName.pair x y z) 512) (nz : Pf Γ (.mem z N) T)
    (tag : Pf Γ (Graph.tag z r) 36) :
    Pf Γ (edgeRow U e N r) (2*T) := by
  let P := HF.Formula.mem z N
  have w := last (N:=N) (Order.extra P ch) (Order.extra P xy) (Order.extra P pr)
    (get List.mem_cons_self) (Order.extra P tag)
  have p := takeX (takeY (takeZ w)) (size ..)
  exact pad (p.inlineProof nz) (by decide)

theorem insert (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Bounds Γ α S U δ V)
    (tbl : BoundedName.Table Γ edge (three U (α 5) (α 16)) V G)
    (p : Fin n) (ch : Pf Γ (Child U x) 512) (xy : Pf Γ (entry (α 5) x y) 512)
    (nz : Inside Γ (targetSite α) V z T) (pr : Pf Γ (PairName.pair x y z) 512) :
    Pf Γ (Atoms.EqLogic.active (targetSite α) p z G) (8*T) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  refine pad (openOne (q:=Atoms.EqLogic.active (targetSite α) p z G) (e:=4*T) (NumberCases.obtainZero k.nums.seed)
    (of_decide_eq_true rfl) ((Atoms.EqLogic.activeDepth ..).trans (by decide)) ?_) (by decide)
  intro Δ i ε
  refine pad (openOne (q:=Atoms.EqLogic.active (targetSite (Fin.succ ∘ α)) p.succ z.succ G.succ)
    (e:=3*T) (Order.makePairs (k.map i).pair z.succ 0)
    (of_decide_eq_true rfl) ((Atoms.EqLogic.activeDepth ..).trans (by decide)) ?_) (by decide)
  intro Θ j row
  have l := comp i j
  have b := a.frame.map l
  have tag := Graph.tagIntro (y:=z.succ.succ) (c:=1) (t:=0) (carry j ε) row
  have m := CheckRank.tagIn (d:=T) b.ground (pad b.reg (by decide)) (pad b.lev (by decide))
    (carry l nz.low) (pad tag (by decide))
  have h := write (U:=U.succ.succ) (e:=(α 5).succ.succ) (N:=(α 16).succ.succ)
    (x:=x.succ.succ) (y:=y.succ.succ) (z:=z.succ.succ) (r:=0) (carry l ch) (carry l xy)
    (carry l pr) (carry l nz.live) tag
  have hit := (tbl.map l).put (e:=2*T) m (by rw [edgeAt]; exact h)
  exact pad (Graph.activatePair (c:=1) (t:=0) (y:=z.succ.succ) (z:=G.succ.succ) (targetSite (Fin.succ ∘ Fin.succ ∘ α))
    p.succ.succ (carry j ε) row hit) (by decide)

/-- Opening the row selected by the active-entry proof identifies the
    pair name in the filter with the actual argument of that proof. -/
private theorem key (E : Order.EqEnv Γ) (o : Pf Γ (op z c r) 24)
    (tag : Pf Γ (Graph.tag t r) 96) : Pf Γ (.eq t z) 720 := by
  have k := Hit.mk tag (of_decide_eq_true rfl)
  have i := Union.opening k
  let P := op t.succ 0 r.succ
  let Q := op z.succ c.succ r.succ
  have u := (((E.map i).push P).push Q).injective (x:=t.succ) (y:=0)
    (u:=z.succ) (v:=c.succ) (w:=r.succ) (.tail _ List.mem_cons_self) List.mem_cons_self
  have h : Pf _ Q 24 := carry i o
  have v := (u.1.inlineProof (Order.extra P h)).inlineProof k.opened.right.pf
  exact pad (k.elim (p:=.eq t z) (done v) (of_decide_eq_true rfl)) (by decide)

private theorem transport (E : Order.EqEnv Γ) (eq : Pf Γ (.eq t z) 720)
    (h : Pf Γ (PairName.pair x y t) 72) (l : Pf Γ (.mem t N) 96) :
    Pf Γ (PairName.pair x y z) 2200 ∧ Pf Γ (.mem z N) 2200 := by
  have v : ∀ i, Pf Γ (.eq (three x y t i) (three x y z i)) 720 :=
    Fin.cases (pad (E.refl x) (by decide)) (Fin.cases (pad (E.refl y) (by decide))
      (Fin.cases eq (fun i => i.elim0)))
  have m := E.substitute (PairName.pair (0 : Fin 3) 1 2)
    ((PairName.pairDepth ..).trans (by decide)) _ _ v
  rw [PairName.renPair,PairName.renPair] at m
  have s := PairName.pairDepth (0 : Fin 3) 1 2
  exact ⟨pad (ap m h) (by omega),pad (ap (E.mem eq (E.refl N)) l) (by decide)⟩

theorem read (a : Bounds Γ α S U δ V)
    (tbl : BoundedName.Table Γ edge (three U (α 5) (α 16)) V G)
    (obs : Pf Γ (Atoms.EqLogic.active (targetSite α) p z G) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x y, Pf Δ (Child (f U) x) 512 → Pf Δ (entry (f (α 5)) x y) 512 →
      Pf Δ (PairName.pair x y (f z)) 512 →
      Pf Δ (Force.named (targetSite (f ∘ α)) (f z)) 512 →
      Pf Δ .bot d) : Pf Γ .bot (max d T+3000) := by
  refine pad (tbl.readActive (d:=max d T+1200) obs (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i c r o _ _ h
  rw [SetArithmetic.three_map,edgeAt] at h
  refine pad (openEdge (Q:=.bot) (d:=max d T+500) h (of_decide_eq_true rfl) ?_) (by omega)
  intro l Θ g j x y t ch xy pr nz tag
  have E := a.frame.ground.equality.map (comp i j)
  have u := key (c:=g c) (z:=g (f z)) (r:=g r) E (carry j o) tag
  obtain ⟨b,v⟩ := transport E u pr nz
  let P := PairName.pair x y (g (f z))
  let Q := HF.Formula.mem (g (f z)) (g (f (α 16)))
  have κ : Force.extend id Θ (Q :: P :: Θ) := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have w := go (comp (comp i j) κ) x y
    (pad (Order.extra Q (Order.extra P ch)) (by decide))
    (pad (Order.extra Q (Order.extra P xy)) (by decide))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have v₀ := (Order.extra P v).cut w
  apply (b.cut v₀).enlarge
  · have s := PairName.pairDepth x y (g (f z))
    simp only [price,K,depth]
    omega
  unfold T
  omega

end GraphTable

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end


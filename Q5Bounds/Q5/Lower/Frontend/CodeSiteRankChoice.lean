import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceMeet

/-! # Choice at the named rank, from a selector on literal rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)
open private atomicAt targetMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private lower basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

namespace Transversal
variable {A B C X Y Z : Fin n}

private theorem State.meets (σ : Fin 3 → Fin n)
    (h : State Γ w L (σ 2) (σ 1) B (σ 0) p (2^245)) :
    Pf Γ (tr w p σ Transversal.meets) (2^250+23500) := by
  unfold Transversal.meets
  refine pad (forallI (d:=2^250+23494) (by decide) ?_) (by decide)
  intro m Δ f i x _
  refine belowI (d:=2^250+23484) (by decide) ?_
  intro l Θ g j t vt tp _
  have a := h.next (comp i j) t vt tp
  refine belowI (d:=2^250+23474) (by decide) ?_
  intro k Ξ u e s vs st xa
  rw [atomicAt] at xa
  have b := a.next e s vs st
  unfold Core.inside
  refine belowI (d:=2^250+23464) (by decide) ?_
  intro v Φ k' r q vq qs no
  let ρ := k' ∘ u ∘ g ∘ Fin.cases x (f ∘ σ)
  have c := b.next r q vq qs
  have m := lower c.data (carryValid r vs) vq qs (carryMem r xa)
  exact pad (refute (σ:=ρ) c (by decide) (pad m (by decide)) no) (by decide)

def forbid : HF.Formula 2 := .all (.imp (.mem 0 2) (N meets))

/-- Apply the denial of any transversal to this particular low name,
at the condition where the family representative is available. -/
private theorem useSelector (h : State Γ w L U A B C p (2^245))
    (no : Pf Γ (tr w t (two A U) forbid) 512) (link : Pf Γ (Force.edge w p t) 512)
    (live : Inside Γ w L C (2^243)) :
    Pf Γ .bot (2^251) := by
  have law := h.meets (Fin.cases C (two A U))
  unfold forbid at no
  have test := Force.allE (of_decide_eq_true rfl) no live.live
  have mem : Pf Γ (memAt w p C U) (2^247) := h.live.live (Force.sameContext Γ) p C h.vp live
  have reject := Force.mp (e:=2^247) (of_decide_eq_true rfl) test (pad h.vp (by decide))
    (pad link (by decide)) mem
  have self := Force.self h.data.order (pad h.vp (by decide))
  exact pad (Force.mp (a:=meets) (b:=.bot) (e:=2^250+23500) (of_decide_eq_true rfl)
    reject (pad h.vp (by decide)) (pad self (by decide)) law) (by decide)

private theorem step {t : Fin m} {P : HF.Formula 2} (I : Foundation.Data Δ (w.map f))
    (i : Force.extend f Γ Δ)
    (vp : Pf Γ (Force.valid w p) 512) (vt : Pf Δ (Force.valid (w.map f) t) 512)
    (tp : Pf Δ (Force.edge (w.map f) t (f p)) 512)
    (law : Pf Γ (tr w p (two A U) P) d) (size : depth P ≤ 50) :
    Pf Δ (tr (w.map f) t (two (f A) (f U)) P) (max d T+1000) := by
  have r := carryTr i law
  rw [SetArithmetic.two_map] at r
  exact pad (Force.down I.order (size.trans (by decide)) (pad (carryValid i vp) (by decide))
    (pad vt (by decide)) (pad tp (by decide)) r) (by omega)

private theorem botAt {k : Nat} (w : Site n) (p : Fin n) (σ : Fin k → Fin n) :
    tr w p σ .bot = .bot := rfl

attribute [local irreducible] tr eqAt memAt

/-- Open the guard only after an alleged denial. Its representative B
is a literal low family. No transfer of an entire quantified formula
along the equality of the two family names is needed. -/
private theorem selectLow (prod : Produce Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (m : Pf Γ (memAt (targetSite α) p A U) (2^245))
    (ne : Pf Γ (tr (targetSite α) p (two A U) full) (T+1000))
    (disj : Pf Γ (tr (targetSite α) p (two A U) dis) 512) :
    Pf Γ (tr (targetSite α) p (two A U) (Core.inside 1 meets)) (2^251+2^250+200) := by
  unfold Core.inside
  refine pad (belowI (d:=2^251+2^250+180) (by decide) ?_) (by decide)
  intro k Θ g j t vt tp no
  rw [botAt]
  rw [SetArithmetic.two_map] at no
  have a := basis (comp e j)
  have n := step a j v vt tp ne (by decide)
  have d := step a j v vt tp disj (by decide)
  refine pad (Foundation.witness (k:=2^251+2^250) (carryMem j m) vt tp ?_) (by decide)
  intro l Ξ f i s B vs st act eq
  have r := comp (comp e j) i
  have b := basis r
  have n' := step b i vt vs st n (by decide)
  have d' := step b i vt vs st d (by decide)
  rw [targetMap,targetMap] at eq act vs st n' d'
  have h := (u.map j).map i
  have low := h.read act
  refine prod r h B low ?_
  intro o Φ k w C live rows
  have ctx : State Φ (targetSite (k ∘ f ∘ g ∘ α)) (k (f (g (α 12)))) (k (f (g U)))
      (k (f (g A))) (k B) C (k s) (2^245) := by
    have ne' := carryTr w n'
    have ds := carryTr w d'
    have eq' := carryEq w eq
    rw [targetMap] at eq' ne' ds
    rw [SetArithmetic.two_map] at ne' ds
    exact ⟨b.map w,Union.preorderAt (comp r w),(accessOf r h low).map w,rows,
      carryValid w vs,pad eq' (by decide),pad ne' (by decide),pad ds (by decide),by decide⟩
  have deny := carryTr (comp i w) no
  rw [SetArithmetic.two_map,targetMap,targetMap] at deny
  exact useSelector ctx deny (carryEdge w st) live

private theorem forFamily (prod : Produce Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (m : Pf Γ (memAt (targetSite α) p A U) 512) :
    Pf Γ (tr (targetSite α) p (two A U) (.imp full (.imp dis (Core.inside 1 meets))))
      (2^251+2^250+220) := by
  refine belowI (d:=2^251+2^250+210) (by decide) ?_
  intro k Θ f i t vt tp ne
  rw [SetArithmetic.two_map] at ne ⊢
  have atT := lower ((basis e).map i) (carryValid i vp) vt tp (carryMem i m)
  refine belowI (d:=2^251+2^250+200) (by decide) ?_
  intro l Ξ g j r vr rt ds
  rw [SetArithmetic.two_map] at ds ⊢
  have b := ((basis e).map i).map j
  have atR := lower b (carryValid j vt) vr rt (carryMem j atT)
  exact selectLow prod (comp (comp e i) j) ((u.map i).map j) vr
    (pad atR (by decide)) (step b j vt vr rt ne (by decide)) ds

private theorem assignment (U : Fin 1 → Fin n) (x : Fin n) (g : Fin n → Fin m) :
    g ∘ Fin.cases x U = two (g x) (g (U 0)) :=
  funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))

theorem choiceOf (prod : Produce Ω) : Test Ω (closedAt WholenessProof.choiceFormula) := by
  intro n Γ α e U W M u
  rw [form]
  refine pad (forallI (d:=2^251+2^250+230) (by decide) ?_) (by decide)
  intro m Δ f i x _
  refine belowI (d:=2^251+2^250+220) (by decide) ?_
  intro l Ξ g j p vp _ hx
  rw [atomicAt,targetMap,targetMap] at hx
  rw [targetMap,targetMap,assignment]
  exact forFamily (A:=g x) prod (comp (comp e i) j) ((u.map i).map j) vp hx

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end

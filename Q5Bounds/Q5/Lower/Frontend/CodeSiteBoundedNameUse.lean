import Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedName

/-! # Reading a bounded name after extending the forcing context -/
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
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)

namespace BoundedName
open Order.Compose (sub iffF)
variable {k e : Nat} {J : Fin n} {σ : Fin k → Fin n}

variable {P : Test k} {θ : Fin n}

private theorem opening {V : HF.Formula (n+1)} (_ : Hit Γ (ex V) d) :
    Force.extend Fin.succ Γ (V :: Γ.map (rename Fin.succ)) := Order.added V Γ

/-- Read both parts of the row that is active at this condition.
The entry, the condition test and the filter are all about that same row. -/
theorem Table.readAt (a : Table Γ P σ J z)
    (obs : Pf Γ (Atoms.EqLogic.active w t y z) e) (small : depth q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c r, Pf Δ (VonNeumannArithmetic.ordered (f y) c r) 24 →
      Pf Δ (Filter.mark (w.map f) (f t) c) 24 →
      Pf Δ (.mem r (f J)) 51 → Hit Δ (P.atRow (f ∘ σ) r) 51 →
      Pf Δ (rename f q) d) : Pf Γ q (max (max e 24) d+96) := by
  have b := Hit.mk obs ((activeDepth ..).trans (by decide))
  have j := b.opened.left
  have i := comp (opening b) (opening j)
  have v := ((a.map i).atRow 0).left.ap j.opened.right.pf
  have p := go i (Fin.succ 0) 0 j.opened.left.pf (carry (opening j) b.opened.right.pf)
    v.left.pf v.right
  have u := j.elim (p:=rename Fin.succ q) (e:=d)
    (by rw [Line.rename_comp]; exact done p) ((depth_rename ..).le.trans small)
  exact pad (b.elim (p:=q) (e:=max 24 d+48) (done u) small) (by omega)

theorem Table.readActive (a : Table Γ P σ J z)
    (obs : Pf Γ (Atoms.EqLogic.active w t y z) 512) (small : depth q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c r, Pf Δ (VonNeumannArithmetic.ordered (f y) c r) 24 →
      Pf Δ (Filter.mark (w.map f) (f t) c) 24 →
      Pf Δ (.mem r (f J)) 51 → Hit Δ (P.atRow (f ∘ σ) r) 51 →
      Pf Δ (rename f q) d) : Pf Γ q (max 512 d+96) :=
  a.readAt obs small go

/-- A legal row names a live child with an allowed tag. -/
theorem Table.live (a : Table Γ P σ J z)
    (ok : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x c r, Pf Δ (VonNeumannArithmetic.ordered x c r) 24 →
      Hit Δ (P.atRow (f ∘ σ) r) 51 →
      Pf Δ (Family.entryClauses (f w.carrier) (f w.names) x c) (2^139)) :
    Live.Rows Γ w z := by
  intro m Δ f i x c v
  have g := Hit.mk v ((Graph.entDepth ..).trans (by decide))
  have j := comp i (opening g)
  have u := ok j x.succ c.succ 0 g.opened.left.pf ((a.map j).selected g.opened.right.pf)
  exact pad (g.elim (p:=Family.entryClauses (f w.carrier) (f w.names) x c)
    (e:=2^139) (done u) (of_decide_eq_true rfl)) (by decide)

theorem receipt (e : Force.extend α (expanded (target (site Ω))) Γ)
    {rule : GroundRules.Rule} (paid : closedAtInput rule.sentence ∈ Ω) :
    GroundRules.Ready Γ [rule] := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have c := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Λ)).map e
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact c _ (setupKept (Prepared.Bearing.HeadSite.Five.keptInitial
    (Lookup.retained (.tail _ (.tail _ paid)))))

/-- The callback gets both the rank certificate and the membership law
for the very same new name. The whole step adds at most 96 to height. -/
theorem withName (P : Test k) (σ : Fin k → Fin n)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput P.rule.sentence ∈ Ω)
    (u : Universe Γ α U W M) (s : Union.Stage Γ α x θ J)
    (legal : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Table Δ P (f ∘ σ) (f J) z → Live.Rows Δ (targetSite (f ∘ α)) z)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (2^243) →
      Table Δ P (f ∘ σ) (f J) z → Pf Δ .bot d) :
    Pf Γ .bot (d+96) := by
  refine withTable (P:=P) (receipt e paid) List.mem_cons_self σ J ?_
  intro m Δ f i z table
  exact go i z ((s.map i).eligible (comp e i) (u.map i) (legal i z table) table.subset) table

end BoundedName
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end

import Q5Bounds.Q5.Lower.Frontend.CodeJointInsert
import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardBoth
import Q5Bounds.Q5.Lower.Frontend.CodeSearchOpsSetup

/-! # Opening a tagged adjunction at the operation site

Work inside the refutation of a universal denial, so that the outer
conclusion is falsity, independent of all freshly introduced slots.
Open the order data first. Its ground theory gives an empty set c,
the ordered pair t = ⟨p,c⟩, and A obtained by adjoining t to g.
The continuation sees the same level and name-set data at all three
witnesses. Each elimination costs 48 above the larger premise, and
the surrounding family data cost 8723.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {g p c t A q W κ L b M : Fin n} {f : Fin n → Fin m}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open Order.Compose (Ground source levelsOf)
open Atoms.Equation (Unions openOne)

namespace Adjoin

private theorem witnesses (a : FamilySite.Data Γ w W κ L b M) (k : Family.Laws Γ)
    (g p : Fin n)
    (bad : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ c t A, FamilySite.Data Δ (w.map f) (f W) (f κ) (f L) (f b) (f M) →
      Order.pairLaw m ∈ Δ → Unions Δ → InsertRows Δ (f g) (f p) c t A → Pf Δ .bot d) :
    Pf Γ .bot (max d 600 + 144) := by
  refine pad (openOne (q:=.bot) (e:=max d 600+96) (NumberCases.obtainZero k.nums.seed)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i e
  have l := k.map i
  refine pad (openOne (q:=.bot) (e:=max d 600+48) (Order.makePairs l.pair p.succ 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ j o
  have h := l.map j
  refine pad (openOne (q:=.bot) (e:=d)
    (Graph.adjoinExists h.nums.eq h.pair h.unions g.succ.succ 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ r aj
  have u := h.map r
  have v := comp i (comp j r)
  exact bad v 2 1 0 (a.map v) u.pair u.unions
    ⟨u.nums.eq,carry (comp j r) e,carry r o,aj⟩

theorem withRows {f : Fin 12 → Fin n} (i : Force.extend f (site Ω) Γ) (g p : Fin n)
    (bad : ∀ {m} {Δ : List (HF.Formula m)} {h : Fin n → Fin m},
      Force.extend h Γ Δ → ∀ W κ L b M c t A,
      FamilySite.Data Δ ((progressSite.map f).map h) W κ L b M →
      Order.pairLaw m ∈ Δ → Unions Δ → InsertRows Δ (h g) (h p) c t A → Pf Δ .bot d) :
    Pf Γ .bot (max d 600 + 8867) := by
  let U := withCollection (base Ω)
  have o := orderInputs U
  have k : Ground (Order.base 11 (setupTheory U)) :=
    ⟨o.equality.atBase 11,source o.meet,levelsOf (source o.levels)⟩
  have s : Pf (site Ω) (Prepared.siteAt progressSite) 0 := get List.mem_cons_self
  have u := carry i s
  rw [Prepared.siteAt,Line.rename_comp,SetArithmetic.three_map] at u
  apply pad (FamilySite.withData (q:=.bot) (w:=progressSite.map f) (d:=max d 600+144)
    ((k.push Prepare.site).map i) u (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ h j W κ L b M a
  apply witnesses (d:=d) a ((setupLaws U).map (comp i j)) (h g) (h p)
  intro r Λ l t c z A y
  exact bad (comp j t) _ _ _ _ _ c z A y

end Adjoin

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end

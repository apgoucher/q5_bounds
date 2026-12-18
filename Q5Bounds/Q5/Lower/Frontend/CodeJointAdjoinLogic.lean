import Q5Bounds.Q5.Lower.Frontend.CodeJointAdjoinSetup

/-! # Closing the forced adjunction sentence

The existential is a denial. At the refining condition, insert the
liveness deduction by a cut and use the forced membership equivalence
at that same condition. No witness is transferred from a different
condition.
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

namespace Adjoin

/-- The only rank and hereditary calculation needed here. -/
def LiveRule : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {w : Site n} {W κ L b M g p c t A : Fin n},
    FamilySite.Data Γ w W κ L b M → Order.pairLaw n ∈ Γ → Atoms.Equation.Unions Γ →
    Pf Γ (named w g) 512 → Pf Γ (named w p) 512 → InsertRows Γ g p c t A →
    Pf Γ (named w A) (2^142)

private theorem reject (σ : Fin 2 → Fin n) (D : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w q) 512)
    (no : Pf Γ (tr w q σ (.all (N (insertAt 2 1 0)))) 512)
    (a : InsertRows Γ (σ 1) (σ 0) c t A) (l : Pf Γ (named w A) (2^142)) :
    Pf Γ .bot (8*T) := by
  let P := named w A
  have live : Pf (P :: Γ) (named w A) 512 := get List.mem_cons_self
  have u := InsertRows.forceAt (Fin.cases A σ) a D v
  have h := forbid (u:=insertAt 2 1 0) (y:=A) (w:=w) (σ:=σ) (q:=q) (p:=q)
    (by decide +kernel) (Order.extra P no) live (Order.extra P v)
    (Order.extra P (Force.self D.order (pad v (by decide)))) (Order.extra P u)
  exact pad (h.inlineProof l) (by decide)

private theorem refute {f : Fin 12 → Fin n} (law : LiveRule) (i : Force.extend f (site Ω) Γ)
    (σ : Fin 2 → Fin n) (lg : Pf Γ (named (progressSite.map f) (σ 1)) 512)
    (lp : Pf Γ (named (progressSite.map f) (σ 0)) 512)
    (v : Pf Γ (Force.valid (progressSite.map f) q) 512)
    (no : Pf Γ (tr (progressSite.map f) q σ (.all (N (insertAt 2 1 0)))) 512) :
    Pf Γ .bot (9*T) := by
  apply pad (withRows (d:=8*T) i (σ 1) (σ 0) ?_) (by decide)
  intro m Δ h j W κ L b M c t A k pr un a
  have l := law k pr un (carry j lg) (carry j lp) a
  have D := ((checks Ω).data.map i).map j
  exact reject (h ∘ σ) D (carryValid j v) (carryTr j no) a l

/-- Introduce both live parameters before constructing the witness.
The outer validity hypothesis is included in the refining condition. -/
theorem derive (law : LiveRule) (Ω : List (HF.Formula 1)) :
    AtEach (site Ω) progressSite adjoinF (24*T) := by
  intro m Δ f i q _
  apply pad (forallI (d:=9*T+16) (u:=.all (ex (insertAt 2 1 0))) (by decide +kernel) ?_)
    (by decide)
  intro r Λ k j g lg
  apply forallI (d:=9*T+10) (u:=ex (insertAt 2 1 0)) (by decide +kernel)
  intro s Ξ h z p lp
  apply belowI (d:=9*T) (a:=.all (N (insertAt 2 1 0))) (b:=.bot) (by decide +kernel)
  intro l Θ u y t v _ no
  let τ : Fin 2 → Fin l := u ∘ Fin.cases p (h ∘ Fin.cases g (k ∘ Fin.elim0))
  unfold Force.tr
  exact refute law (comp (comp i j) (comp z y)) τ (carry (comp z y) lg) (carry y lp) v no

end Adjoin

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end

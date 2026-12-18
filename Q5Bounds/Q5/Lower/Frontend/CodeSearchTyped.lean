import Q5Bounds.Q5.Lower.Frontend.CodeSearchProject

/-! # Numerical values of the three hidden witnesses in term comparisons

It is enough to show that a single term graph has a numerical output
in each interpretation. The projection is cut in after acquiring a
witness, so typing a long term can use the graph as a hypothesis. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (Slots rename two three)
open Q5Bounds.Theory
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_comp Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m r : Nat} {Γ : List (HF.Formula n)} {w : Force.Site n}
    {B : SortContext sig} {a b : HF.Formula r}

open Force hiding B
attribute [local irreducible] Force.tr

/-- The additional slot can be any set or any live name. Only the
    other slots need to be interpreted by numbers and their checks. -/
def TypedValue (Γ : List (HF.Formula n)) (w : Site n) (u : HF.Formula (r+1)) : Prop :=
  depth u ≤ T →
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
  ∀ {σ τ : Fin r → Fin m}, Args Δ (w.map f) σ τ →
  (∀ x, Pf Δ (rename (Fin.cases x σ) u) T → Pf Δ (number x) (120*T)) ∧
  (∀ p x, Pf Δ (Force.valid (w.map f) p) T → Pf Δ (named (w.map f) x) T →
    Pf Δ (tr (w.map f) p (Fin.cases x τ) u) T →
    Pf Δ (tr (w.map f) p (Fin.cases x τ) (number 0)) (120*T))

def TypedTerms (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {B : SortContext sig} {r : Nat} (s : Slots B [] r) (a : Arg B),
    TypedValue Γ w (valueAt s.up 0 a)

private theorem finish {P Q : HF.Formula n} {d : Nat} (p : Pf Γ P d)
    (h : d ≤ 120*T) (x : depth P ≤ 2^248) (y : depth Q ≤ 2^248)
    (q : Pf (P :: Γ) Q (120*T)) : Pf Γ Q (2^251) :=
  pad (ap (introPf q x y) p) (by unfold T at *; omega)

theorem TypedValue.project {u v : HF.Formula (r+1)} (L : Laws Γ w)
    (h : TypedValue Γ w u) (z : depth v ≤ T → depth u ≤ T ∧ Project.Reads v u) :
    Out Γ w v := by
  intro small m Δ f i σ τ j
  obtain ⟨hu,proof⟩ := z small
  constructor
  · intro x t
    let p := rename (Fin.cases x σ) u
    have e := addContext Δ p
    have body := (h hu (comp i e) (j.map e)).1 x (get List.mem_cons_self)
    exact finish (Project.ground proof t) (by decide)
      (lowRename _ hu) (of_decide_eq_true rfl) body
  · intro p x vp live t
    let q := tr (w.map f) p (Fin.cases x τ) u
    have e := addContext Δ q
    have body := (h hu (comp i e) (j.map e)).2 p x (carryValid e vp)
      (carry e live) (get List.mem_cons_self)
    have names : ∀ l, Pf Δ (named (w.map f) (Fin.cases x τ l)) T := Fin.cases live j.live
    exact finish (Project.forced (L.map i) proof small vp names t) (by decide)
      (lowTr _ _ _ hu) (lowTr _ _ _ (of_decide_eq_true rfl)) body

theorem TypedTerms.outputs (L : Laws Γ w) (t : TypedTerms Γ w) : Outputs Γ w where
  left s a Q := (t s a).project L fun h =>
    ⟨by rw [depth_and] at h; omega, Project.left h⟩
  right s a P Q := (t s a).project L fun h =>
    ⟨by rw [depth_and,depth_and] at h; omega, Project.right h⟩
  outer s a Q := by
    rw [earlierValue]
    exact (t s a).project L fun h =>
      ⟨by rw [depth_ex,depth_and,depth_rename] at h; omega, Project.outer h⟩

theorem TypedTerms.equations (t : TypedTerms Γ w) (site : SiteRules Γ w)
    (ord : Force.Preorder Γ w) (tests : SymbolTests Γ w) : Equations Γ w :=
  equationsOfSymbols site ord (t.outputs site.laws) tests

end Q5Bounds.Frontend.SetProof.Search.Reflection
end

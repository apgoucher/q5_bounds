import Q5Bounds.Q5.Lower.Frontend.CodeVerifierInputs

/-! # Pointwise reflection of a numerical matrix

The input, output, and search bound are ordinary natural numbers. A site
supplies live check names for them. For each arithmetic subformula compare
its set interpretation on the numbers with its forcing translation on
the names, at every valid condition. This comparison has two directions
because implication reverses the direction required for its premise.

A universal numerical quantifier has an easy direction. A ground
number has a live check name forced numeric. Instantiate the forced
universal at that name. In the other direction take any name forced
numeric and work below an arbitrary further condition. Decide the name
to be equal to a check name. The ground universal supplies the instance
on that number. The induction hypothesis forces it on the check name
and substitution transfers it to the original name. Stability converts
this dense conclusion to a forced instance. The existential encoding
has a double negation under the universal. Stability and classical
elimination remove it on the respective sides.

The remaining atomic comparison concerns the set formula for equality
of two numerical terms. Its intermediate graph variables range over
sets, so elementary equality of two check names alone does not establish
this input. Neither the search predicate nor an evaluation table enters
the definition of an atomic comparison.

The baseline height is 2^252 and each extra level in the set formula
can use 192 steps. The depth bound 2^244 on both matrices leaves room
inside 2^253 for opening the four check witnesses. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {σ τ : Fin r → Fin n}
    {x y p q t z : Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}
    {P Q : HF.Formula n}
attribute [local irreducible] Force.tr

def cost (a : HF.Formula r) := 2^252 + 192 * depth a

/-- An indexed list of ground numbers and their live check names. -/
structure Args (Γ : List (HF.Formula n)) (w : Site n) (σ τ : Fin r → Fin n) : Prop where
  num (i : Fin r) : Pf Γ (number (σ i)) T
  live (i : Fin r) : Pf Γ (named w (τ i)) T
  check (i : Fin r) : Pf Γ (checkAt (τ i) (σ i)) T

theorem Args.map (h : Args Γ w σ τ) (j : Force.extend f Γ Δ) :
    Args Δ (w.map f) (f ∘ σ) (f ∘ τ) := by
  constructor
  · intro i
    have a := carry j (h.num i)
    rw [Line.rename_number] at a
    exact a
  · intro i
    exact carry j (h.live i)
  · intro i
    have a := carry j (h.check i)
    rw [checkAt,Line.rename_comp,SetArithmetic.three_map] at a
    exact a

theorem Args.bind (h : Args Γ w σ τ) (a : Pf Γ (number x) T)
    (b : Pf Γ (named w y) T) (c : Pf Γ (checkAt y x) T) :
    Args Γ w (Fin.cases x σ) (Fin.cases y τ) where
  num := Fin.cases a h.num
  live := Fin.cases b h.live
  check := Fin.cases c h.check

/-- A single check name for a new numerical argument. -/
def representative (w : Site n) (p x y : Fin n) :=
  andF (checkAt y x) (andF (named w y) (tr w p (fun _ : Fin 1 => y) (number 0)))

def cover (w : Site n) (p x : Fin n) :=
  ex (representative (w.map Fin.succ) p.succ x.succ 0)

def Coverage (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x, Pf Δ (Force.valid (w.map f) p) T → Pf Δ (number x) T →
    Pf Δ (cover (w.map f) p x) (2^252)

structure SiteRules (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  laws : Laws Γ w
  eqs : Congruence Γ w
  decide : Decisions Γ w
  numbers : Coverage Γ w

theorem SiteRules.map (h : SiteRules Γ w) (j : Force.extend f Γ Δ) :
    SiteRules Δ (w.map f) :=
  ⟨Laws.map h.laws j,Congruence.map h.eqs j,Decisions.map h.decide j,by
    intro m Δ f i
    exact h.numbers (Force.comp j i)⟩

structure Compare (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ τ : Fin r → Fin n) (a : HF.Formula r) : Prop where
  up : Pf Γ ((rename σ a).imp (tr w p τ a)) (cost a)
  down : Pf Γ ((tr w p τ a).imp (rename σ a)) (cost a)

def Agrees (Γ : List (HF.Formula n)) (w : Site n) (a : HF.Formula r) : Prop :=
  depth a ≤ 2^244 →
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p : Fin m} {σ τ : Fin r → Fin m}, Pf Δ (Force.valid (w.map f) p) T →
      Args Δ (w.map f) σ τ → Compare Δ (w.map f) p σ τ a

theorem Agrees.map (h : Agrees Γ w a) (j : Force.extend f Γ Δ) :
    Agrees Δ (w.map f) a :=
  by
    intro z m Δ f i
    exact h z (Force.comp j i)

theorem Agrees.use (h : Agrees Γ w a) (z : depth a ≤ 2^244)
    (v : Pf Γ (Force.valid w p) T) (i : Args Γ w σ τ) : Compare Γ w p σ τ a :=
  h z (sameContext Γ) v i

theorem lowTr (w : Site n) (p : Fin n) (σ : Fin r → Fin n)
    (z : depth a ≤ 2^244) : depth (tr w p σ a) ≤ 2^248 := by
  have h : depth (tr w p σ a) ≤ 86+4*depth a := by unfold tr; exact Line.Ground.depth_bound ..
  omega

theorem lowRename (σ : Fin r → Fin n) (z : depth a ≤ 2^244) :
    depth (rename σ a) ≤ 2^248 := by rw [depth_rename]; omega

theorem introPf (h : Pf (P :: Γ) Q d) (x : depth P ≤ 2^248)
    (y : depth Q ≤ 2^248) : Pf Γ (P.imp Q) (d+2) := by
  apply h.impI.enlarge _ le_rfl
  rw [price,depth]
  unfold K
  omega

theorem bot : Agrees Γ w (HF.Formula.bot : HF.Formula r) := by
  intro z m Δ f j p σ τ v i
  have h := get (Γ:=HF.Formula.bot :: Δ) (d:=0) List.mem_cons_self
  have b := pad (introPf h (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (of_decide_eq_true rfl : 2 ≤ cost (HF.Formula.bot : HF.Formula r))
  constructor <;> unfold tr <;> exact b

end Q5Bounds.Frontend.SetProof.Search.Reflection
end

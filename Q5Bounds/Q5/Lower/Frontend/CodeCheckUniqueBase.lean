import Q5Bounds.Q5.Lower.Frontend.CodeDecideChecks

/-! # Uniqueness of check names by ordinary membership induction

Induct on the ground set a. The predicate compares every pair of checks
of a, allowing distinct graphs as witnesses. For each member of the first
check, its row gives a child b of a and a check of b. The second graph
has a check of this same b. The induction hypothesis identifies the
two, so this tagged member belongs to the second check. Reversing the
argument and using ground extensionality identifies the outputs.

The local step can open witnesses in arbitrary extensions. Its recursive
calls only compare checks at strict members of the original set. A
specialization of the induction hypothesis costs at most 1024. A local
step of height 2^243 leaves room for the quantifier introductions and
specializations below the 2^245 budget of Decide.Unique. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y z a b : Fin n}

def Earlier (Γ : List (HF.Formula n)) (a : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ b y z, Pf Δ (.mem b (f a)) 512 → Pf Δ (checkAt y b) 512 →
      Pf Δ (checkAt z b) 512 → Pf Δ (.eq y z) 1024

theorem Earlier.map (h : Earlier Γ a) (i : Force.extend f Γ Δ) : Earlier Δ (f a) :=
  fun j => h (comp i j)

def Step (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a y z, Earlier Δ a → Pf Δ (checkAt y a) 512 → Pf Δ (checkAt z a) 512 →
      Pf Δ (.eq y z) (2^243)

def Small (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a y z, Pf Δ (checkAt y a) 512 → Pf Δ (checkAt z a) 512 →
      Pf Δ (.eq y z) (2^244)

theorem Small.map (h : Small Γ) (i : Force.extend f Γ Δ) : Small Δ :=
  fun j => h (comp i j)

theorem Small.unique (h : Small Γ) : Unique Γ := by
  intro m Δ f i a y z b c
  exact pad (h i a y z b c) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.CheckUnique
end

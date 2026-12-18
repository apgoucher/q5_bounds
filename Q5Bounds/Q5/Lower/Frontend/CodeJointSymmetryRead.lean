import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryKit

/-! # Reading a graph at a previously bounded argument

The lookup exposes one new slot x. Its entry from y is a hypothesis.
The two endpoint bounds and the reverse entry follow from this very
hypothesis and are discharged locally. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}

theorem retain (a : Pf Γ P e) (small : depth P ≤ 40000) (bound : depth X ≤ 40000)
    (l : e ≤ d) (go : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ P 512 → Pf Δ X d) :
    Pf Γ X (d+3) := by
  have k := go (addContext Γ P) (get List.mem_cons_self)
  apply (a.cut k).enlarge _ (by omega)
  simp only [K,price,depth]; omega

private theorem openPair (a : Perm Γ M J) (h : Pf Γ (entry J y x) 512)
    (s : depth X ≤ 40000) (l : 2^230 ≤ d)
    (go : ∀ {Δ}, Force.extend id Γ Δ → Swap Δ M J x y → Pf Δ X d) :
    Pf Γ X (d+9) := by
  have ends := a.ends h
  apply retain (d:=d+6) ends.2 (of_decide_eq_true rfl) s (by omega)
  intro Δ i left
  apply retain (d:=d+3) (carry i ends.1) (of_decide_eq_true rfl) s (by omega)
  intro Θ j right
  have e := comp i j
  apply retain (d:=d) (carry e (a.back h)) (of_decide_eq_true rfl) s l
  intro Λ k fwd
  have t := comp e k
  exact go t ⟨pad (carry (comp j k) left) (by decide),pad (carry k right) (by decide),
    pad fwd (by decide),pad (carry t h) (by decide)⟩

theorem readGraph
    (h : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → Perm Δ (f M) (f J))
    (u : Pf Γ (.mem y M) (2^230)) (s : depth X ≤ 40000) (l : 2^230+3 ≤ d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, Swap Δ (f M) (f J) x (f y) → Pf Δ (entry (f J) (f y) x) 512 →
        Pf Δ (rename f X) d) : Pf Γ X (d+57) := by
  have cover : Pf Γ (ex (entry J.succ y.succ 0)) (2^230+3) := by
    apply retain (d:=2^230) u (of_decide_eq_true rfl) (of_decide_eq_true rfl) le_rfl
    intro Δ i a
    exact (h i).total a
  let P := entry J.succ y.succ 0
  have i := Order.added P Γ
  have a : Pf (P :: Γ.map (rename Fin.succ)) P 512 := get List.mem_cons_self
  have b : Pf (P :: Γ.map (rename Fin.succ)) (rename Fin.succ X) (d+9) := by
    apply openPair (h i) a (by rw [depth_rename]; exact s) (by omega)
    intro Δ j k
    exact go (comp i j) 0 k (carry j a)
  exact pad (cover.exE b (of_decide_eq_true rfl)
    (by unfold price K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end

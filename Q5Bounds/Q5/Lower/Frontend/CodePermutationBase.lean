import Q5Bounds.Q5.Lower.Frontend.CodeGreatestPairs
import Q5Bounds.Q5.Lower.Frontend.CodeOrderDecode
import Q5Bounds.Q5.Lower.Frontend.CodeGroundEquality
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationOrdinary

/-! # Discharging witnesses in the graph proofs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

abbrev Ext (Γ : List (HF.Formula n)) := Order.closed n GroundMatrix.Equality.extF ∈ Γ

theorem Ext.map (u : Ext Γ) (j : Force.extend f Γ Δ) : Ext Δ := j _ u

theorem cite (h : Pf Γ P d) (s : depth P ≤ 1000) (q : depth Q ≤ 1000)
    (body : Pf (P :: Γ) Q e) : Pf Γ Q (max d e+3) := by
  apply (h.cut body).enlarge _ (by omega)
  simp only [price,depth,K]; omega

theorem readOr (t : Pf Γ (orF P Q) d)
    (hp : depth P ≤ 1000) (hq : depth Q ≤ 1000)
    (a : Pf (P :: Γ) (.eq x y) e) (b : Pf (Q :: Γ) (.eq x y) e) :
    Pf Γ (.eq x y) (max d e+24) := by
  let neg := (HF.Formula.eq x y).imp .bot
  have h : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have u : Pf (P :: neg :: Γ) (.eq x y) e := a.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ j))
  have nq := (ap (extra P h) u).impI
  have out := (extra neg t).mp nq
  have bad := h.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [neg,price,depth,K]; omega
  · omega

theorem openAt {A : HF.Formula (n+1)} (h : Pf Γ (ex A) d)
    (ha : depth A ≤ 5000) (hq : depth Q ≤ 5000)
    (body : let Ξ := A :: Γ.map (rename Fin.succ)
      Force.extend Fin.succ Γ Ξ → Pf Ξ A 0 → Pf Ξ (rename Fin.succ Q) e) :
    Pf Γ Q (max d e+48) := by
  exact h.exE (body (Order.added A Γ) (get List.mem_cons_self))
    (by rw [price,depth_ex]; unfold K; omega) (by unfold price K; omega)

theorem openPair {A : HF.Formula (n+2)} (h : Pf Γ (ex (ex A)) d)
    (ha : depth A ≤ 4000) (hq : depth Q ≤ 4000)
    (body : let Ξ := A :: (ex A :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
      Force.extend (Fin.succ ∘ Fin.succ) Γ Ξ → Pf Ξ A 0 →
      Pf Ξ (rename (Fin.succ ∘ Fin.succ) Q) e) : Pf Γ Q (max d e+96) := by
  refine pad (openAt h (by rw [depth_ex]; omega) (hq.trans (by decide))
    (e:=e+48) ?_) (by omega)
  intro Δ i h'
  refine pad (openAt h' (ha.trans (by decide)) (by rw [depth_rename]; omega) (e:=e) ?_) (by omega)
  intro Θ j h''
  rw [Line.rename_comp]
  exact body (comp i j) h''

theorem pairInj (E : EqEnv Γ) (a : Pf Γ (ordered x y z) d) (b : Pf Γ (ordered u v z) e) :
    Pf Γ (.eq x u) (max d e+512) ∧ Pf Γ (.eq y v) (max d e+512) := by
  have c := ((E.push (ordered x y z)).push (ordered u v z)).injective
    (x:=x) (y:=y) (u:=u) (v:=v) (w:=z) (.tail _ List.mem_cons_self) List.mem_cons_self
  have s : depth (ordered x y z) ≤ 1000 := of_decide_eq_true rfl
  have r : depth (ordered u v z) ≤ 1000 := of_decide_eq_true rfl
  constructor
  · exact pad (cite a s (of_decide_eq_true rfl)
      (cite (extra _ b) r (of_decide_eq_true rfl) c.1)) (by omega)
  · exact pad (cite a s (of_decide_eq_true rfl)
      (cite (extra _ b) r (of_decide_eq_true rfl) c.2)) (by omega)

theorem changeFirst {k : Nat} (E : EqEnv Γ) (A : HF.Formula (k+1)) (s : depth A ≤ 1000)
    (σ : Fin k → Fin n) (same : Pf Γ (.eq x y) d)
    (h : Pf Γ (rename (Fin.cases x σ) A) e) :
    Pf Γ (rename (Fin.cases y σ) A) (max d e + 12200) := by
  have a : ∀ j, Pf Γ (.eq (Fin.cases x σ j) (Fin.cases y σ j)) (d+2) := by
    refine Fin.cases (pad same (by omega)) (fun j => pad (E.refl (σ j)) (by omega))
  exact pad (ap (E.substitute A (s.trans (by decide)) _ _ a) h) (by omega)

theorem changeTwo {k : Nat} (E : EqEnv Γ) (A : HF.Formula (k+2)) (s : depth A ≤ 1000)
    (σ : Fin k → Fin n) (a : Pf Γ (.eq x u) d) (b : Pf Γ (.eq y v) d)
    (h : Pf Γ (rename (Fin.cases x (Fin.cases y σ)) A) e) :
    Pf Γ (rename (Fin.cases u (Fin.cases v σ)) A) (max d e + 12200) := by
  have c : ∀ j, Pf Γ (.eq (Fin.cases x (Fin.cases y σ) j)
      (Fin.cases u (Fin.cases v σ) j)) (d+2) := by
    exact Fin.cases (pad a (by omega)) (Fin.cases (pad b (by omega))
      (fun j => pad (E.refl (σ j)) (by omega)))
  exact pad (ap (E.substitute A (s.trans (by decide)) _ _ c) h) (by omega)
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end

import Q5Bounds.Q5.Lower.Frontend.CodePermutationStep

/-! # Matching two alternatives with the same default value -/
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

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem selfExtension (Γ : List (HF.Formula n)) : Force.extend id Γ Γ :=
  fun p h => by rwa [renameId]

theorem plusHyp (Γ : List (HF.Formula n)) (p : HF.Formula n) :
    Force.extend id Γ (p :: Γ) := fun _ h => .tail _ (selfExtension Γ _ h)

def Determines (Γ : List (HF.Formula n)) (t : Target) (T : Fin n) : Prop :=
  match t with
  | .condition =>
    ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {τ i j k}, Pf Δ (swap (f T) τ i j) 512 → Pf Δ (swap (f T) τ i k) 512 →
        Pf Δ (.eq j k) (2^200)
  | .name =>
    ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {p j k}, Pf Δ (entry (f T) p j) 512 → Pf Δ (entry (f T) p k) 512 →
        Pf Δ (.eq j k) (2^200)

theorem Determines.map (u : Determines Γ t T) (i : Force.extend f Γ Δ) :
    Determines Δ t (f T) := by
  cases t <;> intro r Θ g j <;> exact u (comp i j)

theorem Determines.ofFunctional (h : Pf Γ (functional T) 0) : Determines Γ .name T := by
  intro m Δ f i p j k l r
  have a : Pf Δ (functional (f T)) 0 := carry i h
  have b : Pf Δ (uniqueAt (f T) p) 2 := (a.allE p).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (uniqueUse b l r) (by decide)

def unchanged (P : HF.Formula n) (x y : Fin n) := andF (.eq x y) (P.imp .bot)

theorem branch (E : EqEnv Γ) (a : depth P ≤ 1000) (b : depth Q ≤ 1000)
    (c : depth R ≤ 990) (u : Pf Γ (orF P (unchanged R x y)) 24)
    (v : Pf Γ (orF Q (unchanged R x z)) 24)
    (left : Pf (P :: Γ) R 1024) (right : Pf (Q :: Γ) R 1024)
    (both : Pf (Q :: P :: Γ) (.eq y z) d) :
    Pf Γ (.eq y z) (d+2048) := by
  have sy : depth (unchanged R x y) ≤ 994 := by
    simp only [unchanged,depth_and,depth]; omega
  have sz : depth (unchanged R x z) ≤ 994 := by
    simp only [unchanged,depth_and,depth]; omega
  have ry : price (unchanged R x y) ≤ K := by unfold price K; omega
  have rz : price (unchanged R x z) ≤ K := by unfold price K; omega
  have v1 : Pf (P :: Γ) (.eq y z) (d+1200) := by
    apply pad (readOr (x:=y) (y:=z) (extra P v) b (show depth (unchanged R x z) ≤ 1000 from sz.trans (by decide))
      (e:=d+1100) (pad both (by omega)) ?_) (by omega)
    have p : Pf (unchanged R x z :: P :: Γ) (unchanged R x z) 0 := get List.mem_cons_self
    have bad := ap (p.right rz) (extra _ left)
    exact (extra ((HF.Formula.eq y z).imp .bot) bad).impI.classical.enlarge
      (of_decide_eq_true rfl) (by omega)
  have v2 : Pf (unchanged R x y :: Γ) (.eq y z) (d+1200) := by
    apply pad (readOr (x:=y) (y:=z) (extra (unchanged R x y) v) b (sz.trans (by decide))
      (e:=d+1100) ?_ ?_) (by omega)
    · have p : Pf (Q :: unchanged R x y :: Γ) (unchanged R x y) 0 :=
        get (.tail _ List.mem_cons_self)
      have r := right.weaken (Θ:=Q :: unchanged R x y :: Γ) (by
        intro a h
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact .tail _ (.tail _ h))
      have bad := ap (p.right ry) r
      exact (extra ((HF.Formula.eq y z).imp .bot) bad).impI.classical.enlarge
        (of_decide_eq_true rfl) (by omega)
    · have l : Pf (unchanged R x z :: unchanged R x y :: Γ) (unchanged R x y) 0 :=
        get (.tail _ List.mem_cons_self)
      have r : Pf (unchanged R x z :: unchanged R x y :: Γ) (unchanged R x z) 0 :=
        get List.mem_cons_self
      have e := (E.push (unchanged R x y)).push (unchanged R x z)
      exact pad (e.trans (e.symm (l.left ry)) (r.left rz)) (by omega)
  exact pad (readOr u a (sy.trans (by decide)) v1 v2) (by omega)
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end

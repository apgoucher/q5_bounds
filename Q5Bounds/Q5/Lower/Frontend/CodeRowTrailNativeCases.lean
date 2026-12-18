import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeRead

/-! # Equality and the two choices of tag in a path link -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_rename depth_and)
open Strong (Pf K ap extra get pad bind carry fit room)
open MP.Witness (link linkSmall)
open MP.Witness.Reach (same)
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_number Line.rename_num Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i t l M D k v x y : Fin n} {Q : HF.Formula n}

namespace Native

def simple (k v y : Fin n) :=
  andF (orF (tag k 29) (tag k 30)) (same v y)

def side (k a b y : Fin n) := orF
  (andF (tag k 28) (orF (same a y) (same b y)))
  (andF (tag k 31) (same b y))

def fork (k v y : Fin n) :=
  guard (guard (andF (pair v.succ.succ 1 0) (side k.succ.succ 1 0 y.succ.succ)))

theorem edgeEq (k v y : Fin n) : edge k v y = orF (simple k v y) (fork k v y) := rfl

theorem edgeSize (k v y : Fin n) : depth (edge k v y) ≤ 800 := by
  have h := depth_rename (Fin.cases v (two k y))
    ((Definable.edge 1 0 2).compile (id : Fin 3 → Fin 3))
  rw [Children.renameFormula,Function.comp_id] at h
  exact h.le.trans (by decide +kernel)

theorem orSize {P R : HF.Formula n} (s : depth (orF P R) ≤ 800) :
    depth P ≤ 800 ∧ depth R ≤ 800 := by
  change depth ((P.imp .bot).imp R) ≤ 800 at s
  simp only [depth] at s
  constructor <;> omega

theorem andSize {P R : HF.Formula n} (s : depth (andF P R) ≤ 800) :
    depth P ≤ 800 ∧ depth R ≤ 800 := by
  rw [depth_and] at s
  constructor <;> omega

theorem casesAt {P R : HF.Formula n} (h : Pf Γ (orF P R) 0)
    (small : depth (orF P R) ≤ 800) (size : price Q + 64 ≤ Strong.K)
    (a : Pf (P :: Γ) Q d) (b : Pf (R :: Γ) Q d) : Pf Γ Q (d+24) := by
  let neg := Q.imp .bot
  have u : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have v : Pf (P :: neg :: Γ) Q d := a.weaken (by
    intro z g
    rcases List.mem_cons.mp g with rfl | j
    · exact List.mem_cons_self
    exact .tail _ (.tail _ j))
  have no := (ap (extra P u) v).impI
  have out := (extra neg h).mp no
  have bad := u.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · obtain ⟨p,r⟩ := orSize small
    have bound : 9000 ≤ Strong.K := by decide
    simp only [neg,price,depth] at size ⊢
    omega
  omega

theorem equalAt (E : Order.EqEnv Γ) (h : Pf Γ (same x y) 0) :
    Pf Γ (.eq x y) 100 := by
  let P := andF (HF.Formula.eq 0 x.succ) (.eq 0 y.succ)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have e := E.next P
  have c := Order.AtRank.trans (by decide) e
    (Order.AtRank.symm (by decide) e (t.left (of_decide_eq_true rfl)))
    (t.right (of_decide_eq_true rfl))
  exact pad (Deriv.exE (p:=P) (q:=.eq x y) h c (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem unpackSimple (E : Order.EqEnv Γ) (h : Pf Γ (simple k v y) 0)
    (small : depth (simple k v y) ≤ 800) (size : price Q + 64 ≤ Strong.K)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      (Pf Δ (tag k 29) 0 ∨ Pf Δ (tag k 30) 0) → Pf Δ (.eq v y) 0 → Pf Δ Q d) :
    Pf Γ Q (d+172) := by
  refine fields (d:=d+124) h small ?_
  intro Δ c alt eq
  let L := HF.Formula.eq v y
  have t := equalAt (E.map c) eq
  let u := Force.comp c (Force.addContext Δ L)
  have w : Pf (L :: Δ) Q (d+24) := by
    refine casesAt (extra L alt) (andSize small).1 size ?_ ?_
    · exact body (Force.comp u (Force.addContext _ _))
        (.inl (get List.mem_cons_self)) (get (.tail _ List.mem_cons_self))
    · exact body (Force.comp u (Force.addContext _ _))
        (.inr (get List.mem_cons_self)) (get (.tail _ List.mem_cons_self))
  exact pad (w.inlineProof t) (by omega)

variable {a b : Fin n}

def Chosen (Γ : List (HF.Formula n)) (k a b y : Fin n) : Prop :=
  (Pf Γ (tag k 28) 0 ∧ (Pf Γ (.eq a y) 0 ∨ Pf Γ (.eq b y) 0)) ∨
  (Pf Γ (tag k 31) 0 ∧ Pf Γ (.eq b y) 0)

theorem unpackSide (E : Order.EqEnv Γ) (h : Pf Γ (side k a b y) 0)
    (small : depth (side k a b y) ≤ 800) (size : price Q + 64 ≤ Strong.K)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Chosen Δ k a b y →
      Pf Δ Q d) : Pf Γ Q (d+196) := by
  obtain ⟨left,right⟩ := orSize small
  refine casesAt (d:=d+172) h small size ?_ ?_
  · let P := andF (tag k 28) (orF (same a y) (same b y))
    refine fields (d:=d+124) (get List.mem_cons_self) left ?_
    intro Δ g t s
    let u := Force.comp (Force.addContext Γ P) g
    refine casesAt (d:=d+100) s (andSize left).2 size ?_ ?_
    · let c := Force.addContext Δ (same a y)
      have r := equalAt ((E.map u).map c) (get (p:=same a y) List.mem_cons_self)
      have k' := Force.comp (Force.comp u c) (Force.addContext _ (.eq a y))
      have z := body k' (.inl ⟨extra _ (extra _ t),.inl (get List.mem_cons_self)⟩)
      exact pad (z.inlineProof r) (by omega)
    · let c := Force.addContext Δ (same b y)
      have r := equalAt ((E.map u).map c) (get (p:=same b y) List.mem_cons_self)
      have k' := Force.comp (Force.comp u c) (Force.addContext _ (.eq b y))
      have z := body k' (.inl ⟨extra _ (extra _ t),.inr (get List.mem_cons_self)⟩)
      exact pad (z.inlineProof r) (by omega)
  · let P := andF (tag k 31) (same b y)
    refine pad (fields (d:=d+100) (get List.mem_cons_self) right ?_) (by omega)
    intro Δ g t s
    let u := Force.comp (Force.addContext Γ P) g
    have r := equalAt (E.map u) s
    have z := body (Force.comp u (Force.addContext _ (.eq b y)))
      (.inr ⟨extra _ t,get List.mem_cons_self⟩)
    exact pad (z.inlineProof r) (by omega)

end Native

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end

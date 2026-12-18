import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardCases

/-! # Opening both checks needed by an arithmetic successor step

Choose the old ground value, then choose checks for its index and for
the value itself. Discharge both liveness receipts inside the respective
check binders. This keeps the induction hypothesis applicable at its
original height. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open Decide.Numericity (CheckRules)
open DecoderArithmetic.Values (value valueSize)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {i j u t : Fin n} {P : HF.Formula n} {G : HF.Formula 3}

structure Point (Γ : List (HF.Formula n)) (w : Site n) (a x : Fin n) : Prop where
  num : Pf Γ (number a) T
  live : Pf Γ (named w x) T
  check : Pf Γ (checkAt x a) T

theorem Point.map (k : Point Γ w a x) (h : Force.extend f Γ Δ) :
    Point Δ (w.map f) (f a) (f x) := by
  have u := carry h k.num
  rw [Line.rename_number] at u
  have c := carry h k.check
  rw [renCheck] at c
  exact ⟨u,carry h k.live,c⟩

theorem Point.args (u : Point Γ w a x) (v : Point Γ w b y) (q : Point Γ w c z) :
    Args Γ w (three a b c) (three x y z) := by
  constructor
  · exact Fin.cases u.num (Fin.cases v.num (Fin.cases q.num fun i => i.elim0))
  · exact Fin.cases u.live (Fin.cases v.live (Fin.cases q.live fun i => i.elim0))
  · exact Fin.cases u.check (Fin.cases v.check (Fin.cases q.check fun i => i.elim0))

theorem withPoint (r : CheckRules Γ w) (na : Pf Γ (number a) 512)
    (s : depth P ≤ 1000) (l : J ≤ d)
    (k : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, Point Δ (w.map f) (f a) x → Pf Δ (rename f P) d) :
    Pf Γ P (d+51) := by
  let D := checkAt 0 a.succ :: Γ.map (rename Fin.succ)
  let E := named (w.map Fin.succ) 0 :: D
  have i : Force.extend Fin.succ Γ D := Atoms.Mem.bind
  have j : Force.extend Fin.succ Γ E :=
    Force.comp i (addContext D (named (w.map Fin.succ) 0))
  have t := carry i na
  rw [Line.rename_number] at t
  have y := r.live i a.succ 0 t (get List.mem_cons_self)
  have h := k j 0 ⟨pad (Order.extra _ t) (by decide),get List.mem_cons_self,
    get (.tail _ List.mem_cons_self)⟩
  have out : Pf D (rename Fin.succ P) (d+3) := by
    apply (y.cut h).enlarge _ (by omega)
    simp only [price,K,depth,named,depth_rename]
    omega
  have m := r.total (sameContext Γ) a na
  apply pad (m.exE (q:=P) out ?_ ?_) (by omega)
  · have := checkDepth 0 a.succ
    rw [price,depth_ex]; unfold K; omega
  · unfold price K; omega

theorem withPrior (r : CheckRules Γ w) (s : depth R ≤ 200)
    (ni : Pf Γ (number i) 512) (old : Pf Γ (value R a i) (2^250))
    (size : depth P ≤ 1000) (l : 2^250 ≤ d)
    (k : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v j u, Pf Δ (rel R (f a) (f i) v) 24 →
        Point Δ (w.map f) (f i) j → Point Δ (w.map f) v u → Pf Δ (rename f P) d) :
    Pf Γ P (d+150) := by
  let B := andF (number 0) (rel R a.succ i.succ 0)
  let D := B :: Γ.map (rename Fin.succ)
  have h : Force.extend Fin.succ Γ D := Atoms.Mem.bind
  have giv : Pf D B 0 := get List.mem_cons_self
  have b := valueSize s a i
  change depth (ex B) ≤ 220 at b
  rw [depth_ex] at b
  have cap : price B ≤ K := by unfold price K; omega
  have nv : Pf D (number 0) 512 := pad (giv.left cap) (by decide)
  have g : Pf D (rel R a.succ i.succ 0) 24 := giv.right cap
  have n₀ := carry h ni
  rw [Line.rename_number] at n₀
  change Pf Γ (ex B) (2^250) at old
  have out : Pf D (rename Fin.succ P) (d+102) := by
    apply withPoint (d:=d+51) (r.map h) n₀ ((depth_rename ..).le.trans size) (by unfold J; omega)
    intro m Δ f e j ij
    have t := carry e nv
    rw [Line.rename_number] at t
    rw [Line.rename_comp]
    apply withPoint (d:=d) ((r.map h).map e) t ((depth_rename ..).le.trans size) (by unfold J; omega)
    intro q Θ ρ z u vu
    have link := Force.comp e z
    have graph := mapRel link g
    have ij' := ij.map z
    rw [Line.rename_comp]
    have result := k (Force.comp h link) (ρ (f 0)) (ρ j) u graph ij' vu
    exact result
  apply pad (old.exE (q:=P) out ?_ ?_) (by omega)
  · rw [price,depth_ex]; unfold K; omega
  · unfold price K; omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end

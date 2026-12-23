import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardRun

/-! # Zero and successor obligations for transfer by ground induction -/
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

open Decide.Numericity (Decompose part partDepth)

structure Cases (Γ : List (HF.Formula n)) (w : Site n) (R : HF.Formula 3) (d : Nat) : Prop where
  zero : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p a x b y c z}, Pf Δ (Force.valid (w.map f) p) T →
      Args Δ (w.map f) (three a b c) (three x y z) → Pf Δ (rel R a b c) T →
      Pf Δ (empty b) 0 → Pf Δ (tr (w.map f) p (three x y z) R) d
  next : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p a x b y c z i}, Pf Δ (Force.valid (w.map f) p) T →
      Pf Δ (earlier R (w.map f) p a x b) 0 →
      Args Δ (w.map f) (three a b c) (three x y z) → Pf Δ (rel R a b c) T →
      Pf Δ (.mem i b) 512 → Pf Δ (number i) 512 → Pf Δ (VonNeumannArithmetic.successor i b) 512 →
      Pf Δ (tr (w.map f) p (three x y z) R) d

theorem mapArgs (h : Force.extend f Γ Δ) (u : Args Γ w (three a b c) (three x y z)) :
    Args Δ (w.map f) (three (f a) (f b) (f c)) (three (f x) (f y) (f z)) := by
  have t := u.map h
  rw [SetArithmetic.three_map,SetArithmetic.three_map] at t
  exact t

theorem mapRel (h : Force.extend f Γ Δ) (u : Pf Γ (rel R a b c) d) :
    Pf Δ (rel R (f a) (f b) (f c)) d := by
  have t := carry h u
  rw [renRel] at t
  exact t

theorem mapEarlier (h : Force.extend f Γ Δ) (u : Pf Γ (earlier R w p a x b) d) :
    Pf Δ (earlier R (w.map f) (f p) (f a) (f x) (f b)) d := by
  have t := carry h u
  rw [renEarlier] at t
  exact t

theorem Cases.step (c : Cases Γ w R d) (s : depth R ≤ 200) (k : Decompose Γ) :
    Step Γ w R (max d (2^248)+72) := by
  intro m Δ f i p a x b y t z vp old nb u g
  let A := tr (w.map f) p (three x y z) R
  let D := N A :: Δ
  let E := empty b :: D
  have v : depth A ≤ 1000 := trDepth s _ _ _
  have L := addContext Δ (N A)
  have M : Force.extend id Δ E := Force.comp L (addContext D (empty b))
  have z₀ : Pf E A d :=
    c.zero (Force.comp i M) (carryValid M vp) (mapArgs M u) (mapRel M g) (get List.mem_cons_self)
  have no : Pf D (N A) 0 := get List.mem_cons_self
  have n₀ : Pf D (N (empty b)) (d+3) := by
    apply (ap (Order.extra (empty b) no) z₀).impI.enlarge (of_decide_eq_true rfl) (by omega)
  have q := ap (Order.extra (N A) (k i b nb)) n₀
  let F := part 0 b.succ :: D.map (rename Fin.succ)
  have j : Force.extend Fin.succ Δ F := Force.comp L (Atoms.Mem.bind (Γ:=D))
  have B : Pf F (part 0 b.succ) 0 := get List.mem_cons_self
  have h := partDepth 0 b.succ
  have l := room (h.trans (by decide))
  have H := B.right l
  have j₀ : price (andF (number 0) (VonNeumannArithmetic.successor 0 b.succ)) ≤ K := by
    rw [part,depth_and] at h
    exact room (by omega)
  have vp' := carryValid j vp
  have old' := mapEarlier j old
  have u' := mapArgs j u
  have g' := mapRel j g
  have out := c.next (Force.comp i j) (p:=p.succ) (a:=a.succ) (x:=x.succ)
    (b:=b.succ) (y:=y.succ) (c:=t.succ) (z:=z.succ) (i:=0)
    vp' old' u' g' (pad (B.left l) (by decide))
    (pad (H.left j₀) (by decide)) (pad (H.right j₀) (by decide))
  have use : Pf F (rename Fin.succ A) d := by
    rw [show A = tr (w.map f) p (three x y z) R from rfl,tr,
      Line.Ground.renameTranslate,SetArithmetic.three_map]
    unfold tr at out
    exact out
  have yes := q.exE (q:=A) use (by rw [price,depth_ex]; unfold K; omega)
    (by unfold price K; omega)
  apply (ap no yes).impI.classical.enlarge _ (by omega)
  simp only [price,depth,K]
  omega

theorem Cases.forward {σ τ : Fin 3 → Fin n}
    (c : Cases Γ w R d) (s : depth R ≤ 200) (k : Decompose Γ)
    (law : Order.closed n (ax R) ∈ Γ) (v : Pf Γ (Force.valid w p) T)
    (g : Args Γ w σ τ) (u : Pf Γ (rename σ R) T) :
    Pf Γ (tr w p τ R) (max d (2^248)+120) :=
  pad (Forward.forward s (c.step s k) law v g u) (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end

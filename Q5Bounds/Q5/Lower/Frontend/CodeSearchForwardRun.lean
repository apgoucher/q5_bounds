import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardBase

/-! # Closing the ground induction for an operation on live checks -/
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

open Line.Ground (beforeF inductionF progressiveF depth_induction)
open Foundation (close reopenAt)
open private up from Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardBase

private theorem peel {P Q : HF.Formula n} (h : depth (P.imp Q) ≤ 10000) :
    depth Q ≤ 10000 := by rw [depth] at h; omega

def Step (Γ : List (HF.Formula n)) (w : Site n) (R : HF.Formula 3) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {p a x b y c z}, Pf Δ (Force.valid (w.map f) p) T →
      Pf Δ (earlier R (w.map f) p a x b) 0 → Pf Δ (number b) 512 →
      Args Δ (w.map f) (three a b c) (three x y z) → Pf Δ (rel R a b c) T →
      Pf Δ (tr (w.map f) p (three x y z) R) d

theorem progress (s : depth R ≤ 200) (r : Step Γ w R d)
    (v : Pf Γ (Force.valid w p) T) (na : Pf Γ (number a) T)
    (lx : Pf Γ (named w x) T) (cx : Pf Γ (checkAt x a) T) :
    Pf Γ (stage R w p a x) (d+32) := by
  let w' := w.map Fin.succ
  let W := w'.map up
  let P := up p.succ
  let A := up a.succ
  let X := up x.succ
  let E := earlier R w' p.succ a.succ x.succ 0
  let D := E :: Γ.map (rename Fin.succ)
  let U := D.map (rename Fin.succ)
  let V := U.map (rename Fin.succ)
  let Θ := rel R A 3 1 :: checkAt 0 1 :: named W 0 :: number 1 :: checkAt 2 3 ::
    named W 2 :: number 3 :: V.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := Atoms.Mem.bind
  have j : Force.extend Fin.succ D U := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ U V := fun _ h => List.mem_map_of_mem h
  have l : Force.extend Fin.succ V Θ := fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))))))
  have h : Force.extend up D Θ := Force.comp j (Force.comp k l)
  have e := Force.comp i h
  have old := carry h (get (u:=E) (d:=0) (Γ:=D) List.mem_cons_self)
  rw [show E = earlier R w' p.succ a.succ x.succ 0 from rfl,renEarlier] at old
  have old' : Pf Θ (earlier R W P A X 3) 0 := old
  have n₀ := carry e na
  rw [Line.rename_number] at n₀
  have c₀ := carry e cx
  rw [renCheck] at c₀
  have b : Pf Θ (number 3) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  have g : Args Θ W (three A 3 1) (three X 2 0) := by
    constructor
    · exact Fin.cases n₀ (Fin.cases (pad b (by decide)) (Fin.cases
        (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) fun i => i.elim0))
    · exact Fin.cases (carry e lx) (Fin.cases
        (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
        (Fin.cases (get (.tail _ (.tail _ List.mem_cons_self))) fun i => i.elim0))
    · exact Fin.cases c₀ (Fin.cases (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
        (Fin.cases (get (.tail _ List.mem_cons_self)) fun i => i.elim0))
  have u : Pf Θ (tr W P (three X 2 0) R) d := r e (carryValid e v) old' b g (get List.mem_cons_self)
  have t : Pf (V.map (rename Fin.succ)) (test R W P A X 3 2 1 0) (d+14) := by
    apply u.impI.impI.impI.impI.impI.impI.impI.enlarge _ le_rfl
    have g : depth (test R W P A X 3 2 1 0) ≤ 10000 :=
      (testDepth s W P A X 3 2 1 0).trans (by decide)
    have g₁ := peel g
    have g₂ := peel g₁
    have g₃ := peel g₂
    have g₄ := peel g₃
    have g₅ := peel g₄
    have g₆ := peel g₅
    exact max_le (max_le (max_le (max_le (max_le (max_le (max_le le_rfl
      (room g₆)) (room g₅)) (room g₄)) (room g₃)) (room g₂)) (room g₁)) (room g)
  have b : Pf D (claim R w' p.succ a.succ x.succ 0) (d+26) := by
    apply t.allI.allI.allI.enlarge _ le_rfl
    have u := testDepth s W P A X 3 2 1 0
    simp only [price,K,depth]
    omega
  apply b.impI.allI.enlarge _ le_rfl
  have u := claimDepth s w' p.succ a.succ x.succ 0
  have z := claimDepth s (w'.map Fin.succ) p.succ.succ a.succ.succ x.succ.succ 0
  simp only [price,E,earlier,K,depth]
  omega

def predicate (R : HF.Formula 3) : HF.Formula 7 :=
  claim R ⟨1,2,3⟩ 4 5 6 0

def ax (R : HF.Formula 3) : HF.Formula 0 := close (inductionF (predicate R))

theorem predDepth (s : depth R ≤ 200) : depth (predicate R) ≤ 1013 := claimDepth s ..

theorem insert {Ω : List (HF.Formula 1)} (s : depth R ≤ 200) (b : Background Ω) :
    Background (closedAtInput (ax R) :: Ω) :=
  b.consClosed (Foundation.ordinary (predicate R) (by decide)
    ((predDepth s).trans (by decide))) le_rfl le_rfl

theorem run (s : depth R ≤ 200) (r : Step Γ w R d) (law : Order.closed n (ax R) ∈ Γ)
    (v : Pf Γ (Force.valid w p) T) (na : Pf Γ (number a) T)
    (lx : Pf Γ (named w x) T) (cx : Pf Γ (checkAt x a) T) :
    Pf Γ (allChecks R w p a x) (d+33) := by
  let f : Fin 6 → Fin n := Fin.cases w.carrier (Fin.cases w.order
    (Fin.cases w.names (three p a x)))
  have h := reopenAt (p:=inductionF (predicate R)) f
    (by rw [depth_induction]; have := predDepth s; omega) law
  simp only [inductionF,progressiveF,beforeF,predicate,rename,renClaim] at h
  have k : Pf Γ ((stage R w p a x).imp (allChecks R w p a x)) 12 := h
  exact ap k (progress s r v na lx cx)

theorem forward {σ τ : Fin 3 → Fin n}
    (s : depth R ≤ 200) (r : Step Γ w R d) (law : Order.closed n (ax R) ∈ Γ)
    (v : Pf Γ (Force.valid w p) T) (g : Args Γ w σ τ) (u : Pf Γ (rename σ R) T) :
    Pf Γ (tr w p τ R) (max d T+48) := by
  have a := run s r law v (g.num 0) (g.live 0) (g.check 0)
  have t := claimDepth s (w.map Fin.succ) p.succ (σ 0).succ (τ 0).succ 0
  have q := (a.allE (σ 1)).enlarge (max_le le_rfl (room (by rw [depth]; omega))) le_rfl
  rw [renClaim] at q
  have h : Pf Γ (claim R w p (σ 0) (τ 0) (σ 1)) (d+35) := q
  have slots (f : Fin 3 → Fin n) : three (f 0) (f 1) (f 2) = f :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0)))
  have k : Args Γ w (three (σ 0) (σ 1) (σ 2)) (three (τ 0) (τ 1) (τ 2)) := by
    rwa [slots,slots]
  have e : Pf Γ (rel R (σ 0) (σ 1) (σ 2)) T := by rwa [rel,slots]
  have z := useClaim s h k e
  rw [slots] at z
  exact pad z (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end

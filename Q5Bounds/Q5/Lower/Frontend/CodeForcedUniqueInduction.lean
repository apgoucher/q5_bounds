import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueIndex

/-! # Ground induction on the checked index of an iteration

Keep the condition, endpoint, and both graph names fixed throughout
the induction. Only the index needs a check. At each successor use the
live check of a predecessor supplied by the numerical case split.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open Force Decide
open Decide.Numericity (Cases)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
attribute [local irreducible] Force.tr checkAt

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b x y : Fin n} {σ : Fin 3 → Fin n}
open Line.Ground (beforeF inductionF progressiveF depth_induction)
open Foundation (close reopenAt)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def atCheck (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a x : Fin n) :=
  (checkAt x a).imp ((named w x).imp (target w p σ x))

def claim (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a : Fin n) :=
  (number a).imp (.all (atCheck (w.map Fin.succ) p.succ (Fin.succ ∘ σ) a.succ 0))

def earlier (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (claim (w.map Fin.succ) p.succ (Fin.succ ∘ σ) 0))

def stage (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) : HF.Formula n :=
  .all (.imp (earlier (w.map Fin.succ) p.succ (Fin.succ ∘ σ) 0)
    (claim (w.map Fin.succ) p.succ (Fin.succ ∘ σ) 0))

def allChecks (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) : HF.Formula n :=
  .all (claim (w.map Fin.succ) p.succ (Fin.succ ∘ σ) 0)

theorem renAt (f : Fin n → Fin m) (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a x : Fin n) :
    rename f (atCheck w p σ a x) = atCheck (w.map f) (f p) (f ∘ σ) (f a) (f x) := by
  rw [atCheck,rename,renCheck,rename,renTarget]
  rfl

theorem renClaim (f : Fin n → Fin m) (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a : Fin n) :
    rename f (claim w p σ a) = claim (w.map f) (f p) (f ∘ σ) (f a) := by
  rw [claim,rename,Line.rename_number,rename,renAt]
  rfl

theorem renEarlier (f : Fin n → Fin m) (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a : Fin n) :
    rename f (earlier w p σ a) = earlier (w.map f) (f p) (f ∘ σ) (f a) := by
  rw [earlier,rename,rename,renClaim]
  rfl

theorem atDepth (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a x : Fin n) :
    depth (atCheck w p σ a x) ≤ 432 := by
  have h := targetDepth w p σ x
  have c := checkDepth x a
  simp only [atCheck,named,depth]
  omega

theorem claimDepth (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (a : Fin n) :
    depth (claim w p σ a) ≤ 1001 := by
  have h := atDepth (w.map Fin.succ) p.succ (Fin.succ ∘ σ) a.succ 0
  have c : depth (number a) ≤ 1000 := of_decide_eq_true rfl
  simp only [claim,depth]
  omega

theorem useClaim {e : Nat} (u : Pf Γ (claim w p σ a) d)
    (na : Pf Γ (number a) e) (ck : Pf Γ (checkAt x a) e) (lx : Pf Γ (named w x) e) :
    Pf Γ (target w p σ x) (max d e + 5) := by
  have h := atDepth (w.map Fin.succ) p.succ (Fin.succ ∘ σ) a.succ 0
  have z := ((ap u na).allE x).enlarge
    (max_le le_rfl (Numericity.room (by rw [depth]; omega))) le_rfl
  rw [renAt] at z
  exact pad (ap (ap z ck) lx) (by omega)

theorem useEarlier (h : Pf Γ (earlier w p σ a) 512)
    (m : Pf Γ (.mem b a) 512) (nb : Pf Γ (number b) 512)
    (ck : Pf Γ (checkAt y b) 512) (ly : Pf Γ (named w y) 512) :
    Pf Γ (target w p σ y) 1024 := by
  have z := claimDepth (w.map Fin.succ) p.succ (Fin.succ ∘ σ) 0
  have t := (h.allE b).enlarge
    (max_le le_rfl (Numericity.room (by simp only [depth]; omega))) le_rfl
  rw [rename,renClaim] at t
  exact pad (useClaim (ap t m) nb ck ly) (by decide)

theorem advanceCheck (r : Rules Γ w p σ) (h : Pf Γ (earlier w p σ a) 512)
    (na : Pf Γ (number a) 512) (ck : Pf Γ (checkAt x a) 512)
    (lx : Pf Γ (named w x) 512) : Pf Γ (target w p σ x) (2^250) := by
  apply r.cases (sameContext Γ) a x na ck _ ((targetDepth ..).trans (by decide))
  · intro m Δ f i z
    rw [renTarget]
    exact start (r.map i) (carry i lx) z
  · intro m Δ f i b y mem nb read live step
    have prev := carry i h
    rw [renEarlier] at prev
    rw [renTarget]
    exact next (r.map i) live (carry i lx) step (useEarlier prev mem nb read live)

theorem progress (r : Rules Γ w p σ) : Pf Γ (stage w p σ) (2^250+16) := by
  let w' := w.map Fin.succ
  let w'' := w'.map Fin.succ
  let σ' := Fin.succ ∘ σ
  let σ'' := Fin.succ ∘ σ'
  let E := earlier w' p.succ σ' 0
  let D := number 0 :: E :: Γ.map (rename Fin.succ)
  let R := named w'' 0 :: checkAt 0 1 :: D.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ D := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have j : Force.extend Fin.succ D R := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have eh : Pf D (earlier w' p.succ σ' 0) 512 := get (.tail _ List.mem_cons_self)
  have nh : Pf D (number 0) 512 := get List.mem_cons_self
  have a := carry j eh
  have b := carry j nh
  rw [renEarlier] at a
  rw [Line.rename_number] at b
  have ck : Pf R (checkAt 0 1) 512 := get (.tail _ List.mem_cons_self)
  have nm : Pf R (named w'' 0) 512 := get List.mem_cons_self
  have out := advanceCheck (r.map (Force.comp i j)) a b ck nm
  change Pf R (target w'' p.succ.succ σ'' 0) (2^250) at out
  have at0 : Pf (D.map (rename Fin.succ)) (atCheck w'' p.succ.succ σ'' 1 0) (2^250+4) := by
    apply out.impI.impI.enlarge _ le_rfl
    have h := checkDepth (0 : Fin (n+2)) 1
    have t := targetDepth w'' p.succ.succ σ'' 0
    simp only [price,named,depth,K]
    omega
  have u : Pf (E :: Γ.map (rename Fin.succ)) (claim w' p.succ σ' 0) (2^250+10) := by
    apply at0.allI.impI.enlarge _ le_rfl
    have s := atDepth w'' p.succ.succ σ'' 1 0
    have t : depth (number (0 : Fin (n+1))) ≤ 1000 := of_decide_eq_true rfl
    simp only [price,depth,K]
    omega
  apply u.impI.allI.enlarge _ le_rfl
  have h := claimDepth w' p.succ σ' 0
  have t := claimDepth w'' p.succ.succ σ'' 0
  simp only [price,depth,K,E,earlier,w'',σ''] at h t ⊢
  omega

def predicate : HF.Formula 8 := claim ⟨1,2,3⟩ 4 (fun i => i.succ.succ.succ.succ.succ) 0

def ax : HF.Formula 0 := close (inductionF predicate)

def augment (Ω : List (HF.Formula 1)) := closedAtInput ax :: Ω

theorem predDepth : depth predicate ≤ 1001 := claimDepth ..

theorem insert {Ω : List (HF.Formula 1)} (h : Background Ω) : Background (augment Ω) :=
  h.consClosed (Foundation.ordinary predicate (by decide)
    (predDepth.trans (by decide))) le_rfl le_rfl

theorem run (r : Rules Γ w p σ) (law : Order.closed n ax ∈ Γ) :
    Pf Γ (allChecks w p σ) (2^250+17) := by
  let f : Fin 7 → Fin n := Fin.cases w.carrier
    (Fin.cases w.order (Fin.cases w.names (Fin.cases p σ)))
  have h := reopenAt (p:=inductionF predicate) f
    (by rw [depth_induction]; have := predDepth; omega) law
  simp only [inductionF,progressiveF,beforeF,predicate,rename,renClaim] at h
  have k : Pf Γ ((stage w p σ).imp (allChecks w p σ)) 14 := h
  exact ap k (progress r)

theorem atIndex (r : Rules Γ w p σ) (law : Order.closed n ax ∈ Γ)
    (na : Pf Γ (number a) T) (ck : Pf Γ (checkAt x a) T) (lx : Pf Γ (named w x) T) :
    Pf Γ (target w p σ x) (2^250+24) := by
  have z := claimDepth (w.map Fin.succ) p.succ (Fin.succ ∘ σ) 0
  have t := ((run r law).allE a).enlarge
    (max_le le_rfl (Numericity.room (by rw [depth]; omega))) le_rfl
  rw [renClaim] at t
  exact useClaim t na ck lx

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
end

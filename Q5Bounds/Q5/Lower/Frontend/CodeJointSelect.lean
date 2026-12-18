import Q5Bounds.Q5.Lower.Frontend.CodeSearchJoint

/-! # From an active-child filter to forced separation

The two implications of the membership test share a dense refinement.
Only at the refinement do we know which actual child represents the
queried name. Equality transports the full predicate, including binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open Atoms.EqLogic (memAt eqAt carryActive carryEq active)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q x y z h : Fin n} {f : Fin n → Fin m}

/- Moving the predicate through a refinement costs at most nine steps
per connective. Stability costs at most eighty. The same bounds also
apply to the local denials used in descent by symmetry. -/
section
variable {r e : Nat} {σ : Fin r → Fin n} {P u : HF.Formula r}

theorem stableAt (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) 512)
    (s : depth P ≤ 10000) (a : Pf Γ (tr w p σ (N (N P))) d) :
    Pf Γ (tr w p σ P) (max d T + 801000) := by
  have h : depth (N (N P)) ≤ B+4 := by simp only [depth,B]; omega
  have i : depth P ≤ B := s.trans (by decide)
  apply pad (feed (σ:=σ) L (pad v (by decide)) h (i.trans (by omega)) a
    (fun laws live test => Force.stable laws live i test)) (by omega)

theorem conflictAt (sm : depth u ≤ 10000) (v : Pf Γ (Force.valid w q) 512)
    (l : Pf Γ (edge w q p) d) (no : Pf Γ (tr w p σ (N u)) 512)
    (h : Pf Γ (tr w q σ u) e) :
    Pf Γ .bot (max (max d e) 512+5) := by
  have cap : depth (N u) ≤ B+4 := by simp only [depth]; unfold B; omega
  have step := Force.mp (a:=u) (b:=.bot) (e:=max (max d e) 512) cap no
    (pad v (by omega)) (pad l (by omega)) (pad h (by omega))
  exact pad step (by omega)

end

attribute [local irreducible] Force.tr
variable {σ : Fin 4 → Fin n} {P : HF.Formula 5}

def At (w : Site n) (p x : Fin n) (σ : Fin 4 → Fin n) (P : HF.Formula 5) :=
  tr w p (Fin.cases x σ) P

structure Filtered (Γ : List (HF.Formula n)) (w : Site n) (y h : Fin n)
    (σ : Fin 4 → Fin n) (P : HF.Formula 5) : Prop where
  extract : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ r t, Pf Δ (Force.valid (w.map f) r) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) r t (f h)) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) r t (f y)) (12*T) ∧
    Pf Δ (At (w.map f) r t (f ∘ σ) P) (12*T)
  accept : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ r t, Pf Δ (Force.valid (w.map f) r) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) r t (f y)) 512 →
    Pf Δ (At (w.map f) r t (f ∘ σ) P) (36*T) →
    Pf Δ (Atoms.EqLogic.active (w.map f) r t (f h)) (42*T)

theorem Filtered.map (a : Filtered Γ w y h σ P) (i : Force.extend f Γ Δ) :
    Filtered Δ (w.map f) (f y) (f h) (f ∘ σ) P :=
  ⟨fun j => a.extract (comp i j), fun j => a.accept (comp i j)⟩

abbrev Live (Γ : List (HF.Formula n)) (w : Site n) (σ : Fin 4 → Fin n) :=
  ∀ i, Pf Γ (named w (σ i)) 512

theorem liveMap (l : Live Γ w σ) (i : Force.extend f Γ Δ) :
    Live Δ (w.map f) (f ∘ σ) := fun t => Foundation.carryName i (l t)

theorem substitute (A : Foundation.Data Γ w) (s : depth P ≤ 9000)
    (v : Pf Γ (Force.valid w p) 512) (l : Live Γ w σ)
    (nx : Pf Γ (named w x) (T+64)) (ny : Pf Γ (named w y) (T+64))
    (e : Pf Γ (eqAt w p x y) T) (u : Pf Γ (At w p x σ P) (12*T)) :
    Pf Γ (At w p y σ P) (34*T) := by
  have v' := pad v (show 512 ≤ T+64 by decide)
  have E : Congruence Γ w := A.congruence
  have l₀ : ∀ i, Pf Γ (named w (Fin.cases x σ i)) (T+64) :=
    Fin.cases nx (fun i => pad (l i) (by decide))
  have l₁ : ∀ i, Pf Γ (named w (Fin.cases y σ i)) (T+64) :=
    Fin.cases ny (fun i => pad (l i) (by decide))
  have e' : ∀ i, Pf Γ (eqAt w p (Fin.cases x σ i) (Fin.cases y σ i)) (2^248) :=
    Fin.cases (pad e (by decide)) (fun i => Congruence.refl E v' (pad (l i) (by decide)))
  have a := Congruence.relate E v' l₀ l₁ e'
  have b := a.transfer A.order E le_rfl v' (s.trans (by decide))
  exact pad (ap b u) (by unfold T; omega)

theorem carryAt (i : Force.extend f Γ Δ) (a : Pf Γ (At w p x σ P) d) :
    Pf Δ (At (w.map f) (f p) (f x) (f ∘ σ) P) d := by
  have b := carryTr i a
  rw [show f ∘ Fin.cases x σ = Fin.cases (f x) (f ∘ σ) from
    funext (Fin.cases rfl fun _ => rfl)] at b
  exact b

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
end

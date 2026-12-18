import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueSeed

/-! # Advancing a forced comparison at a checked index

Fix the endpoint Y and both graphs, without assuming any of them is a
check name. Apply the two forced clauses at the current condition. An
empty check gives the base case. Two consecutive checks give the step.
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
open private Decide.succAt from Q5Bounds.Q5.Lower.Frontend.CodeNumericCheck
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

def test : HF.Formula 4 := Iteration.test 1 2 3 0
def base : HF.Formula 3 := .all (.imp (empty 0) test)
def now : Fin 4 → Fin 5 := Fin.cases 0 (fun i => i.succ.succ)
def advance : HF.Formula 3 :=
  .all (.all (.imp (successor 1 0) (.imp (rename Fin.succ test) (rename now test))))

theorem baseEq : base = Iteration.first 0 1 2 := rfl
theorem advanceEq : advance = Iteration.advance 0 1 2 := rfl

theorem depthTest : depth test = 29 := Iteration.testDepth ..
theorem depthBase : depth base ≤ 64 := by simp only [base,depth,depthTest]; decide
theorem depthAdvance : depth advance ≤ 64 := by
  simp only [advance,depth,depth_rename,depthTest]
  decide

def target (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (x : Fin n) :=
  tr w p (Fin.cases x σ) test

theorem targetDepth (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) (x : Fin n) :
    depth (target w p σ x) ≤ 202 := by
  have t : depth (target w p σ x) ≤ 86 + 4 * depth test := by
    unfold target tr
    exact Line.Ground.depth_bound ..
  rw [depthTest] at t
  exact t

theorem renTarget (f : Fin n → Fin m) (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n)
    (x : Fin n) :
    rename f (target w p σ x) = target (w.map f) (f p) (f ∘ σ) (f x) := by
  rw [target,tr,Line.Ground.renameTranslate,target,tr,
    show f ∘ Fin.cases x σ = Fin.cases (f x) (f ∘ σ) from funext (Fin.cases rfl fun _ => rfl)]
  rfl

structure Rules (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) (σ : Fin 3 → Fin n) : Prop where
  data : Foundation.Data Γ w
  cases : Cases Γ w
  valid : Pf Γ (Force.valid w p) 512
  first : Pf Γ (tr w p σ base) 512
  step : Pf Γ (tr w p σ advance) 512

theorem Rules.map (r : Rules Γ w p σ) (i : Force.extend f Γ Δ) :
    Rules Δ (w.map f) (f p) (f ∘ σ) :=
  ⟨r.data.map i,Numericity.Cases.map r.cases i,carryValid i r.valid,
    carryTr i r.first,carryTr i r.step⟩

theorem start (r : Rules Γ w p σ) (live : Pf Γ (named w x) 512) (z : EmptyAt Γ w x) :
    Pf Γ (target w p σ x) (2^249) := by
  have emp : Pf Γ (tr w p (Fin.cases x σ) (empty 0)) (Decide.H+200) := by
    change Pf Γ (tr w p (Fin.cases x σ) (rename (fun _ : Fin 3 => 0) (empty 0))) _
    rw [Force.trRename]
    exact forceEmpty (fun _ => x) r.data p z
  have law := Force.allE (u:=.imp (empty 0) test) (depthBase.trans (by decide)) r.first live
  have link := Force.self r.data.order (pad r.valid (by decide))
  have sm : depth (.imp (empty (0 : Fin 4)) test) ≤ B+4 := by
    have h := depthBase
    rw [base,depth] at h
    unfold B; omega
  exact pad (Force.mp sm law (pad r.valid (by decide)) (pad link (by decide)) emp) (by decide)

theorem next (r : Rules Γ w p σ) (lx : Pf Γ (named w x) 512)
    (ly : Pf Γ (named w y) 512) (u : Extension Γ w x y)
    (old : Pf Γ (target w p σ x) 1024) : Pf Γ (target w p σ y) (2^249) := by
  let ρ : Fin 5 → Fin n := Fin.cases y (Fin.cases x σ)
  let Q := (rename Fin.succ test).imp (rename now test)
  let R := (successor 1 0).imp Q
  have sm : depth (.all (.all R)) ≤ 64 := depthAdvance
  have l := Force.allE (u:=.all R) (sm.trans (by decide)) r.step lx
  have s₁ : depth (.all R) ≤ B+4 := by rw [depth] at sm; unfold B; omega
  have s₂ : depth R ≤ B+4 := by rw [depth,depth] at sm; unfold B; omega
  have s₃ : depth Q ≤ B+4 := by
    simp only [R,depth] at sm
    unfold B; omega
  have t := Force.allE (u:=R) s₁ l ly
  have succ : Pf Γ (tr w p ρ (successor 1 0)) Fh := by
    let slots : Fin 4 → Fin 5 := Fin.cases 0 (fun _ => 1)
    change Pf Γ (tr w p ρ (rename slots (successor 1 0))) _
    rw [Force.trRename]
    exact Decide.succAt (ρ ∘ slots) r.data r.valid u
  have link := Force.self r.data.order (pad r.valid (by decide))
  have k := Force.mp (a:=successor 1 0) (b:=Q) s₂ t
    (pad r.valid (by decide)) (pad link (by decide)) succ
  have a : Pf Γ (tr w p ρ (rename Fin.succ test)) Fh := by
    rw [Force.trRename]
    exact pad old (by decide)
  have b := Force.mp (a:=rename Fin.succ test) (b:=rename now test) s₃ k
    (pad r.valid (by decide)) (pad link (by decide)) a
  rw [Force.trRename,show ρ ∘ now = Fin.cases y σ from funext (Fin.cases rfl fun _ => rfl)] at b
  exact pad b (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Indices
end

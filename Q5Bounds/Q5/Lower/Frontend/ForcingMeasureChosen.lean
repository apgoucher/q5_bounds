import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSelection

/-! # Two ground selections in the seven-name rank argument

The list below omits the domain and measure equations. Each equation
comes from a single selection made in the ground proof. Its support is
the live bounding level and a proof that the level covers all subsets
of the chosen set at the condition in question.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (Pf T Site tr Bundle checkAt)
open Search.Reflection.Operation
open Search.Reflection.Operation.Forward.Joint
open Prepared.Bearing
open Pinned (targetSite)
open SetArithmetic (rename two)
open Superhuge (uncountableCardinal)
open Two (domain)
open CodeInduction
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private smallFilter from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSelection

variable {n m h d : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p L R : Fin n} {ρ : Fin 7 → Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

def remaining : List (HF.Formula 7) :=
  normalTests ++ [test 1 3 4 5 6, uncountableCardinal 1, uncountableCardinal 2] ++ cutInputs ++
  [hit 5 6 4, reflects 4 5 6, enumerates 5 6 2,
    slice .meet 4 5 6 2, slice .complement 4 5 6 2, slice .cone 4 5 6 2]

theorem remainingCount : remaining.length = 16 := by rfl

private theorem divide (v : HF.Formula 7) (j : v ∈ residual) :
    v = domain 4 1 2 ∨ v = defines 3 4 5 6 ∨ v ∈ remaining := by
  simp only [residual,remaining,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at j ⊢
  tauto

/-- Both selections can be reopened after extending the context. -/
structure Selections (Γ : List (HF.Formula n)) (w : Site n) (ρ : Fin 7 → Fin n)
    (L R : Fin n) : Prop where
  left : Pf Γ (Force.named w L) T
  right : Pf Γ (Force.named w R) T
  dom : Pf Γ (Select.frozen w (ρ 4) (domainArgs L ρ) (filterOn domainQ)) 0
  measure : Pf Γ (Select.frozen w (ρ 3) (seedArgs R ρ) (filterOn seedQ)) 0

theorem argsMap (f : Fin n → Fin m) (l a b c : Fin n) :
    f ∘ args l a b c = args (f l) (f a) (f b) (f c) := by
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))

theorem Selections.map {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (z : Selections Γ w ρ L R) (j : Force.extend f Γ Δ) :
    Selections Δ (w.map f) (f ∘ ρ) (f L) (f R) := by
  have a := Force.carry j z.dom
  have b := Force.carry j z.measure
  rw [Select.frozenMap,domainArgs,argsMap] at a
  rw [Select.frozenMap,seedArgs,argsMap] at b
  exact ⟨Force.carry j z.left,Force.carry j z.right,a,b⟩

attribute [local irreducible] Force.tr

theorem rankSelected (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (col : Atoms.Equation.Instances Ω)
    (z : Selections Γ (targetSite α) ρ L R)
    (b : Bundle.Ready Γ (targetSite α) p ρ remaining h)
    (ls : Pf Γ (tr (targetSite α) p (two L (ρ 2)) covers) h)
    (rs : Pf Γ (tr (targetSite α) p (two R (ρ 4)) covers) h)
    (k : Pf Γ (checkAt (ρ 1) (α 6)) h) (l : Pf Γ (checkAt (ρ 2) (α 8)) h)
    (enough : 2*T+4700 ≤ h) :
    Pf Γ (tr (targetSite α) p (fun _ => ρ 0) inRank) (h+2457) := by
  have order : Force.Laws Γ (targetSite α) := (Pinned.siteAt i (setupSite col)).order
  have all : Bundle.Ready Γ (targetSite α) p ρ residual (h+2400) := by
    refine ⟨⟨fun v j => ?_⟩,b.live,b.names⟩
    rcases divide v j with rfl | rfl | e
    · exact domainAt order b.live b.names z.left z.dom ls (by omega)
    · exact measureAt order b.live b.names z.right z.measure rs (by omega)
    exact Force.pad (b.lookup _ e) (by omega)
  exact rankAtHead i col all (Force.pad k (by omega)) (Force.pad l (by omega)) (by omega)

/-- Fill precisely the two slots reserved for M and D in the site tests. -/
def assign (ρ : Fin 7 → Fin n) (M D : Fin n) : Fin 7 → Fin n :=
  Fin.cases (ρ 0) (Fin.cases (ρ 1) (Fin.cases (ρ 2) (Fin.cases M
    (Fin.cases D (two (ρ 5) (ρ 6))))))

structure FilterLaws (Ω : List (HF.Formula 1)) : Prop where
  left : closedAtInput (Filter.law (filterOn domainQ)) ∈ Ω
  right : closedAtInput (Filter.law (filterOn seedQ)) ∈ Ω

private theorem argsLive {l a b c : Fin n}
    (ll : Pf Γ (Force.named w l) 512) (la : Pf Γ (Force.named w a) 512)
    (lb : Pf Γ (Force.named w b) 512) (lc : Pf Γ (Force.named w c) 512) :
    ∀ i, Pf Γ (Force.named w (args l a b c i)) 512 :=
  Fin.cases ll (Fin.cases la (Fin.cases lb (Fin.cases lc (fun _ => ll))))

/-- The first selection becomes a parameter of the second. No condition
is needed until the continuation reopens the two selected names. -/
theorem withSelections (r : Orders Ω) (law : FilterLaws Ω)
    (i : Force.extend α (HeadSite.expanded (theory (full Ω))) Γ)
    (ll : Pf Γ (Force.named (targetSite α) L) 512)
    (lr : Pf Γ (Force.named (targetSite α) R) 512)
    (k : Pf Γ (Force.named (targetSite α) (ρ 1)) 512)
    (l : Pf Γ (Force.named (targetSite α) (ρ 2)) 512)
    (j : Pf Γ (Force.named (targetSite α) (ρ 5)) 512)
    (s : Pf Γ (Force.named (targetSite α) (ρ 6)) 512)
    {u : HF.Formula n} (room : price u + 64 ≤ Force.K)
    (next : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ M D,
      Pf Δ (Force.named (targetSite (f ∘ α)) M) 512 →
      Pf Δ (Force.named (targetSite (f ∘ α)) D) 512 →
      Selections Δ (targetSite (f ∘ α)) (assign (f ∘ ρ) M D) (f L) (f R) →
      Pf Δ (rename f u) d) :
    Pf Γ u (max (55*T+10) d+96) := by
  apply Force.pad (r.withFrozenAtHead (smallFilter domainSmall) law.left i
    (domainArgs L ρ) (argsLive ll l k ll) room (d:=max (55*T+10) d+48) ?_) (by omega)
  intro m Δ f i' D ld a
  have small : price (rename f u) + 64 ≤ Force.K := by
    rwa [price,GraphKit.depth_rename]
  apply r.withFrozenAtHead (smallFilter seedSmall) law.right (Force.comp i i')
    (args (f R) D (f (ρ 5)) (f (ρ 6))) (argsLive (Force.carry i' lr) ld
      (Force.carry i' j) (Force.carry i' s)) small
  intro m' Θ g j' M lm b
  have z := Force.comp i' j'
  have a' := Force.carry j' a
  rw [Select.frozenMap,domainArgs,argsMap,argsMap] at a'
  rw [argsMap] at b
  rw [Line.rename_comp]
  exact next z M (g D) lm (Force.carry j' ld)
    ⟨Force.pad (Force.carry z ll) (by decide), Force.pad (Force.carry z lr) (by decide),a',b⟩

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
end

import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingChecks

/-! # The prior term query in the substitution test

The term comparison never needs stability under an additional binder.
Its own tester therefore proves the depth-zero row without the later
formula comparison. Cut that row into the formula test so that every
new binder can use it directly, including after renaming the stack.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval.RejectPath
open Strong (Pf pad get extra ap)
open GraphKit (depth)
open Recognize (site)
open Alignment (row rowSize Stationary)

def Anchored : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ additional →
    ∀ {k : Nat} {x a b z : Fin n}, Query Γ f k x a b →
    Stationary Γ (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x →
    Pf Γ (number x) 512 → Pf Γ (number a) 512 → Pf Γ (number b) 512 →
    Pf Γ (number z) 0 → Pf Γ (empty z) 0 →
    Pf Γ ((row (k == 1) (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x z a b).imp .bot) 0 →
    (∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s, AddSeed.Pf Δ (number s) 0 →
      Missing Δ (g ∘ f) k (g x) (g a) (g b) s → Pf Δ .bot (transferCost - 2^224)) →
    Pf Γ .bot (transferCost - 2^224 + 61000)

theorem prior (use : Anchored) : Alignment.Countertables additional := by
  intro n Γ f e paid test k x a b z first next nx na nb nz ez denied run
  by_cases insert : (k == 1) = true
  · let R := row false false (f (site 2)) (f (site 4)) (f (site 3)) x z x x
    let N := R.imp .bot
    have i := Force.addContext Γ N
    have j := Force.addContext Γ R
    have bad : Pf (N::Γ) .bot (transferCost - 2^224 + 61000) := by
      refine use (Force.comp e i) (paid.map i) (z:=z) (first.map i) (by intro h; contradiction)
        (extra N nx) (extra N nx) (extra N nx) (extra N nz) (extra N ez)
        (get List.mem_cons_self) ?_
      intro m Δ g u s ns miss
      have w := Force.comp i u
      exact (first.map w).reject (Force.comp e w) (test.map w) ns miss
    have stationary : Stationary (R::Γ) (k == 1) (f (site 2)) (f (site 4)) (f (site 3)) x :=
      fun _ => ⟨z,extra R ez,extra R nx,get List.mem_cons_self⟩
    have close : Pf (R::Γ) .bot (transferCost - 2^224 + 61000) := by
      refine use (Force.comp e j) (paid.map j) (z:=z) (next.map j) stationary
        (extra R nx) (extra R na) (extra R nb) (extra R nz) (extra R ez) (extra R denied) ?_
      intro m Δ g u s ns miss
      exact run (Force.comp j u) s ns miss
    have s : depth R ≤ 197 := rowSize ..
    have neg : Pf Γ N (transferCost - 2^224 + 61002) := by
      apply close.impI.enlarge _ (by decide)
      simp only [Strong.K,price,depth]
      omega
    exact pad (ap (bad.impI.enlarge (by
      simp only [Strong.K,price,N,depth]
      omega) (show _ ≤ transferCost - 2^224 + 61010 by decide)) neg) (by decide)
  · exact pad (use e paid next (fun h => False.elim (insert h))
      nx na nb nz ez denied run) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

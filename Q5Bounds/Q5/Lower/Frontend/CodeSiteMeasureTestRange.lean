import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRankAtHeight

/-! # The range of the restriction at λ

The graph witnessing the order type of the seed s is the restriction
of the trace J to λ. Retain just its bijection law and inclusion in J.
Totality proves enumeration, and surjectivity gives the preimages used
by regression, with the very same seed and graph at every index. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take pad ap move specialize R)
open Measure.Seed
open Superhuge (subset bijective mapOn)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {j l s J x y p : Fin n}
    {ρ : Fin 7 → Fin n}

private theorem liftEntry (sub : Pr Γ (subset j J) 0) (r : Pr Γ (entry j x y) 24) :
    Pr Γ (entry J x y) 109 := by
  let A := andF (VonNeumannArithmetic.ordered x.succ y.succ 0) (.mem 0 j.succ)
  let Δ := A :: Γ.map (rename Fin.succ)
  have t : Pr Δ A 0 := take List.mem_cons_self
  have u : Pr Δ (subset j.succ J.succ) 0 := move (Order.added A Γ) sub
  have inside : Pr Δ (.mem 0 J.succ) 25 :=
    ap (specialize u 0 (of_decide_eq_true rfl)) (t.right (of_decide_eq_true rfl))
  have entry' := (t.left (of_decide_eq_true rfl)).andI inside (of_decide_eq_true rfl)
  exact r.exE (q:=entry J x y) (entry'.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem bound (j l s : Fin n) : depth (bijective j l s) ≤ 1024 := by
  change depth (rename (three j l s) (bijective 0 1 2)) ≤ 1024
  rw [GraphKit.depth_rename]
  decide +kernel

private theorem split {p q : HF.Formula n}
    (a : Pr Γ (andF p q) h) (b : depth (andF p q) ≤ 1024) :
    (Pr Γ p (h+24) ∧ depth p ≤ 1024) ∧ (Pr Γ q (h+24) ∧ depth q ≤ 1024) := by
  have s := Measure.cost b
  rw [GraphKit.depth_and] at b
  exact ⟨⟨a.left s,by omega⟩,⟨a.right s,by omega⟩⟩

private theorem enumerate (b : Pr Γ (bijective j l s) 0) (sub : Pr Γ (subset j J) 0) :
    Pr Γ (enumerates J s l) 199 := by
  let a := HF.Formula.mem 0 l.succ
  let Δ := a :: Γ.map (rename Fin.succ)
  let B := andF (.mem 0 s.succ.succ) (entry j.succ.succ 1 0)
  let Θ := B :: Δ.map (rename Fin.succ)
  have b' := (split b (bound ..)).1
  have c := (split b'.1 b'.2).2
  have total : Pr Γ (.all (.imp (.mem 0 l.succ) (ex B))) 72 := (split c.1 c.2).1.1
  have atArg : Pr Δ (a.imp (ex B)) 74 :=
    (total.fresh.weaken (Θ:=Δ) (fun _ h => .tail _ h)).enlarge (of_decide_eq_true rfl) le_rfl
  have val := ap atArg (take (d:=0) List.mem_cons_self)
  have found : Pr Θ B 0 := take List.mem_cons_self
  have t : Pr Θ (subset j.succ.succ J.succ.succ) 0 :=
    move (Force.comp (Order.added a Γ) (Order.added B Δ)) sub
  have ent := liftEntry (x:=1) (y:=0) t (found.right (of_decide_eq_true rfl))
  have answer := ent.andI (found.left (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have result : Pr Δ (point J.succ s.succ 0) 193 :=
    val.exE (answer.exFresh (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (result.impI.allI (Δ:=Γ)).enlarge (of_decide_eq_true rfl) le_rfl

private theorem cover (b : Pr Γ (bijective j l s) 0) (sub : Pr Γ (subset j J) 0) :
    Pr Γ (covers J s l) 199 := by
  let a := HF.Formula.mem 0 s.succ
  let Δ := a :: Γ.map (rename Fin.succ)
  let B := andF (.mem 0 l.succ.succ) (entry j.succ.succ 0 1)
  let Θ := B :: Δ.map (rename Fin.succ)
  have b' := (split b (bound ..)).2
  have onto : Pr Γ (.all (.imp (.mem 0 s.succ) (ex B))) 48 := (split b'.1 b'.2).1.1
  have atArg : Pr Δ (a.imp (ex B)) 50 :=
    (onto.fresh.weaken (Θ:=Δ) (fun _ h => .tail _ h)).enlarge (of_decide_eq_true rfl) le_rfl
  have val := ap atArg (take (d:=0) List.mem_cons_self)
  have found : Pr Θ B 0 := take List.mem_cons_self
  have t : Pr Θ (subset j.succ.succ J.succ.succ) 0 :=
    move (Force.comp (Order.added a Γ) (Order.added B Δ)) sub
  have ent := liftEntry (x:=0) (y:=1) t (found.right (of_decide_eq_true rfl))
  have answer := (found.left (of_decide_eq_true rfl)).andI ent (of_decide_eq_true rfl)
  have result : Pr Δ (ex (andF (.mem 0 l.succ.succ) (entry J.succ.succ 0 1))) 193 :=
    val.exE (answer.exFresh (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (result.impI.allI (Δ:=Γ)).enlarge (of_decide_eq_true rfl) le_rfl

private def rangeTests : List (HF.Formula 4) := [bijective 0 1 2, subset 0 3]

private theorem size : ∀ v ∈ rangeTests, depth v ≤ 2^220 := by
  simp only [rangeTests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

attribute [local irreducible] Force.tr

/-- The representative j need not be one of the seven final names. -/
theorem range (laws : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (named : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (live : Pf Γ (Force.named w j) T)
    (bij : Pf Γ (tr w p (three j (ρ 2) (ρ 6)) (bijective 0 1 2)) h)
    (sub : Pf Γ (tr w p (two j (ρ 5)) (subset 0 1)) h) (room : 2*T ≤ h) :
    Pf Γ (tr w p ρ (enumerates 5 6 2)) (h+3980) ∧
    Pf Γ (tr w p ρ (covers 5 6 2)) (h+3980) := by
  let σ : Fin 4 → Fin n := Fin.cases j (three (ρ 2) (ρ 6) (ρ 5))
  have env : Bundle.Ready Γ w p σ rangeTests h := by
    refine ⟨⟨fun q mem => ?_⟩,vp,?_⟩
    · rcases List.mem_cons.mp mem with rfl | m
      · rw [show bijective (0 : Fin 4) 1 2 = rename (three 0 1 2) (bijective 0 1 2)
          from rfl,Force.trRename,SetArithmetic.three_map]
        exact bij
      · obtain rfl := List.mem_singleton.mp m
        rw [show subset (0 : Fin 4) 3 = rename (two 0 3) (subset 0 1) from rfl,
          Force.trRename,SetArithmetic.two_map]
        exact sub
    · exact Fin.cases live (Fin.cases (named 2) (Fin.cases (named 6) (fun _ => named 5)))
  have b : Pr rangeTests (bijective 0 1 2) 0 := take List.mem_cons_self
  have u : Pr rangeTests (subset 0 3) 0 := take (.tail _ List.mem_cons_self)
  have e := env.force (enumerate b u) le_rfl size laws room
  have c := env.force (cover b u) le_rfl size laws room
  rw [show enumerates (3 : Fin 4) 2 1 = rename (three 3 2 1) (enumerates 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at e
  rw [show covers (3 : Fin 4) 2 1 = rename (three 3 2 1) (covers 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at c
  rw [show enumerates (5 : Fin 7) 6 2 = rename (three 5 6 2) (enumerates 0 1 2) from rfl,
    show covers (5 : Fin 7) 6 2 = rename (three 5 6 2) (covers 0 1 2) from rfl,
    Force.trRename,Force.trRename,SetArithmetic.three_map]
  exact ⟨e,c⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end


import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedPure

/-! # Selecting the trace image before selecting the measure

Freeze the image in the image of ℓ, and the restriction in the trace.
The same choice of graph and range then works in each later extension.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i z W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

open Measure.Seed.Support.Pick (args argsMap)
open private Measure.Seed.Support.Pick.argsLive
  from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureChosen
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open Force (carryTr)
open Measure (take)
attribute [local irreducible] Force.tr

private def tests : List (HF.Formula 5) :=
  [functional 0,injective 0,preserves 0,total 0 1 2,imageLaw 3 0 1 2,restrictionLaw 4 0 1 3]

private theorem testFacts : Facts tests 0 1 2 3 4 :=
  ⟨take (List.get_mem tests (0 : Fin 6)),take (List.get_mem tests (1 : Fin 6)),
   take (List.get_mem tests (2 : Fin 6)),take (List.get_mem tests (3 : Fin 6)),
   take (List.get_mem tests (4 : Fin 6)),take (List.get_mem tests (5 : Fin 6))⟩

private theorem testSize : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private def inputSlots (J l u s j : Fin n) : Fin 5 → Fin n :=
  Fin.cases J (Fin.cases l (three u s j))

private theorem imageTest
    (vp : Pf Γ (Force.valid w p) T)
    (h : Pf Γ (Select.frozen w s (args u l J u) imageQ) 0) :
    Pf Γ (tr w p (inputSlots J l u s j) (imageLaw 3 0 1 2)) (319*T) := by
  have q := Select.frozenAt (by decide +kernel : depth imageQ ≤ 900) h
    (Force.sameContext Γ) vp
  rw [show imageLaw (3 : Fin 5) 0 1 2 =
    rename (Fin.cases 3 (args 2 1 0 2)) (.all (Select.iffAt imageQ)) from rfl,Force.trRename,
    show inputSlots J l u s j ∘ Fin.cases 3 (args 2 1 0 2) =
      Fin.cases s (args u l J u) from funext
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))]
  exact pad q (by decide)

private theorem restrictionTest
    (vp : Pf Γ (Force.valid w p) T)
    (h : Pf Γ (Select.frozen w j (args J l s J) restrictionQ) 0) :
    Pf Γ (tr w p (inputSlots J l u s j) (restrictionLaw 4 0 1 3)) (319*T) := by
  have q := Select.frozenAt (by decide +kernel : depth restrictionQ ≤ 900) h
    (Force.sameContext Γ) vp
  rw [show restrictionLaw (4 : Fin 5) 0 1 3 =
    rename (Fin.cases 4 (args 0 1 3 0)) (.all (Select.iffAt restrictionQ)) from rfl,Force.trRename,
    show inputSlots J l u s j ∘ Fin.cases 4 (args 0 1 3 0) =
      Fin.cases j (args J l s J) from funext
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))]
  exact pad q (by decide)

private def pointedTests : List (HF.Formula 6) :=
  .mem 0 2 :: .mem 2 3 :: entry 1 0 2 :: tests.map (rename Fin.succ)

private theorem rawPoint : Measure.Pr pointedTests (Two.orderType 4 0) 544 := by
  have i : Force.extend Fin.succ tests pointedTests :=
    fun _ k => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem k)))
  exact (testFacts.map i).pointed (take List.mem_cons_self)
    (take (.tail _ List.mem_cons_self)) (take (.tail _ (.tail _ List.mem_cons_self)))

private theorem smallPoint : ∀ q ∈ pointedTests, depth q ≤ 2^220 := by
  intro q h
  simp only [pointedTests,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  obtain ⟨r,j,rfl⟩ := List.mem_map.mp h
  rw [depth_rename]; exact testSize _ j

private theorem keepPoint
    (laws : Force.Laws Γ (targetSite α))
    (env : Bundle.Ready Γ (targetSite α) (α 13) (inputSlots J l u s j) tests (319*T)) :
    Points Γ α J l u s := by
  intro m Δ f i x nx il lu old
  let σ : Fin 6 → Fin m := Fin.cases x (f ∘ inputSlots J l u s j)
  have b := env.map i
  have r : Bundle.Ready Δ (targetSite (f ∘ α)) (f (α 13)) σ pointedTests (319*T) := by
    refine ⟨⟨fun q h => ?_⟩,b.live,Fin.cases nx b.names⟩
    simp only [pointedTests,List.mem_cons] at h
    rcases h with rfl|rfl|rfl|h
    · rw [show HF.Formula.mem (0 : Fin 6) 2 = rename (two 0 2) (.mem 0 1)
        from rfl,Force.trRename,SetArithmetic.two_map]
      exact il
    · rw [show HF.Formula.mem (2 : Fin 6) 3 = rename (two 2 3) (.mem 0 1)
        from rfl,Force.trRename,SetArithmetic.two_map]
      exact lu
    · rw [show entry (1 : Fin 6) 0 2 = rename (three 1 0 2) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact old
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    rw [Force.trRename]
    exact b.lookup q hq
  have e := r.force rawPoint le_rfl smallPoint (laws.map i) (by decide)
  rw [show Two.orderType (4 : Fin 6) 0 = rename (two 4 0) (Two.orderType 0 1)
    from rfl,Force.trRename,SetArithmetic.two_map] at e
  exact pad e (by decide)

private theorem witnessAt
    (laws : Force.Laws Γ (targetSite α))
    (vp : Pf Γ (Force.valid (targetSite α) (α 13)) T)
    (nj : Pf Γ (named (targetSite α) J) 512) (nl : Pf Γ (named (targetSite α) l) 512)
    (nu : Pf Γ (named (targetSite α) u) 512)
    (ns : Pf Γ (named (targetSite α) s) 512) (nr : Pf Γ (named (targetSite α) j) 512)
    (im : Pf Γ (Select.frozen (targetSite α) s (args u l J u) imageQ) 0)
    (rest : Pf Γ (Select.frozen (targetSite α) j (args J l s J) restrictionQ) 0)
    (fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => J) (functional (0 : Fin 1))) (319*T))
    (inj : Pf Γ (tr (targetSite α) (α 13) (fun _ => J) (injective (0 : Fin 1))) (319*T))
    (ord : Pf Γ (tr (targetSite α) (α 13) (fun _ => J) (preserves (0 : Fin 1))) (319*T))
    (all : Pf Γ (tr (targetSite α) (α 13) (three J l u) (total 0 1 2)) (319*T)) :
    Witness Γ α J l u s j := by
  have env : Bundle.Ready Γ (targetSite α) (α 13) (inputSlots J l u s j) tests (319*T) := by
    refine ⟨⟨fun q mem => ?_⟩,vp,?_⟩
    · simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show functional (0 : Fin 5) =
          rename (fun _ => 0) (functional (0 : Fin 1)) from rfl,Force.trRename]
        exact fn
      · rw [show injective (0 : Fin 5) =
          rename (fun _ => 0) (injective (0 : Fin 1)) from rfl,Force.trRename]
        exact inj
      · rw [show preserves (0 : Fin 5) =
          rename (fun _ => 0) (preserves (0 : Fin 1)) from rfl,Force.trRename]
        exact ord
      · rw [show total (0 : Fin 5) 1 2 = rename (three 0 1 2) (total 0 1 2)
          from rfl,Force.trRename,SetArithmetic.three_map]
        exact all
      · exact imageTest vp im
      · exact restrictionTest vp rest
    · exact Fin.cases (pad nj (by decide)) (Fin.cases (pad nl (by decide))
        (Fin.cases (pad nu (by decide)) (Fin.cases (pad ns (by decide))
          (Fin.cases (pad nr (by decide)) (fun i => i.elim0)))))
  have b := env.force testFacts.bijNew le_rfl testSize laws (by decide)
  have v := env.force testFacts.sub le_rfl testSize laws (by decide)
  have o := env.force testFacts.ordNew le_rfl testSize laws (by decide)
  have c := env.force testFacts.bound le_rfl testSize laws (by decide)
  rw [show bijective (4 : Fin 5) 1 3 = rename (three 4 1 3) (bijective 0 1 2)
    from rfl,Force.trRename,SetArithmetic.three_map] at b
  rw [show subset (4 : Fin 5) 0 = rename (two 4 0) (subset 0 1)
    from rfl,Force.trRename,SetArithmetic.two_map] at v
  rw [show preserves (4 : Fin 5) = rename (fun _ => 4) (preserves (0 : Fin 1))
    from rfl,Force.trRename] at o
  rw [show subset (3 : Fin 5) 2 = rename (two 3 2) (subset 0 1)
    from rfl,Force.trRename,SetArithmetic.two_map] at c
  exact ⟨keepPoint laws env,ns,nr,pad b (by decide),pad v (by decide),pad o (by decide),pad c (by decide)⟩

private theorem filterReceipt {q : HF.Formula 5} (h : q ∈ ps) :
    closedAtInput (Filter.law q) ∈ Joint.augment (baseList (site (Funded.inputs ps))) := by
  have a : q ∈ Funded.predicates ps :=
    List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ h))))
  have b : closedAtInput (Filter.law q) ∈ Funded.inputs ps :=
    Mono.Extra.contains _ _ q a
  exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _
    (Lookup.retained (.tail _ (.tail _ b)))))))

theorem withWitness (paid : ∀ q ∈ filters, q ∈ ps)
    (a : Head ps Γ α W M L H t B k) (J u : Fin n)
    (nj : Pf Γ (named (targetSite α) J) 512) (nu : Pf Γ (named (targetSite α) u) 512)
    (fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => J) (functional (0 : Fin 1))) (319*T))
    (inj : Pf Γ (tr (targetSite α) (α 13) (fun _ => J) (injective (0 : Fin 1))) (319*T))
    (ord : Pf Γ (tr (targetSite α) (α 13) (fun _ => J) (preserves (0 : Fin 1))) (319*T))
    (all : Pf Γ (tr (targetSite α) (α 13) (three J (t 0) u) (total 0 1 2)) (319*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ s j, Witness Δ (f ∘ α) (f J) (f (t 0)) (f u) s j → Pf Δ .bot d) :
    Pf Γ .bot (max (55*T+10) d+96) := by
  have r : Orders (Joint.augment (baseList (site (Funded.inputs ps)))) :=
    seedOrders [] (endowed (Funded.inputs ps))
  have nl := pad a.right.live (show 0 ≤ 512 by decide)
  have im : imageQ ∈ filters := List.mem_cons_self
  have rs : restrictionQ ∈ filters := .tail _ List.mem_cons_self
  refine pad (r.withFrozenAtHead (P:=imageQ) (u:=.bot) (d:=max (55*T+10) d+48)
    (small _ im) (filterReceipt (paid _ im)) a.origin
    (args u (t 0) J u) (Measure.Seed.Support.Pick.argsLive nu nl nj nu) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f e s ns frozen
  refine r.withFrozenAtHead (P:=restrictionQ) (u:=.bot) (d:=d)
    (small _ rs) (filterReceipt (paid _ rs)) (comp a.origin e)
    (args (f J) (f (t 0)) s (f J))
    (Measure.Seed.Support.Pick.argsLive (carry e nj) (carry e nl) ns (carry e nj)) (of_decide_eq_true rfl) ?_
  intro m' Θ g h j nr restricted
  have eh := comp e h
  have origin := comp a.origin eh
  have all' := carryTr eh all
  rw [SetArithmetic.three_map] at all'
  have kept := carry h frozen
  rw [Select.frozenMap,argsMap,argsMap] at kept
  rw [argsMap] at restricted
  exact go eh (g s) j (witnessAt (α:=g ∘ f ∘ α) (Listing.basis origin).order
    (validAt origin) (carry eh nj) (carry eh nl) (carry eh nu) (carry h ns) nr
    kept restricted (carryTr eh fn) (carryTr eh inj) (carryTr eh ord) all')

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
end

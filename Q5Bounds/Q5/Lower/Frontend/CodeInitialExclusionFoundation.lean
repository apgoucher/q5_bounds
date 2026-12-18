import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixed
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstGraph

/-! # Equality on arbitrary names in the larger order

The two inductions for equality use an ordinary five-slot template.
Only its carrier, order and auxiliary coordinate change at the new site.
The graph equations use the same closed inputs at every site.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction.Quot
open CodeInduction
open CodeInduction.ForcedFinish
open GraphKit (ambient depth depth_rename)
open SetArithmetic (rename)
open Force (Pf K pad carry)
open Foundation.AtomicInduction (Predicate reflexiveTest transitiveTest instanceFor
  progressFor moveIH reflexivity transitivity)
open DC.First (graphList graphLaws graphSets schema site fitsSchema)
open Line.Ground (inductionF)
open private RawCollect.innerP RawCollect.middleP RawCollect.outerP
  RawCollect.innerEq RawCollect.middleEq RawCollect.outerEq
  from Q5Bounds.Q5.Lower.Frontend.CodeUnionCollection
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private depthClose from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixed

def foundationTheory : List (HF.Formula 7) :=
  (DC.First.add graphList).map (Order.closed 7)

private theorem shortGraph (p : HF.Formula 0) (h : p ∈ DC.First.add graphList) :
    Stored.D context (ambient p Fin.elim0) (2^253+2^240) := by
  simp only [DC.First.add,graphList,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact (GroundRules.inductionAt (schema reflexiveTest) (by decide) (fitsSchema _)).enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt (schema transitiveTest) (by decide) (fitsSchema _)).enlarge (by decide) (by decide)
  · rw [RawCollect.innerEq]
    exact (RawCollect.atFive (P:=RawCollect.innerP)
      ((Atoms.Equation.cellDepth ..).trans (by decide))).enlarge (by decide) (by decide)
  · rw [RawCollect.middleEq]
    exact (RawCollect.atFive (P:=RawCollect.middleP)
      ((Atoms.Equation.rowDepth ..).trans (by decide))).enlarge (by decide) (by decide)
  · rw [RawCollect.outerEq]
    exact (RawCollect.atFour (P:=RawCollect.outerP)
      ((Atoms.Equation.blockDepth ..).trans (by decide))).enlarge (by decide) (by decide)
  · exact RawSeparate.ground.enlarge (by decide) (by decide)
  · exact RawUnion.ground.enlarge (by decide) (by decide)
  · exact Pairing.ground.enlarge (by decide) (by decide)
  · exact (RawSeparate.startLaws _ h).enlarge (by decide) (by decide)

theorem foundationPaid : Shared foundationTheory := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  rw [Line.read_ambient,Order.closed,Local.ambientRename,
    show (nm ∘ seven) ∘ (Fin.elim0 : Fin 0 → Fin 7) = Fin.elim0 from funext fun i => i.elim0]
  exact Stored.grow (atRanks (shortGraph q hq))

private theorem inductionPrice (A : Predicate) :
    price (Order.closed 7 (Foundation.close (inductionF (schema A)))) ≤ K := by
  rw [price,Order.closed,depth_rename,depthClose,Line.Ground.depth_induction]
  have h := fitsSchema A
  unfold K
  omega

theorem foundationCost (q : HF.Formula 7) (h : q ∈ foundationTheory) : price q ≤ K := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  rcases List.mem_cons.mp hp with rfl|hp
  · exact inductionPrice _
  rcases List.mem_cons.mp hp with rfl|hp
  · exact inductionPrice _
  apply capGap
  rw [Order.closed,depth_rename]
  simp only [graphList,RawSeparate.laws,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem foundationLength : foundationTheory.length = 12 := rfl

variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}

private theorem haveLaw (j : Force.extend f foundationTheory Γ)
    (p : HF.Formula 0) (h : p ∈ DC.First.add graphList) :
    Order.closed n p ∈ Γ := by
  have a := j _ (List.mem_map_of_mem (f:=Order.closed 7) h)
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin 7) =
    Fin.elim0 from funext fun i => i.elim0] at a
  exact a

private theorem closedGraph (j : Force.extend f foundationTheory Γ) :
    Atoms.Equation.Closed Γ graphLaws := by
  intro p hp
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp hp
  have g := haveLaw j q (.tail _ (.tail _ hq))
  have k := congrArg (rename (fun _ : Fin 1 => f 0)) eq
  simp only [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => f 0) ∘
      (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext fun i => i.elim0] at k
  rwa [← k]

private theorem ordinary (j : Force.extend f foundationTheory Γ)
    (A : Predicate) (h : Foundation.close (inductionF (schema A)) ∈ DC.First.add graphList)
    (w : Force.Site n) : Pf Γ (instanceFor A w) (2^243) := by
  let P := Foundation.close (inductionF (schema A))
  let Θ := Order.closed 5 P :: Stored.theory 5
  have g : Pf Θ (instanceFor A site) (2^243) := by
    apply Foundation.Chain.atomicProof A ((Stored.env 5).push _)
    refine Foundation.reopen ?_ (by decide) List.mem_cons_self
    rw [Line.Ground.depth_induction]
    exact (Nat.add_le_add_right (fitsSchema A) 5).trans (by decide)
  let σ : Fin 5 → Fin n := Fin.cases w.names (Fin.cases w.names
    (Fin.cases w.carrier (Fin.cases w.order (fun _ => w.names))))
  have e : Force.extend σ Θ Γ := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ : ∃ q ∈ P :: RawSeparate.laws, Order.closed 5 q = p :=
      List.mem_map.mp (show p ∈ (P :: RawSeparate.laws).map (Order.closed 5) from hp)
    rw [Order.closed,Line.rename_comp,show σ ∘ (Fin.elim0 : Fin 0 → Fin 5) =
      Fin.elim0 from funext fun i => i.elim0]
    apply haveLaw j
    rcases List.mem_cons.mp hq with rfl|hq
    · exact h
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hq)))))))
  have a := carry e g
  simp only [instanceFor,progressFor,rename,moveIH,A.move] at a ⊢
  exact a

theorem foundation (j : Force.extend f foundationTheory Γ) {w : Force.Site n}
    (o : Force.Preorder Γ w) : Foundation.Data Γ w := by
  have u : Atoms.EqLogic.Expansion Γ w := graphSets.expansionAt ⟨.head _, .tail _ (.head _),
    .tail _ (.tail _ (.head _))⟩ (closedGraph j) w
  refine ⟨Atoms.Equation.lawsAt o u,u,?_⟩
  intro m Δ g i
  exact ⟨reflexivity (o.map i) (u.map i) (ordinary (Force.comp j i) reflexiveTest (.head _) _),
    transitivity (o.map i) (u.map i) (ordinary (Force.comp j i) transitiveTest (.tail _ (.head _)) _)⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end

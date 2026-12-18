import Q5Bounds.Q5.Lower.Frontend.CodeJointGraphOffsets
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveAdvance
import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalFixed
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeAgreement
import Q5Bounds.Q5.Lower.Frontend.CodeJointRegistration

/-! # Choosing the table and both graphs at the actual refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S : Fin n}

open Greatest.Permutation (graph)
open Greatest.Permutation.Table (predicate small defines construct renDefines depDefines)

open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

def tableRule : GroundRules.Rule :=
  GroundRules.Rule.separate Greatest.Permutation.Table.predicate (by decide)
    Greatest.Permutation.Table.small

def diagonalRule : GroundRules.Rule :=
  GroundRules.Rule.separate Greatest.Permutation.Diagonal.predicate (by decide)
    (Greatest.Permutation.Diagonal.size.trans (by decide))

open Greatest.Permutation.Carrier (comparisonRule)
open Greatest.Permutation.Mixed (Copies Totals copiesOfTotals segmentRule offsetRules allOffsets)

def graphRules : List GroundRules.Rule :=
  tableRule :: GroundRules.left :: GroundRules.right :: diagonalRule ::
    (Greatest.Permutation.Total.rules ++ (comparisonRule :: segmentRule :: (offsetRules ++ GroundRules.actions)))

variable {Ω : List (HF.Formula 1)}

open Greatest.Permutation.Mapped (cleanAx registerClean)

def extraLaws (Ω : List (HF.Formula 1)) := closedAtInput cleanAx :: Ω

theorem fundAll (h : Background Ω) : Background (withInduction (extraLaws Ω)) :=
  funded (registerClean h)

def selected (rs : List GroundRules.Rule) (ps : List (HF.Formula 5))
    (Ω : List (HF.Formula 1)) := Lookup.register (graphRules ++ rs) ps (withInduction (extraLaws Ω))

private theorem cleanAtSite (rs : List GroundRules.Rule) (ps : List (HF.Formula 5))
    (Ω : List (HF.Formula 1)) :
    Order.closed 12 cleanAx ∈ atSite (Lookup.target (selected rs ps Ω)) := by
  apply registeredAt (Ω:=selected rs ps Ω)
  exact List.mem_append_right _ (List.mem_append_right _
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

private theorem changeAtSite (Ω : List (HF.Formula 1)) :
    Order.closed 12 Order.Change.law ∈ atSite (setupTheory Ω) :=
  .tail _ (Order.Compose.source (k:=11) (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

/-- Eleven Separations give the table, two greatest graphs, member images,
the low diagonal, the segment of used indices and the offset recursion.
The offset graph
used for moving rows also proves bounded support of the permutation. -/
theorem direct (rs : List GroundRules.Rule) (ps : List (HF.Formula 5))
    (Ω : List (HF.Formula 1)) :
    Direct (Lookup.inserted (selected rs ps Ω)) := by
  intro m Δ f i W κ U b M data ord _ c L p r l cut vp _ _ _ n Γ g j t vt tr
  have y := comp i j
  have ready := (Lookup.available (graphRules ++ rs) ps (withInduction (extraLaws Ω))).map y
  have fund := lawsAt (graphRules ++ rs) ps (extraLaws Ω)
  have s := construct (Γ:=Γ) (ready tableRule (.tail _ (List.mem_append_left _ (.head _))))
    (g M) (g b) (g c) (g p) t
  let D := defines 0 (g M).succ (g b).succ (g c).succ (g p).succ t.succ
  have k := Order.added D Γ
  have paid := ready.map k
  have acts : GroundRules.actions ⊆ GroundRules.image :: (graphRules ++ rs) :=
    fun _ h => .tail _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (.tail _ (.tail _ (List.mem_append_right _ h)))))))))
  have needed : Greatest.Permutation.Total.rules ⊆ GroundRules.image :: (graphRules ++ rs) :=
    fun _ h => .tail _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_left _ h))))))
  refine pad (s.exE (q:=witnesses (progressSite.map (g ∘ f)) (g M) (g L) (g p) t)
    (e:=35*T+421) ?_ ?_ (witnessesPrice ..)) (by decide)
  · refine paid.withGraphs (Q:=witnesses (progressSite.map (Fin.succ ∘ g ∘ f))
      (g M).succ (g L).succ (g p).succ t.succ) (d:=35*T+325)
      acts (witnessesPrice ..) (g M).succ 0 ?_
    intro l' Θ h z F H f₀ h₀
    have e := comp k z
    have v := comp j e
    have x := comp i v
    have table := carry z (get (d:=0) (u:=D) List.mem_cons_self)
    unfold D at table
    rw [renDefines] at table
    have tv := carryValid e vt
    have te := carryEdge e tr
    have lws := (setupLaws (withCollection (base (full
      (inputs (Lookup.inserted (selected rs ps Ω))))))).map x
    have reg := paid.map z
    have info : Order.Compose.Joint.Ordinals.Inputs Θ :=
      ⟨(data.map v).high.ground, fund.1.map x,
        reg GroundRules.left (.tail _ (List.mem_append_left _ (.tail _ (.head _)))),
        reg GroundRules.right (.tail _ (List.mem_append_left _ (.tail _ (.tail _ (.head _)))))⟩
    have irr := x _ fund.2.2.2.1
    have equal := x _ fund.2.2.2.2
    have agree : Greatest.Permutation.Table.Agreement Θ (h (g p).succ) (h t.succ) :=
      Greatest.Permutation.Table.agreement info irr equal _ _
    have sep := reg diagonalRule (.tail _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.head _))))))
    have fixed := Greatest.Permutation.Diagonal.fromTables (data.map v).high (l.map v)
      info lws.pair (NumberCases.obtainZero lws.nums.seed) sep table f₀ h₀
    have keep := Hit.mk fixed ((Greatest.Permutation.Diagonal.fixedSize ..).trans (by decide))
    have segment := reg segmentRule (.tail _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (.tail _ (.head _)))))))))
    have off : offsetRules ⊆ GroundRules.image :: (graphRules ++ rs) :=
      fun _ a => .tail _ (List.mem_append_left _
        (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _
          (.tail _ (.tail _ (List.mem_append_left _ a)))))))))
    have total : Totals Θ (h (g b).succ) := allOffsets (data.map v).high info lws.pair
      lws.unions irr (fund.1.map x) equal (reg.restrict off)
    have more : Copies Θ (h (g b).succ) (h (g c).succ) (h (g p).succ) (h t.succ) :=
      copiesOfTotals info irr segment (rawAtRefinement (ord.map v) (carryValid v vp))
        (rawAtRefinement (ord.map v) tv) total
    have cl := reg comparisonRule (.tail _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (.head _))))))))
    have clean : Order.closed l' cleanAx ∈ Θ := DecoderArithmetic.Values.closedMap x (cleanAtSite rs ps Ω)
    have changeLaw : Order.closed l' Order.Change.law ∈ Θ :=
      DecoderArithmetic.Values.closedMap x (changeAtSite (withCollection (base (full (inputs (Lookup.inserted (selected rs ps Ω)))))))
    have verified := useLocal (w:=progressSite.map (h ∘ Fin.succ ∘ g ∘ f))
      (data.map v) (ord.map v) lws.pair lws.unions clean changeLaw info (fund.1.map x)
      (NumberCases.obtainZero lws.nums.seed) (cut.map v) te
      (pad keep.left.pf (by decide)) irr table f₀ h₀ (localOfCopies table equal cl more)
    exact finishLevels verified (reg.restrict needed) (data.map v) (ord.map v) (fund.1.map x) (x _ fund.2.2.1)
      irr agree (x _ fund.2.1) lws.pair (NumberCases.obtainZero lws.nums.seed)
      table f₀ h₀ (pad keep.right.pf (by decide)) (carryValid v vp)
  · have dep := depDefines (0 : Fin (n+1)) (g M).succ (g b).succ (g c).succ (g p).succ t.succ
    rw [price,depth_ex]
    unfold K
    omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end


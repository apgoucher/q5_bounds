import Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph

/-! # The intermediate head at the chosen site

Retain the complete graph matrix in the eight slots already used by
the anchor. The original pins and terminal fields remain at precisely
the same indices. Thus the head law used to read subsets of the
critical rank belongs to the same projection as both pins. Exposing
it costs no extra witness eliminations.

For construction, keep the matrix hypothesis beside the original
anchor while the allocation and both pins are proved. Pack the
matrix with the pins, inline the projection to the anchor once, and
discharge the original critical graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private bearingSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

open private matrixDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private fiveFields from Q5Bounds.Q5.Lower.Frontend.CodePrepared
open private triplet seven room pinRoom costs from Q5Bounds.Q5.Lower.Frontend.ForcingBearingRead
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.pf Given.left Given.right Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular

def data : HF.Formula 14 :=
  andF (rename firstEight matrix) (andF terminal (telescope 14 5 pins))

def R : HF.Formula 6 := telescope 6 8 data

theorem dataDepth : depth data ≤ 710 := by
  have a := matrixDepth
  have b := terminalDepth
  have c := pinsDepth
  rw [data,depth_and,depth_and,depth_rename,telescopeDepth]
  omega

theorem depth_R : depth R ≤ 740 := by
  rw [R,telescopeDepth]
  exact (Nat.add_le_add_right dataDepth _).trans (by decide)

theorem small : depth R ≤ 2^252 := depth_R.trans (by decide)

variable {n d : Nat} {Γ : List (HF.Formula n)} {f : Fin 8 → Fin n}
  {Ω : List (HF.Formula 1)}

/-- The head and cofinality laws on the first two stage indices. -/
theorem heads (h : Pf Γ (rename f matrix) d) :
    Pf Γ (rename (fun _ => f 2) goodHead) (d+120) ∧
    Pf Γ (rename (fun _ => f 1) cofinalHeads) (d+120) := by
  have a := Given.mk h
    ((depth_rename f matrix).le.trans (matrixDepth.trans (by decide)))
  have b := Given.left (Given.split a)
  have u := Given.left (Given.split (Given.right (Given.split b)))
  have k := Given.left (Given.split b)
  rw [Premise.atIndex,Line.rename_comp] at u k
  have v := Given.split (Given.right (Given.split u))
  have w := Given.split (Given.right (Given.split k))
  exact ⟨Given.pf (Given.left v),pad (Given.pf (Given.right w)) (by omega)⟩

theorem asAnchor (h : Pf Γ (rename f matrix) d) :
    Pf Γ (rename f anchor) (d+360) := by
  have a : Pf (rename f matrix :: Γ) (rename f matrix) 0 := get List.mem_cons_self
  exact (projectGraph a).inlineProof h

theorem readLocal (Ω : List (HF.Formula 1)) : Pf (localAt Ω R) R T :=
  (fiveFields (Γ := localAt Ω R) (bearingSize small) (.tail _ List.mem_cons_self)).2.2.2.2

def diagram (Ω : List (HF.Formula 1)) :=
  data :: (localAt Ω R).map (rename (shiftSlots 6 8))

def expanded (Ω : List (HF.Formula 1)) :=
  pins :: (diagram Ω).map (rename (shiftSlots 14 5))

private theorem components (Ω : List (HF.Formula 1)) :
    Pf (diagram Ω) (rename firstEight matrix) T ∧
    Pf (diagram Ω) terminal T ∧ Pf (diagram Ω) (telescope 14 5 pins) T :=
  triplet dataDepth List.mem_cons_self

def graphSlots : Fin 8 → Fin 19 := shiftSlots 14 5 ∘ firstEight

theorem full (Ω : List (HF.Formula 1)) :
    Pf (expanded Ω) (rename graphSlots matrix) 24 := by
  have i : Force.extend (shiftSlots 14 5) (diagram Ω) (expanded Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have t : Pf (diagram Ω) data 0 := get List.mem_cons_self
  have h := carry i (t.left ((Nat.le_add_right _ 64).trans (room dataDepth (by decide))))
  rw [Line.rename_comp] at h
  exact h

structure Facts (Ω : List (HF.Formula 1)) : Prop where
  graph : Pf (expanded Ω) (rename graphSlots anchor) T
  middleHead : Pf (expanded Ω) (rename (fun _ => 7) goodHead) 144
  firstCofinal : Pf (expanded Ω) (rename (fun _ => 6) cofinalHeads) 144
  finalOrder : Pf (expanded Ω) (rename (shiftSlots 14 5) terminal) T
  sourceB : Pf (expanded Ω) (rename (two 0 7) (Orders.setF Orders.carrierF)) T
  targetD : Pf (expanded Ω) (rename (two 1 10) (Orders.setF Orders.carrierF)) T
  orderD : Pf (expanded Ω) (rename (two 2 10) (Orders.setF Orders.edgeF)) T
  sourceE : Pf (expanded Ω) (rename (two 3 9) (Orders.setF Orders.carrierF)) T
  proj : Pf (expanded Ω) (Orders.cutF 13 10 4) T
  middle : Pf (expanded Ω) (rename (Atomic.five 0 1 2 5 4) pinnedF) T
  last : Pf (expanded Ω) (rename (Atomic.five 3 14 15 5 13) pinnedF) T

theorem facts (Ω : List (HF.Formula 1)) : Facts Ω := by
  have i : Force.extend (shiftSlots 14 5) (diagram Ω) (expanded Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have x := seven (Γ := expanded Ω) pinsDepth List.mem_cons_self
  have h := full Ω
  obtain ⟨u,k⟩ := heads h
  exact ⟨pad (asAnchor h) (by decide),u,k,carry i (components Ω).2.1,
    x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2⟩

theorem localExtension (Ω : List (HF.Formula 1)) :
    Force.extend shift (localAt Ω R) (expanded Ω) :=
  Force.comp (Δ := diagram Ω) (f := shiftSlots 6 8) (g := shiftSlots 14 5)
    (fun _ h => .tail _ (List.mem_map_of_mem h))
    (fun _ h => .tail _ (List.mem_map_of_mem h))

theorem useFacts {u : HF.Formula 6} (sm : price u + 64 ≤ K)
    (body : Pf (expanded Ω) (rename shift u) d) :
    Pf (localAt Ω R) u (max T d + 630) := by
  have a := room depth_R le_rfl
  have b := pinRoom pinsDepth
  rw [shift,← Line.rename_comp] at body
  have cap : price (rename (shiftSlots 6 8) u) + 64 ≤ K := by
    rw [price,depth_rename]
    exact sm
  have c := openBlock (n := 14) (m := 5) (Γ := diagram Ω) (u := pins)
    (v := rename (shiftSlots 6 8) u) (components Ω).2.2 body b cap
  exact pad (openBlock (n := 6) (m := 8) (Γ := localAt Ω R) (u := data) (v := u)
    (readLocal Ω) c a sm) (costs d)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end

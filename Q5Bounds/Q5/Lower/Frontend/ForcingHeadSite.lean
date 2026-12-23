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
open SetArithmetic (rename two)
open GraphKit
open Force
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private bearingSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

open private matrixDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private fiveFields from Q5Bounds.Q5.Lower.Frontend.CodePrepared
open private triplet sourceAndPin room pinRoom costs from Q5Bounds.Q5.Lower.Frontend.ForcingBearingRead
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

private theorem depthEnvelope {P : HF.Formula 14} (h : depth P ≤ 710) :
    depth (telescope 6 8 P) ≤ 740 := by
  rw [telescopeDepth]
  exact (Nat.add_le_add_right h _).trans (by decide)

theorem depth_R : depth R ≤ 740 := depthEnvelope dataDepth

theorem small : depth R ≤ 2^252 := depth_R.trans (by decide)

variable {n d : Nat} {Γ : List (HF.Formula n)} {f : Fin 8 → Fin n} {Ω : List (HF.Formula 1)}

/-- The first stage has cofinally many good heads. -/
private theorem cofinalAtFirst (h : Pf Γ (rename f matrix) d) :
    Pf Γ (rename (fun _ => f 1) cofinalHeads) (d+120) := by
  have a := Given.mk h
    ((depth_rename f matrix).le.trans (matrixDepth.trans (by decide)))
  have b := Given.left (Given.split a)
  have k := Given.left (Given.split b)
  rw [Premise.atIndex,Line.rename_comp] at k
  have w := Given.split (Given.right (Given.split k))
  exact pad (Given.pf (Given.right w)) (by omega)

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
  firstCofinal : Pf (expanded Ω) (rename (fun _ => 6) cofinalHeads) 144
  finalOrder : Pf (expanded Ω) (rename (shiftSlots 14 5) terminal) T
  sourceE : Pf (expanded Ω) (rename (two 3 9) (Orders.setF Orders.carrierF)) T
  last : Pf (expanded Ω) (rename (Atomic.five 3 14 15 5 13) pinnedF) T

theorem facts (Ω : List (HF.Formula 1)) : Facts Ω := by
  have i : Force.extend (shiftSlots 14 5) (diagram Ω) (expanded Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have x := sourceAndPin (Γ := expanded Ω) pinsDepth List.mem_cons_self
  exact ⟨cofinalAtFirst (full Ω), carry i (components Ω).2.1, x.1, x.2⟩

theorem localExtension (Ω : List (HF.Formula 1)) :
    Force.extend shift (localAt Ω R) (expanded Ω) :=
  Force.comp (Δ := diagram Ω) (f := shiftSlots 6 8) (g := shiftSlots 14 5)
    (fun _ h => .tail _ (List.mem_map_of_mem h))
    (fun _ h => .tail _ (List.mem_map_of_mem h))

private theorem useEnvelope {u : HF.Formula 6} {A : HF.Formula 14} {B : HF.Formula 19}
    {Δ : List (HF.Formula 6)}
    (sa : depth (telescope 6 8 A) ≤ 740) (sb : depth B ≤ 460)
    (a : Pf Δ (telescope 6 8 A) T)
    (b : Pf (A :: Δ.map (rename (shiftSlots 6 8))) (telescope 14 5 B) T)
    (sm : price u + 64 ≤ K)
    (body : Pf (B :: (A :: Δ.map (rename (shiftSlots 6 8))).map (rename (shiftSlots 14 5))) (rename shift u) d) :
    Pf Δ u (max T d + 630) := by
  rw [shift,← Line.rename_comp] at body
  have cap : price (rename (shiftSlots 6 8) u) + 64 ≤ K := by
    rw [price,depth_rename]
    exact sm
  have c := openBlock (n := 14) (m := 5) (u := B)
    (v := rename (shiftSlots 6 8) u) b body (pinRoom sb) cap
  exact pad (openBlock (n := 6) (m := 8) (u := A) (v := u)
    a c (room sa le_rfl) sm) (costs d)

theorem useFacts {u : HF.Formula 6} (sm : price u + 64 ≤ K)
    (body : Pf (expanded Ω) (rename shift u) d) :
    Pf (localAt Ω R) u (max T d + 630) := by
  exact useEnvelope (A:=data) (B:=pins) (Δ:=localAt Ω R)
    depth_R pinsDepth (readLocal Ω) (components Ω).2.2 sm body

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end

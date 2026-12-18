import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementSyntax
import Q5Bounds.Q5.Lower.Frontend.CodeJointLookup

/-! # Using numerical agreement under the prepared decoder
The equality and Separation premises are obtained by the actual two
renamings of the supplied input list. The first table slot contains
the region, independently of the chosen rank property. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open private Prepared.recordsSize Prepared.tablesSize
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside

structure Site (Γ : List (HF.Formula n)) (U : Fin n) : Prop where
  eq : Order.EqEnv Γ
  region : Pf Γ (rename (fun _ => U) Line.regionF) 120
  testInputs : ∃ θ, Force.extend θ DecoderLookup.inputs Γ

theorem Site.map (s : Site Γ U) (w : Force.extend ρ Γ Δ) : Site Δ (ρ U) := by
  have h := carry w s.region
  rw [Line.rename_comp] at h
  obtain ⟨t,i⟩ := s.testInputs
  exact ⟨s.eq.map w,h,_,Force.comp i w⟩

theorem eqInputs (h : Force.extend θ Search.Reflection.Operation.Forward.Joint.Mono.inputs Γ) :
    Order.EqEnv Γ := by
  have k : ∀ p ∈ Row.Input.sentences, Order.closed n p ∈ Γ := by
    intro p hp
    have l : p ∈ Search.Reflection.Operation.Forward.Joint.Mono.laws :=
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp)))))))
    have t := h (closedAtInput p) (List.mem_map_of_mem l)
    rw [closedAtInput,Line.rename_comp,show θ ∘ Fin.elim0 = Fin.elim0 from
      funext fun j => j.elim0] at t
    exact t
  exact ⟨k _ List.mem_cons_self,k _ (.tail _ List.mem_cons_self),
    k _ (.tail _ (.tail _ List.mem_cons_self)),
    k _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))⟩

private theorem inputsToHistory (Ω : List (HF.Formula 1)) (G : HF.Formula 1) :
    Force.extend (Prepared.shiftSlots 4 3 ∘ Prepared.shiftSlots 1 3)
      Ω (Prepared.history Ω G) := by
  intro p hp
  rw [← Line.rename_comp]
  have t : p ∈ Prepared.inputs Ω := .tail _ (.tail _ hp)
  have h : rename (Prepared.shiftSlots 1 3) p ∈ Prepared.numbers Ω :=
    .tail _ (List.mem_map_of_mem t)
  exact .tail _ (List.mem_map_of_mem h)

private theorem narrow (q : HF.Formula n) (a : Pf Γ (andF p q) d)
    (h : depth (andF p q) ≤ 2000) :
    Pf Γ q (d+24) ∧ depth q ≤ 2000 := by
  refine ⟨a.right (fit (by omega)), ?_⟩
  rw [depth_and] at h
  omega

private theorem regionAt (Ω : List (HF.Formula 1)) {G : HF.Formula 1}
    (sm : depth G ≤ 2^245) :
    Pf (Prepared.history Ω G) (rename (fun _ => (0 : Fin 7)) Line.regionF) 120 := by
  have h : Pf (Prepared.history Ω G) (Prepared.tables G) 0 := get List.mem_cons_self
  have b : price (Prepared.tables G) ≤ K := by
    have x := Prepared.tablesSize sm
    unfold price K
    omega
  have w : Pf (Prepared.history Ω G) Prepared.records 24 := h.left b
  have k := Prepared.recordsSize
  unfold Prepared.records at w k
  obtain ⟨t,l⟩ := narrow _ w k
  obtain ⟨u,m⟩ := narrow _ t l
  obtain ⟨v,n⟩ := narrow _ u m
  rw [Line.closedF,Line.rename_and] at v n
  exact v.left (fit (by omega))

def background (Ω : List (HF.Formula 1)) :=
  DecoderLookup.inputs ++ Search.Reflection.Operation.Forward.Joint.Mono.inputs ++ Ω

theorem prepared (Ω : List (HF.Formula 1)) {G : HF.Formula 1} (sm : depth G ≤ 2^245) :
    Site (Prepared.history (background Ω) G) 0 := by
  have h := inputsToHistory (background Ω) G
  refine ⟨eqInputs (θ:=Prepared.shiftSlots 4 3 ∘ Prepared.shiftSlots 1 3) ?_,
    regionAt _ sm,Prepared.shiftSlots 4 3 ∘ Prepared.shiftSlots 1 3,?_⟩
  · exact fun p i => h p (List.mem_append_left _ (List.mem_append_right _ i))
  · exact fun p i => h p (List.mem_append_left _ (List.mem_append_left _ i))

theorem Site.formulas {D : Fin n} (s : Site Γ U)
    (ni : Pf Γ (number i) 512) (bi : Pf Γ (.mem b i) 0)
    (l : Pf Γ (syntaxRec.historyF U D g i) d) (r : Pf Γ (syntaxRec.historyF U D f i) d) :
    Pf Γ (atPoint g f b) (max d 120 + 65536) := by
  obtain ⟨_,h⟩ := s.testInputs
  exact formulaAgreement s.eq s.region h ni bi l r

theorem Site.terms {L t : Fin n} (s : Site Γ U)
    (ni : Pf Γ (number i) 512) (bi : Pf Γ (.mem b i) 0)
    (l : Pf Γ (DecoderLookup.histF L U t g i) d) (r : Pf Γ (DecoderLookup.histF L U t f i) d) :
    Pf Γ (atPoint g f b) (max d 120 + 65536) := by
  obtain ⟨_,h⟩ := s.testInputs
  exact termAgreement s.eq s.region h ni bi l r

end Q5Bounds.Frontend.SetProof.HistoryAgreement
end

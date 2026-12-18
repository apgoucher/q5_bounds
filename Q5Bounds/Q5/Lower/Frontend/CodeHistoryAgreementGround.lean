import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPaid

/-! # Instantiating graph formation at the prepared decoder site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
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

open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderLookup (orderedDepth numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

open private Prepared.recordsSize Prepared.tablesSize
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside
open private HistoryAgreement.narrow HistoryAgreement.inputsToHistory
  from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPrepared

structure Ground (Γ : List (HF.Formula n)) (U : Fin n) : Prop where
  site : Site Γ U
  env : AddSeed.Env Γ
  closed : Pf Γ (rename (fun _ => U) Line.closedF) 96

theorem Ground.map (a : Ground Γ U) (k : Force.extend ρ Γ Δ) : Ground Δ (ρ U) := by
  have h := carry k a.closed
  rw [Line.rename_comp] at h
  have c : ∀ p : HF.Formula 0, Order.closed n p ∈ Γ → Order.closed m p ∈ Δ := by
    intro p hp
    have t := k _ hp
    rw [Order.closed,Line.rename_comp,show ρ ∘ Fin.elim0 = Fin.elim0 from
      funext fun j => j.elim0] at t
    exact t
  exact ⟨a.site.map k,⟨a.site.eq.map k,c _ a.env.ext,c _ a.env.pair⟩,h⟩

private theorem closedAt (Ω : List (HF.Formula 1)) {G : HF.Formula 1}
    (sm : depth G ≤ 2^245) :
    Pf (Prepared.history Ω G) (rename (fun _ => (0 : Fin 7)) Line.closedF) 96 := by
  have h : Pf (Prepared.history Ω G) (Prepared.tables G) 0 := get List.mem_cons_self
  have b : price (Prepared.tables G) ≤ K := by
    have x := Prepared.tablesSize sm
    unfold price K
    omega
  have w : Pf (Prepared.history Ω G) Prepared.records 24 := h.left b
  have k := Prepared.recordsSize
  unfold Prepared.records at w k
  obtain ⟨t,l⟩ := HistoryAgreement.narrow _ w k
  obtain ⟨u,m⟩ := HistoryAgreement.narrow _ t l
  exact (HistoryAgreement.narrow _ u m).1

theorem ground (Ω : List (HF.Formula 1)) {G : HF.Formula 1} (sm : depth G ≤ 2^245) :
    Ground (Prepared.history (background Ω) G) 0 := by
  let Γ := Prepared.history (background Ω) G
  have k : ∀ p ∈ Row.Input.sentences, Order.closed 7 p ∈ Γ := by
    intro p hp
    have l : p ∈ Search.Reflection.Operation.Forward.Joint.Mono.laws :=
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp)))))))
    have v : closedAtInput p ∈ Search.Reflection.Operation.Forward.Joint.Mono.inputs :=
      List.mem_map_of_mem l
    have t := HistoryAgreement.inputsToHistory (background Ω) G (closedAtInput p)
      (List.mem_append_left _ (List.mem_append_right _ v))
    rw [closedAtInput,Line.rename_comp,show
      (Prepared.shiftSlots 4 3 ∘ Prepared.shiftSlots 1 3) ∘ Fin.elim0 = Fin.elim0 from
      funext fun j => j.elim0] at t
    exact t
  have s := prepared Ω sm
  refine ⟨s,⟨s.eq,?_,?_⟩,closedAt _ sm⟩
  · exact k _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  · exact k _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem Ground.entryIff (a : Ground Γ (σ 0)) (sm : depth P ≤ 500) (guard : Guard P)
    (lawful : Pf Γ (law (select P) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (x : Fin n) : Pf Γ (DecoderLookup.iffF (entry g i x) (result P σ i x)) 8400 := by
  let t := entry g i x
  let r := result P σ i x
  have left : Pf (t :: Γ) r 8336 :=
    read (a.env.push t) sm (extra t lawful) (get List.mem_cons_self)
  have v : Pf (r :: Γ) r 0 := get List.mem_cons_self
  have u := close (extra r a.closed) (extra r ni) (guard v)
  have right : Pf (r :: Γ) t 848 := write sm (extra r lawful) v (extra r ni) u
  have sr : depth r ≤ 500 := by unfold r; rw [result,depth_rename]; exact sm
  have st : depth t = 24 := entryDepth ..
  have l : Pf Γ (.imp t r) 8338 :=
    left.impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have k : Pf Γ (.imp r t) 850 :=
    right.impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  exact pad (l.andI k (fit (by simp only [t,r,depth_and,depth,entryDepth,result,depth_rename]; omega))) (by decide)

theorem Ground.termEntry (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select termRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (x : Fin n) :
    Pf Γ (DecoderLookup.iffF (entry g i x) (DecoderLookup.readF (σ 2) (σ 0) (σ 1) i x)) 8400 := by
  rw [← termAt σ i x]
  exact a.entryIff termSize termGuard lawful ni x

theorem Ground.formulaEntry (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select formulaRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (x : Fin n) :
    Pf Γ (DecoderLookup.iffF (entry g i x)
      (rename (Source.Forcing.Decoder.four (σ 0) (σ 1) i x) Line.satF)) 8400 := by
  rw [← formulaAt σ i x]
  exact a.entryIff formulaSize formulaGuard lawful ni x

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end

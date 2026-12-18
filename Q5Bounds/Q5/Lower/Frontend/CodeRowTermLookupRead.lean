import Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupInner
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTriple

/-! # Reading a separated table at an actual triple

Open the recorded triple and the four binders supplied by Separation.
The pair cancellations identify the three parameters of the predicate.
Its other parameters stay in the same slots throughout.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {σ : Fin 4 → Fin n}
    {U D a b c i j r s x y u v L T w z : Fin n}

open private inner from Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupInner
open private HistoryAgreement.Graph.equalPair
  from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGraph
open Prepared (shiftSlots telescope openBlock)
variable {F : HF.Formula 7}

private theorem moveResult (env : AddSeed.Env Γ) (small : depth F ≤ 500)
    (a : Pf Γ (triplePoint F σ j r y z w) 0)
    (l : Pf Γ (ordered i v w) 24) (h : Pf Γ (ordered s x v) 24) :
    Pf Γ (payload F σ i s x) 8192 := by
  have t := fit (p:=triplePoint F σ j r y z w)
    (by simp only [triplePoint,depth_and,orderedDepth,payload,depth_rename]; omega)
  have u := a.right t
  have b := fit (p:=andF (ordered r y z) (payload F σ j r y))
    (by simp only [depth_and,orderedDepth,payload,depth_rename]; omega)
  have l₁ := HistoryAgreement.Graph.equalPair env l (a.left t)
  have l₂ := inner env (l₁.right (of_decide_eq_true rfl)) h (u.left b)
  have ei := l₁.left (of_decide_eq_true rfl)
  have es := l₂.left (of_decide_eq_true rfl)
  have ex' := l₂.right (of_decide_eq_true rfl)
  have E := env.toEqEnv
  have e : Order.AtRank.Agree K Γ (tripleSlots σ j r y) (tripleSlots σ i s x) 1529 := by
    intro d
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun t => ?_))) d
    · exact ⟨Order.AtRank.symm (by decide) E ex',pad ex' (by decide)⟩
    · exact ⟨Order.AtRank.symm (by decide) E es,pad es (by decide)⟩
    · exact ⟨pad (Order.AtRank.symm (by decide) E ei) (by decide),pad ei (by decide)⟩
    · have m := pad (e:=1529) (Order.AtRank.refl (k:=K) (by decide) E (σ t)) (by decide)
      exact ⟨m,m⟩
  have m := Order.AtRank.congr E F (by unfold K; omega) _ _ e (by decide)
  exact pad (ap m (u.right b)) (by omega)

private theorem selectResult (G : Ground Γ U) (small : depth F ≤ 500)
    (a : Pf Γ (tripleHits F σ w) 73)
    (l : Pf Γ (ordered i v w) 24) (h : Pf Γ (ordered s x v) 24) :
    Pf Γ (payload F σ i s x) 8400 := by
  let f := shiftSlots n 4
  let P := triplePoint F (f ∘ σ) 3 2 1 0 (f w)
  let Δ := P :: Γ.map (rename f)
  have e : Force.extend f Γ Δ := fun _ m => .tail _ (List.mem_map_of_mem m)
  have b : Pf Δ (rename f (payload F σ i s x)) 8192 := by
    rw [payloadMap]
    exact moveResult (j:=3) (r:=2) (y:=1) (z:=0) (w:=f w) (v:=f v)
      (G.map e).env small (get List.mem_cons_self) (carry e l) (carry e h)
  have p : Pf Γ (telescope n 4 P) 73 := a
  have sz : depth P ≤ 550 := by
    simp only [P,triplePoint,depth_and,orderedDepth,payload,depth_rename]
    omega
  exact pad (openBlock p b (room (by rw [Prepared.telescopeDepth]; omega))
    (room (by rw [payload,depth_rename]; omega))) (by decide)

private theorem selected (small : depth F ≤ 500)
    (l : Pf Γ (Strong.law (tripleSelector F) U L σ) 0)
    (a : Pf Γ (.mem w L) 48) : Pf Γ (tripleHits F σ w) 73 := by
  have d := tripleSelectorSize small
  have b := Strong.rowSize d U.succ L.succ (Fin.succ ∘ σ) 0
  have r := (l.allE w).enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at r
  have v := r.left (fit ((Strong.rowSize d U L σ w).trans (by decide)))
  have u := (ap v a).right (fit ((Strong.partSize d U σ w).trans (by decide)))
  rw [tripleShape] at u
  exact u

theorem readTriple (G : Ground Γ U) (small : depth F ≤ 500)
    (l : Pf Γ (Strong.law (tripleSelector F) U L σ) 0) (h : Pf Γ (tripleF L i s x) 0) :
    Pf Γ (payload F σ i s x) 30000 := by
  let A := andF (ordered s.succ x.succ 0) (entry L.succ i.succ 0)
  let B := andF (ordered i.succ.succ 1 0) (.mem 0 L.succ.succ)
  let Δ := A :: Γ.map (rename Fin.succ)
  let Θ := B :: Δ.map (rename Fin.succ)
  have j := Strong.bind Γ A
  have k := Strong.bind Δ B
  have e := Force.comp j k
  have a : Pf Δ A 0 := get List.mem_cons_self
  have b : Pf Θ B 0 := get List.mem_cons_self
  have t := carry e l
  rw [Strong.renameLaw] at t
  have hit := selected (w:=0) small t (pad (b.right (of_decide_eq_true rfl)) (by decide))
  have result : Pf Θ (rename Fin.succ (rename Fin.succ (payload F σ i s x))) 8400 := by
    rw [payloadMap,payloadMap]
    exact selectResult (v:=1) (w:=0) (G.map e) small hit (b.left (of_decide_eq_true rfl))
      (carry k (a.left (of_decide_eq_true rfl)))
  have r := (a.right (of_decide_eq_true rfl)).exE (p:=B) (q:=rename Fin.succ (payload F σ i s x))
    result (of_decide_eq_true rfl) (room (by rw [depth_rename,payload,depth_rename]; omega))
  exact pad (h.exE (p:=A) (q:=payload F σ i s x) r (of_decide_eq_true rfl)
    (room (by rw [payload,depth_rename]; omega))) (by decide)

theorem readLookup (G : Ground Γ U)
    (law : Pf Γ (Strong.law DecoderLookup.lookupTest U L σ) 0)
    (h : Pf Γ (tripleF L i s x) 0) :
    Pf Γ (GuardRewrite.Lookup.raw s i x) 30000 := by
  rw [lookupSelector] at law
  have v := readTriple G lookupPayloadSize law h
  rw [lookupActual] at v
  exact v

theorem readTerm (G : Ground Γ U)
    (law : Pf Γ (Strong.law DecoderLookup.termTest U T σ) 0)
    (h : Pf Γ (tripleF T i s x) 0) :
    Pf Γ (DecoderLookup.readF (σ 1) (σ 0) s i x) 30000 := by
  rw [termSelector] at law
  have v := readTriple G termPayloadSize law h
  rw [termActual] at v
  exact v

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end

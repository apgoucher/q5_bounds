import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap

/-! # From an active theory leaf to the rank's axiom checks

The site supplies the header and tables independently of the claim on
theory leaves. Open the active line, identify its root from that header
and recover a reusable check above every requested test bound. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Row.Rejection
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach head)
open SetArithmetic (rename two)
open GraphKit (depth depth_rename)
open Strong (Pf pad carry ap get)
open HistoryAgreement (background)
open HistoryAgreement.Graph (tagScope tagShape)
open MatrixEval.RejectPath
open private Line.rename_comp Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.theory_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {s : Fin 6 → Fin n} {g : Fin n → Fin m} {G : HF.Formula 1}
  {i y σ u v h k z : Fin n}

open private onActive from Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap
private theorem exportLaw {a b c : HF.Formula (n+3)}
    (t : Pf (a :: b :: GuardRewrite.lift (GuardRewrite.lift (GuardRewrite.lift Γ))) c (2^244+1000))
    (sm : depth (.all (.all (.all (.imp b (.imp a c))))) ≤ 900) :
    Pf Γ (.all (.all (.all (.imp b (.imp a c))))) stageCost := by
  apply t.impI.impI.allI.allI.allI.enlarge _ (by decide)
  simp only [price, depth, Strong.K] at sm ⊢
  omega

private theorem byCases {Λ : List (HF.Formula 0)} (B : Supplied Γ G s Λ) (work : ReadAt G Λ) :
    Pf Γ (rename (two (s 2) (s 3)) Line.theoryF) stageCost := by
  let f : Fin n → Fin (n+3) := Fin.succ ∘ Fin.succ ∘ Fin.succ
  have ext : Force.extend f Γ (tagScope Γ (s 3)) := by
    intro p hp
    unfold f
    rw [← Line.rename_comp,← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hp))))
  have u : depth (rename (two (s 2) (s 3)) Line.theoryF) ≤ 900 :=
    (depth_rename ..).le.trans Line.theory_depth
  rw [tagShape] at u ⊢
  refine exportLaw ?_ u
  exact onActive (i:=2) (y:=1) (σ:=0) work (B.map ext)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))

open private HistoryAgreement.inputsToHistory from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPrepared

theorem finish {Λ : List (HF.Formula 0)} {Ω : List (HF.Formula 1)} (inc : ∀ u ∈ Parse.extras, u ∈ Ω)
    (laws : ∀ p ∈ Λ, closedAtInput p ∈ Ω)
    (small : depth G ≤ 2^245) (work : ReadAt G Λ) :
    Pf (history (background Ω) G) (rename (two 0 1) Line.theoryF) stageCost :=
  by
  refine byCases (s:=slots) ⟨book inc small,?_⟩ work
  intro p hp
  apply DecoderArithmetic.Values.closedMap (HistoryAgreement.inputsToHistory (background Ω) G)
  exact List.mem_append_right _ (laws p hp)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end

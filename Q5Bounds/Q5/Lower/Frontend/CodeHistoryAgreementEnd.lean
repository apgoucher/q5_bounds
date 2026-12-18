import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGround

/-! # Obtaining uniform graph equations for the two internal readings -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open DecoderLookup (numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

theorem Ground.withGraph (a : Ground Γ (σ 0)) (pay : select P ∈ DecoderLookup.tests)
    (sq : depth q ≤ 2000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m},
      Force.extend ρ Γ Δ → Ground Δ (ρ (σ 0)) → ∀ g,
      Pf Δ (law (select P) (ρ (σ 0)) g (ρ ∘ σ)) 0 → Pf Δ (rename ρ q) d) :
    Pf Γ q (max 10 d + 48) := by
  let w := law (select P) (σ 0).succ 0 (Fin.succ ∘ σ)
  have e := Strong.bind Γ w
  have h := construct a.site pay σ
  exact Deriv.exE (p:=w) (q:=q) h (body e (a.map e) 0 (get List.mem_cons_self))
    (room ((subsetSize ((DecoderLookup.small pay).trans (by decide)) (σ 0) σ).trans (by decide)))
    (room (by omega))

/-- The whole law at one graph, for every internal number and arbitrary output. -/
def represents (P : HF.Formula 6) (σ : Fin 4 → Fin n) (g : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.all (DecoderLookup.iffF (entry g.succ.succ 1 0)
    (result P (Fin.succ ∘ Fin.succ ∘ σ) 1 0))))

theorem eqSmall (sm : depth P ≤ 500) (g : Fin n) (σ : Fin 4 → Fin n) :
    depth (represents P σ g) ≤ 580 := by
  simp only [represents,DecoderLookup.iffF,depth,depth_and,entryDepth,numberDepth,result,
    depth_rename]
  omega

theorem Ground.equation (a : Ground Γ (σ 0)) (sm : depth P ≤ 500) (guard : Guard P)
    (lawful : Pf Γ (law (select P) (σ 0) g σ) 0) :
    Pf Γ (represents P σ g) 8410 := by
  let t := number (0 : Fin (n+1))
  let Θ := t :: Γ.map (rename Fin.succ)
  have k : Force.extend Fin.succ Θ (Θ.map (rename Fin.succ)) :=
    fun _ v => List.mem_map_of_mem v
  have e := Strong.bind Γ t
  have num : Pf Θ t 512 := get List.mem_cons_self
  have ni := carry k num
  unfold t at ni
  rw [Line.rename_number] at ni
  have h := carry k (carry e lawful)
  rw [renameLaw,renameLaw] at h
  have v := ((a.map e).map k).entryIff (σ:=Fin.succ ∘ Fin.succ ∘ σ) sm guard h ni 0
  apply v.allI.impI.allI.enlarge _ le_rfl
  simp only [t,price,depth,DecoderLookup.iffF,depth_and,entryDepth,numberDepth,result,depth_rename,K]
  omega

theorem Ground.existsEquation (a : Ground Γ (σ 0)) (pay : select P ∈ DecoderLookup.tests)
    (sm : depth P ≤ 500) (guard : Guard P) :
    Pf Γ (ex (represents P (Fin.succ ∘ σ) 0)) 8470 := by
  let w := law (select P) (σ 0).succ 0 (Fin.succ ∘ σ)
  have e := Strong.bind Γ w
  have h := construct a.site pay σ
  have v := (a.map e).equation (σ:=Fin.succ ∘ σ) (g:=0) sm guard (get List.mem_cons_self)
  have b : depth (ex (represents P (Fin.succ ∘ σ) 0)) ≤ 650 := by
    rw [depth_ex]
    have t := eqSmall sm 0 (Fin.succ ∘ σ)
    omega
  exact Deriv.exE (p:=w) (q:=ex (represents P (Fin.succ ∘ σ) 0)) h
    (v.exFresh (fit (by omega)))
    (room ((subsetSize (selectSize sm) (σ 0) σ).trans (by decide)))
    (room (by omega))

theorem Ground.termGraph (a : Ground Γ (σ 0)) :
    Pf Γ (ex (represents termRead (Fin.succ ∘ σ) 0)) 8470 :=
  a.existsEquation (σ:=σ) paidTerm termSize termGuard

theorem Ground.formulaGraph (a : Ground Γ (σ 0)) :
    Pf Γ (ex (represents formulaRead (Fin.succ ∘ σ) 0)) 8470 :=
  a.existsEquation (σ:=σ) paidFormula formulaSize formulaGuard

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end

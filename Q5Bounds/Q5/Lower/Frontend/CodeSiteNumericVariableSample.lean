import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableBase

/-! # Sampling an assigned stack at an internal index -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

open private Least.tagNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop

theorem sampleValue (G : Ground Γ U) (sg : depth good ≤ 1000)
    (h : Pf Γ (assignRow good T σ w a i u x y j) 0) :
    Pf Γ (number u) 24 ∧ Pf Γ (.mem u U) 3000 ∧
    Pf Γ (variableValue U T σ i u) 3200 ∧ Pf Γ (plus i w j) 3200 ∧
    Pf Γ (tagged 0 y j) 3200 ∧ Pf Γ (CanHit good 0 y a u) 3200 := by
  obtain ⟨lu,lx,_⟩ := Least.rowLive G sg h
  obtain ⟨nu,h,_,sr⟩ := Row.MP.parts h ((assignRowSize sg ..).trans (by decide))
  obtain ⟨_,h,_,sr⟩ := Row.MP.parts h sr
  obtain ⟨sum,h,_,sr⟩ := Row.MP.parts h sr
  obtain ⟨tag,h,_,sr⟩ := Row.MP.parts h sr
  obtain ⟨v,h,_,sr⟩ := Row.MP.parts h sr
  obtain ⟨tag',hit,_⟩ := Row.MP.parts h sr
  have b := valueIntro lx (pad (Least.tagNum tag) (by decide))
    (pad tag (by decide)) (pad v (by decide))
  exact ⟨nu,lu,b,pad sum (by decide),pad tag' (by decide),pad hit (by decide)⟩

theorem sample (sg : depth good ≤ 1000) (h : Pf Γ (Assigned good T σ N w a) 0)
    (m : Pf Γ (.mem i N) 0) (sz : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u x y j, Pf Δ (assignRow good (f T) (f σ) (f w) (f a) (f i) u x y j) 0 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (d+400) := by
  let R := assignRow good T.succ.succ.succ.succ σ.succ.succ.succ.succ
    w.succ.succ.succ.succ a.succ.succ.succ.succ i.succ.succ.succ.succ 3 2 1 0
  let Γ₁ := ex (ex (ex R)) :: Γ.map (rename Fin.succ)
  let Γ₂ := ex (ex R) :: Γ₁.map (rename Fin.succ)
  let Γ₃ := ex R :: Γ₂.map (rename Fin.succ)
  let Q₁ := rename Fin.succ Q
  let Q₂ := rename Fin.succ Q₁
  let Q₃ := rename Fin.succ Q₂
  have e := Force.comp (Strong.bind Γ (ex (ex (ex R))))
    (Force.comp (Strong.bind Γ₁ (ex (ex R))) (Force.comp (Strong.bind Γ₂ (ex R))
      (Strong.bind Γ₃ R)))
  have t : Pf (R :: Γ₃.map (rename Fin.succ)) (rename Fin.succ Q₃) d := by
    simp only [Q₃,Q₂,Q₁,Line.rename_comp]
    exact go e 3 2 1 0 (get List.mem_cons_self)
  have b : depth R ≤ 1150 := assignRowSize sg ..
  have v₃ : Pf Γ₃ (ex R) 0 := get List.mem_cons_self
  have v₂ : Pf Γ₂ (ex (ex R)) 0 := get List.mem_cons_self
  have v₁ : Pf Γ₁ (ex (ex (ex R))) 0 := get List.mem_cons_self
  have t₃ := v₃.exE (q:=Q₃) t (room (by rw [depth_ex];omega))
    (room (by simp only [Q₃,Q₂,Q₁,depth_rename];omega))
  have t₂ := v₂.exE (q:=Q₂) t₃ (room (by simp only [depth_ex];omega))
    (room (by simp only [Q₂,Q₁,depth_rename];omega))
  have t₁ := v₁.exE (q:=Q₁) t₂ (room (by simp only [depth_ex];omega))
    (room (by simp only [Q₁,depth_rename];omega))
  have b' := (h.allE i).enlarge (max_le le_rfl (fit ((assignedSize sg ..).trans (by decide)))) le_rfl
  rw [rename,rename,assignedAtMap] at b'
  have out : Pf Γ (ex (ex (ex (ex R)))) 3 := ap b' m
  exact pad (out.exE (q:=Q) t₁ (room (by simp only [depth_ex];omega)) (room (by omega))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

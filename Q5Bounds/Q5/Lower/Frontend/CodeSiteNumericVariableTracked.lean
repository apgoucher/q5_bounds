import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableMove

/-! # Reading a tracked slot through both internally computed shifts -/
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

private theorem discardGuard {P : HF.Formula (n+1)} (s : depth P ≤ 1000)
    (q : depth Q ≤ 2000) (t : Pf Γ (someIn U P) e)
    (h : Pf (P :: Γ.map (rename Fin.succ)) (rename Fin.succ Q) d) :
    Pf Γ Q (max d e+80) := by
  let A := andF (.mem 0 U.succ) P
  have a : depth A ≤ 2000 := by simp only [A,depth_and,depth];omega
  have m : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  have p := m.right (fit (a.trans (by decide)))
  have b : Pf (P :: A :: Γ.map (rename Fin.succ)) (rename Fin.succ Q) d := by
    refine h.weaken ?_
    intro R r
    rcases List.mem_cons.mp r with rfl | w
    · exact List.mem_cons_self
    exact .tail _ (.tail _ w)
  exact pad (t.exE (p:=A) (q:=Q) (b.inlineProof p) (room (by rw [depth_ex];omega))
      (room (by omega))) (by omega)

private theorem withTrackAt (tr : Pf Γ (Tracks U T σ τ N w r) 0)
    (m : Pf Γ (.mem i N) 0) (li : Pf Γ (.mem i U) 8192) (q : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x y v, Pf Δ (trackAt (f U) (f T) (f σ) (f τ) (f i) (f w) (f r) x y v) 24 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (d+9000) := by
  let g := shiftSlots n 3
  let R := trackAt (g U) (g T) (g σ) (g τ) (g i) (g w) (g r) 2 1 0
  let R₂ := someIn U.succ.succ R
  let R₁ := someIn U.succ R₂
  let Γ₁ := R₁ :: Γ.map (rename Fin.succ)
  let Γ₂ := R₂ :: Γ₁.map (rename Fin.succ)
  let Q₁ := rename Fin.succ Q
  let Q₂ := rename Fin.succ Q₁
  have e := Force.comp (Strong.bind Γ R₁)
    (Force.comp (Strong.bind Γ₁ R₂) (Strong.bind Γ₂ R))
  have t : Pf (R :: Γ₂.map (rename Fin.succ)) (rename Fin.succ Q₂) d := by
    simp only [Q₂,Q₁,Line.rename_comp]
    exact go e 2 1 0 (get List.mem_cons_self)
  have b : depth R ≤ 200 := trackAtSize ..
  have v₂ : Pf Γ₂ R₂ 0 := get List.mem_cons_self
  have v₁ : Pf Γ₁ R₁ 0 := get List.mem_cons_self
  have t₂ := discardGuard (P:=R) (U:=U.succ.succ) (Q:=Q₂)
    (by omega) (by simp only [Q₂,Q₁,depth_rename];omega) v₂ t
  have t₁ := discardGuard (P:=R₂) (U:=U.succ) (Q:=Q₁)
    (by unfold R₂; rw [someDepth];omega)
    (by simp only [Q₁,depth_rename];omega) v₁ t₂
  have h := (tr.allE i).enlarge (max_le le_rfl (fit ((tracksSize ..).trans (by decide)))) le_rfl
  simp only [rename,someIn,Line.rename_ex,Line.rename_and,trackAtMap] at h
  have a : Pf Γ (someIn U R₁) 8194 := ap (ap h li) m
  exact pad (discardGuard (P:=R₁) (U:=U)
    (by unfold R₁ R₂; simp only [someDepth]; omega) q a t₁) (by omega)

theorem trackedValue (C : Env Γ U T σ) (tr : Pf Γ (Tracks U T σ τ N w r) 0)
    (m : Pf Γ (.mem i N) 0) (li : Pf Γ (.mem i U) 8192)
    (s₁ : Pf Γ (plus i w j) 24) (s₂ : Pf Γ (plus j r k) 24)
    (l : Pf Γ (variableValue U T σ i u) 3200) :
    Pf Γ (variableValue U T τ k u) (2^231+549000) := by
  refine withTrackAt (d:=2^231+540000) tr m li (by rw [valueSize]; decide) ?_
  intro o Θ g e x y v row
  have a := carry e s₁
  have b := carry e s₂
  have c := carry e l
  rw [Line.rename_plus] at a b
  rw [valueMap] at c ⊢
  exact transferAt (C.map e) a b c row

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

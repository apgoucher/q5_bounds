import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPrepared

/-! # Agreement below a cut and substitution at the cut -/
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

open GuardRewrite (Bi lift)
open DecoderLookup (iffF)
variable {P Q : HF.Formula (n+2)}

def below (g f i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (atPoint g.succ f.succ 0))

def upTwo (ρ : Fin n → Fin m) : Fin (n+2) → Fin (m+2) :=
  Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ ρ))

theorem Local.map (h : Local g f P Q) (ρ : Fin n → Fin m) :
    Local (ρ g) (ρ f) (rename (upTwo ρ) P) (rename (upTwo ρ) Q) := by
  intro k Ξ ψ z x a
  have v : Fin.cases x (Fin.cases z ψ) ∘ upTwo ρ =
      Fin.cases x (Fin.cases z (ψ ∘ ρ)) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  rw [Line.rename_comp,Line.rename_comp,v]
  exact h (ψ ∘ ρ) z x a

theorem Site.below (s : Site Γ U)
    (ni : Pf Γ (number i) 512)
    (l : Pf Γ (history g i P) d) (r : Pf Γ (history f i Q) d)
    (sp : depth P ≤ 500) (sq : depth Q ≤ 500) (loc : Local g f P Q) :
    Pf Γ (HistoryAgreement.below g f i) (max d 120 + 65542) := by
  let a := HF.Formula.mem 0 i.succ
  let e := Strong.bind Γ a
  have t := s.map e
  obtain ⟨_,h⟩ := t.testInputs
  have z := compareAt t.eq t.region h (i:=i.succ) (b:=0) (g:=g.succ) (f:=f.succ)
    (P:=rename (upTwo Fin.succ) P) (Q:=rename (upTwo Fin.succ) Q)
    (carry e ni) (get List.mem_cons_self) (carry e l) (carry e r)
    (by rw [depth_rename]; exact sp) (by rw [depth_rename]; exact sq) (loc.map Fin.succ)
  apply z.impI.allI.enlarge _ le_rfl
  simp only [a,price,depth,atPointDepth,K]
  decide

theorem belowPrevious (t : Pf Γ (below g f i) 0) : Previous Γ g f i := by
  intro m Δ ρ ext c l x
  have h : Pf Δ (below (ρ g) (ρ f) (ρ i)) 0 := carry ext t
  have r : Pf Δ ((HF.Formula.mem c (ρ i)).imp (atPoint (ρ g) (ρ f) c)) 2 :=
    (h.allE c).enlarge (max_le le_rfl (fit (by simp only [depth,atPointDepth]; decide))) le_rfl
  exact fromPoint (pad (ap r l) (by decide)) x

theorem compareBodies (h : Pf Γ (below g f i) d) (x : Fin n)
    (sp : depth P ≤ 500) (sq : depth Q ≤ 500) (loc : Local g f P Q) :
    Pf Γ (iffF (rename (Fin.cases x (Fin.cases i id)) P)
      (rename (Fin.cases x (Fin.cases i id)) Q)) (max d 16408 + 3) := by
  let Θ := below g f i :: Γ
  let A := rename (Fin.cases x (Fin.cases i id)) P
  let B := rename (Fin.cases x (Fin.cases i id)) Q
  have a : depth A ≤ 500 := by unfold A; rw [depth_rename]; exact sp
  have b : depth B ≤ 500 := by unfold B; rw [depth_rename]; exact sq
  have t : Pf Θ (below g f i) 0 := get List.mem_cons_self
  have v : Bi Θ A B K 16384 := loc id i x (belowPrevious t)
  have c : GuardRewrite.rank K A B ≤ K := max_le le_rfl (fit (by rw [depth]; omega))
  have z := (v.forward.enlarge c le_rfl).andI (v.backward.enlarge c le_rfl)
    (fit (by simp only [depth_and,depth]; omega))
  apply (h.cut z).enlarge
  · simp only [below,price,depth,atPointDepth,depth_and,K]
    omega
  · omega

theorem Site.formulaCut {D : Fin n} (s : Site Γ U) (x : Fin n) (ni : Pf Γ (number i) 512)
    (l : Pf Γ (syntaxRec.historyF U D g i) d) (r : Pf Γ (syntaxRec.historyF U D f i) d) :
    Pf Γ (iffF (syntaxRec.formula U D g i x) (syntaxRec.formula U D f i x)) (d+131072) := by
  have h : Local g f (formulaBody U D g) (formulaBody U D f) := formulaLocal U D g f
  have k := s.below (g:=g) (f:=f) (P:=formulaBody U D g) (Q:=formulaBody U D f)
    ni l r (formulaSmall ..) (formulaSmall ..) h
  have t := compareBodies k x (formulaSmall U D g) (formulaSmall U D f) h
  rw [formulaBody,formulaBody,renameFormula,renameFormula] at t
  exact pad t (by omega)

theorem Site.termCut {L σ : Fin n} (s : Site Γ U) (x : Fin n) (ni : Pf Γ (number i) 512)
    (l : Pf Γ (DecoderLookup.histF L U σ g i) d) (r : Pf Γ (DecoderLookup.histF L U σ f i) d) :
    Pf Γ (iffF (DecoderLookup.stepF L U σ g i x) (DecoderLookup.stepF L U σ f i x)) (d+131072) := by
  have h : Local g f (termBody L U σ g) (termBody L U σ f) := termLocal L U σ g f
  have a : depth (termBody L U σ g) ≤ 500 := by rw [termBody,DecoderLookup.stepDepth]; decide
  have b : depth (termBody L U σ f) ≤ 500 := by rw [termBody,DecoderLookup.stepDepth]; decide
  have k := s.below (g:=g) (f:=f) (P:=termBody L U σ g) (Q:=termBody L U σ f) ni l r a b h
  have t := compareBodies k x a b h
  rw [termBody,termBody,renameTerm,renameTerm] at t
  exact pad t (by omega)

end Q5Bounds.Frontend.SetProof.HistoryAgreement
end

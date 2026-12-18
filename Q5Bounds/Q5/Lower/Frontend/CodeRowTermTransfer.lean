import Q5Bounds.Q5.Lower.Frontend.CodeRowTermEquation
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignBase

/-! # Transporting variable results through a change of assignment

Every equality used by the variable evaluator is stable under
pointwise equivalence of raw lookup. This includes the negative test
that selects the fallback value.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad get ap extra carry fit room bind)
open GuardRewrite (Bi)
open GuardRewrite.Lookup (raw original originalOnly originalDepth originalOnlyDepth tripleDepth rawDepth)
open DecoderLookup (iffF iffDepth child childDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth)
open MP.Witness.Reach (Base)
open private Line.rename_and Line.rename_or Line.rename_comp Line.rename_number Line.rename_ex
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U L T x y z a b r s σ τ u v : Fin n}

open Unary.Alignment (equalAt)

def SameLookup (Γ : List (HF.Formula n)) (σ τ a b : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x, Bi Δ (raw (f σ) (f a) x) (raw (f τ) (f b) x) Strong.K (2^228)

theorem SameLookup.map (c : SameLookup Γ σ τ a b) (e : Force.extend f Γ Δ) :
    SameLookup Δ (f σ) (f τ) (f a) (f b) := by
  intro l Ξ g i x
  exact c (Force.comp e i) x

private theorem SameLookup.only (c : SameLookup Γ σ τ a b) (U x : Fin n) :
    Bi Γ (originalOnly U σ a x) (originalOnly U τ b x) Strong.K (2^228+64) := by
  have j : Force.extend Fin.succ Γ (GuardRewrite.lift Γ) := fun _ h => List.mem_map_of_mem h
  have rival := c j 0
  have uniq := ((Bi.refl (.mem 0 U.succ)).imp (rival.imp (Bi.refl (.eq 0 x.succ)))).all
  have view := c (Force.sameContext Γ) x
  exact ((Bi.refl (.mem x U)).and (view.and uniq)).pad (by decide)

theorem SameLookup.terminal (c : SameLookup Γ σ τ a b) (U x : Fin n) :
    Bi Γ (terminal U σ a x) (terminal U τ b x) Strong.K (2^228+160) := by
  have j : Force.extend Fin.succ Γ (GuardRewrite.lift Γ) := fun _ h => List.mem_map_of_mem h
  have fallback := (Bi.refl (empty x)).and ((SameLookup.only (SameLookup.map c j) U.succ 0).ex.not)
  exact ((Bi.refl (.mem x U)).and ((SameLookup.only c U x).or fallback)).pad (by decide)

theorem transferRaw (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem σ U) 8192) (r : Pf Γ (.mem τ U) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (ta : Pf Γ (tagged i a u) 0) (tb : Pf Γ (tagged j b v) 0)
    (hi : i ≤ 1) (hj : j ≤ 1) (raws : SameLookup Γ σ τ a b) :
    Pf Γ (equalAt T σ τ a b) (2^231) := by
  let p := tripleF T.succ a.succ σ.succ 0
  let Δ := p :: Γ.map (rename Fin.succ)
  have e := bind Γ p
  have h' := carry e h
  rw [Line.rename_comp,SetArithmetic.two_map] at h'
  have left := variableEquation (A.map e) (G.map e) h' (carry e l) (MP.numMap e na)
    (MP.Tag.mapTag e ta) hi 0
  have right := variableEquation (A.map e) (G.map e) h' (carry e r) (MP.numMap e nb)
    (MP.Tag.mapTag e tb) hj 0
  have t : Pf Δ p 0 := get List.mem_cons_self
  have out := ap (left.left (variableRoom ..)) t
  have result : Bi Δ (terminal U.succ σ.succ a.succ 0) (terminal U.succ τ.succ b.succ 0) Strong.K (2^228+160) :=
    SameLookup.terminal (SameLookup.map raws e) U.succ 0
  have q := result.use out (fit (by
    have sz₁ := terminalShort U.succ σ.succ a.succ 0
    have sz₂ := terminalShort U.succ τ.succ b.succ 0
    change depth ((terminal U.succ σ.succ a.succ 0).imp (terminal U.succ τ.succ b.succ 0)) ≤ _
    rw [depth]
    omega))
  have y := ap (right.right (variableRoom ..)) q
  have w : Pf Δ (tripleF T.succ b.succ τ.succ 0) (2^230+2^227+200) :=
    pad y (by decide)
  apply w.impI.allI.enlarge _ (by decide)
  simp only [p,price,depth,tripleDepth,Strong.K]
  decide

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end

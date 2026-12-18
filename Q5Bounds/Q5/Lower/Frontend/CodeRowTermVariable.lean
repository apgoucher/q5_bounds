import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInduct
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryAll

/-! # Evaluating a variable without invoking a recursive child

The application code has tag 2. A variable tag rules out that entire
case. Its equation depends only on the current lookup relation.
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

open private Source.Forcing.Arithmetic.Test.Terms.nextF
  from Q5Bounds.Q5.Lower.Frontend.TermRead

theorem tagConflict (C : MP.Context Γ U)
    (a₁ : Pf Γ (tagged i a x) 0) (a₂ : Pf Γ (tagged j a y) d)
    (hi : i ≤ 1) (hj : j ≤ 2) (ne : j ≠ i) :
    Pf Γ .bot (max d (2^225)+100) := by
  refine pad (MP.Tag.openTag (p:=.bot) (e:=max d (2^224+130000)+48)
    (by omega) a₁ (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f e t num pair
  have H := Gate.Label.ofPair (C.map e) (pad num (by decide))
    (pad pair (by decide)) (by omega)
  exact MP.Tag.openTag (p:=.bot) (by omega) (MP.Tag.mapTag e a₂) (of_decide_eq_true rfl)
    (fun inc _ n q => H.deny inc ne (by omega) n q)

private theorem childConflict (C : MP.Context Γ U)
    (a₁ : Pf Γ (tagged i a x) 0) (hi : i ≤ 1)
    (h : Pf Γ (rename (two a b) child) 24) : Pf Γ .bot (2^226) := by
  let P := andF (empty (1 : Fin (n+2))) (andF (pairF b.succ.succ 1 0) (tagged 2 a.succ.succ 0))
  have H : Pf Γ (andF (.mem b a) (andF (number b) (ex (ex P)))) 24 := by
    simp only [DecoderLookup.child,Source.Forcing.Arithmetic.Test.Terms.nextF,Line.rename_and,Line.rename_ex,
      Line.rename_number,Line.rename_pair,tagged,Line.rename_num,rename] at h
    exact h
  have dP : depth P ≤ 900 := by
    have := MP.Tag.tagSize (k:=2) (by decide) a.succ.succ 0
    simp only [P,depth_and,MP.Tag.size,show depth (empty (1 : Fin (n+2))) = 2 by rfl]
    omega
  have t := H.right (fit (by simp only [depth_and,depth,DecoderLookup.numberDepth,depth_ex]; omega))
  have r := t.right (fit (by simp only [depth_and,DecoderLookup.numberDepth,depth_ex]; omega))
  let Ω := ex P :: Γ.map (rename Fin.succ)
  let Θ := P :: Ω.map (rename Fin.succ)
  have e := Force.comp (bind Γ (ex P)) (bind Ω P)
  have z : Pf Θ P 0 := get List.mem_cons_self
  have w := z.right (fit (dP.trans (by decide)))
  have g := w.right (fit (by unfold P at dP; rw [depth_and] at dP; omega))
  have bad := tagConflict (C.map e) (MP.Tag.mapTag e a₁) g hi (by decide) (by omega)
  have v : Pf Ω (ex P) 0 := get List.mem_cons_self
  have q := v.exE (p:=P) (q:=.bot) bad (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
  exact pad (r.exE (p:=ex P) (q:=.bot) q (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)

theorem leaf (C : MP.Context Γ U)
    (a₁ : Pf Γ (tagged i a r) 0) (hi : i ≤ 1) : Pf Γ ((hasChild a).imp .bot) (2^227) := by
  let W := rename (two a.succ 0) child
  let B := hasChild a
  let Δ := W :: (B :: Γ).map (rename Fin.succ)
  have e := Force.comp (Force.addContext Γ B) (bind (B::Γ) W)
  have w : Pf Δ W 24 := get List.mem_cons_self
  have h := childConflict (C.map e) (MP.Tag.mapTag e a₁) hi w
  have z : Pf (B :: Γ) B 0 := get List.mem_cons_self
  have d : depth B ≤ 500 := by unfold B hasChild; rw [depth_ex,depth_rename,childDepth]; decide
  exact (z.exE (p:=W) (q:=.bot) h (room (d.trans (by decide))) (of_decide_eq_true rfl)).impI.enlarge
    (max_le le_rfl (fit (by simp only [depth]; omega))) (by decide)

def choice (U σ a x : Fin n) :=
  orF (originalOnly U σ a x)
    (andF (empty x) ((ex (originalOnly U.succ σ.succ a.succ 0)).imp .bot))

theorem choiceShort (U σ a x : Fin n) : depth (choice U σ a x) ≤ 500 := by
  simp only [choice,DecoderLookup.orDepth,originalOnlyDepth,depth_and,depth,depth_ex]
  exact of_decide_eq_true rfl

theorem viewToChoice (v : Pf Γ (originalView U σ a x) (2^229+25))
    (none : Pf Γ ((hasChild a).imp .bot) (2^227)) : Pf Γ (choice U σ a x) (2^230) := by
  let W := rename (two a.succ 0) child
  let P := andF W (original.satF U.succ σ.succ 0 x.succ)
  let B := ex P
  have dp : depth P ≤ 500 := by
    simp only [P,W,depth_and,depth_rename,childDepth,originalDepth]
    decide
  have h : Pf (B :: Γ) B 0 := get List.mem_cons_self
  have k : Pf (P :: (B::Γ).map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have no : Pf (B :: Γ) (hasChild a) 128 :=
    pad (h.exE (p:=P) (q:=hasChild a)
      ((k.left (fit (dp.trans (by decide)))).exFresh (by
        simp only [price,Strong.K,W,depth_rename,childDepth,depth_ex]; decide))
      (room (by rw [depth_ex];omega))
      (room (by rw [hasChild,depth_ex,depth_rename,childDepth];decide))) (by decide)
  have bad : Pf Γ (B.imp .bot) (2^227+3) :=
    (ap (extra B none) no).impI.enlarge (max_le le_rfl
      (fit (by simp only [B,depth,depth_ex]; omega))) (by decide)
  have w := v.right (fit ((originalViewDepth ..).trans (by decide)))
  have z := ap w bad
  have u := choiceShort U σ a x
  exact pad (z.right (fit (by
    change depth (andF ((hasChild a).imp .bot) (choice U σ a x)) ≤ _
    simp only [depth_and,depth,hasChild,depth_ex,depth_rename,childDepth]
    omega))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end

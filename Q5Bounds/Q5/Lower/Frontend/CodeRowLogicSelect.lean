import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicCompare
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicAccept
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryIntro

/-! # Selecting the pattern at the row's logical tag

Scan the finite disjunction in descending order. A different
numeral refutes its whole branch. At the right numeral the pattern
test itself is available, with the same search limit.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad ap)
open Trail (Fits Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Item1SchemaChallenge (sig)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {U k : Fin n}
    {p q : HF.Formula n}

private theorem split {a b c : HF.Formula n}
    (sz : depth (orF (andF a b) c) ≤ 2^245) :
    depth (andF a b) ≤ 2^245 ∧ depth a ≤ 2^245 ∧ depth b ≤ 2^245 ∧ depth c ≤ 2^245 := by
  simp only [DecoderLookup.orDepth,depth_and] at sz ⊢
  omega

private theorem boundAccept (s : Stage B m) (f : Fin m → Fin n)
    (hj : j < i) (sm : depth (s.view f (Pattern.select Pattern.logical i)) ≤ 2^245) :
    depth (s.view f (Pattern.logical j).accept) ≤ 2^245 := by
  induction i with
  | zero => omega
  | succ i ih =>
    change depth (orF (andF (s.view f (.eq (.var 7) (.lit i)))
      (s.view f (Pattern.logical i).accept)) (s.view f (Pattern.select Pattern.logical i))) ≤ _ at sm
    obtain ⟨_,_,hb,hc⟩ := split sm
    by_cases h : j = i
    · subst j; exact hb
    exact ih (by omega) hc

private theorem exclude (A : Base Γ) (C : MP.Context Γ U)
    (reg : Flag.Register s f 7 k) (hi : i ≤ 27) (hj : j < 27)
    (tag : Pf Γ (numeralF k j) 0)
    (no : Pf Γ ((s.view f (Pattern.logical j).accept).imp .bot) 0)
    (t : Pf Γ (s.view f (Pattern.select Pattern.logical i)) 0)
    (sm : depth (s.view f (Pattern.select Pattern.logical i)) ≤ 2^245) :
    Pf Γ .bot (2^231 + 100*i) := by
  induction i generalizing Γ with
  | zero => exact emptyCase A t sm
  | succ i ih =>
    let p := s.view f (.eq (.var 7) (.lit i))
    let q := s.view f (Pattern.logical i).accept
    let r := s.view f (Pattern.select Pattern.logical i)
    let a := andF p q
    change Pf Γ (orF (andF p q) r) 0 at t
    change depth (orF (andF p q) r) ≤ _ at sm
    obtain ⟨ha,hp,_,_⟩ := split sm
    have h : price a ≤ Strong.K := by unfold a price Strong.K; omega
    have b : Pf (a :: Γ) a 0 := get List.mem_cons_self
    have fail : Pf (a :: Γ) .bot (2^231 + 24) := by
      by_cases e : i = j
      · subst j
        exact pad (ap (extra a no) (b.right h)) (by decide)
      have g := Force.comp (Force.addContext Γ a) (Force.addContext (a :: Γ) p)
      have v := wrongCase (A.map g) (C.map g) reg (by omega : i < 27) hj e
        (extra p (extra a tag)) (get List.mem_cons_self) hp
      exact pad (v.inlineProof (b.left h)) (by decide)
    have ref : Pf Γ (a.imp .bot) (2^231+26) := by
      apply fail.impI.enlarge _ le_rfl
      simp only [price,depth,Strong.K,a]
      omega
    have g := Force.addContext Γ r
    have w := ih (A.map g) (C.map g) (by omega) (extra r tag) (extra r no)
      (get List.mem_cons_self) (split sm).2.2.2
    have u : Pf Γ (r.imp .bot) (2^231+100*i+2) := by
      apply w.impI.enlarge _ le_rfl
      have ss : depth r ≤ 2^245 := (split sm).2.2.2
      simp only [price,Strong.K,depth]
      omega
    exact pad (ap u (ap t ref)) (by omega)

theorem select (A : Base Γ) (C : MP.Context Γ U) (reg : Flag.Register s f 7 k)
    (hj : j < 27) (tag : Pf Γ (numeralF k j) 0)
    (t : Pf Γ (s.view f (Pattern.select Pattern.logical 27)) 0)
    (sm : depth (s.view f (Pattern.select Pattern.logical 27)) ≤ 2^245) :
    Pf Γ (s.view f (Pattern.logical j).accept) (2^232) ∧
      depth (s.view f (Pattern.logical j).accept) ≤ 2^245 := by
  have sz := boundAccept s f hj sm
  let R := (s.view f (Pattern.logical j).accept).imp .bot
  have g := Force.addContext Γ R
  have bad := exclude (A.map g) (C.map g) reg le_rfl hj (extra R tag)
    (get List.mem_cons_self) (extra R t) sm
  refine ⟨?_,sz⟩
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,Strong.K,depth,R]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end

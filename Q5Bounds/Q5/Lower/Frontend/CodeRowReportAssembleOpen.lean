import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraph

/-! # Inverting a bounded operand of the compiled comparison

Keep the actual result slot when opening a bounded graph. The two
conjuncts over the new register and its numerical guard are put in
the context by cuts, so their next elimination has local height zero.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (bound wks top prev graph exLt Form)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
local notation "S" => ArithmeticPath.canonical
variable {B : SortContext sig} {n m c d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z G : Fin n} {a b : E}

private theorem readBody {g p q : HF.Formula (n+1)}
    (h : Strong.Pf Γ (ex (andF (number 0) (andF g (andF p q)))) 0)
    (sm : depth (ex (andF (number 0) (andF g (andF p q)))) ≤ c) (hc : c ≤ 2^245)
    (body : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → Strong.Pf Δ p 0 → Strong.Pf Δ q 0 →
      depth p ≤ c → depth q ≤ c → Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+240) := by
  let num := number (0 : Fin (n+1))
  let T := andF num (andF g (andF p q))
  let Δ := T :: Γ.map (rename Fin.succ)
  have r : Strong.Pf Δ T 0 := Strong.get List.mem_cons_self
  have w : price (ex T) + 64 ≤ Strong.K := by
    change depth (ex T) ≤ c at sm
    unfold price Strong.K
    omega
  rw [depth_ex] at sm
  have f : price T ≤ Strong.K := by
    change depth T + 3 ≤ c at sm
    unfold price Strong.K
    omega
  have k := r.right f
  rw [depth_and] at sm
  have u := k.right (by unfold price Strong.K; omega)
  rw [depth_and] at sm
  have t : price (andF p q) ≤ Strong.K := by unfold price Strong.K; omega
  rw [depth_and] at sm
  have ext := Force.comp (Strong.bind Γ T) (Force.comp (Force.addContext Δ num)
    (Force.comp (Force.addContext (num :: Δ) p) (Force.addContext (p :: num :: Δ) q)))
  have a := body ext (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (Strong.get (.tail _ List.mem_cons_self)) (Strong.get List.mem_cons_self) (by omega) (by omega)
  have b := ((a.inlineProof (Strong.extra p (Strong.extra num (u.right t)))).inlineProof
    (Strong.extra num (u.left t))).inlineProof (r.left f)
  exact Strong.pad (h.exE (q:=.bot) b w (of_decide_eq_true rfl)) (by omega)

theorem openBound {t : Arg B} {p q : Form (N::B)}
    (h : Strong.Pf Γ (test s f (exLt t (.conj p q))) 0)
    (sm : depth (test s f (exLt t (.conj p q))) ≤ c) (hc : c ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x, AddSeed.Pf Δ (number x) 0 →
      Strong.Pf Δ (test s.bind (Fin.cases x (g ∘ f)) p) 0 →
      Strong.Pf Δ (test s.bind (Fin.cases x (g ∘ f)) q) 0 →
      depth (test s.bind (Fin.cases x (g ∘ f)) p) ≤ c →
      depth (test s.bind (Fin.cases x (g ∘ f)) q) ≤ c → Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+240) := by
  let a := SetArithmetic.formula S s.bind (RawEndpoint.lt MatrixEval.Limited.top (shift t))
  let b := SetArithmetic.formula S s.bind p
  let u := SetArithmetic.formula S s.bind q
  have v : test s f (exLt t (.conj p q)) =
      ex (andF (number 0)
        (andF (rename (Fin.cases 0 (Fin.succ ∘ f)) a)
          (andF (test s.bind (Fin.cases 0 (Fin.succ ∘ f)) p)
            (test s.bind (Fin.cases 0 (Fin.succ ∘ f)) q)))) := by
    change rename f (ex (andF (number 0) (andF a (andF b u)))) = _
    rw [Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and,Line.rename_and]
    rfl
  rw [v] at h sm
  exact readBody h sm hc (fun i => body i 0)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end

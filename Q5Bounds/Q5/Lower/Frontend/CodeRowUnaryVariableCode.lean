import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryNoReplace
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBound
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedOne

/-! # Evaluating both codes in a variable comparison

The arithmetical pairing proof and the semantic label use the same
output number. Likewise the register plus the literal one is the same
number as the successor used to shift a free-variable index.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Logic.Special.Counter (Output Issue contextAt remainingPrice chooseLabel)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MP.Witness.Reach (Base)
open Strong (Pf pad extra get)
open Recognize (site)
open private Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n}
  {Q : HF.Formula n} {z i k a b h N L R c v l M : Fin n} {α β : E}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

open DecoderArithmetic.Values (num carry)
open private Calc.fromOne from Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedOne

theorem atVariableTag (A : Base Γ) (small : j ≤ 2)
    (arg : Tree Γ t.slots f t.reg α i 2) (size : depth Q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ a, AddSeed.Pf Δ (number a) 0 →
      Pf Δ (tagged j a (g i)) 0 →
      Tree Δ t.slots (g ∘ f) t.reg (MatrixEval.Coding.pair (.lit j) α) a 3 →
      Pf Δ (rename g Q) d) : Pf Γ Q (d+10000) := by
  let neg := Q.imp .bot
  have s := Force.addContext Γ neg
  have no : Pf (neg::Γ) .bot (d+9900) := by
    refine pad (chooseLabel (j:=j) (d:=d+4000) (Q:=.bot) (A.map s) (by omega)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro u Δ g e h nh lit
    let se := Force.comp s e
    change Pf Δ .bot _
    refine pad (Logic.Special.Counter.join (d:=d+700) (A.map se)
      (AddSeed.pad nh (by decide)) (num se arg.numeric) ?_) (by omega)
    intro Θ r na pair
    have tag := carry r lit
    rw [Line.rename_num] at tag
    let T := tagged j 0 (g i).succ
    have proof := Rejection.Gate.taggedAt (k:=j) (t:=h.succ) (by omega)
      (tag.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
      (pair.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    have v := Force.addContext Θ T
    have w := Force.comp e (Force.comp r v)
    have m := Force.comp s w
    have out := body m 0 (AddSeed.extra T na) (get List.mem_cons_self)
      (Tree.node (AddSeed.extra T (AddSeed.pad na (by decide)))
        (AddSeed.extra T (AddSeed.pad pair (by decide)))
        (.lit (num (Force.comp r v) (AddSeed.pad nh (by decide))) (by omega)
          (AddSeed.extra T (AddSeed.pad tag (by decide)))) (arg.map m))
    have nn := Strong.carry w (get (Γ:=neg::Γ) (p:=neg) (d:=0) List.mem_cons_self)
    unfold neg at nn
    rw [rename,rename] at nn
    exact pad ((Strong.ap nn out).inlineProof proof) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Strong.K,neg,depth]
  omega

theorem atVariable (A : Base Γ) (small : j ≤ 1)
    (arg : Tree Γ t.slots f t.reg α i 2) (size : depth Q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ a, AddSeed.Pf Δ (number a) 0 →
      Pf Δ (tagged j a (g i)) 0 →
      Tree Δ t.slots (g ∘ f) t.reg (MatrixEval.Coding.pair (.lit j) α) a 3 →
      Pf Δ (rename g Q) d) : Pf Γ Q (d+10000) :=
  atVariableTag (t:=t) A (by omega) arg size body

def nextIndex := MatrixEval.Table.plus (.var 16) (.lit 1)

theorem atNextIndex (A : Base Γ)
    (arg : Tree Γ t.slots f t.reg α i 1) (size : depth Q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ k, Pf Δ (successor (g i) k) 0 →
      Tree Δ t.slots (g ∘ f) t.reg (MatrixEval.Table.plus α (.lit 1)) k 2 →
      Pf Δ (rename g Q) d) : Pf Γ Q (d+40000) := by
  let neg := Q.imp .bot
  have s := Force.addContext Γ neg
  have no : Pf (neg::Γ) .bot (d+39900) := by
    refine pad (chooseLabel (j:=1) (d:=d+36000) (Q:=.bot) (A.map s) (by decide)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro u Δ g e h nh lit
    let se := Force.comp s e
    change Pf Δ .bot _
    refine pad (Logic.Special.Counter.add (d:=d+30000) (A.map se)
      (num se arg.numeric) (AddSeed.pad nh (by decide)) ?_) (by omega)
    intro Θ r na sum
    have tag := carry r lit
    rw [Line.rename_num] at tag
    let T := successor (g i).succ 0
    have proof := Calc.fromOne (A.map (Force.comp se r)).facts sum tag
    have v := Force.addContext Θ T
    have w := Force.comp e (Force.comp r v)
    have m := Force.comp s w
    have out := body m 0 (get List.mem_cons_self)
      (Tree.add (AddSeed.extra T (AddSeed.pad na (by decide)))
        (AddSeed.extra T (AddSeed.pad sum (by decide))) (arg.map m)
        (.lit (num (Force.comp r v) (AddSeed.pad nh (by decide))) (by decide)
          (AddSeed.extra T (AddSeed.pad tag (by decide)))))
    have nn := Strong.carry w (get (Γ:=neg::Γ) (p:=neg) (d:=0) List.mem_cons_self)
    unfold neg at nn
    rw [rename,rename] at nn
    exact pad ((Strong.ap nn out).inlineProof
      (proof.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Strong.K,neg,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end

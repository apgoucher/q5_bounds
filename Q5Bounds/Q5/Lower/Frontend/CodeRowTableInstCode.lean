import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBound
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicOutput

/-! # Producing a variable code for the two substitution-specific clauses

The table label is zero for terms. The separate tag of the variable
is one for a free index and zero for a bound index.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open Alignment (Directory)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic.Values (num carry)
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i r w : Fin n} {erase insert : Bool}

variable {Q : HF.Formula n}

theorem variableCode (A : Base Γ) (hk : k ≤ 1)
    (arg : Tree Γ t.slots f t.reg (.var j) i 3) (size : depth Q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ h a, AddSeed.Pf Δ (number h) 0 →
      AddSeed.Pf Δ (numeralF h 0) 0 → AddSeed.Pf Δ (number a) 0 →
      Pf Δ (tagged k a (g i)) 0 →
      Tree Δ t.slots (g ∘ f) t.reg (pair (.lit k) (.var j)) a 3 →
      Pf Δ (rename g Q) d) : Pf Γ Q (d+60000) := by
  have ni : AddSeed.Pf Γ (number i) 512 := by cases arg with | reg _ nx => exact nx
  have index : Tree Γ t.slots f t.reg (.var j) i 2 := by
    cases arg with | reg h nx => exact .reg h nx
  let neg := Q.imp .bot
  have s := Force.addContext Γ neg
  have no : Pf (neg::Γ) .bot (d+59000) := by
    refine pad (chooseLabel (j:=0) (d:=d+57000) (Q:=.bot) (A.map s) (by decide)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro u Δ g e h nh zero
    let se := Force.comp s e
    refine pad (chooseLabel (j:=k) (d:=d+47000) (Q:=.bot) (A.map se) (by omega)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro m Ξ f' e' t nt label
    have prev := Force.comp se e'
    refine pad (join (d:=d+100) (A.map prev) (AddSeed.pad nt (by decide)) (num prev ni) ?_)
      (by omega)
    intro Θ j' na prod
    have z := carry j' label
    rw [Line.rename_num] at z
    let P := tagged k 0 (f' (g i)).succ
    have tag := Rejection.Gate.taggedAt (k:=k) (t:=t.succ) (by omega)
      (z.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
      (prod.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    have c := Force.addContext Θ P
    have j₁ := Force.comp e' (Force.comp j' c)
    have l := Force.comp e j₁
    have m₁ := Force.comp s l
    have nh' := num j₁ nh
    have na' := AddSeed.extra P na
    have z' := carry j₁ zero
    rw [Line.rename_num] at z'
    have code := body m₁ (f' h).succ 0 nh' z' na' (Strong.get List.mem_cons_self)
      (Tree.node (AddSeed.pad na' (by decide)) (AddSeed.pad (AddSeed.extra P prod) (by decide))
        (.lit (AddSeed.pad (AddSeed.extra P (num j' nt)) (by decide)) (by omega)
          (AddSeed.pad (AddSeed.extra P z) (by decide))) (index.map m₁))
    have nn := Strong.carry l (Strong.get (Γ:=neg::Γ) (p:=neg) (d:=0) List.mem_cons_self)
    unfold neg at nn
    rw [rename,rename] at nn
    exact pad ((Strong.ap nn code).inlineProof tag) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Strong.K,neg,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

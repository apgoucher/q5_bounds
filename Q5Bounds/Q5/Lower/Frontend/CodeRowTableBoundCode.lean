import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBase

/-! # The code for a bound variable in the current scanner row

Pair the literal zero with the live index. The same pairing witness
both proves the semantic tag and builds its evaluated arithmetic tree.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MP.Witness.Reach (Base)
open Trail (Stage)
open Calc (Tree)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open SetArithmetic (rename)
open GraphKit (depth)
open DecoderArithmetic.Values (carry num)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {i : Fin n} {Q : HF.Formula n}

theorem atBoundCode (A : Base Γ) (arg : Tree Γ t.slots f t.reg (.var 16) i 3)
    (size : depth Q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ h a, AddSeed.Pf Δ (number h) 0 →
      AddSeed.Pf Δ (numeralF h 0) 0 → AddSeed.Pf Δ (number a) 0 →
      Pf Δ (tagged 0 a (g i)) 0 →
      Tree Δ t.slots (g ∘ f) t.reg (Trail.Stage.Clause.bnd (.var 16)) a 3 →
      Pf Δ (rename g Q) d) : Pf Γ Q (d+50000) := by
  have ni : AddSeed.Pf Γ (number i) 512 := by cases arg with | reg _ nx => exact nx
  have index : Tree Γ t.slots f t.reg (.var 16) i 2 := by
    cases arg with | reg h nx => exact .reg h nx
  let neg := Q.imp .bot
  have s := Force.addContext Γ neg
  have no : Pf (neg::Γ) .bot (d+49000) := by
    refine pad (chooseLabel (j:=0) (d:=d+47000) (Q:=.bot) (A.map s) (by decide)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro u Δ g e h nh zero
    let se := Force.comp s e
    change Pf Δ .bot _
    refine pad (join (d:=d+100) (A.map se) (AddSeed.pad nh (by decide)) (num se ni) ?_)
      (by omega)
    intro Θ j na pair
    have z := carry j zero
    rw [Line.rename_num] at z
    let P := tagged 0 0 (g i).succ
    have tag := Rejection.Gate.taggedAt (k:=0) (t:=h.succ) (by decide)
      (z.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
      (pair.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    have c := Force.addContext Θ P
    have l := Force.comp e (Force.comp j c)
    have k := Force.comp s l
    have nh' := AddSeed.extra P (num j nh)
    have na' := AddSeed.extra P na
    have z' := AddSeed.extra P z
    have code := body k h.succ 0 nh' z' na' (Strong.get List.mem_cons_self)
      (Tree.node (AddSeed.pad na' (by decide)) (AddSeed.pad (AddSeed.extra P pair) (by decide))
        (.lit (AddSeed.pad nh' (by decide)) (by decide) (AddSeed.pad z' (by decide)))
        (index.map k))
    have nn := Strong.carry l (Strong.get (Γ:=neg::Γ) (p:=neg) (d:=0) List.mem_cons_self)
    unfold neg at nn
    rw [rename,rename] at nn
    exact pad ((Strong.ap nn code).inlineProof tag) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Strong.K,neg,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end

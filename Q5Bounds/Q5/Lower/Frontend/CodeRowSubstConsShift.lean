import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignNext
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushCut
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialLive

/-! # Producing a shifted assignment at the precise length of a vector

The length of a nonempty vector is already known. Instantiate the
assignment induction directly at that length to keep the quantitative
cost of the vector step close to the cost of its induction step.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open Rejection.Term (tripleMap)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open MP.Witness.Reach (Base)
open Rejection.Trail (Fits done)
open DecoderArithmetic.Values (closedMap)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open Rejection.Probe.Logic.Refl (terms)
open Rejection.Probe.Logic.Special.Alignment (free freeMap same sameMap sameSize sameIntro sameUse)
open Alignment (Shifted)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {U T N v i j a b c p w t s x y z q u h r : Fin n} {f : Fin 17 → Fin n}
  {Q : HF.Formula n}

open Alignment (assignAt assignTest assignByInduction beginAssignment splitAssignment markedNotPair)
open private Alignment.extendAssignment from Q5Bounds.Q5.Lower.Frontend.CodeRowShiftBuild

private theorem shiftExact (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (live : Pf Γ (.mem t (f (site 2))) 8192) (head : Pf Γ (.mem h (f (site 2))) 0)
    (ni : Pf Γ (number i) 512) :
    Pf Γ (assignAt (f (site 2)) (f (site 4)) t h i) (2^237+2000) := by
  have A := lookupBase.map scope
  have G := decoderGround.map scope
  refine assignByInduction (d:=2^237) G (paid.tests assignTest (.tail _ List.mem_cons_self)) ni ?_ ?_
  · intro m Δ g e z o nz
    exact pad (beginAssignment (G.map e) (closedMap e paid.adjoin) o nz
      (g (f (site 4))) (g t) (g h)) (by decide)
  intro m Δ g e z j next nz _ ih
  exact Alignment.extendAssignment (A.map e) (G.map e)
    ((paid.map e).tests _ List.mem_cons_self) (closedMap e paid.adjoin)
    (terms (Force.comp scope e)) (carry e live) (pad (carry e head) (by decide)) next nz ih

theorem atShift (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (live : Pf Γ (.mem t (f (site 2))) 8192) (head : Pf Γ (.mem h (f (site 2))) 0)
    (nx : Pf Γ (number x) 512) (succ : Pf Γ (successor x i) 0)
    (small : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s,
      Shifted Δ (g (f (site 2))) (g (f (site 4))) (g t) (g h) s (g i) →
      Pf Δ (rename g Q) d) :
    Pf Γ Q (max (2^237+2000) d + 4000) := by
  let X := number x
  let Y := successor x i
  let I := number i
  have r := AddAdvance.isSuccNumber ((((decoderGround.map scope).env).push X).push Y)
    (x:=x) (a:=i) (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have ni := ((r.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra X succ)).inlineProof nx
  let k := Force.addContext Γ I
  have out := shiftExact (Force.comp scope k) (paid.map k) (extra I live) (extra I head)
    (i:=i) (get List.mem_cons_self)
  have src := out.inlineProof ni
  refine pad (splitAssignment (d:=348+d) (P:=Q) src small ?_) (by omega)
  intro m Δ g e s us mark graph
  let R := (Lookup.pair s).imp .bot
  let j := Force.comp e (Force.addContext Δ R)
  let ctx := Force.comp scope j
  have F : Shifted (R::Δ) (g (f (site 2))) (g (f (site 4))) (g t) (g h) s (g i) :=
    ⟨lookupBase.map ctx,decoderGround.map ctx,closedMap j paid.adjoin,terms ctx,
      carry j live,extra R us,extra R graph,get List.mem_cons_self⟩
  exact (body j s F).inlineProof (markedNotPair (lookupBase.map (Force.comp scope e)).facts.data.basis.env mark)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end

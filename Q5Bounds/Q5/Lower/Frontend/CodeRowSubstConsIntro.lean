import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsShift

/-! # Introducing the three universal obligations of a substitution vector -/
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

open Rejection.Probe.Logic.Special.Alignment (freeSize)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem supplyIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ r y, Pf Δ (number r) 0 → Pf Δ (tagged 1 r (g i)) 0 →
    Pf Δ (.mem y (g U)) 0 → Pf Δ (Rejection.Probe.Logic.Special.Alignment.free (g T) (g t) y) 0 →
    Pf Δ (same (g T) (g s) y r (g w)) d) :
    Pf Γ (supply U T s t i w) (d+16) := by
  let P := number (0 : Fin (n+1))
  let Q := tagged 1 (0 : Fin (n+1)) i.succ
  let R := HF.Formula.mem 0 U.succ.succ
  let S := Rejection.Probe.Logic.Special.Alignment.free T.succ.succ t.succ.succ 0
  let H := P :: Γ.map (rename Fin.succ)
  let M := R :: (Q :: H).map (rename Fin.succ)
  let j := Force.comp (bind (Q::H) R) (Force.addContext M S)
  let e := Force.comp (Force.comp (bind Γ P) (Force.addContext H Q)) j
  have code := MP.Tag.mapTag j (k:=1) (c:=0) (x:=i.succ) (get (d:=0) List.mem_cons_self)
  have r := MP.numMap j (a:=0) (get (d:=0) (.tail _ List.mem_cons_self))
  have u := body e 1 0 r code (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := freeSize T.succ.succ t.succ.succ 0
  have ss := taggedSize (j:=1) (by decide) 0 i.succ
  apply u.impI.impI.allI.impI.impI.allI.enlarge _ le_rfl
  simp only [price,Function.comp_apply,id_eq,P,Q,R,S,depth,max_le_iff,DecoderLookup.numberDepth,sameSize,Strong.K]
  omega

theorem settledIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i w, Pf Δ (number i) 0 → Pf Δ (.mem i (g N)) 0 →
    Pf Δ (number w) 0 → Pf Δ (getF (g v) i w) 0 →
    Pf Δ (supply (g U) (g T) (g s) (g t) i w) d) :
    Pf Γ (settled U T N v s t) (d+16) := by
  let P := number (0 : Fin (n+1))
  let Q := HF.Formula.mem 0 N.succ
  let R := number (0 : Fin (n+2))
  let S := getF v.succ.succ 1 0
  let H := P :: Γ.map (rename Fin.succ)
  let M := R :: (Q :: H).map (rename Fin.succ)
  let j := Force.comp (bind (Q::H) R) (Force.addContext M S)
  let e := Force.comp (Force.comp (bind Γ P) (Force.addContext H Q)) j
  have low : Pf (Q::H) Q 0 := get List.mem_cons_self
  have r := MP.numMap j (a:=0) (get (d:=0) (.tail _ List.mem_cons_self))
  have u := body e 1 0 r (carry j low) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := supplySize U.succ.succ T.succ.succ s.succ.succ t.succ.succ 1 0
  have ss := getSize v.succ.succ 1 0
  apply u.impI.impI.allI.impI.impI.allI.enlarge _ le_rfl
  simp only [price,Function.comp_apply,id_eq,P,Q,R,S,depth,max_le_iff,DecoderLookup.numberDepth,Strong.K]
  omega

theorem validIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ t, Pf Δ (.mem t (g U)) 0 →
    Pf Δ (assign (g U) (g T) (g N) (g v) t) d) :
    Pf Γ (valid U T N v) (d+6) := by
  let P := HF.Formula.mem 0 U.succ
  have u := body (bind Γ P) 0 (get List.mem_cons_self)
  have sz := assignSize U.succ T.succ N.succ v.succ 0
  apply u.impI.allI.enlarge _ le_rfl
  simp only [price,P,depth,max_le_iff,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end

import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableMove
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableUnique
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectGuards
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftLive

/-! # In a transitive region, a live value with no internal members is zero. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z E : Fin n}

private def noneIn (U y : Fin n) :=
  HF.Formula.all (.imp (.mem 0 U.succ) (.imp (.mem 0 y.succ) .bot))

private theorem noMember (B : Tag.Supplied Γ G s Λ)
    (ly : Pf Γ (.mem y (s 2)) 0) (h : Pf Γ (noneIn (s 2) y) 0) : Pf Γ (empty y) 200 := by
  let M := HF.Formula.mem 0 y.succ
  let e := Strong.bind Γ M
  have r : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 (s 2).succ) (.imp M .bot)) 2 :=
    h.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have a : Pf (M :: Γ.map (rename Fin.succ)) M 0 := get List.mem_cons_self
  have q := Row.Unary.Lookup.lower (B.map e).ground (pad (carry e ly) (by decide)) a
  exact (ap (ap (extra M r) q) a).impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem noMemberIn (B : Tag.Supplied Γ G s Λ)
    (eq : Pf Γ (.eq y u) (2^231+530000))
    (zero : Pf Γ (numeralF u 0) 0) : Pf Γ (noneIn (s 2) y) (2^232-24) := by
  rw [numeralF] at zero
  let H := HF.Formula.mem 0 (s 2).succ
  let M := HF.Formula.mem 0 y.succ
  let e := Force.comp (Strong.bind Γ H) (Force.addContext _ M)
  have a : Pf (M :: H :: Γ.map (rename Fin.succ)) M 0 := get List.mem_cons_self
  have r : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 u.succ) .bot) 2 :=
    zero.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have l := Order.AtRank.refl (k:=K) (by decide) (B.map e).basis.eq 0
  have z := ap (Order.AtRank.mem (by decide) (B.map e).basis.eq l (carry e eq)) a
  exact (ap (extra M (extra H r)) z).impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem emptyValue (B : Tag.Supplied Γ G s Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (ly : Pf Γ (.mem y (s 2)) 0)
    (zero : Pf Γ (numeralF u 0) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) τ z y) 0) :
    Bi Γ (.all (.imp (.mem 0 (s 2).succ) (.imp (.mem 0 y.succ) .bot)))
      (variableValue (s 2) (s 4) τ z u) K (2^232) := by
  let N := noneIn (s 2) y
  let V := variableValue (s 2) (s 4) τ z u
  have nv : depth N = 3 := rfl
  have vv : depth V = 158 := valueSize ..
  refine .ofProofs ?_ ?_
  · let C := B.map (Force.addContext Γ N)
    have n : Pf (N::Γ) N 0 := get List.mem_cons_self
    have d := noMember C (extra N ly) n
    let Z := numeralF y 0
    have eq := Policy.sameLit (a:=y) (C.basis.map (Force.addContext _ Z)) (by decide)
      (get List.mem_cons_self) (extra Z (extra N zero))
    have h : Pf (N::Γ) Z 200 := by unfold Z;rw [numeralF];exact d
    have r := Order.AtRank.refl (k:=K) (by decide) C.basis.eq z
    have m := valueCongr C.basis (pad r (by decide))
      (pad (eq.inlineProof h) (by decide)) (pad (extra N v) (by decide))
    exact m.impI.enlarge (max_le le_rfl (fit (by change depth (N.imp V) ≤ _;rw [depth,nv,vv];decide))) (by decide)
  · let e := Force.addContext Γ V
    let C := B.map e
    have l : Pf (V::Γ) V 0 := get List.mem_cons_self
    have F : Env (V::Γ) (s 2) (s 4) τ :=
      ⟨C.basis,C.ground,pad C.terms (by decide),pad (extra V live) (by decide)⟩
    have m := uniqueValue F (pad (extra V v) (by decide)) (pad l (by decide))
    have t := noMemberIn C m (extra V zero)
    exact t.impI.enlarge (max_le le_rfl (fit (by change depth (V.imp N) ≤ _;rw [depth,vv,nv];decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard

/-! # Functional lookup for codes chosen independently at the same slot -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

open private Row.Rejection.Probe.Logic.Special.Counter.identify
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard

private theorem alignTriple (A : Base Γ) (r : Pf Γ (.eq x y) 510000)
    (t : Pf Γ (tripleF T x σ u) 0) :
    Pf Γ (tripleF T y σ u) 520000 := by
  have l (z : Fin n) := Order.AtRank.refl (k:=K) (by decide) A.eq z
  have z : Order.AtRank.Agree K Γ (four T x σ u) (four T y σ u) 510010 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨pad (l T) (by decide),pad (l T) (by decide)⟩
    · exact ⟨pad r (by decide),pad (Order.AtRank.symm (by decide) A.eq r) (by decide)⟩
    · exact ⟨pad (l σ) (by decide),pad (l σ) (by decide)⟩
    · exact ⟨pad (l u) (by decide),pad (l u) (by decide)⟩
  have h := Order.AtRank.congr A.eq (tripleF 0 1 2 3)
    (by rw [GuardRewrite.Lookup.tripleDepth];decide) _ _ z (by decide)
  rw [tripleMap,tripleMap,GuardRewrite.Lookup.tripleDepth] at h
  exact pad (ap h t) (by decide)

theorem sameLookup (C : Env Γ U T σ) (nx : Pf Γ (number x) 512)
    (tx : Pf Γ (tagged 0 x i) 0) (ty : Pf Γ (tagged 0 y i) 0)
    (h : Pf Γ (tripleF T x σ u) 0) (v₀ : Pf Γ (tripleF T y σ v) 0) :
    Pf Γ (.eq u v) (2^231+520000) := by
  have l := Row.Unary.Lookup.boundCodeSame C.base ty (pad tx (by decide))
    (Order.AtRank.refl (by decide) C.base.eq i)
  have t := alignTriple C.base (pad l (by decide)) v₀
  let P := tripleF T x σ v
  have A := C.map (Force.addContext Γ P)
  have z := Row.Rejection.Term.variableUnique A.base A.ground A.terms A.live
    (extra P nx) (extra P tx) (by decide) (extra P h) (x:=v) (get List.mem_cons_self)
  exact z.inlineProof t

theorem uniqueValue (C : Env Γ U T σ)
    (h : Pf Γ (variableValue U T σ i u) 3200)
    (l : Pf Γ (variableValue U T σ i v) 3200) :
    Pf Γ (.eq u v) (2^231+530000) := by
  refine pad (withValue (Q:=.eq u v) (d:=2^231+525000) h (of_decide_eq_true rfl) ?_)
    (by decide)
  intro m Δ f e x nx tx t
  have w := carry e l
  rw [valueMap] at w
  refine pad (withValue (Q:=.eq (f u) (f v)) (d:=2^231+520000) w (of_decide_eq_true rfl) ?_)
    (by decide)
  intro o Θ g j y _ ty q
  have t' := carry j t
  rw [tripleMap] at t'
  exact sameLookup (C.map (Force.comp e j)) (Row.MP.numMap j nx) (Row.MP.Tag.mapTag j tx)
    ty t' q

theorem preserveHit (A : Base Γ) (sg : depth good ≤ 1000)
    (yy : Pf Γ (.eq y x) 1000000) (uv : Pf Γ (.eq u v) (2^231+530000))
    (h : Pf Γ (CanHit good 0 y a u) 3200) :
    Pf Γ (CanHit good 0 x a v) (2^231+600000) := by
  have l := Order.AtRank.refl (k:=K) (by decide) A.eq a
  have q : Order.AtRank.Agree K Γ (three y a u) (three x a v) (2^231+530010) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad yy (by decide),pad (Order.AtRank.symm (by decide) A.eq yy) (by decide)⟩
    · exact ⟨pad l (by decide),pad l (by decide)⟩
    · exact ⟨pad uv (by decide),pad (Order.AtRank.symm (by decide) A.eq uv) (by decide)⟩
  have s := canHitSize (n:=3) sg (k:=0) (by decide) 0 1 2
  have p := Order.AtRank.congr A.eq (CanHit good 0 0 1 2)
    (by unfold K;omega) _ _ q (by decide)
  rw [canHitMap,canHitMap] at p
  exact pad (ap p h) (by omega)

theorem sameSource (A : Base Γ) (tag : Pf Γ (tagged 0 x j) 0)
    (sum : Pf Γ (plus i w j) 24) (h : Pf Γ (tagged 0 y k) 3200)
    (s : Pf Γ (plus i w k) 3200) : Pf Γ (.eq y x) 1000000 := by
  let P := tagged 0 y k
  have f := Force.addContext Γ P
  have r := Row.Rejection.Probe.Logic.Special.Counter.identify A s sum
  have t := Row.Unary.Lookup.boundCodeSame (a:=y) (b:=x) (i:=k)
    (A.map f) (get List.mem_cons_self) (pad (extra P tag) (by decide)) (extra P r)
  exact pad (t.inlineProof h) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

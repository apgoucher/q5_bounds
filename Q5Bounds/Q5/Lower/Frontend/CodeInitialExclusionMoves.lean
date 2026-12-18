import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionCandidate

/-! # A dense family of legal prefix moves supplies all the rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (three)
open Force (Site Pf edge checkAt pad ap carry comp carryValid carryEdge)
open DC.First
open HeadForcing.Dependent (History)
open Atoms.EqLogic (eqAt memAt)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Q5Bounds.Choice (solution)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q η Y B F S X T t : Fin n}

def Moves (Γ : List (HF.Formula n)) (w : Site n) (q η T X Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v a i, Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f q)) (2^239) →
      Pf Δ (.mem a (f η)) 24 → Pf Δ (checkAt i a) 24 →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ p s b, Pf Ξ (Force.valid (w.map (g ∘ f)) p) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) p (g v)) (2^238+64) →
          Candidate Ξ (w.map (g ∘ f)) p (g i) (g (f T)) (g (f X)) (g (f Y))
            (g (f B)) (g (f F)) (g (f S)) s b →
          Pf Ξ .bot (2^249+2^245+160)) →
      Pf Δ .bot (2^249+2^247)

theorem Allocated.dense (tab : Allocated Γ w t η q Y B F S T)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (unq : Decide.CheckUnique.Small Γ)
    (vq : Pf Γ (Force.valid w q) 512) (parent : Pf Γ (checkAt t η) 512)
    (moves : Moves Γ w q η T X Y B F S) : Dense Γ w q η B X T := by
  intro m Δ f j v a i vv vq' lt ck answer
  refine moves j v a i vv vq' lt ck ?_
  intro k Ξ g l p s b vp pv row
  have jl := comp j l
  have o := O.map jl
  have pp := pad (ap (o.refl p) vp) (by decide : _ ≤ 2^239)
  refine Foundation.witness (k:=2^249+2^245) row.member (pad vp (by decide)) pp ?_
  intro d Θ h r z y vz zp act eq
  have lr := comp l r
  have all := comp jl r
  have vv₁ := carryValid lr vv
  have vp₁ := carryValid r vp
  have vq₁ := carryValid all vq
  have pv₁ := carryEdge r pv
  have vq₂ := carryEdge lr vq'
  have zv := chainJoin (O.map all) vv₁ vp₁ vz zp pv₁
  have zq := chainJoin (O.map all) vq₁ vv₁ vz zv vq₂
  have ck₁ := carryCheck lr ck
  have z₀ : Pf Θ (ex (empty 0)) 512 := carry all zero
  have proof := (row.map r).realize (a:=h (g a)) (tab.map all) (A.map all) (O.map all) (E.map all)
      (carryPair all pair) z₀ (Decide.CheckUnique.Small.map unq all)
      vp₁ vz (pad zp (by decide)) (pad zq (by decide)) (carryCheck all parent)
      (pad (carry lr lt) (by decide)) (pad ck₁ (by decide)) act eq
  exact answer lr z (h s) (h b) vz (pad zv (by decide)) proof

theorem Allocated.solve (tab : Allocated Γ w t η q Y B F S T)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (unq : Decide.CheckUnique.Small Γ)
    (vq : Pf Γ (Force.valid w q) 512) (parent : Pf Γ (checkAt t η) 512)
    (hist : Pf Γ (History w q t X T) (2^249)) (moves : Moves Γ w q η T X Y B F S) :
    Pf Γ (tr q w.carrier w.order (three B X t) solution) (2^250) :=
  Dense.solution (tab.dense A O E pair zero unq vq parent moves) A O E vq parent hist

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

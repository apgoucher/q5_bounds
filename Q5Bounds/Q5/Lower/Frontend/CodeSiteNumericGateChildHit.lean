import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstantSat

/-! # Accessing the table and signed answers of an immediate child -/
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

open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Row.Unary.Alignment (takeBoth)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap)
open Source.Forcing.Decoder (four four_map)
variable {e : Nat} {T S A : Fin n} {R : HF.Formula 5}

theorem withHit (hk : k ≤ 1) (hit : Pf Γ (CanHit (combined Rest.rest) k x y z) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ W, Pf Δ (finite W) 24 → Pf Δ (accepts (combined Rest.rest) W) 24 →
      Pf Δ (entryF k W (g x) (g y) (g z)) 36 → Pf Δ .bot d) :
    Pf Γ .bot (e+d+200) := by
  have sg := Prefix.sizeGood.trans (show 330 ≤ 1000 by decide)
  refine pad (takeBoth (d:=d+100) (Q:=.bot) hit
    ((canHitSize sg hk ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ i f r
  refine pad (takeBoth (d:=d) (Q:=.bot) f ((canSize sg ..).trans (by decide))
    (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ j member ok
  have sm : price (andF (finite (0 : Fin (n+2))) (accepts (combined Rest.rest) 0)) ≤ K := by
    have s : depth (finite (0 : Fin (n+2))) ≤ 100 := of_decide_eq_true rfl
    apply fit
    rw [depth_and,accepts,depth_rename]
    omega
  apply go (Force.comp i j) 0 (ok.left sm) (ok.right sm)
  have t := carry j r
  rw [indexMap] at t
  refine Fits.some (d:=24) 1 ?_ ((entrySize hk ..).trans (by decide))
  rw [Line.rename_and,indexMap,rename]
  exact (done member).and (done t)

theorem childSigns (sr : depth R ≤ 3000)
    (gr : Ground Γ U)
    (law : Pf Γ (Strong.law (test (combined Rest.rest) R) A S (four H U T D)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0)
    (zero : Pf Γ (numeralF z 0) 0)
    (nx : Pf Γ (number x) 0) (nb : Pf Γ (number b) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (grammar : Pf Γ (entryF 1 S N z x) 0) (emission : Pf Γ (entryF 1 H z x b) 0)
    (ls : Pf Γ (.mem σ U) 0) (a : Pf Γ (Assigned (combined Rest.rest) T σ N z y) 0) :
    Pf Γ (signed (combined Rest.rest) U D x b σ y o) 8200 := by
  have sg := Prefix.sizeGood.trans (show 330 ≤ 1000 by decide)
  have sm := signedSize sg U D x b σ y o
  refine withEntry (d:=5200) (k:=1) (by decide) grammar (sm.trans (by decide)) ?_
  intro m Δ f i w p r v _ hit addr
  have e := carry i emission
  rw [entryMap] at e
  refine withEntry (d:=2200) (k:=1) (by decide) e
    (by rw [depth_rename];exact sm.trans (by decide)) ?_
  intro l Ξ h u t k a' b' _ hit' addr'
  have step := Force.comp i u
  have c := carry step law
  rw [Strong.renameLaw,four_map] at c
  have x' := carry step a
  rw [assignedMap] at x'
  rw [Line.rename_comp,signedMap]
  exact answers sg sr (gr.map step) c (carry step nN).arithmetic (carry step nz).arithmetic
    (Row.MP.Tag.mapLit step zero).arithmetic (carry step nx).arithmetic (carry step nb).arithmetic
    (carry step ny).arithmetic (carry step no).arithmetic ⟨h w,h p,h r,h v,addr.map u,carry u hit⟩
    ⟨t,k,a',b',addr',hit'⟩ (carry step ls) x'

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end


import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPayments
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRespond
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingHits

/-! # Reduction of path reflection to a listing of the old children

The remaining graph construction may strengthen the starting condition.
It supplies the later range, an ordinal listing of its elements, and
availability of a move for every proper history over the later range.
There is no requirement on the listing away from the chosen range. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

structure Data (Γ : List (HF.Formula n)) (w : Site n) (v η B X Y F S σ : Fin n) : Prop where
  len : Pf Γ (checkAt S σ) 512
  ord : Pf Γ (ordinalFormula σ) 512
  single : Pf Γ (tr v w.carrier w.order (three F S Y) (functional 0)) (2^247)
  range : Pf Γ (contains w v Y X) (2^247)
  answers : Answers Γ w v η Y B
  indexed : Indexed Γ w v Y F σ

def Accept (Γ : List (HF.Formula n)) (w : Site n) (q η B X : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v Y F S σ, Pf Δ (Force.valid (w.map f) v) 512 →
      Pf Δ (edge (w.map f) v (f q)) (2^249) →
      Data Δ (w.map f) v (f η) (f B) (f X) Y F S σ →
      Pf Δ .bot (2^250+1400)

theorem accept {κ : Fin n}
    (C : Short.Rules Γ w) (site : SiteAt Γ w.carrier w.order κ)
    (r : Ready Γ rules) (paid : Ready Γ auxiliary)
    (o : Pf Γ (ordinalFormula η) 512) (ck : Pf Γ (checkAt t η) 512)
    (done : Finish Γ w q t η B X) : Accept Γ w q η B X := by
  intro m Δ f k v Y F S σ vv vq data
  have D := C.map k
  obtain ⟨a,b,c,cmp⟩ := resources (paid.map k)
  have K := comparisonInputs (site.map k) (r.map k) cmp
  have o' := carry k o
  rw [Order.Compose.renOrd] at o'
  have final : Finish Δ (w.map f) (f q) (f t) (f η) (f B) (f X) := by
    intro l Ξ g h
    exact done (comp k h)
  exact fromHits D vv (r.map k) a b c o' (Decide.carryCheck k ck) K
    data.len data.ord data.single data.range (hits D vv data.answers data.indexed) vq final

/-- Only the image range, its enumeration and history transfer remain
as graph inputs. The path and all truncations are supplied internally. -/
def Enumeration (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Ready Γ rules → Ready Γ auxiliary →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex GraphKit.Orders.both (f 5)) (2^241) →
    ∀ p t η r x C B T C' B' r' x' q,
    LocalFailure Γ (f 1) (f 5) p t η r x C B T →
    Images Γ (f 0) C B r x (f 6) C' B' r' x' →
    SiteAt Γ C B (f 5) → SiteAt Γ C' B' (f 6) →
    Pf Γ (.mem q C) 0 → Pf Γ (entry B q p) (2^239+32) →
    Pieces Γ q C B r x t →
    Short.Rules Γ ⟨C,B,q⟩ → Short.Rules Γ ⟨C',B',q⟩ →
    Pf Γ (.mem q C') 0 → Accept Γ ⟨C',B',q⟩ q η r' x' →
    Pf Γ .bot (2^250+2^248)

theorem listing (a : Enumeration Φ) : Listing (checked (payments ++ Φ)) := by
  intro n Γ f i r c ord p t η R x C B T C' B' R' x' q z im low high v qp parts A H valid reply
  have j : Force.extend f (payments ++ Φ) Γ := fun _ h => i _ (.tail _ h)
  have k : Force.extend f Φ Γ := fun _ h => j _ (List.mem_append_right _ h)
  have h : Ready Γ auxiliary := (GroundRules.ready auxiliary Φ).map j
  have P := useChecks i r c.upper.eq c.upper.pairs A (low.pre q)
  have Q := useChecks i r c.upper.eq c.upper.pairs H (high.pre q)
  have o := Order.Compose.ordinalDown (c.toCore.ord c.first) z.shorter
  exact a k r h c ord p t η R x C B T C' B' R' x' q z im low high v qp parts P Q valid
    (accept Q high r h (pad o (by decide)) (pad z.check (by decide)) reply)

theorem ofEnumeration (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K)
    (len : Φ.length ≤ 2^233) (stable : Stable Φ) (a : Enumeration Φ) : DC.Exclusion :=
  withPayments s cost len stable (listing a)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end

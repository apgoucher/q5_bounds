import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReserve
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionMap

/-! # What the old image must supply

Each active name in the chosen range must be traced to a literal child
of the original range. This condition makes no reference to the listing,
its ordinal length or any bound on the rank of the image name. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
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

  {E x v κ W R L l M C C' B' r T : Fin n}

open GraphKit.Orders (coordinateF inLevelF dep_in)
open Force (get carryEdge)
open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

def Certifies (Γ : List (HF.Formula n)) (w : Site n) (Y E x : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p b, Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) p b (f Y)) 512 →
      ∀ {d : Nat},
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ u t, Pf Ξ (entry (g (f E)) u (g b)) (2^246) →
          Pf Ξ (entry (g (f x)) u t) (2^246) → Pf Ξ .bot d) →
      Pf Δ .bot (max d (2^246)+2^243)

theorem Certifies.map (z : Certifies Γ w Y E x) (k : Force.extend f Γ Δ) :
    Certifies Δ (w.map f) (f Y) (f E) (f x) :=
  fun j => z (comp k j)

def Receive (Γ : List (HF.Formula n)) (w : Site n) (q η B X E x : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v Y, Pf Δ (Force.valid (w.map f) v) 512 →
      Pf Δ (edge (w.map f) v (f q)) (2^249) →
      Pf Δ (contains (w.map f) v Y (f X)) (2^247) →
      Coverage.Answers Δ (w.map f) v (f η) Y (f B) →
      Certifies Δ (w.map f) Y (f E) (f x) → Pf Δ .bot (2^250+2^246)

theorem Receive.map (a : Receive Γ w q η B X E x) (k : Force.extend f Γ Δ) :
    Receive Δ (w.map f) (f q) (f η) (f B) (f X) (f E) (f x) :=
  fun j => a (comp k j)

def Image (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Ready Γ rules → Ready Γ Coverage.auxiliary →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex GraphKit.Orders.both (f 5)) (2^241) →
    ∀ p t η r x C B T C' B' r' x' q,
    LocalFailure Γ (f 1) (f 5) p t η r x C B T →
    Images Γ (f 0) C B r x (f 6) C' B' r' x' →
    SiteAt Γ C B (f 5) → SiteAt Γ C' B' (f 6) →
    Pf Γ (.mem q C) 0 → Pf Γ (entry B q p) (2^239+32) →
    Pieces Γ q C B r x t →
    Short.Rules Γ ⟨C,B,q⟩ → Short.Rules Γ ⟨C',B',q⟩ →
    Pf Γ (.mem q C') 0 → Receive Γ ⟨C',B',q⟩ q η r' x' (f 0) x →
    Pf Γ .bot (2^250+2^248)

theorem receiveAt (go : Coverage.Accept Γ w q η B X)
    (vv : Pf Γ (Force.valid w v) 512) (vq : Pf Γ (edge w v q) (2^249))
    (ck : Pf Γ (checkAt S σ) 512) (ord : Pf Γ (ordinalFormula σ) 512)
    (single : Pf Γ (tr v w.carrier w.order (three F S Y) (functional 0)) (2^249))
    (sub : Pf Γ (contains w v Y X) (2^247))
    (ans : Coverage.Answers Γ w v η Y B)
    (idx : Coverage.Indexed Γ w v Y F σ) : Pf Γ .bot (2^250+1404) := by
  let P := tr v w.carrier w.order (three F S Y) (functional 0)
  have k := Force.addContext Γ P
  have sz : depth P ≤ 600 :=
    (forceDepth (functional (0 : Fin 3)) v w.carrier w.order (three F S Y)).trans (by decide +kernel)
  have a : Coverage.Answers (P :: Γ) w v η Y B := fun j => ans (comp k j)
  have b : Coverage.Indexed (P :: Γ) w v Y F σ := fun j => idx (comp k j)
  refine pad (Exclusion.cut single sz (go k v Y F S σ (Order.extra P vv)
    (Order.extra P vq) ?_)) (by decide)
  exact ⟨Order.extra P ck,Order.extra P ord,get List.mem_cons_self,Order.extra P sub,a,b⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end

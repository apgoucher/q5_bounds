import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingCover
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFunctional
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingRange

/-! # Constructing a shorter listing in the inductive step -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open HeadForcing.Dependent (History)
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open GroundRules (Ready)
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q η Y B F S T t X : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

namespace Coverage
/-- The two remaining local obligations after the common listing has been
chosen. Functionality is used only at the current checked length. Respond
operates at an arbitrary stronger condition, using a completed history. -/
def FunctionAt (Γ : List (HF.Formula n)) (w : Site n) (q η Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i T, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Allocated Δ (w.map f) i a (f q) (f Y) (f B) (f F) (f S) T →
      Pf Δ (tr (f q) (f w.carrier) (f w.order) (three T i (f Y)) (functional 0)) (2^248+2^247)

local notation "J₀" => (2^249+2^246)
def Respond (Γ : List (HF.Formula n)) (w : Site n) (q η Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i T v, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Covered Δ (w.map f) (f q) a (f Y) (f B) (f F) (f S) →
      Allocated Δ (w.map f) i a (f q) (f Y) (f B) (f F) (f S) T →
      Pf Δ (History (w.map f) (f q) i (f Y) T) (2^248+2^247+10214) →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f q)) 0 →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ p b, Pf Ξ (Force.valid (w.map (g ∘ f)) p) 512 →
         Pf Ξ (edge (w.map (g ∘ f)) p (g v)) (2^239) →
         Pf Ξ (legalAt (w.map (g ∘ f)) p (g T) (g i) (g (f Y)) (g (f B)) (g (f F)) (g (f S))) J₀ →
         Pf Ξ (pickAt (w.map (g ∘ f)) p (g T) b (g (f Y)) (g (f B)) (g (f F)) (g (f S))) J₀ →
         Pf Ξ .bot (J₀+6500)) →
      Pf Δ .bot (2^249+2^247)

theorem advance (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ready : GroundRules.Ready Γ rules)
    (fn : FunctionAt Γ w q η Y B F S) (r : Respond Γ w q η Y B F S) :
    Step Γ w q η Y B F S := by
  intro m Δ f j a i ae ci cov
  let σ : Fin 5 → Fin m := Fin.cases i (tail (f B) (f F) (f S) (f Y))
  refine pad (regularEx (P:=resultF) (σ:=σ) (d:=J₀+6000) (e:=2^249+2^247+1500)
    (C.O.map j) (presentDepth.trans (by decide)) ?_) (by decide)
  intro k Ξ g h v vv low deny
  have all := comp j h
  have R := ready.map all
  have M := C.map all
  refine pad (allocate (d:=2^249+2^247) R (.head _) (w.map (g ∘ f)) (g i) (g a)
    (g (f q)) (g (f Y)) (g (f B)) (g (f F)) (g (f S)) M.E M.pair
    (unions R) (pwr R) M.zero ?_) (by decide)
  intro l Θ u d T tab
  have c := comp h d
  have jj := comp j c
  have ck := Decide.carryCheck c ci
  have pre : Covered Θ (w.map ((u ∘ g) ∘ f)) (u (g (f q))) (u (g a))
      (u (g (f Y))) (u (g (f B))) (u (g (f F))) (u (g (f S))) := cov.map c
  have rel := carry c ae
  have arg := fn jj (u (g a)) (u (g i)) T rel ck tab
  have live := carryValid jj vq
  have hist := tab.history (C.map jj) live (pad ck (by decide)) pre arg
  refine r jj (u (g a)) (u (g i)) T (u v) rel ck pre tab hist (carryValid d vv)
    (carryEdge d low) ?_
  intro m' Γ' f' b p x vp pv lead picked
  have K := C.map (comp jj b)
  have yes := publish K vp (choose K.A K.O vp lead picked)
  refine pad (deny (comp d b) p vp pv ?_) (by decide)
  unfold σ
  rw [rowMap]
  exact pad yes (by decide)

/-- Move generation only needs to return the legal choices at single
checked indices. The history proof at the full length is automatic. -/
def Prefixes (Γ : List (HF.Formula n)) (w : Site n) (q t η X Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ T, Covered Δ (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) →
      Allocated Δ (w.map f) (f t) (f η) (f q) (f Y) (f B) (f F) (f S) T →
      Moves Δ (w.map f) (f q) (f η) T (f X) (f Y) (f B) (f F) (f S)

end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

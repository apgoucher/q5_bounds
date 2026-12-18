import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingAdvance
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryUnique

/-! # The same least-index law supplies functionality for every shorter listing -/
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

theorem Coverage.byLeast (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (o : Pf Γ (ordinalFormula η) 512) (paid : Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S) :
    Coverage.FunctionAt Γ w q η Y B F S := by
  intro m Δ f j a i R ae _ tab
  have oo := carry j o
  rw [Order.Compose.renOrd] at oo
  have oa := Order.Compose.ordinalDown oo ae
  let k := Force.addContext Δ (ordinalFormula a)
  have jk := comp j k
  have N := C.map jk
  have vv := carryValid jk vq
  have same : UniqueLegal (ordinalFormula a :: Δ) (w.map f) (f q) a (f Y) (f B) (f F) (f S) :=
    uniqueLegal N vv (get List.mem_cons_self) (paid.map jk) (u.map jk)
  have pf := Single.force ((tab.map k).single N vv same (u.map jk)) N.O vv i (f Y)
  exact pad (pf.inlineProof oa) (by decide)

/-- The listing required at the original length has the original range.
The forced range condition is used only after constructing its history. -/
theorem Allocated.exactHistory (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (paid : Ready Γ [coordinateRule]) (u : UniquePick Γ w q Y B F S)
    (o : Pf Γ (ordinalFormula η) 512) (ck : Pf Γ (checkAt t η) 512)
    (cov : Covered Γ w q η Y B F S)
    (sub : Pf Γ (contains w q Y X) (2^247)) :
    Pf Γ (History w q t X T) (2^249) := by
  have fn := Single.force (tab.single C vq (uniqueLegal C vq o paid u) u) C.O vq t Y
  have hist := tab.history C vq ck cov (pad fn (by decide))
  exact pad (growHistory C.O vq vq (ap (C.O.refl q) vq) sub hist) (by decide)

namespace Coverage

theorem byStep (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (a : Ready Γ rules) (b : Ready Γ [registration]) (paid : Ready Γ [coordinateRule])
    (o : Pf Γ (ordinalFormula η) 512) (u : UniquePick Γ w q Y B F S)
    (r : Respond Γ w q η Y B F S)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Covered Δ w q η Y B F S → Pf Δ .bot d) :
    Pf Γ .bot (max (2^249+2^248+16) d+4) :=
  run b o (advance C vq a (byLeast C vq o paid u) r) body

open Order.Compose.Joint.Ordinals (Inputs)
/-- Discharge the common checked-listing induction before asking
the caller to allocate its final sequence. -/
theorem finish {p σ : Fin n}
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (a : Ready Γ rules) (b : Ready Γ [registration]) (paid : Ready Γ [coordinateRule])
    (o : Pf Γ (ordinalFormula η) 512) (ck : Pf Γ (checkAt t η) 512)
    (K : Inputs Γ) (len : Pf Γ (checkAt S σ) 512) (ol : Pf Γ (ordinalFormula σ) 512)
    (listed : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^247))
    (sub : Pf Γ (contains w q Y X) (2^247))
    (r : Respond Γ w q η Y B F S) (prolong : Prefixes Γ w q t η X Y B F S)
    (qp : Pf Γ (edge w q p) (2^249)) (done : Finish Γ w p t η B X) :
    Pf Γ .bot (2^250+1400) := by
  have u : UniquePick Γ w q Y B F S := Least.uniquePick C vq K len ol listed
  refine pad (byStep (d:=2^250+1300) C vq a b paid o u r ?_) (by decide)
  intro Δ k cov
  have vk := carryValid k vq
  have qpk := carryEdge k qp
  refine done k q Y F S vk qpk ?_
  intro m Ξ g j T tab
  have path := comp k j
  have oo := carry path o
  rw [Order.Compose.renOrd] at oo
  have vk₁ := carryValid path vq
  have ck₁ := Decide.carryCheck path ck
  have range := carries path sub
  exact ⟨tab.exactHistory (C.map path) vk₁ (paid.map path) (u.map path)
      oo ck₁ (cov.map j) range,
    prolong path T (cov.map j) tab⟩

end Coverage

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

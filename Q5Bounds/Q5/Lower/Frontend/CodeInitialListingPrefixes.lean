import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingProject

/-! # Every earlier legal history agrees with the common listing -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open GroundRules (Ready)
open Decide (carryCheck)
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q η Y B F S T t X p σ : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Allocated.truncates (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ord : Pf Γ (ordinalFormula η) 1024) (paid : Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S) (top : Pf Γ (checkAt t η) 512)
    (cov : Covered Γ w q η Y B F S) : Truncates Γ w q η T Y B F S := by
  intro m Δ f j a i v s lt ci vv vq' legal
  refine Coordinates.agreesAt (C.map j) vv (pad ci (by decide)) ?_
  intro k Ξ g h r b x y vr rv ba cx link
  have both := comp j h
  have o := carry both ord
  rw [Order.Compose.renOrd] at o
  have low := Order.Compose.trans o (carry h lt) ba
  let L := HF.Formula.mem b (g (f η))
  let P := edge (w.map (g ∘ f)) (g v) (g (f q))
  let O := ordinalFormula (g (f η))
  let Θ := P :: L :: O :: Ξ
  have e : Force.extend id Ξ Θ := Atoms.EqLogic.keep
    (fun _ k => .tail _ (.tail _ (.tail _ k)))
  have after := comp h e
  have all := comp both e
  have cj := carryCheck e cx
  have yes := cov all b x (get (.tail _ List.mem_cons_self)) cj
  have cv := carryValid after vv
  have rr := carryValid e vr
  have step := carryEdge e rv
  have prior := carryCheck after ci
  have old := Coordinates.carryLegal after legal
  have got := Short.carryLink e link
  have row := Transfer.project (tab.map all) (C.map all) (carryValid all vq)
    (get (.tail _ (.tail _ List.mem_cons_self))) (paid.map all) (u.map all)
    cv (get List.mem_cons_self) (carryCheck all top) (pad (carry after lt) (by decide))
    (pad prior (by decide)) (pad (carry e ba) (by decide)) (pad cj (by decide))
    old rr step got yes
  have r₁ := row.inlineProof (Order.extra L (Order.extra O (carryEdge h vq')))
  have r₂ := r₁.inlineProof (Order.extra O low)
  exact pad (r₂.inlineProof o) (by decide)

namespace Coverage
open Order.Compose.Joint.Ordinals (Inputs)

theorem prefixes (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ord : Pf Γ (ordinalFormula η) 512) (paid : Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S) (top : Pf Γ (checkAt t η) 512)
    (len : Pf Γ (checkAt S σ) 512) (sub : Pf Γ (contains w q Y X) (2^247)) :
    Prefixes Γ w q t η X Y B F S := by
  intro m Δ f j R cov tab
  have o := carry j ord
  rw [Order.Compose.renOrd] at o
  intro k Ξ g h
  exact movesOf (C.map j) (carryValid j vq) (carryCheck j len) (carries j sub)
    cov (tab.truncates (C.map j) (carryValid j vq) (pad o (by decide))
      (paid.map j) (u.map j) (carryCheck j top) cov) h

/-- All preexisting histories and their dense move proofs are supplied
by this one induction on the common checked length. -/
theorem fromResponses (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (a : Ready Γ rules) (b : Ready Γ [registration]) (paid : Ready Γ [coordinateRule])
    (o : Pf Γ (ordinalFormula η) 512) (ck : Pf Γ (checkAt t η) 512)
    (K : Inputs Γ) (len : Pf Γ (checkAt S σ) 512) (ol : Pf Γ (ordinalFormula σ) 512)
    (listed : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^247))
    (sub : Pf Γ (contains w q Y X) (2^247))
    (r : Respond Γ w q η Y B F S)
    (qp : Pf Γ (edge w q p) (2^249)) (done : Finish Γ w p t η B X) :
    Pf Γ .bot (2^250+1400) :=
  finish C vq a b paid o ck K len ol listed sub r
    (prefixes C vq o paid (Least.uniquePick C vq K len ol listed) ck len sub) qp done

end Coverage

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

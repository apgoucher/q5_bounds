import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingAdvance
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistorySelection

/-! # A legal witness at a checked predecessor gives the matching row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open HeadForcing.Dependent (History openEx)
open HeadForcing.Dependent.Transition
open GraphKit (depth)
open Atoms.EqLogic (memAt)
open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite
open private downBoth from Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFunctional
open Source.Forcing.Realize.Critical (forceDepth)
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q η Y B F S T t X p s v b i : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

def Truncates (Γ : List (HF.Formula n)) (w : Site n) (q η T Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i p s, Pf Δ (.mem a (f η)) 24 → Pf Δ (checkAt i a) 24 →
      Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (edge (w.map f) p (f q)) (2^241) →
      Pf Δ (legalAt (w.map f) p s i (f Y) (f B) (f F) (f S)) (2^245) →
      Pf Δ (tr p (f w.carrier) (f w.order) (three (f T) s i) agrees) (2^249+2^245)

private theorem finishRow
    (legal : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (picked : Pf Γ (pickAt w p s b Y B F S) (2^245))
    (mem : Pf Γ (memAt w p b Y) (2^246))
    (h : Pf Γ (History w p i X s) (2^248))
    (eq : Pf Γ (tr p w.carrier w.order (three T s i) agrees) (2^249+2^245))
    (move : Pf Γ (HeadForcing.Dependent.Link w p B s b) (2^246))
    (pv : Pf Γ (edge w p v) (2^241))
    (done : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (edge w p v) (2^238+64) → Candidate Δ w p i T X Y B F S s b →
      Pf Δ .bot (2^249+2^245+160)) :
    Pf Γ .bot (2^249+2^245+180) := by
  let A := tr p w.carrier w.order (three T s i) agrees
  let L := edge w p v
  have a : depth A ≤ 600 :=
    (forceDepth agrees p w.carrier w.order (three T s i)).trans (by decide +kernel)
  have l : depth L ≤ 600 := (Atoms.EqLogic.edgeDepth w p v).le.trans (by decide)
  let Δ := L :: A :: Γ
  have ext : Force.extend id Γ Δ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have take : ∀ k ∈ Γ, k ∈ Δ := fun _ h => .tail _ (.tail _ h)
  have r := done ext (get List.mem_cons_self)
    ⟨pad (legal.weaken take) (by decide),pad (picked.weaken take) (by decide),
     pad (mem.weaken take) (by decide),h.weaken take,get (.tail _ List.mem_cons_self),
     pad (move.weaken take) (by decide)⟩
  exact pad (Exclusion.cut eq a (Exclusion.cut (Order.extra A pv) l r)) (by decide)

theorem movesOf (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    {σ : Fin n} (ck : Pf Γ (checkAt S σ) 512)
    (sub : Pf Γ (contains w q Y X) (2^247))
    (covered : Covered Γ w q η Y B F S)
    (trunc : Truncates Γ w q η T Y B F S) :
    Moves Γ w q η T X Y B F S := by
  intro m Δ f j v a i vv vq' lt ci answer
  have D := C.map j
  have yes := covered j a i lt ci
  have sm := presentDepth.trans (by decide : 80 ≤ 140)
  have ok := descend (a:=ex resultF) D.O .arrow sm (carryValid j vq) vv vq' yes
  refine pad (openEx (a:=resultF) (e:=2^249+2^245+900) D.O vv sm ok ?_) (by have := presentDepth; omega)
  intro k Ξ g h r y vr rv next
  rw [resultF,reindex,slotsMap] at next
  have a₁ := comp j h
  have v₁ : Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 := pad vr (by decide)
  refine pad (openNext (e:=2^249+2^245+800) (C.map a₁) v₁ next ?_) (by decide)
  intro l Θ u z p s vp pr legal pick
  have a₂ := comp a₁ z
  refine pad (Least.readPick (e:=2^249+2^245+180) (C.map a₂) vp
    (Decide.carryCheck a₂ ck) pick ?_) (by decide)
  intro o Ω t x b' a' k' vb bp facts
  have all := comp a₂ x
  have last := comp z x
  have after := comp h last
  have K := C.map all
  have vp₁ := carryValid x vp
  have vr₁ := carryValid last v₁
  have vv₁ := carryValid after vv
  have vq₁ := carryValid all vq
  have br := chainJoin K.O vr₁ vp₁ vb bp (carryEdge x pr)
  have bv := chainJoin K.O vv₁ vr₁ vb br (carryEdge last rv)
  have bq := chainJoin K.O vq₁ vv₁ vb bv (carryEdge after vq')
  have l₀ := carryAt x legal
  have p₀ := carryAt x pick
  rw [slotsMap] at l₀ p₀
  obtain ⟨l₁,p₁⟩ := downBoth K vp₁ vb bp l₀ p₀
  have hist := Coordinates.history K vb l₁
  have full := growHistory K.O vq₁ vb bq (carries all sub) hist
  have short := trunc all _ _ _ _ (carry after lt) (Decide.carryCheck after ci) vb
    (pad bq (by decide)) l₁
  refine finishRow l₁ p₁ facts.member (pad full (by decide)) short facts.move
    (pad bv (by decide)) ?_
  intro Γ' w'
  exact answer (comp after w') b' (t s) (t (u y)) (carryValid w' vb)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

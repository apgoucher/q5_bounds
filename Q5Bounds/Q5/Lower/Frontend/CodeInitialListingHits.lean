import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryHits
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingPrefixes

/-! # Reading an available move at an actual checked index

Only the chosen move is looked up. The index may depend on a refinement,
and the listing need not be total on its checked ordinal. -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing
open HeadForcing.Dependent (History Link openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt)
open Decide (carryCheck)
open Foundation (carryMem)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {q p r x a i v Y B F S σ T η : Fin n}

open private Short.rawLinkSlots from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier
open private Coordinates.reindexLink from Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryAgreement
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

namespace Coverage

local notation "K₁" => (2^248+2^247)
local notation "K₂" => (2^249+2^246+2^245)

/-- Density of actual answers to shorter histories, with no listing in scope. -/
def Answers (Γ : List (HF.Formula n)) (w : Site n) (q η Y B : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i T v, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Pf Δ (History (w.map f) (f q) i (f Y) T) (K₁+10214) →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f q)) 0 →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ p x, Pf Ξ (Force.valid (w.map (g ∘ f)) p) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) p (g v)) K₁ →
          Pf Ξ (memAt (w.map (g ∘ f)) p x (g (f Y))) K₁ →
          Pf Ξ (Link (w.map (g ∘ f)) p (g (f B)) (g T) x) K₁ →
          Pf Ξ .bot (K₂+5000)) →
      Pf Δ .bot (2^249+2^247)

/-- The listing covers every member of Y, with no restriction on other entries. -/
def Indexed (Γ : List (HF.Formula n)) (w : Site n) (q Y F σ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x, Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (edge (w.map f) p (f q)) (2^249) →
      Pf Δ (memAt (w.map f) p x (f Y)) K₁ →
      (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
        ∀ r b j, Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) r (g p)) (2^240) →
          Pf Ξ (.mem b (g (f σ))) (2^249) → Pf Ξ (checkAt j b) (2^249) →
          Pf Ξ (Link (w.map (g ∘ f)) r (g (f F)) j (g x)) (2^249) →
          Pf Ξ .bot K₂) →
      Pf Δ .bot (K₂+5000)

/-- F, S, Y. Each y in Y is listed by some index in S. -/
def onto : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (ex (andF (.mem 0 3) (entry 2 0 1))))

/-- B, T, Y. The shorter history T admits a move in Y. -/
def nextF : HF.Formula 3 := ex (andF (.mem 0 3) (entry 1 2 0))

private theorem indexAt (vp : Pf Γ (Force.valid w p) 512)
    (pq : Pf Γ (edge w p q) (2^249)) (h : Pf Γ (memAt w p x Y) K₁)
    (a : Pf Γ (tr q w.carrier w.order (three F S Y) onto) (2^249)) :
    Pf Γ (tr p w.carrier w.order (Fin.cases x (three F S Y))
      (ex (andF (.mem 0 3) (entry 2 0 1)))) (2^249+7) := by
  unfold onto at a
  exact applyAt (by decide +kernel) (everyAt (by decide +kernel) a x) vp pq h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem hits (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (moves : Answers Γ w q η Y B) (index : Indexed Γ w q Y F σ) :
    Hits Γ w q η Y B F σ := by
  intro m Δ f k a i T v lo ci hist vv vq' go
  refine moves k a i T v lo ci hist vv vq' ?_
  intro l Ξ g h p x vp pv xY step
  have path := comp k h
  have vv₁ := carryValid h vv
  have vq₁ := carryEdge h vq'
  have pq := chainJoin (C.O.map path) (carryValid path vq) vv₁ vp pv vq₁
  refine index path p x vp (pad pq (by decide)) xY ?_
  intro d Θ u j r b z vr rp low cz found
  have N := C.map (comp path j)
  have vp' := carryValid j vp
  have vv₂ := carryValid (comp h j) vv
  have pv₂ := carryEdge j pv
  have rv := chainJoin N.O vv₂ vp' vr rp pv₂
  have m₀ := carryMem j xY
  have m' := lower N.A vp' vr rp m₀
  let E := edge (w.map (u ∘ (g ∘ f))) r (u p)
  have link := Short.carryLink j step
  have O := N.O.map (Force.addContext Θ E)
  have a₁ := Short.belowLink O (Order.extra E vp') (Order.extra E vr)
    (get List.mem_cons_self) (Order.extra E link)
  exact go (comp h j) r b z (u x) vr (pad rv (by decide)) low cz (pad m' (by decide))
    (pad (a₁.inlineProof rp) (by decide)) found

theorem indexed (C : Short.Rules Γ w) (ck : Pf Γ (checkAt S σ) 512)
    (a : Pf Γ (tr q w.carrier w.order (three F S Y) onto) (2^249)) :
    Indexed Γ w q Y F σ := by
  intro m Δ f k p x vp pq xY go
  have N := C.map k
  have onto' := carryAt k a
  rw [SetArithmetic.three_map] at onto'
  have start := indexAt vp pq xY onto'
  refine pad (openEx (e:=K₂+350) N.O vp (by decide +kernel) start ?_) (by decide)
  intro n₁ Γ₁ f₁ j₁ u l vu up ask
  have v₁ := pad vu (by decide : 0 ≤ 512)
  have L := N.map j₁
  refine pad (Normal.takeMember (e:=K₂+250) (j:=0) (u:=3) (b:=entry 2 0 1)
    L.A L.O v₁ (by decide +kernel) ask ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ v vv vu' mem row
  have path := comp j₁ j₂
  have v₂ := pad vv (by decide : 0 ≤ 512)
  have M := N.map path
  have v₁' := carryValid j₂ v₁
  have vp' := chainJoin M.O (carryValid path vp) v₁' v₂ vu' (carryEdge j₂ up)
  have ck' := carryCheck (comp k path) ck
  refine pad (Normal.readMember (e:=K₂) (y:=f₂ l) M.E M.O v₂ ck' mem ?_) (by decide)
  intro n₃ Γ₃ f₃ j₃ r b j vr rv low check same
  have all := comp path j₃
  have R := N.map all
  have v₂' := carryValid j₃ v₂
  have rp := chainJoin R.O (carryValid all vp) v₂' vr rv (carryEdge j₃ vp')
  rw [Short.rawLinkSlots] at row
  have old := carryAt j₃ row
  rw [SetArithmetic.three_map] at old
  have checked := Coordinates.reindexLink (s:=f₃ (f₂ (f₁ (f F)))) (i:=f₃ (f₂ l))
    (x:=f₃ (f₂ (f₁ x))) R v₂' vr (pad rv (by decide)) (pad old (by decide)) same
  exact go all r b j vr (pad rp (by decide)) (pad low (by decide)) (pad check (by decide))
    (pad checked (by decide))

/-- The move may be known before the request for a particular refinement. -/
theorem answers (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (a : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a i T, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Pf Δ (History (w.map f) (f q) i (f Y) T) (K₁+10214) →
      Pf Δ (tr (f q) (f w.carrier) (f w.order) (three (f B) T (f Y)) nextF) (2^249)) :
    Answers Γ w q η Y B := by
  intro m Δ f k b i T v low check h vv vq' go
  have N := C.map k
  have sm : depth nextF ≤ 140 := by decide +kernel
  have start := descend N.O .arrow sm (carryValid k vq) vv (pad vq' (by decide))
    (a k b i T low check h)
  refine pad (openEx (a:=andF (.mem 0 3) (entry 1 2 0)) (e:=K₂+5100) N.O vv
    (by decide +kernel) start ?_) (by decide +kernel)
  intro n₁ Γ₁ f₁ j₁ u x vu uv yes
  have v₁ := pad vu (by decide : 0 ≤ 512)
  have L := N.map j₁
  refine pad (Normal.takeMember (e:=K₂+5000) (j:=0) (u:=3) (b:=entry 1 2 0)
    L.A L.O v₁ (by decide +kernel) yes ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ p vp pu mem row
  have all := comp j₁ j₂
  have v₂ := pad vp (by decide : 0 ≤ 512)
  have v₁' := carryValid j₂ v₁
  have uv' := carryEdge j₂ uv
  have pv := chainJoin (N.O.map all) (carryValid all vv) v₁' v₂ pu uv'
  rw [Short.rawLinkSlots] at row
  exact go all p (f₂ x) v₂ (pad pv (by decide)) (pad mem (by decide)) (pad row (by decide))

end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

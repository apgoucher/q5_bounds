import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecision
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortEarlier

/-! # Two links at the chosen earlier coordinate

Read the value of the checked coordinate in the good sequence.
Its step supplies the label. Using the comparison hypothesis only
after that last refinement keeps both links at the same condition. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
open GraphKit.Orders (cutF)
open Force (Site Pf K get ap pad comp carry carryValid carryEdge checkAt edge)
open GroundRules (Ready Rule)
open HeadForcing.Dependent (History Link Run)
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
  {p t η r x C B T C' B' r' x' q h z i j k a b c I J Y U A X F R κ l s y : Fin n}

open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open DC.First (chainJoin)
open Atoms.EqLogic (memAt)
open Foundation (carryMem)
open Decide (carryCheck)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {Z : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem tagOfStep (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (yes : Pf Γ (StepAt w p i s b X B T t) (2^248))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
        Pf Δ (Link (w.map f) q (f T) (f i) (f b)) (2^240) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^248)+240) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at yes
  let l := max d (2^248)
  refine pad (HeadForcing.Normal.takeRight (e:=l+180) O vp (by decide +kernel) yes ?_)
    (by unfold l; omega)
  intro m Δ f k r vr rp body
  have vr' := pad vr (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.takeRight (e:=l+130)
    (O.map k) vr' (by decide +kernel) body ?_) (by unfold l; omega)
  intro o Ξ g j q vq qr tail
  have kj := comp k j
  have vq' := pad vq (by decide : 0 ≤ 512)
  have qp := chainJoin (O.map kj) (carryValid kj vp) (carry j vr') vq' qr (carry j rp)
  refine pad (HeadForcing.Dependent.openBoth (a:=entry (5:Fin 7) 1 0)
    (e:=l+80) (O.map kj) vq' .arrow (by decide +kernel) tail ?_) (by unfold l; omega)
  intro b' Θ h i a va aq link _
  have all := comp kj i
  erw [Short.linkSlots (w:=w.map (h ∘ g ∘ f))] at link
  have va' := pad va (by decide : 0 ≤ 512)
  have ap' := chainJoin (O.map all) (carryValid all vp) (carry i vq') va' aq (carry i qp)
  let P := edge (w.map (h ∘ g ∘ f)) a (h (g (f p)))
  have inc := comp all (Force.addContext Θ P)
  have out := go inc a (Order.extra P va') (get List.mem_cons_self) (Order.extra P link)
  apply (ap'.cut out).enlarge _ (by unfold l; omega)
  exact of_decide_eq_true rfl

private theorem joinTags (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vk : Pf Γ (Force.valid w k) 512) (kp : Pf Γ (edge w k p) (2^238+6))
    (good : Pf Γ (GoodAt w p J y X B T t) (2^247))
    (past : Short.Earlier Γ w p J y B Z (2^249) (2^238+12))
    (idx : Pf Γ (memAt w k a J) (2^244+3000))
    (row : Pf Γ (Link w k y a b) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ u, Pf Δ (Force.valid (w.map f) u) 512 → Pf Δ (edge (w.map f) u (f k)) 512 →
         Pf Δ (Link (w.map f) u (f T) (f a) (f b)) (2^249) →
         Pf Δ (Link (w.map f) u (f B) (f Z) (f b)) (2^249) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^249)+1000) := by
  let l := max d (2^249)
  have near := refinePrefix C.O vp vk (pad kp (by decide)) good
  have s := MixedHistory.step C.O vk near (pad idx (by decide)) (pad row (by decide))
  refine pad (tagOfStep (d:=l+500) C.O vk (pad s (by decide)) ?_) (by unfold l; omega)
  intro m Δ f j u vu uk tag
  have op := C.O.map j
  have old := carryValid j vk
  have before := chainJoin op (carryValid j vp) old vu uk (carryEdge j kp)
  have m' := lower (C.A.map j) old vu uk (carryMem j idx)
  have link := Short.belowLink op old vu (pad uk (by decide)) (Short.carryLink j row)
  let L := Link (w.map f) u (f y) (f a) (f b)
  have inc := comp j (Force.addContext Δ L)
  have e := past inc u (f a) (f b) (Order.extra L vu) (Order.extra L before)
    (pad (Order.extra L m') (by decide)) (get List.mem_cons_self)
  have result := go inc u (Order.extra L vu) (Order.extra L uk)
    (pad (Order.extra L tag) (by decide)) e
  apply (link.cut result).enlarge _ (by unfold l; omega)
  have size : depth L ≤ 640 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) u
      (f w.carrier) (f w.order) (SetArithmetic.three (f y) (f a) (f b))).trans (by decide +kernel)
  simp only [price,depth,K,show Link (w.map f) u (f y) (f a) (f b) = L from rfl]; omega

theorem decisionLinks (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt J I) 512) (seq : Pf Γ (History w p J X y) (2^247))
    (good : Pf Γ (GoodAt w p J y X B T t) (2^247))
    (past : Short.Earlier Γ w p J y B Z (2^249) (2^238+12))
    (lt : Pf Γ (.mem j I) 24) (vh : Pf Γ (Force.valid w h) 512)
    (hp : Pf Γ (edge w h p) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ k a b, Pf Δ (Force.valid (w.map f) k) 512 →
        Pf Δ (edge (w.map f) k (f h)) (2^240) → Pf Δ (checkAt a (f j)) 512 →
        Pf Δ (Link (w.map f) k (f T) a b) (2^249) →
        Pf Δ (Link (w.map f) k (f B) (f Z) b) (2^249) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^249)+2^241) := by
  let l := max d (2^249)
  refine pad (HeadForcing.withCheck (Q:=.bot) (d:=l+5000) C.checks j
    (of_decide_eq_true rfl) ?_) (by unfold l; omega)
  intro m Δ f i a ca
  let E := edge (w.map f) (f h) (f p)
  have j₁ := comp i (Force.addContext Δ E)
  have D := C.map j₁
  have parent := carryValid j₁ vp
  have here := carryValid j₁ vh
  have edge₁ : Pf (E :: Δ) E 0 := get List.mem_cons_self
  have pivot := refineHistory D.O parent here (pad edge₁ (by decide)) (carryHistory j₁ seq)
  have ck := Order.extra E ca
  have act := Decide.Graph.realiseAt (w.map f) (f h) D.E D.pair D.zero D.uniq
    (carryCheck j₁ ci) (pad (carry j₁ lt) (by decide)) (pad ck (by decide))
  have m₀ := Decide.childMember D.A here act
  have out : Pf (E :: Δ) .bot (l+4000) := by
    refine pad (Short.Origin.obtainValue (e:=l+3500) D here (pad m₀ (by decide)) pivot ?_)
      (by unfold l; omega)
    intro m' Ξ g t' k b vk kh _ row
    let P := edge ((w.map f).map g) k (g (f h))
    have j₂ := comp t' (Force.addContext Ξ P)
    have all := comp j₁ j₂
    have O := C.O.map all
    have base := carryValid all vp
    have last := carryValid j₂ here
    have val := Order.extra P vk
    have edge₂ : Pf (P :: Ξ) P 0 := get List.mem_cons_self
    have kp := chainJoin O base last val edge₂ (carry j₂ edge₁)
    have oldMem := carryMem j₂ m₀
    have idx := lower (C.A.map all) last val edge₂ oldMem
    have later : Short.Earlier (P :: Ξ) ((w.map f).map g) (g (f p)) (g (f J))
        (g (f y)) (g (f B)) (g (f Z)) (2^249) (2^238+12) := fun j => past (comp all j)
    have next : Pf (P :: Ξ) .bot (l+2500) := by
      refine pad (joinTags (d:=d) (C.map all) base val kp (carryPrefix all good)
        later (pad idx (by decide)) (Order.extra P row) ?_) (by unfold l; omega)
      intro o Θ r s z vz zk tag read
      have all' := comp all s
      have mid := carryValid s val
      have zh := chainJoin (C.O.map all') (carryValid all' vh) mid vz zk (carry s edge₂)
      have ck' := carryCheck (comp j₂ s) ck
      exact go all' z (r (g a)) (r b) vz (pad zh (by decide))
        (pad ck' (by decide)) tag read
    apply (kh.cut next).enlarge _ (by omega)
    exact of_decide_eq_true rfl
  apply ((carryEdge i hp).cut out).enlarge _ (by unfold l; omega)
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end


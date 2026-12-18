import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathDense
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortProjectOrder
import Q5Bounds.Q5.Lower.Frontend.CodeGroundSite
import Q5Bounds.Q5.Lower.Frontend.CodeDecideGround
import Q5Bounds.Q5.Lower.Frontend.ForcingJointReverse
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathSupply
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier

/-! # Functionality at arbitrary refinements -/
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
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Decide (carryCheck)
open Foundation (carryMem)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

/-- Equality of two legal histories at a common checked length. -/
def UniqueLegal (Γ : List (HF.Formula n)) (w : Site n) (q η Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p a i s t, Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (edge (w.map f) p (f q)) (2^241) →
      Pf Δ (.mem a (f η)) 512 → Pf Δ (checkAt i a) 512 →
      Pf Δ (legalAt (w.map f) p s i (f Y) (f B) (f F) (f S)) (2^245) →
      Pf Δ (legalAt (w.map f) p t i (f Y) (f B) (f F) (f S)) (2^245) →
      Pf Δ (eqAt (w.map f) p s t) (2^248+2^246+2^242)

/-- Equality of two least-listed moves from the same history. -/
def UniquePick (Γ : List (HF.Formula n)) (w : Site n) (q Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p s x y, Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (edge (w.map f) p (f q)) (2^241) →
      Pf Δ (pickAt (w.map f) p s x (f Y) (f B) (f F) (f S)) (2^248+2^245) →
      Pf Δ (pickAt (w.map f) p s y (f Y) (f B) (f F) (f S)) (2^248+2^245) →
      Pf Δ (eqAt (w.map f) p x y) (2^248+2^246)

def Single (Γ : List (HF.Formula n)) (w : Site n) (q T : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p i x y, Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (edge (w.map f) p (f q)) (2^239) →
      Pf Δ (Link (w.map f) p (f T) i x) (2^240) →
      Pf Δ (Link (w.map f) p (f T) i y) (2^240) →
      Pf Δ (eqAt (w.map f) p x y) d

theorem UniqueLegal.map (h : UniqueLegal Γ w q η Y B F S) (k : Force.extend f Γ Δ) :
    UniqueLegal Δ (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) :=
  fun l => h (comp k l)

theorem UniquePick.map (h : UniquePick Γ w q Y B F S) (k : Force.extend f Γ Δ) :
    UniquePick Δ (w.map f) (f q) (f Y) (f B) (f F) (f S) :=
  fun l => h (comp k l)

open private Short.rawLinkSlots from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier

private theorem toEq {k : Nat} {ρ : Fin k → Fin n} {u v : Fin k}
    (h : Pf Γ (eqAt w p (ρ u) (ρ v)) d) :
    Pf Γ (tr p w.carrier w.order ρ (.eq u v)) d := h

private theorem fromEq {k : Nat} {ρ : Fin k → Fin n} {u v : Fin k}
    (h : Pf Γ (tr p w.carrier w.order ρ (.eq u v)) d) :
    Pf Γ (eqAt w p (ρ u) (ρ v)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Single.force (h : Single Γ w q T d)
    (O : Force.Preorder Γ w) (vq : Pf Γ (Force.valid w q) 512) (t X : Fin n) :
    Pf Γ (tr q w.carrier w.order (three T t X) (functional 0)) (d+10+10+4+4+4) := by
  apply introEvery (by decide +kernel)
  intro n₁ Γ₁ f₁ k₁ i
  apply introEvery (by decide +kernel)
  intro n₂ Γ₂ f₂ k₂ x
  apply introEvery (by decide +kernel)
  intro n₃ Γ₃ f₃ k₃ y
  apply introAt _ (by decide +kernel)
  intro n₄ Γ₄ f₄ k₄ r vr rq rx
  apply introAt _ (by decide +kernel)
  intro n₅ Γ₅ f₅ k₅ p vp pr py
  have k := comp (comp (comp (comp k₁ k₂) k₃) k₄) k₅
  have o := O.map k
  have live := pad vp (by decide : 0 ≤ 512)
  have old := pad (carry k₅ vr) (by decide : 0 ≤ 512)
  have pq := chainJoin o (carryValid k vq) old live pr (carry k₅ rq)
  rw [Short.rawLinkSlots] at rx py
  have rx' := Short.carryLink (w:=w.map (f₄ ∘ f₃ ∘ f₂ ∘ f₁)) k₅ rx
  have px := Short.belowLink o old live (pad pr (by decide)) rx'
  let ρ : Fin 6 → Fin n₃ := Fin.cases y (f₃ ∘ Fin.cases x (f₂ ∘ Fin.cases i (f₁ ∘ three T t X)))
  refine toEq (ρ:=f₅ ∘ f₄ ∘ ρ) (u:=1) (v:=0) (w:=w.map (f₅ ∘ f₄ ∘ f₃ ∘ f₂ ∘ f₁)) ?_
  exact h k p (f₅ (f₄ (f₃ (f₂ i)))) (f₅ (f₄ (f₃ x))) (f₅ (f₄ y)) live
    (pad pq (by decide)) (pad px (by decide)) (pad py (by decide))

private def singleF : HF.Formula 6 :=
  .imp (entry 3 2 1) (.imp (entry 3 2 0) (.eq 1 0))

theorem atSingle (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (pq : Pf Γ (edge w p q) e)
    (one : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) d)
    (ix : Pf Γ (Link w p F i x) (2^247)) (iy : Pf Γ (Link w p F i y) (2^247)) :
    Pf Γ (eqAt w p x y) (max (max d e) (2^247)+16) := by
  have a := everyAt (φ:=.all (.all singleF)) (by decide +kernel) one i
  have b := everyAt (φ:=.all singleF) (by decide +kernel) a x
  have c := everyAt (φ:=singleF) (by decide +kernel) b y
  let ρ : Fin 6 → Fin n := Fin.cases y (Fin.cases x (Fin.cases i (three F S Y)))
  have hi : Pf Γ (tr p w.carrier w.order ρ (entry 3 2 1)) (2^247) := by
    rw [Short.linkSlots (w:=w)]; exact ix
  have hj : Pf Γ (tr p w.carrier w.order ρ (entry 3 2 0)) (2^247) := by
    rw [Short.linkSlots (w:=w)]; exact iy
  have l := applyAt (σ:=ρ) (a:=entry 3 2 1) (b:=.imp (entry 3 2 0) (.eq 1 0))
    (by decide +kernel) c vp pq hi
  have r := applyAt (by decide +kernel) l vp (ap (O.refl p) vp) hj
  exact pad (fromEq (w:=w) (ρ:=ρ) (u:=1) (v:=0) r) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

/-! # Recovering the checked least index of a forced move -/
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
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Decide (carryCheck)
open Foundation (carryMem)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

open HeadForcing.Normal (takeMember readMember)
open private Short.rawLinkSlots from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Q5Bounds.Choice.SetForcing.Paths.availableF from Q5Bounds.Choice.LongPaths

namespace Least

def noneBefore : HF.Formula 7 := .all (.imp (.mem 0 1)
  (.imp (Q5Bounds.Choice.SetForcing.Paths.availableF 4 5 6 2 0) .bot))

def indexed : HF.Formula 7 := andF (entry 5 0 2) noneBefore
def witnessF : HF.Formula 7 := andF (.mem 0 6) indexed
def afterMem : HF.Formula 6 := andF (entry 3 0 1) (ex witnessF)

structure Choice (Γ : List (HF.Formula n)) (w : Site n) (p s x Y B F S σ a i : Fin n) (d : Nat) : Prop where
  lt : Pf Γ (.mem a σ) 24
  ck : Pf Γ (checkAt i a) 24
  member : Pf Γ (memAt w p x Y) d
  move : Pf Γ (Link w p B s x) d
  listed : Pf Γ (Link w p F i x) d
  first : Pf Γ (tr p w.carrier w.order (Fin.cases i (slots s x Y B F S)) noneBefore) d

theorem mapArgs (f : Fin n → Fin m) :
    f ∘ Fin.cases i (slots s x Y B F S) =
      Fin.cases (f i) (slots (f s) (f x) (f Y) (f B) (f F) (f S)) := by
  rw [← slotsMap]
  exact funext (Fin.cases rfl fun _ => rfl)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Choice.map (h : Choice Γ w p s x Y B F S σ a i d) (k : Force.extend f Γ Δ) :
    Choice Δ (w.map f) (f p) (f s) (f x) (f Y) (f B) (f F) (f S) (f σ) (f a) (f i) d := by
  have u := carryAt k h.first
  rw [mapArgs] at u
  exact ⟨carry k h.lt,carryCheck k h.ck,carryMem k h.member,Short.carryLink k h.move,
    Short.carryLink k h.listed,u⟩

theorem Choice.below (h : Choice Γ w p s x Y B F S σ a i (2^246))
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^240)) :
    Choice Γ w q s x Y B F S σ a i (2^247) := by
  let l := edge w q p
  have k := Force.addContext Γ l
  have L : Short.Rules (l :: Γ) w := C.map k
  have v := Order.extra l vp
  have u := Order.extra l vq
  have e : Pf (l :: Γ) (edge w q p) (2^239) := get List.mem_cons_self
  have g := Short.belowLink L.O v u e (Order.extra l h.move)
  have t := Short.belowLink L.O v u e (Order.extra l h.listed)
  have sm : depth noneBefore ≤ 140 := by decide +kernel
  have z := descend (a:=noneBefore) L.O (.every .arrow) sm v u e (Order.extra l h.first)
  exact ⟨h.lt,h.ck,pad (lower C.A vp vq qp h.member) (by decide),
    pad (g.inlineProof qp) (by decide),pad (t.inlineProof qp) (by decide),
    pad (z.inlineProof qp) (by omega)⟩

private theorem transport (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (eq : Pf Γ (eqAt w q i j) 512)
    (h : Pf Γ (tr p w.carrier w.order (Fin.cases i (slots s x Y B F S)) indexed) 0) :
    Pf Γ (tr q w.carrier w.order (Fin.cases j (slots s x Y B F S)) indexed) (2^246) := by
  have sm : depth indexed ≤ 140 := by decide +kernel
  let ρ := slots s x Y B F S
  have self (a : Fin 6) : Pf Γ (eqAt w q (ρ a) (ρ a)) (2^245) :=
    pad (ap (C.A.here.refl q (ρ a)) vq) (by decide)
  have same : EqualAt Γ w q (Fin.cases i ρ) (Fin.cases j ρ) (2^245) :=
    ⟨Fin.cases (pad eq (by decide)) self,
      Fin.cases (pad (C.A.symmetry vq eq) (by decide)) self⟩
  have u := descend (a:=indexed) C.O .arrow sm vp vq (pad qp (by decide)) h
  exact pad (ap (same.transfer C.A vq (by decide) sm) u) (by omega)

set_option maxHeartbeats 560000 in
private theorem readIndex (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (ck : Pf Γ (checkAt S σ) 512)
    (h : Pf Γ (tr p w.carrier w.order (slots s x Y B F S) (ex witnessF)) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r a i, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^239+32) →
        Pf Δ (.mem a (f σ)) 24 → Pf Δ (checkAt i a) 24 →
        Pf Δ (Link (w.map f) r (f F) i (f x)) (2^240) →
        Pf Δ (tr r (f w.carrier) (f w.order)
            (Fin.cases i (slots (f s) (f x) (f Y) (f B) (f F) (f S))) noneBefore) 0 →
        Pf Δ .bot e) : Pf Γ .bot (max e (2^246)+320) := by
  let k := max e (2^246)
  refine pad (openEx (e:=k+280) C.O vp (by decide +kernel) h ?_) (by unfold k; omega)
  intro n₁ Γ₁ f₁ j₁ u l vu up hl
  have v₁ := pad vu (by decide : 0 ≤ 512)
  have L := C.map j₁
  rw [slotsMap] at hl
  refine pad (takeMember (e:=k+250) (j:=0) (u:=6) (b:=indexed) L.A L.O v₁
    (by decide +kernel) hl ?_) (by unfold k; omega)
  intro n₂ Γ₂ f₂ j₂ v vv vu' mem row
  have path := comp j₁ j₂
  have v₂ := pad vv (by decide : 0 ≤ 512)
  have M := C.map path
  have v₁' := carryValid j₂ v₁
  have vp' := chainJoin M.O (carryValid path vp) v₁' v₂ vu' (carryEdge j₂ up)
  rw [mapArgs] at row
  refine pad (readMember (e:=k+30) (y:=f₂ l) M.E M.O v₂ (carryCheck path ck) mem ?_)
    (by unfold k; omega)
  intro n₃ Γ₃ f₃ j₃ q a i vq qv lt hi same
  have path' := comp path j₃
  have N := C.map path'
  have v₂' := carryValid j₃ v₂
  have qp := chainJoin N.O (carryValid path' vp) v₂' vq qv (carryEdge j₃ vp')
  have old := carryAt j₃ row
  rw [mapArgs] at old
  have new := transport N v₂' vq qv same old
  refine pad (openBoth (a:=entry (5:Fin 7) 0 2) (b:=noneBefore) (e:=e)
    N.O vq .arrow (by decide +kernel) new ?_) (by unfold k; omega)
  intro n₄ Γ₄ f₄ j₄ r vr rq listed first
  have all := comp path' j₄
  have v₄ := pad vr (by decide : 0 ≤ 512)
  have q₁ := carryValid j₄ vq
  have rp := chainJoin (C.O.map all) (carryValid all vp) q₁ v₄ rq (carryEdge j₄ qp)
  rw [mapArgs] at first
  rw [Short.rawLinkSlots] at listed
  exact go all r (f₄ a) (f₄ i) v₄ (pad rp (by decide)) (carry j₄ lt) (carryCheck j₄ hi) listed first

private theorem readAtIndex (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (ck : Pf Γ (checkAt S σ) 512)
    (m : Pf Γ (memAt w p x Y) (2^245))
    (step : Pf Γ (Link w p B s x) (2^240))
    (h : Pf Γ (tr p w.carrier w.order (slots s x Y B F S) (ex witnessF)) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r a i, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^239+32) →
        Choice Δ (w.map f) r (f s) (f x) (f Y) (f B) (f F) (f S) (f σ) a i (2^246) →
        Pf Δ .bot e) : Pf Γ .bot (max e (2^246)+320) := by
  refine readIndex C vp ck h ?_
  intro l Ξ g j r a i vr rp lt ci listed first
  have D := C.map j
  have v := carryValid j vp
  have old := Short.carryLink j step
  let P := edge (w.map g) r (g p)
  have O : Force.Preorder (P :: Ξ) (w.map g) := D.O.map (Force.addContext Ξ P)
  have below := Short.belowLink O (Order.extra P v)
    (Order.extra P vr) (get List.mem_cons_self) (Order.extra P old)
  have low := lower D.A v vr rp (carryMem j m)
  exact go j r a i vr rp ⟨lt,ci,pad low (by decide),
    pad (below.inlineProof rp) (by decide),pad listed (by decide),pad first (by decide)⟩

private theorem pickShape :
    pick = andF (.mem 1 2) afterMem := rfl

set_option maxHeartbeats 620000 in
theorem readPick (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (ck : Pf Γ (checkAt S σ) 512)
    (h : Pf Γ (pickAt w p s x Y B F S) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r a i, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^240) →
        Choice Δ (w.map f) r (f s) (f x) (f Y) (f B) (f F) (f S) (f σ) a i (2^246) →
        Pf Δ .bot e) : Pf Γ .bot (max (max d e) (2^246)+420) := by
  let k := max (max d e) (2^246)
  rw [pickAt,pickShape] at h
  refine pad (takeMember (e:=k+370) (σ:=slots s x Y B F S) (b:=afterMem) (j:=1) (u:=2) C.A C.O vp
    (by decide +kernel) h ?_) (by unfold k; omega)
  intro n₁ Γ₁ f₁ j₁ u vu up member rest
  have v₁ := pad vu (by decide : 0 ≤ 512)
  have L := C.map j₁
  rw [slotsMap] at rest
  unfold afterMem at rest
  refine pad (openBoth (e:=k+320) (a:=entry (3:Fin 6) 0 1) (b:=ex witnessF) L.O v₁
    .arrow (by decide +kernel) rest ?_) (by unfold k; omega)
  intro n₂ Γ₂ f₂ j₂ v vv vu' step row
  have path := comp j₁ j₂
  have v₂ := pad vv (by decide : 0 ≤ 512)
  have M := C.map path
  have v₁' := carryValid j₂ v₁
  have vp' := chainJoin M.O (carryValid path vp) v₁' v₂ vu' (carryEdge j₂ up)
  have old := carryMem j₂ member
  have m := lower M.A v₁' v₂ vu' old
  rw [slotsMap] at row
  rw [Short.rawLinkSlots] at step
  have checked := carryCheck path ck
  refine pad (readAtIndex (e:=e) (s:=f₂ (f₁ s)) (x:=f₂ (f₁ x)) (Y:=f₂ (f₁ Y))
    (B:=f₂ (f₁ B)) (F:=f₂ (f₁ F)) M v₂ checked (pad m (by decide)) step row ?_)
      (by unfold k; omega)
  intro n₃ Γ₃ f₃ j₃ r a i vr rv choice
  have all := comp path j₃
  have v₂' := carryValid j₃ v₂
  have rp := chainJoin (C.O.map all) (carryValid all vp) v₂' vr rv (carryEdge j₃ vp')
  exact go all r a i vr (pad rp (by decide)) choice

end Least

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

/-! # Comparing the two least indices -/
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
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Decide (carryCheck)
open Foundation (carryMem)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

open private reverseEq from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathDense
namespace Least

open private Q5Bounds.Choice.SetForcing.Paths.availableF from Q5Bounds.Choice.LongPaths
open Order.Compose.Joint.Ordinals (Inputs)

private def available : HF.Formula 8 :=
  Q5Bounds.Choice.SetForcing.Paths.availableF 4 5 6 2 0

private theorem asMem {k : Nat} {ρ : Fin k → Fin n} {u v : Fin k}
    (h : Pf Γ (memAt w p (ρ u) (ρ v)) d) :
    Pf Γ (tr p w.carrier w.order ρ (.mem u v)) d := h

private theorem asBot {k : Nat} {ρ : Fin k → Fin n} {C D : Fin n}
    (h : Pf Γ (tr p C D ρ .bot) d) : Pf Γ .bot d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem readyAt {ρ : Fin 8 → Fin n}
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Choice Γ w p (ρ 2) x (ρ 4) (ρ 5) (ρ 6) S σ a (ρ 0) (2^247)) :
    Pf Γ (tr p w.carrier w.order ρ available) (2^247+4700) := by
  let τ : Fin 9 → Fin n := Fin.cases x ρ
  let P := entry (6:Fin 9) 3 0
  let Q := entry (7:Fin 9) 1 0
  have l : Pf Γ (tr p w.carrier w.order τ P) (2^247) := by
    unfold P
    rw [Short.linkSlots (w:=w)]; exact h.move
  have r : Pf Γ (tr p w.carrier w.order τ Q) (2^247) := by
    unfold Q
    rw [Short.linkSlots (w:=w)]; exact h.listed
  have both := forceBoth (P:=P) (S:=Q) C.A C.O vp (.inl .arrow) .arrow
    (by unfold P Q; decide +kernel) l r
  have together := forceBoth (σ:=τ) (P:=.mem 0 5) (S:=andF P Q) C.A C.O vp
    (.inr ⟨0,5,rfl⟩) .arrow (by unfold P Q; decide +kernel)
    (asMem (w:=w) (ρ:=τ) (u:=0) (v:=5) h.member) both
  exact forceEx (φ:=andF (.mem 0 5) (andF P Q)) (σ:=ρ) (i:=x) C.O vp
    .arrow (by unfold P Q; decide +kernel) together

private theorem excludes (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (l : Choice Γ w p s x Y B F S σ a i (2^247))
    (r : Choice Γ w p s y Y B F S σ b j (2^247)) :
    Pf Γ (Force.N (.mem a b)) (2^247+4720) := by
  let P := HF.Formula.mem a b
  have K := C.map (Force.addContext Γ P)
  have act := Decide.Graph.realiseAt w p K.E K.pair K.zero K.uniq
    (Order.extra P (pad r.ck (by decide))) (get List.mem_cons_self)
    (Order.extra P (pad l.ck (by decide)))
  have mem := Decide.childMember K.A (Order.extra P vp) act
  let ρ : Fin 8 → Fin n := Fin.cases i (Fin.cases j (slots s y Y B F S))
  have ready := readyAt (ρ:=ρ) C vp l
  have top := everyAt (φ:=.imp (.mem 0 1) (.imp available .bot))
    (by decide +kernel) r.first i
  have pp := ap (C.O.refl p) vp
  have no := applyAt (σ:=ρ) (a:=.mem 0 1) (b:=.imp available .bot) (by decide +kernel)
    (Order.extra P top) (Order.extra P vp) (Order.extra P pp)
    (asMem (w:=w) (ρ:=ρ) (u:=0) (v:=1) mem)
  have bad := applyAt (a:=available) (b:=.bot) (by decide +kernel) no
    (Order.extra P vp) (Order.extra P pp) (Order.extra P ready)
  have b₀ : Pf (P :: Γ) .bot (2^247+4710) := pad (asBot bad) (by decide)
  exact b₀.impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem sameIndex (K : Inputs Γ) (ol : Pf Γ (ordinalFormula σ) 512)
    (l : Pf Γ (.mem a σ) 24) (r : Pf Γ (.mem b σ) 24)
    (lr : Pf Γ (Force.N (.mem a b)) (2^247+4720))
    (rl : Pf Γ (Force.N (.mem b a)) (2^247+4720)) :
    Pf Γ (.eq a b) (2^247+4800) := by
  let P := ordinalFormula σ
  have j := Force.addContext Γ P
  have o : Pf (P :: Γ) (ordinalFormula σ) 0 := get List.mem_cons_self
  have u := Order.Compose.ordinalDown o (Order.extra P l)
  have v := Order.Compose.ordinalDown o (Order.extra P r)
  have cmp := (K.map j).compare (pad u (by decide)) (pad v (by decide))
  exact pad (ap (ap (cmp.inlineProof ol) lr) rl) (by decide)

private theorem sameValue (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt i a) 24) (cj : Pf Γ (checkAt j b) 24)
    (same : Pf Γ (.eq a b) (2^247+4800))
    (pq : Pf Γ (edge w p q) (2^242))
    (one : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^247))
    (ix : Pf Γ (Link w p F i x) (2^247))
    (jy : Pf Γ (Link w p F j y) (2^247)) :
    Pf Γ (eqAt w p x y) (2^248) := by
  let P := HF.Formula.eq a b
  let L := Link w p F i x
  have k := comp (Force.addContext Γ P) (Force.addContext (P :: Γ) L)
  have D : Short.Rules (L :: P :: Γ) w := C.map k
  have v := Order.extra L (Order.extra P vp)
  have e : Pf (L :: P :: Γ) (.eq a b) (Decide.J+10) := get (.tail _ List.mem_cons_self)
  have u := Decide.checkedEqual D.E (Decide.CheckUnique.Small.unique D.uniq)
    (pad (Order.extra L (Order.extra P ci)) (by decide))
    (pad (Order.extra L (Order.extra P cj)) (by decide)) e
  have ij := Decide.toForced D.E D.A v u
  have ji := reverseEq D.A v ij
  have self (z : Fin n) : Pf (L :: P :: Γ) (eqAt w p z z) (2^246) :=
    pad (ap (D.A.here.refl p z) v) (by decide)
  have eq : EqualAt (L :: P :: Γ) w p (three F i x) (three F j x) (2^246) :=
    ⟨Fin.cases (self F) (Fin.cases (pad ij (by decide)) (fun _ => self x)),
     Fin.cases (self F) (Fin.cases (pad ji (by decide)) (fun _ => self x))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have t := eq.transfer D.A v (by decide) sm
  have jx : Pf (L :: P :: Γ) (Link w p F j x) (2^247) :=
    pad (ap t (get (d:=0) List.mem_cons_self)) (by omega)
  have ans := atSingle D.O v (Order.extra L (Order.extra P pq))
    (Order.extra L (Order.extra P one)) jx (Order.extra L (Order.extra P jy))
  have sl : depth L ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2)
      p w.carrier w.order (three F i x)).trans (by decide +kernel)
  refine (same.cut ((Order.extra P ix).cut ans)).enlarge ?_ (by decide)
  have := Atoms.EqLogic.eqDepth w p x y
  unfold L at sl
  simp only [price,depth,Force.K]; omega

private theorem downPick (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^241)) (h : Pf Γ (pickAt w p s x Y B F S) (2^248+2^245)) :
    Pf Γ (pickAt w q s x Y B F S) (2^248+2^245+2^243) := by
  let P := edge w q p
  have k := Force.addContext Γ P
  have sm : depth pick ≤ 140 := by decide +kernel
  have d := descend (a:=pick) (C.O.map k) .arrow sm (Order.extra P vp)
    (Order.extra P vq) (get List.mem_cons_self) (Order.extra P h)
  exact pad (d.inlineProof qp) (by omega)

private theorem pickMap (k : Force.extend f Γ Δ) (h : Pf Γ (pickAt w p s x Y B F S) d) :
    Pf Δ (pickAt (w.map f) (f p) (f s) (f x) (f Y) (f B) (f F) (f S)) d := by
  have r := carryAt k h
  rw [slotsMap] at r
  exact r

set_option maxHeartbeats 650000 in
theorem uniquePick (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (K : Inputs Γ) (ck : Pf Γ (checkAt S σ) 512) (ol : Pf Γ (ordinalFormula σ) 512)
    (listed : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^247)) :
    UniquePick Γ w q Y B F S := by
  intro m Δ f k p s x y vp pq left right
  let budget := 2^248+2^245+2^244
  refine pad (Decide.regular (σ:=two x y) (d:=budget+1000) (C.A.map k) vp (.eq 0 1)
    (by decide) ?_) (by decide)
  intro n₁ Γ₁ f₁ j₁ u vu up deny
  rw [SetArithmetic.two_map] at deny
  have k₁ := comp k j₁
  have M := C.map k₁
  have vp₁ := carryValid j₁ vp
  have l := downPick M vp₁ vu (pad up (by decide)) (pickMap j₁ left)
  refine pad (readPick (e:=budget+500) M vu (carryCheck k₁ ck) l ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ v a i vv vu' l₁
  have k₂ := comp k₁ j₂
  have path := comp j₁ j₂
  have N := C.map k₂
  have vp₂ := carryValid path vp
  have vu₂ := carryValid j₂ vu
  have vp' := chainJoin N.O vp₂ vu₂ vv vu' (carryEdge j₂ up)
  have r := downPick N vp₂ vv (pad vp' (by decide)) (pickMap path right)
  refine pad (readPick (e:=budget) N vv (carryCheck k₂ ck) r ?_) (by decide)
  intro n₃ Γ₃ f₃ j₃ z b j vz zv r₁
  have all := comp k₂ j₃
  have D := C.map all
  have vv' := carryValid j₃ vv
  have l₂ := (l₁.map j₃).below D vv' vz zv
  have r₂ := r₁.below D vz vz (pad (ap (D.O.refl z) vz) (by decide))
  have ord : Pf Γ₃ (ordinalFormula ((f₃ ∘ f₂ ∘ f₁ ∘ f) σ)) 512 := by
    rw [← Order.Compose.renOrd]
    exact carry all ol
  have eq := sameIndex (K.map all) ord l₂.lt r₂.lt (excludes D vz l₂ r₂) (excludes D vz r₂ l₂)
  have v' := carryValid j₃ vp₂
  have zp := chainJoin D.O v' vv' vz zv (carryEdge j₃ vp')
  have zq := chainJoin D.O (carryValid all vq) v' vz zp (carryEdge (comp path j₃) pq)
  have one := carryAt all listed
  rw [SetArithmetic.three_map] at one
  have agree := sameValue D vz l₂.ck r₂.ck eq (pad zq (by decide)) one l₂.listed r₂.listed
  have vu₃ := carryValid (comp j₂ j₃) vu
  have zu := chainJoin D.O vu₃ vv' vz zv (carryEdge j₃ vu')
  have no := Decide.carryNotEq (w:=((w.map f).map f₁)) (comp j₂ j₃) deny
  exact pad (Decide.denyEq vz zu no agree) (by decide)

end Least

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

/-! # The checked path is forced to be single-valued -/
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
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Decide (carryCheck)
open Foundation (carryMem)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

open private joined from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionChoose
open private reverseEq from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathDense

theorem pickDepth : depth pick ≤ 140 := by decide +kernel
theorem legalDepth : depth legal ≤ 140 := by decide +kernel

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- Open a legal-history witness and the associated move at one refinement. -/
theorem openNext (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (nextAt w p i x Y B F S) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r s, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^240) →
        Pf Δ (legalAt (w.map f) r s (f i) (f Y) (f B) (f F) (f S)) (2^240) →
        Pf Δ (pickAt (w.map f) r s (f x) (f Y) (f B) (f F) (f S)) 0 →
        Pf Δ .bot e) : Pf Γ .bot (max (max d e) (2^239)+60) := by
  let P := rename (slots (n:=7) 0 1 3 4 5 6) legal
  let Q := rename (slots (n:=7) 0 2 3 4 5 6) pick
  have sm : depth (ex (andF P Q)) ≤ 140 := by
    unfold P Q
    rw [← joined]
    exact nextDepth.trans (by decide)
  have sz : depth (andF P Q) ≤ 140 := by rw [GraphKit.depth_ex] at sm; omega
  unfold nextAt at h
  rw [joined] at h
  refine pad (openEx (a:=andF P Q) (e:=max e (2^239)+25) C.O vp sm h ?_) (by omega)
  intro m Δ f k v s vv low legal
  have v₁ := pad vv (by decide : 0 ≤ 512)
  refine pad (openBoth (a:=P) (b:=Q) (e:=e) (C.O.map k) v₁ .arrow sz legal ?_) (by omega)
  intro l Ξ g j r vr rv h₁ h₂
  have all := comp k j
  have live := pad vr (by decide : 0 ≤ 512)
  have v₂ := carryValid j v₁
  have rp := chainJoin (C.O.map all) (carryValid all vp) v₂ live rv (carryEdge j low)
  unfold P at h₁
  unfold Q at h₂
  rw [reindex,slotsMap] at h₁ h₂
  exact go all r (g s) live (pad rp (by decide)) h₁ h₂

/-- The two histories need only agree in forcing at the final comparison. -/
theorem changeHistory (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p s t) (2^248))
    (h : Pf Γ (pickAt w p s x Y B F S) (2^245)) :
    Pf Γ (pickAt w p t x Y B F S) (2^248+2^245) := by
  let k := 2^248+2^244
  have rev := reverseEq C.A vp eq
  have self (a : Fin n) : Pf Γ (eqAt w p a a) k :=
    pad (ap (C.A.here.refl p a) vp) (by decide)
  have same : EqualAt Γ w p (slots s x Y B F S) (slots t x Y B F S) k :=
    ⟨Fin.cases (pad eq (by decide)) (fun j => self (slots s x Y B F S j.succ)),
     Fin.cases (pad rev (by decide)) (fun j => self (slots s x Y B F S j.succ))⟩
  exact pad (ap (same.transfer C.A vp (by decide) pickDepth) h)
    (by have := pickDepth; unfold k; omega)

private theorem downBoth (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^240))
    (l : Pf Γ (legalAt w p s i Y B F S) (2^240))
    (m : Pf Γ (pickAt w p s x Y B F S) 0) :
    Pf Γ (legalAt w r s i Y B F S) (2^245) ∧ Pf Γ (pickAt w r s x Y B F S) (2^245) := by
  let P := edge w r p
  have O : Force.Preorder (P :: Γ) w := C.O.map (Force.addContext Γ P)
  have u := Order.extra P vp
  have v := Order.extra P vr
  have k : Pf (P :: Γ) P (2^239) := get List.mem_cons_self
  have one := descend (a:=legal) O .arrow legalDepth u v k (Order.extra P l)
  have two := descend (a:=pick) O .arrow pickDepth u v k (Order.extra P m)
  exact ⟨pad (one.inlineProof rp) (by have := legalDepth; omega),
    pad (two.inlineProof rp) (by have := pickDepth; omega)⟩

private theorem refineNext (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^240+16))
    (h : Pf Γ (nextAt w p i x Y B F S) d) :
    Pf Γ (nextAt w r i x Y B F S) (max d (2^239)+2^241) := by
  let P := edge w r p
  have O : Force.Preorder (P :: Γ) w := C.O.map (Force.addContext Γ P)
  have low := descend (a:=nextF) O .arrow (nextDepth.trans (by decide)) (Order.extra P vp)
    (Order.extra P vr) (get List.mem_cons_self) (Order.extra P h)
  exact pad (low.inlineProof rp) (by have := nextDepth; omega)

/-- Cut the equality of the histories once before using the two least moves. -/
theorem comparePicks (C : Short.Rules Γ w) (u : UniquePick Γ w q Y B F S)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) (2^241))
    (eq : Pf Γ (eqAt w p s t) d)
    (l : Pf Γ (pickAt w p s x Y B F S) (2^245))
    (r : Pf Γ (pickAt w p t y Y B F S) (2^245)) :
    Pf Γ (eqAt w p x y) (max d (2^248+2^246)+4) := by
  let P := eqAt w p s t
  have i := Force.addContext Γ P
  have D : Short.Rules (P :: Γ) w := C.map i
  have same := changeHistory (t:=t) D (Order.extra P vp) (get List.mem_cons_self)
    (Order.extra P l)
  have answer : Pf (P :: Γ) (eqAt w p x y) (2^248+2^246) :=
    u i p t x y (Order.extra P vp) (Order.extra P pq) same
    (pad (Order.extra P r) (by decide))
  apply (eq.cut answer).enlarge _ (by omega)
  have a := Atoms.EqLogic.eqDepth w p s t
  have b := Atoms.EqLogic.eqDepth w p x y
  simp only [price,depth,Force.K]
  omega

set_option maxHeartbeats 650000 in
theorem uniqueNext (C : Short.Rules Γ w) (h : UniqueLegal Γ w q η Y B F S)
    (u : UniquePick Γ w q Y B F S)
    (vq : Pf Γ (Force.valid w q) 512) (vp : Pf Γ (Force.valid w p) 512)
    (pq : Pf Γ (edge w p q) (2^240)) (lt : Pf Γ (.mem a η) 512)
    (ci : Pf Γ (checkAt i a) 512)
    (l : Pf Γ (nextAt w p i x Y B F S) (2^248+2^246+6000))
    (r : Pf Γ (nextAt w p i y Y B F S) (2^248+2^246+6000)) :
    Pf Γ (eqAt w p x y) (2^248+2^246+2^244) := by
  let k := 2^248+2^246+2^243
  refine pad (Decide.regular (σ:=two x y) (d:=k+200) C.A vp (.eq 0 1) (by decide) ?_) (by decide)
  intro n₁ Γ₁ f₁ j₁ v vv low deny
  rw [SetArithmetic.two_map] at deny
  have l' := carry j₁ l
  rw [nextMap] at l'
  have L := C.map j₁
  have left := refineNext L (carryValid j₁ vp) vv (pad low (by decide)) l'
  refine pad (openNext (e:=k+100) L vv left ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ z s vz zv hs mx
  have j := comp j₁ j₂
  have M := C.map j
  have v₀ := carryValid j₂ vv
  have zp := chainJoin M.O (carryValid j vp) v₀ vz zv (carryEdge j₂ low)
  have r' := carry j r
  rw [nextMap] at r'
  have right := refineNext M (carryValid j vp) vz (pad zp (by decide)) r'
  refine pad (openNext (e:=k) M vz right ?_) (by decide)
  intro n₃ Γ₃ f₃ j₃ z' t vz' zz ht my
  have all := comp j j₃
  have back := comp j₂ j₃
  have D := C.map all
  have v₁ := carryValid j₃ vz
  have v₂ := carryValid back vv
  have v₃ := carryValid all vp
  have zv' := chainJoin D.O v₂ v₁ vz' zz (carryEdge j₃ zv)
  have zp' := chainJoin D.O v₃ v₁ vz' zz (carryEdge j₃ zp)
  have zq := chainJoin D.O (carryValid all vq) v₃ vz' zp' (carryEdge all pq)
  have share := carryAt j₃ hs
  have pick₁ := carryAt j₃ mx
  rw [slotsMap] at share pick₁
  obtain ⟨shared,pick₂⟩ := downBoth D v₁ vz' zz share pick₁
  have checked := carryCheck all ci
  have eq := h all z' (f₃ (f₂ (f₁ a))) (f₃ (f₂ (f₁ i))) (f₃ s) t vz' (pad zq (by decide))
    (carry all lt) checked shared (pad ht (by decide))
  have final := comparePicks D (u.map all) vz' (pad zq (by decide)) eq pick₂ (pad my (by decide))
  have no := Decide.carryNotEq (w:=w.map f₁) back deny
  exact pad (Decide.denyEq vz' zv' no final) (by decide)

private theorem linkIndex (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (same : Pf Γ (eqAt w p j i) (2^248+30000))
    (l : Pf Γ (Link w p T i y) (2^241)) :
    Pf Γ (Link w p T j y) (2^248+2^246) := by
  let k := 2^248+2^245
  have rev := reverseEq C.A vp same
  have self (x : Fin n) : Pf Γ (eqAt w p x x) k :=
    pad (ap (C.A.here.refl p x) vp) (by decide)
  have eq : EqualAt Γ w p (three T i y) (three T j y) k :=
    ⟨Fin.cases (self T) (Fin.cases (pad rev (by decide)) (fun _ => self y)),
      Fin.cases (self T) (Fin.cases (pad same (by decide)) (fun _ => self y))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (eq.transfer C.A vp (by decide) sm) l) (by unfold k; omega)

set_option maxHeartbeats 700000 in
/-- Decode an observed row in order to compare two proposed outputs at
a checked index below the ground length. -/
theorem Allocated.single (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (h : UniqueLegal Γ w q η Y B F S) (u : UniquePick Γ w q Y B F S) :
    Single Γ w q T (2^248+2^246+2^245) := by
  intro m Δ f k p i x y vp pq left right
  let d := 2^248+2^246+2^244
  refine pad (Decide.regular (σ:=two x y) (d:=d+2200) (C.A.map k) vp (.eq 0 1)
    (by decide) ?_) (by decide)
  intro n₁ Γ₁ f₁ j₁ v vv low deny
  rw [SetArithmetic.two_map] at deny
  have k₁ := comp k j₁
  have L := C.map k₁
  have vp₁ := carryValid j₁ vp
  have left₁ := Short.carryLink j₁ left
  have l := Short.belowLink L.O vp₁ vv (pad low (by decide)) left₁
  refine pad (Short.openLink (e:=d+1900) L vv l ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ r z vr rv act pair
  have k₂ := comp k₁ j₂
  refine pad ((tab.map k₂).inspect (d:=d+750) (Q:=.bot) (C.E.map k₂) (C.O.map k₂)
    vr act (of_decide_eq_true rfl) ?_) (by decide)
  intro n₃ Γ₃ f₃ j₃ a j b lt ck o mv
  have k₃ := comp k₂ j₃
  have obs := carry j₃ pair
  rw [Short.Inject.pairRename] at obs
  have vr' := carryValid j₃ vr
  refine pad (Short.Inject.inject (e:=d+50) (C.A.map k₃) (C.O.map k₃)
    vr' o obs ?_) (by decide)
  intro n₄ Γ₄ f₄ j₄ r' live rr eqI eqB
  have all := comp k₃ j₄
  have back := comp (comp j₂ j₃) j₄
  have path := comp j₁ back
  have D := C.map all
  have prev := carryValid j₄ vr'
  have v₁ := carryValid back vv
  have v₂ := carryValid path vp
  have v₃ := carryValid all vq
  have rv' := chainJoin D.O v₁ prev live rr (carryEdge (comp j₃ j₄) rv)
  have rp := chainJoin D.O v₂ v₁ live rv' (carryEdge back low)
  have rq := chainJoin D.O v₃ v₂ live rp (carryEdge path pq)
  have m₁ := carry j₄ mv
  rw [nextMap] at m₁
  have m₂ := descend (a:=nextF) D.O .arrow (nextDepth.trans (by decide))
    prev live (pad rr (by decide)) m₁
  have e := ap (D.A.here.refl r' (f₄ j)) live
  have own := congrNext D.A live (pad e (by decide)) eqB (pad m₂ (by have := nextDepth; omega))
  have right₁ := Short.carryLink path right
  have other := Short.belowLink D.O v₂ live (pad rp (by decide)) right₁
  have idx := linkIndex D live eqI (pad other (by decide))
  have other' := (tab.map all).ofLink D live idx
  have agree := uniqueNext D (h.map all) (u.map all) v₃ live (pad rq (by decide))
    (pad (carry j₄ lt) (by decide)) (pad (carryCheck j₄ ck) (by decide))
    (pad own (by decide)) other'
  have no := Decide.carryNotEq (w:=((w.map f).map f₁)) (p:=v) (x:=f₁ x) (y:=f₁ y) back deny
  exact pad (Decide.denyEq live rv' no agree) (by decide)

open Order.Compose.Joint.Ordinals (Inputs outer inner claimDepth)
open GroundRules (Ready Rule)

/-- The two ordinary inductions which compare the checked indices. -/
def comparisonRules : List Rule :=
  [GroundRules.left, GroundRules.right]

theorem comparisonInputs {c b κ : Fin n} (A : SiteAt Γ c b κ)
    (h : Ready Γ rules) (r : Ready Γ comparisonRules) : Inputs Γ :=
  ⟨Short.Projected.siteGround A,h extRule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    r GroundRules.left (.head _),r GroundRules.right (.tail _ (.head _))⟩

theorem Allocated.functional (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (K : Inputs Γ) (ck : Pf Γ (checkAt S σ) 512) (ol : Pf Γ (ordinalFormula σ) 512)
    (listed : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^247))
    (h : UniqueLegal Γ w q η Y B F S) :
    Pf Γ (tr q w.carrier w.order (three T t Y) (functional 0)) (2^248+2^247) :=
  pad (Single.force (tab.single C vq h (Least.uniquePick C vq K ck ol listed)) C.O vq t Y) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryCoordinate
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFunctional
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsPairSame
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseDeny
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortSupply
import Q5Bounds.Q5.Lower.Frontend.CodeHeadEquality

/-! # Reading the chosen value of a legal history -/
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
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Foundation (carryMem)
open Order.Compose (Hit Goal done small)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

namespace Coordinates
open private Short.rawLinkSlots from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier
open Q5Bounds.Choice.SetForcing
open private Paths.prefixF from Q5Bounds.Choice.LongPaths

def forwards (Γ : List (HF.Formula n)) (w : Site n) (p j u s : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r i x, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^241) →
      Pf Δ (memAt (w.map f) r i (f j)) (2^246) →
      Pf Δ (Link (w.map f) r (f u) i x) (2^246) →
      Pf Δ (Link (w.map f) r (f s) i x) (2^247)

def shortAt (w : Site n) (p j u s : Fin n) :=
  tr p w.carrier w.order (three u s j) (Paths.prefixF 0 1 2)

private theorem firstMem {ρ : Fin 4 → Fin n}
    (h : Pf Γ (memAt w p (ρ 0) (ρ 3)) d) :
    Pf Γ (tr p w.carrier w.order ρ (.mem 0 3)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem carryShort (k : Force.extend f Γ Δ) (h : Pf Γ (shortAt w p j u s) d) :
    Pf Δ (shortAt (w.map f) (f p) (f j) (f u) (f s)) d := by
  have g := carryAt k h
  rw [SetArithmetic.three_map] at g
  exact g

theorem forward (C : Short.Rules Γ w) (h : Pf Γ (shortAt w p j u s) (2^242)) :
    forwards Γ w p j u s := by
  intro m Δ f k r i x vr rp mem hit
  let Q := HF.Formula.imp (entry (2:Fin 5) 1 0) (entry 3 1 0)
  let P := HF.Formula.imp (.mem (0:Fin 4) 3) (.all Q)
  let ρ : Fin 4 → Fin m := Fin.cases i (three (f u) (f s) (f j))
  let τ : Fin 5 → Fin m := Fin.cases x ρ
  have l := everyAt (φ:=P) (by unfold P Q; decide +kernel) (carryShort k h) i
  have g := applyAt (σ:=ρ) (a:=.mem 0 3) (b:=.all Q)
    (by unfold Q; decide +kernel) l vr rp (firstMem (ρ:=ρ) (w:=w.map f) mem)
  have v := everyAt (φ:=Q) (by unfold Q; decide +kernel) g x
  have l₁ : Pf Δ (tr r (f w.carrier) (f w.order) τ (entry 2 1 0)) (2^246) := by
    rw [Short.rawLinkSlots]
    exact hit
  have z := applyAt (a:=entry (2:Fin 5) 1 0) (b:=entry 3 1 0)
    (by decide +kernel) v vr (ap ((C.O.map k).refl r) vr) l₁
  rw [Short.rawLinkSlots] at z
  exact pad z (by decide)

end Coordinates

namespace Coordinates
open Q5Bounds.Choice.SetForcing
open private Paths.prefixF from Q5Bounds.Choice.LongPaths
open private Normal.supplies from Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsRows
open private Short.rawLinkSlots from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier
open private reverseEq from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathDense
variable {l h c J X : Fin n}

private def seq : HF.Formula 3 := seqFormula 0 1 2
private def move : HF.Formula 9 :=
  andF (entry 3 2 0) (rename (slots 1 0 5 6 7 8) pick)
private def rows : HF.Formula 9 :=
  andF (rename (three 1 3 2) (Paths.prefixF 0 1 2)) move
private def facts : HF.Formula 9 :=
  andF (rename (three 1 2 5) seq) rows
private def more : HF.Formula 6 := .all (.imp (.mem 0 2) (ex (ex facts)))

private theorem shape : legal = andF (rename (three 0 1 2) seq) more := rfl

private theorem atLength {ρ : Fin 7 → Fin n}
    (h : Pf Γ (memAt w p (ρ 0) (ρ 2)) d) :
    Pf Γ (tr p w.carrier w.order ρ (.mem 0 2)) d := h

private theorem bot {k : Nat} {ρ : Fin k → Fin n} {C D : Fin n}
    (h : Pf Γ (tr p C D ρ .bot) d) : Pf Γ .bot d := h

private theorem forceBot {k : Nat} {ρ : Fin k → Fin n} {C D : Fin n}
    (h : Pf Γ .bot d) : Pf Γ (tr p C D ρ .bot) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem carryLegal (k : Force.extend f Γ Δ) (h : Pf Γ (legalAt w p s i Y B F S) d) :
    Pf Δ (legalAt (w.map f) (f p) (f s) (f i) (f Y) (f B) (f F) (f S)) d := by
  have g := carryAt k h
  rw [slotsMap] at g
  exact g

theorem lowerLegal (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rp : Pf Γ (edge w r p) (2^241)) (h : Pf Γ (legalAt w p s i Y B F S) (2^245)) :
    Pf Γ (legalAt w r s i Y B F S) (2^246) := by
  let P := edge w r p
  have O : Force.Preorder (P :: Γ) w := C.O.map (Force.addContext Γ P)
  have l := descend (a:=legal) O .arrow legalDepth (Order.extra P vp)
    (Order.extra P vr) (get List.mem_cons_self) (Order.extra P h)
  exact pad (l.inlineProof rp) (by have := legalDepth; omega)

private theorem openLegal (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (legalAt w p s i Y B F S) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^239) →
        Pf Δ (History (w.map f) r (f i) (f Y) (f s)) (2^240) →
        Pf Δ (tr r (f w.carrier) (f w.order) (slots (f s) (f i) (f Y) (f B) (f F) (f S)) more) 0 →
        Pf Δ .bot e) : Pf Γ .bot (max (max d (2^239)) e + 25) := by
  rw [legalAt,shape] at h
  refine openBoth (a:=rename (three (0:Fin 6) 1 2) seq) (b:=more) C.O vp
    .arrow (by decide +kernel) h ?_
  intro m Δ f k r vr rp hist rest
  rw [reindex,SetArithmetic.three_map] at hist
  rw [slotsMap] at rest
  exact go k r (pad vr (by decide)) rp hist rest

structure Selection (Γ : List (HF.Formula n)) (w : Site n)
    (p s j Y B F S u x : Fin n) (d : Nat) : Prop where
  hist : Pf Γ (History w p j Y u) d
  past : Pf Γ (shortAt w p j u s) d
  entry : Pf Γ (Link w p s j x) d
  select : Pf Γ (pickAt w p u x Y B F S) d

theorem Selection.map (h : Selection Γ w p s j Y B F S u x d) (k : Force.extend f Γ Δ) :
    Selection Δ (w.map f) (f p) (f s) (f j) (f Y) (f B) (f F) (f S) (f u) (f x) d := by
  have g := carryAt k h.select
  rw [slotsMap] at g
  exact ⟨carryHistory k h.hist,carryShort k h.past,Short.carryLink k h.entry,g⟩

private theorem lowerShort (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^239))
    (h : Pf Γ (shortAt w p j u s) d) :
    Pf Γ (shortAt w r j u s) (max d (2^239)+1500) := by
  have sm : depth (Paths.prefixF (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (descend (a:=Paths.prefixF (0:Fin 3) 1 2) O (.every .arrow) sm vp vr rp h) (by omega)

theorem Selection.below (h : Selection Γ w p s j Y B F S u x (2^240+5000))
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^239+64)) :
    Selection Γ w r s j Y B F S u x (2^241) := by
  let E := edge w r p
  have O : Force.Preorder (E :: Γ) w := C.O.map (Force.addContext Γ E)
  have v := Order.extra E vp
  have l := Order.extra E vr
  have e : Pf (E :: Γ) E (2^239) := get List.mem_cons_self
  have g := refineHistory O v l e (Order.extra E h.hist)
  have t := lowerShort O v l e (Order.extra E h.past)
  have b := Short.belowLink O v l e (Order.extra E h.entry)
  have z := descend (a:=pick) O .arrow pickDepth v l e (Order.extra E h.select)
  exact ⟨pad (g.inlineProof rp) (by decide),pad (t.inlineProof rp) (by decide),
    pad (b.inlineProof rp) (by decide),pad (z.inlineProof rp) (by have := pickDepth; omega)⟩

private theorem lowerHistory (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^239+16))
    (h : Pf Γ (History w p j Y u) (2^240)) :
    Pf Γ (History w r j Y u) (2^240+5000) := by
  let E := edge w r p
  have g : Pf (E :: Γ) (History w r j Y u) (2^240+1500) :=
    refineHistory (O.map (Force.addContext Γ E)) (Order.extra E vp)
    (Order.extra E vr) (get List.mem_cons_self) (Order.extra E h)
  apply (rp.cut g).enlarge _ (by decide)
  have d₁ : depth (History w r j Y u) ≤ 640 :=
    (Source.Forcing.Realize.Critical.forceDepth (seqFormula (0:Fin 3) 1 2)
      r w.carrier w.order (three u j Y)).trans (by decide +kernel)
  have d₂ := Atoms.EqLogic.edgeDepth w r p
  simp only [price,depth,Force.K]
  omega

private theorem openFacts {ρ : Fin 9 → Fin n} (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (tr p w.carrier w.order ρ facts) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^239+24) →
        Selection Δ (w.map f) r (f (ρ 3)) (f (ρ 2)) (f (ρ 5)) (f (ρ 6))
          (f (ρ 7)) (f (ρ 8)) (f (ρ 1)) (f (ρ 0)) (2^240+5000) →
        Pf Δ .bot e) : Pf Γ .bot (max e (2^239)+75) := by
  unfold facts at h
  refine pad (openBoth (a:=rename (three (1:Fin 9) 2 5) seq) (b:=rows)
    (e:=max e (2^239)+50) C.O vp .arrow (by decide +kernel) h ?_) (by omega)
  intro m Δ f a q vq qp hist rest
  have v := pad vq (by decide : 0 ≤ 512)
  unfold rows at rest
  refine pad (openBoth (a:=rename (three (1:Fin 9) 3 2) (Paths.prefixF 0 1 2)) (b:=move)
    (e:=max e (2^239)+25) (C.O.map a) v (.every .arrow)
    (by decide +kernel) rest ?_) (by omega)
  intro m₁ Θ g b t vt tq past last
  have ab := comp a b
  have t₁ := pad vt (by decide : 0 ≤ 512)
  unfold move at last
  refine pad (openBoth (a:=entry (3:Fin 9) 2 0) (b:=rename (slots 1 0 5 6 7 8) pick)
    (e:=e) (C.O.map ab) t₁ .arrow (by decide +kernel) last ?_) (by omega)
  intro m₂ Λ l k r vr rt got yes
  have all := comp ab k
  have bk := comp b k
  have O := C.O.map all
  have v₁ := carryValid bk v
  have v₂ := carryValid k t₁
  have v₃ := pad vr (by decide : 0 ≤ 512)
  have rq := chainJoin O v₁ v₂ v₃ rt (carryEdge k tq)
  have rp := chainJoin O (carryValid all vp) v₁ v₃ rq (carryEdge bk qp)
  rw [reindex,SetArithmetic.three_map] at hist past
  rw [reindex,slotsMap] at yes
  rw [Short.rawLinkSlots] at got
  have h₁ := carryHistory (w:=w.map f) bk hist
  have h₂ := carryShort (w:=w.map (g ∘ f)) k past
  have later := lowerShort O v₂ v₃ rt h₂
  exact go all r v₃ (pad rp (by decide))
    ⟨lowerHistory O v₁ v₃ (pad rq (by decide)) h₁,pad later (by decide),
      pad got (by decide),pad yes (by decide)⟩

private theorem memberCheck (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt i a) 512) (cj : Pf Γ (checkAt j b) 512)
    (ba : Pf Γ (.mem b a) 2048) : Pf Γ (memAt w p j i) (2^245) := by
  let P := HF.Formula.mem b a
  have D := C.map (Force.addContext Γ P)
  have g := Decide.Graph.realiseAt w p D.E D.pair D.zero D.uniq
    (Order.extra P ci) (get List.mem_cons_self) (Order.extra P cj)
  have m := Decide.childMember D.A (Order.extra P vp) g
  exact pad (m.inlineProof ba) (by decide)

/-- The prefix, value and least move are supplied together. -/
theorem select (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ci : Pf Γ (checkAt i a) 512) (cj : Pf Γ (checkAt j b) 512)
    (ba : Pf Γ (.mem b a) 2048) (h : Pf Γ (legalAt w p s i Y B F S) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r u x, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^239+64) →
        Selection Δ (w.map f) r (f s) (f j) (f Y) (f B) (f F) (f S) u x (2^240+5000) →
        Pf Δ .bot e) : Pf Γ .bot (max (max d e) (2^245)+200) := by
  let k := max (max d e) (2^245)
  refine pad (openLegal (e:=k+150) C vp h ?_) (by unfold k; omega)
  intro m Δ f l q vq qp _ all
  have D := C.map l
  let ρ : Fin 7 → Fin m := Fin.cases (f j) (slots (f s) (f i) (f Y) (f B) (f F) (f S))
  have g := memberCheck D vq (carryCheck l ci) (carryCheck l cj) (carry l ba)
  have expected := everyAt (φ:=.imp (.mem 0 2) (ex (ex facts))) (by decide +kernel) all (f j)
  have got := applyAt (a:=.mem 0 2) (b:=ex (ex facts)) (σ:=ρ)
    (by decide +kernel) expected vq (ap (D.O.refl q) vq) (atLength (w:=w.map f) (ρ:=ρ) g)
  refine pad (openEx (e:=k+115) D.O vq (by decide +kernel) got ?_) (by unfold k; omega)
  intro m₁ Θ α l₁ v u vv vq' h₁
  have le := comp l l₁
  have v₁ := pad vv (by decide : 0 ≤ 512)
  have vq₁ := carryValid l₁ vq
  have vp₁ := chainJoin (C.O.map le) (carryValid le vp) vq₁ v₁ vq' (carryEdge l₁ qp)
  refine pad (openEx (e:=k+85) (C.O.map le) v₁ (by decide +kernel) h₁ ?_) (by unfold k; omega)
  intro m₂ Φ β z t x vt tv row
  have total := comp le z
  have v₂ := pad vt (by decide : 0 ≤ 512)
  have v₁' := carryValid z v₁
  have tp := chainJoin (C.O.map total) (carryValid total vp) v₁' v₂ tv (carryEdge z vp₁)
  refine pad (openFacts (e:=e) (C.map total) v₂ row ?_) (by unfold k; omega)
  intro m₃ Ψ γ j₁ r vr rt result
  have chain := comp total j₁
  have v₂' := carryValid j₁ v₂
  have rp := chainJoin (C.O.map chain) (carryValid chain vp) v₂' vr rt (carryEdge j₁ tp)
  exact go chain r (γ (β u)) (γ x) vr (pad rp (by decide)) result

private def reject : HF.Formula 3 :=
  .imp (functional 0) (.imp (andF Normal.supplies Normal.noStrays) .bot)

/-- The first conjunct is a negation. A denial of the sequence
therefore persists to the condition where both conjuncts are read. -/
theorem history (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (legalAt w p s i Y B F S) d) :
    Pf Γ (History w p i Y s) (max d (2^240)+2100) := by
  let k := max d (2^240)
  refine pad (introAt (d:=k+2090) (σ:=three s i Y) (a:=reject) (b:=.bot)
    (C:=w.carrier) (D:=w.order) p (by decide +kernel) ?_) (by unfold k; omega)
  intro m Δ f l r vr rp no
  rw [SetArithmetic.three_map] at no
  have D := C.map l
  have v := pad vr (by decide : 0 ≤ 512)
  have g := descend (a:=legal) D.O .arrow legalDepth (carryValid l vp) v
    (pad rp (by decide)) (carryLegal l h)
  refine forceBot (pad (openLegal (e:=2^240+10) D v g ?_) ?_)
  · intro m₁ Θ α b z vz zr seq' _
    have E := C.map (comp l b)
    have no' := carryAt b no
    rw [SetArithmetic.three_map] at no'
    have vr' := carry b v
    have up := descend (a:=reject) E.O .arrow (by decide +kernel)
      vr' vz zr no'
    have bad := applyAt (a:=reject) (b:=.bot) (by decide +kernel)
      seq' vz (ap (E.O.refl z) vz) up
    exact pad (bot bad) (by decide +kernel)
  · have := legalDepth
    unfold k
    omega

theorem entryEquality (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (History w p i Y s) (2^247))
    (l : Pf Γ (Link w p s j x) (2^241)) (r : Pf Γ (Link w p s j y) (2^241)) :
    Pf Γ (eqAt w p x y) (2^247+3000) := by
  refine pad (Decide.regular (d:=2^247+2900) (σ:=two x y) C.A vp (.eq 0 1)
    (by decide) ?_) (by decide)
  intro m Δ f k q vq qp no
  rw [SetArithmetic.two_map] at no
  have D := C.map k
  have h₁ := refineHistory D.O (carryValid k vp) vq (pad qp (by decide)) (carryHistory k h)
  change Pf Δ (tr q (f w.carrier) (f w.order) (three (f s) (f i) (f Y))
    (andF (functional 0) (andF Normal.supplies Normal.noStrays))) _ at h₁
  refine pad (openBoth (a:=functional (0:Fin 3)) (b:=andF Normal.supplies Normal.noStrays)
    (e:=2^247+50) D.O vq (.every (.every (.every .arrow)))
    (by decide +kernel) h₁ ?_) (by decide)
  intro m₁ Θ α b t vt tq one _
  have all := comp k b
  have E := C.map all
  have v := pad vt (by decide : 0 ≤ 512)
  have u := carryValid all vp
  have vq' := carryValid b vq
  have qp' := carryEdge b qp
  have lq := Short.belowLink E.O u vq' (pad qp' (by decide)) (Short.carryLink all l)
  have rq := Short.belowLink E.O u vq' (pad qp' (by decide)) (Short.carryLink all r)
  have l' := Short.belowLink E.O vq' v tq lq
  have r' := Short.belowLink E.O vq' v tq rq
  rw [SetArithmetic.three_map] at one
  have eq := atSingle (i:=α (f j)) (x:=α (f x)) (y:=α (f y)) E.O v (ap (E.O.refl t) v) one (pad l' (by decide)) (pad r' (by decide))
  have bad := Decide.carryNotEq (w:=w.map f) (p:=q) (x:=f x) (y:=f y) b no
  exact pad (Decide.denyEq (w:=w.map (α ∘ f)) (p:=α q) (x:=α (f x)) (y:=α (f y)) v tq bad eq) (by decide)

theorem Selection.value (h : Selection Γ w p s j Y B F S u x (2^241))
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (hist : Pf Γ (History w p i Y s) (2^247))
    (l : Pf Γ (Link w p s j y) (2^241)) :
    Pf Γ (pickAt w p u y Y B F S) (2^248) := by
  have g := entryEquality C vp hist h.entry l
  let k := 2^247+2^245
  have rev := reverseEq C.A vp g
  have self (z : Fin n) : Pf Γ (eqAt w p z z) k :=
    pad (ap (C.A.here.refl p z) vp) (by decide)
  have e : EqualAt Γ w p (slots u x Y B F S) (slots u y Y B F S) k :=
    ⟨Fin.cases (self u) (Fin.cases (pad g (by decide)) (fun m => self (slots u x Y B F S m.succ.succ))),
     Fin.cases (self u) (Fin.cases (pad rev (by decide)) (fun m => self (slots u x Y B F S m.succ.succ)))⟩
  exact pad (ap (e.transfer C.A vp (by decide) pickDepth) h.select)
    (by have := pickDepth; unfold k; omega)

theorem lowerLink (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rp : Pf Γ (edge w r p) (2^240)) (h : Pf Γ (Link w p s j x) 0) :
    Pf Γ (Link w r s j x) (2^241) := by
  let P := edge w r p
  have O : Force.Preorder (P :: Γ) w := C.O.map (Force.addContext Γ P)
  have l := Short.belowLink O (Order.extra P vp) (Order.extra P vr)
    (get List.mem_cons_self) (Order.extra P h)
  exact pad (l.inlineProof rp) (by decide)

end Coordinates
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

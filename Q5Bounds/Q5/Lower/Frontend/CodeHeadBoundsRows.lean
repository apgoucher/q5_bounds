import Q5Bounds.Q5.Lower.Frontend.CodeHeadBounds
import Q5Bounds.Q5.Lower.Frontend.CodeHeadLocal

/-! # Reading a member of an arbitrary forced sequence

The no-stray-elements clause identifies the member densely with an
ordered pair. Both endpoint memberships hold at the same refinement.
-/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Dependent (History openEx openBoth)
open Q5Bounds.Choice (seqFormula)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin k → Fin n} {a b : HF.Formula k}
  {p I X B V H A i x r y z : Fin n}

abbrev IsPair (w : Site n) (p x y z : Fin n) :=
  F p w.carrier w.order (three x y z) (ordered 0 1 2)

/-- The first conjunct may be atomic. A proof of the second
conjunct at a later condition suffices. -/
theorem takeRight (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (sz : depth (andF a b) ≤ 140) (yes : Pf Γ (F p w.carrier w.order σ (andF a b)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (F q (f w.carrier) (f w.order) (f ∘ σ) b) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^239)) e + 25) := by
  have k : Pf Γ (F p w.carrier w.order σ (.imp a (.imp b .bot))) (e+10+10) := by
    apply introAt _ (by rw [depth_and] at sz; simp only [depth]; omega)
    intro m Δ f i r vr rp _
    apply introAt _ (by rw [depth_and] at sz; simp only [depth]; omega)
    intro j Ξ g l q vq qr bq
    have h := comp i l
    have qp := chainJoin (o.map h) (carryValid h vp)
      (pad (carry l vr) (by decide)) (pad vq (by decide)) qr (carry l rp)
    exact go h q vq (pad qp (by decide)) bq
  change Pf Γ (F p w.carrier w.order σ (.imp (.imp a (.imp b .bot)) .bot)) d at yes
  change depth (.imp (.imp a (.imp b .bot)) .bot) ≤ 140 at sz
  exact pad (applyAt sz yes vp (ap (o.refl p) vp) k) (by omega)

theorem takeMember {j u : Fin k} (D : Foundation.Data Γ w)
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (sz : depth (andF (.mem j u) b) ≤ 140)
    (yes : Pf Γ (F p w.carrier w.order σ (andF (.mem j u) b)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (memAt (w.map f) q (f (σ j)) (f (σ u))) (2^244+4) →
        Pf Δ (F q (f w.carrier) (f w.order) (f ∘ σ) b) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^239)) e + 25) := by
  have k : Pf Γ (F p w.carrier w.order σ (.imp (.mem j u) (.imp b .bot))) (e+10+10) := by
    apply introAt _ (by rw [depth_and] at sz; simp only [depth]; omega)
    intro m Δ f i r vr rp ar
    have m₀ : Pf Δ (memAt (w.map f) r (f (σ j)) (f (σ u))) 0 := ar
    apply introAt _ (by rw [depth_and] at sz; simp only [depth]; omega)
    intro j Ξ g l q vq qr bq
    have h := comp i l
    have vr' := pad (carry l vr) (by decide : 0 ≤ 512)
    have v := pad vq (by decide : 0 ≤ 512)
    have qp := chainJoin (o.map h) (carryValid h vp) vr' v qr (carry l rp)
    have up := carryMem l m₀
    have down := lower (D.map h) vr' v qr up
    exact go h q vq (pad qp (by decide)) down bq
  change Pf Γ (F p w.carrier w.order σ (.imp (.imp (.mem j u) (.imp b .bot)) .bot)) d at yes
  change depth (.imp (.imp (.mem j u) (.imp b .bot)) .bot) ≤ 140 at sz
  exact pad (applyAt sz yes vp (ap (o.refl p) vp) k) (by omega)

def row : HF.Formula 6 :=
  andF (.mem 1 4) (andF (.mem 0 5) (ordered 1 0 2))

def noStrays : HF.Formula 3 := .all (.imp (.mem 0 1) (ex (ex row)))

private def supplies : HF.Formula 3 :=
  .all (.imp (.mem 0 2) (ex (andF (.mem 0 4) (entry 2 1 0))))

def AtPair (Γ : List (HF.Formula n)) (w : Site n) (p I X z : Fin n) (e : Nat)
    (slack : Nat := 64) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q j u, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (edge (w.map f) q (f p)) (2^239+slack) →
      Pf Δ (memAt (w.map f) q j (f I)) (2^245) →
      Pf Δ (memAt (w.map f) q u (f X)) (2^245) →
      Pf Δ (IsPair (w.map f) q j u (f z)) 0 → Pf Δ .bot e

private theorem rowPair {σ : Fin 6 → Fin n}
    (h : Pf Γ (F p w.carrier w.order σ (ordered 1 0 2)) 0) :
    Pf Γ (IsPair w p (σ 1) (σ 0) (σ 2)) 0 := by
  rw [show ordered (1:Fin 6) 0 2 = rename (three 1 0 2) (ordered 0 1 2) by rfl,
    reindex,SetArithmetic.three_map] at h
  exact h

private theorem memberAt {σ : Fin 4 → Fin n}
    (h : Pf Γ (memAt w p (σ 0) (σ 1)) d) :
    Pf Γ (F p w.carrier w.order σ (.mem 0 1)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt

private theorem openRow (D : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (F p w.carrier w.order (Fin.cases z (three y I X)) (ex (ex row))) d)
    (go : AtPair Γ w p I X z e 40) :
    Pf Γ .bot (max (max d (2^239)) e + 100) := by
  refine pad (openEx (e:=max (2^239) e+69) o vp (by decide +kernel) h ?_) (by omega)
  intro m Δ f i q j vq qp h₁
  have v := pad vq (by decide : 0 ≤ 512)
  refine pad (openEx (e:=max (2^239) e+50) (o.map i) v (by decide +kernel) h₁ ?_) (by omega)
  intro l Θ g a r u vr rq h₂
  have ia := comp i a
  have v' := pad vr (by decide : 0 ≤ 512)
  have rp := chainJoin (o.map ia) (carryValid ia vp) (carry a v) v' rq (carry a qp)
  unfold row at h₂
  refine pad (takeMember (e:=max (2^239) e+25) (j:=1) (u:=4) (D.map ia) (o.map ia) v'
    (by decide +kernel) h₂ ?_) (by omega)
  intro b Λ t c s vs sr ji h₃
  have iac := comp ia c
  have v'' := pad vs (by decide : 0 ≤ 512)
  have sp := chainJoin (o.map iac) (carryValid iac vp) (carry c v') v'' sr (carry c rp)
  refine pad (takeMember (e:=e) (j:=0) (u:=5) (D.map iac) (o.map iac) v''
    (by decide +kernel) h₃ ?_) (by omega)
  intro b' Φ l' k q' vq' qs ux h₄
  have allSteps := comp iac k
  have v₄ := pad vq' (by decide : 0 ≤ 512)
  have vs' := carryValid k v''
  have q'p := chainJoin (o.map allSteps) (carryValid allSteps vp) vs' v₄ qs (carry k sp)
  have hi := carryMem k ji
  have ji' := lower (D.map allSteps) vs' v₄ qs hi
  exact go allSteps q' (l' (t (g j))) (l' (t u)) v₄ (pad q'p (by decide))
    (pad ji' (by decide)) (pad ux (by decide)) (rowPair (w:=w.map (l' ∘ t ∘ g ∘ f)) h₄)

/-- Specialize the final conjunct of Seq at an arbitrary forced member.
The pair witnesses can be chosen after any prior refinement. -/
theorem readHistory (D : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (h : Pf Γ (History w p I X y) (2^245))
    (m₀ : Pf Γ (memAt w p z y) (2^245)) (go : AtPair Γ w p I X z e) :
    Pf Γ .bot (max (2^245) e + 200) := by
  change Pf Γ (F p w.carrier w.order (three y I X)
    (andF (functional 0) (andF supplies noStrays))) _ at h
  refine pad (takeRight (e:=max (2^245) e+150) o vp (by decide +kernel) h ?_) (by omega)
  intro m Δ f i q vq qp yes
  have v := pad vq (by decide : 0 ≤ 512)
  refine pad (takeRight (e:=max (2^245) e+125) (o.map i) v
    (by decide +kernel) yes ?_) (by omega)
  intro l Θ g a r vr rq tail
  have ia := comp i a
  have v' := pad vr (by decide : 0 ≤ 512)
  have rp := chainJoin (o.map ia) (carryValid ia vp) (carry a v) v' rq (carry a qp)
  have mem := lower (D.map ia) (carryValid ia vp) v' rp (carryMem ia m₀)
  unfold noStrays at tail
  rw [SetArithmetic.three_map,SetArithmetic.three_map] at tail
  have h₁ := everyAt (by decide +kernel) tail (g (f z))
  have z₁ := applyAt (by decide +kernel) h₁ vr (ap ((o.map ia).refl r) vr)
    (memberAt (w:=w.map (g ∘ f))
      (σ:=Fin.cases (g (f z)) (three (g (f y)) (g (f I)) (g (f X)))) mem)
  refine pad (openRow (e:=e) (D.map ia) (o.map ia) v' z₁ ?_) (by unfold Force.T; omega)
  intro b Λ t c u j x vu ur ji hx o₁
  have iac := comp ia c
  have up := chainJoin (o.map iac) (carryValid iac vp) (carry c v') vu ur (carry c rp)
  exact go iac u j x vu (pad up (by decide)) ji hx o₁

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end

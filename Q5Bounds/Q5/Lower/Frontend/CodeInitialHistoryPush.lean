import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPushTests

/-! # Moving a history along the collected graph

The old condition is the first fixed coordinate of the tuple. The two
order tables then move to their images. Each remaining argument follows
the given graph entry, including repetitions. The truth of an entire
sequence statement transfers without transporting its individual rows. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open Force (Site Pf K get pad comp carry checkAt edge)
open HeadForcing.Dependent (History Link)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (seqFormula)
open Measure.Pinned (registered)
open Source.Forcing.Realize.Critical
variable {n m k d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
    {E κ p t η r x C B T C' B' r' x' q y y' a i : Fin n}

open Atoms.EqLogic (memAt eqAt)
open SetArithmetic (rename two)
open Hierarchy.FirstHead

structure Transport (Γ : List (HF.Formula n)) (w v : Site n) (E κ : Fin n) : Prop where
  core : ∃ W R L Y l, Initial.Core Γ E W R L Y κ l
  low : SiteAt Γ w.carrier w.order κ
  checks : GroundRules.Ready Γ CheckLow.rules
  carrier : Pf Γ (entry E w.carrier v.carrier) 0
  order : Pf Γ (entry E w.order v.order) 0
  equality : Pf Γ (testAt E (.eq 0 1 : HF.Formula 2)) 0
  denial : Pf Γ (testAt E (.imp (.eq 0 1) .bot : HF.Formula 2)) 0
  member : Pf Γ (testAt E (.mem 0 1 : HF.Formula 2)) 0
  links : Pf Γ (testAt E (entry 0 1 2 : HF.Formula 3)) 0
  histories : Pf Γ (testAt E (seqFormula 0 1 2 : HF.Formula 3)) 0

theorem Transport.map (h : Transport Γ w v E κ) (j : Force.extend f Γ Δ) :
    Transport Δ (w.map f) (v.map f) (f E) (f κ) := by
  obtain ⟨W,R,L,Y,l,c⟩ := h.core
  exact ⟨⟨_,_,_,_,_,c.map j⟩,h.low.map j,h.checks.map j,carry j h.carrier,
    carry j h.order,renLaw _ j h.equality,renLaw _ j h.denial,
    renLaw _ j h.member,renLaw _ j h.links,renLaw _ j h.histories⟩

theorem Scope.transport (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (paid : Force.extend α transportTests Γ) :
    Transport Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 0) (α 5) := by
  have checks : GroundRules.Ready transportTests CheckLow.rules := by
    have h : GroundRules.Ready fixedTheory CheckLow.rules := GroundRules.ready _ _
    exact fun z hz => List.mem_append_right _ (h z hz)
  have e : Force.extend α licences Γ := fun z hz => paid z (List.mem_append_left _ hz)
  refine ⟨⟨_,_,_,_,_,s.graph.toCore⟩,s.low,checks.map paid,s.images.carrier,
    s.images.order,?_,?_,?_,?_,?_⟩
  · exact renLaw _ e (get (.head _))
  · exact renLaw _ e (get (.tail _ (.head _)))
  · exact renLaw _ e (get (.tail _ (.tail _ (.head _))))
  · exact renLaw _ e (get (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact renLaw _ e (get (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

theorem Transport.fixed (h : Transport Γ w v E κ)
    (vp : Pf Γ (Force.valid w p) 512) : Pf Γ (entry E p p) 1600 := by
  obtain ⟨_,_,_,_,_,c⟩ := h.core
  let j := Force.addContext Γ (Force.valid w p)
  have e := conditionFixedShort (q:=p) (c.map j) (h.low.map j) (get List.mem_cons_self)
  exact pad (e.inlineProof vp) (by decide)

theorem Transport.check (h : Transport Γ w v E κ)
    (lt : Pf Γ (.mem a κ) 72) (ci : Pf Γ (checkAt i a) 120) :
    Pf Γ (entry E i i) (2^248) := by
  obtain ⟨_,_,_,_,_,c⟩ := h.core
  exact checkFixed c h.low h.checks lt ci

theorem Transport.link (h : Transport Γ w v E κ) (vp : Pf Γ (Force.valid w p) 512)
    (er : Pf Γ (entry E r r') (2^248)) (ex : Pf Γ (entry E x x') (2^248))
    (ey : Pf Γ (entry E y y') (2^248)) (yes : Pf Γ (Link w p r x y) (2^248)) :
    Pf Γ (Link v p r' x' y') (2^248+200) :=
  transfer (P:=entry 0 1 2) (by decide) h.links (pad (h.fixed vp) (by decide))
    (pad h.carrier (by decide)) (pad h.order (by decide)) er ex ey yes

theorem Transport.history (h : Transport Γ w v E κ) (vp : Pf Γ (Force.valid w p) 512)
    (ex : Pf Γ (entry E x x') (2^248)) (ei : Pf Γ (entry E r r') (2^248))
    (ey : Pf Γ (entry E y y') (2^248)) (yes : Pf Γ (History w p r y x) (2^248)) :
    Pf Γ (History v p r' y' x') (2^248+200) :=
  transfer (P:=seqFormula 0 1 2) (by decide +kernel) h.histories (pad (h.fixed vp) (by decide))
    (pad h.carrier (by decide)) (pad h.order (by decide)) ex ei ey yes

private def args (w : Site n) (p x y : Fin n) : Fin 5 → Fin n :=
  Fin.cases p (Fin.cases w.carrier (Fin.cases w.order (two x y)))

private theorem unpack (w : Site n) (p x y : Fin n) (A : HF.Formula 2) :
    rename (args w p x y) (atomic.translate A 0 1 2 Atomic.slots) =
    DC.First.tr p w.carrier w.order (two x y) A := by
  rw [Hierarchy.FirstHead.renameAtomic]
  have l : args w p x y ∘ Atomic.slots = two x y := funext fun _ => rfl
  rw [l]
  rfl

private theorem binary (h : Transport Γ w v E κ) (vp : Pf Γ (Force.valid w p) 512)
    (ex : Pf Γ (entry E x x') (2^246)) (ey : Pf Γ (entry E y y') (2^246))
    (A : HF.Formula 2) (sm : depth A ≤ 120) (law : Pf Γ (testAt E A) 0)
    (yes : Pf Γ (DC.First.tr p w.carrier w.order (two x y) A) (2^246)) :
    Pf Γ (DC.First.tr p v.carrier v.order (two x' y') A) (2^246+200) := by
  rw [← unpack w] at yes
  rw [← unpack v]
  apply tuple (clauseSize A sm) (by decide) law _ yes
  exact Fin.cases (pad (h.fixed vp) (by decide)) (Fin.cases (pad h.carrier (by decide))
    (Fin.cases (pad h.order (by decide)) (Fin.cases ex (Fin.cases ey fun i => i.elim0))))

theorem Transport.mem (h : Transport Γ w v E κ) (vp : Pf Γ (Force.valid w p) 512)
    (ex : Pf Γ (entry E x x') (2^246)) (ey : Pf Γ (entry E y y') (2^246))
    (yes : Pf Γ (memAt w p x y) (2^246)) : Pf Γ (memAt v p x' y') (2^246+200) :=
  binary h vp ex ey (.mem 0 1) (by decide) h.member yes

theorem Transport.equal (h : Transport Γ w v E κ) (vp : Pf Γ (Force.valid w p) 512)
    (ex : Pf Γ (entry E x x') (2^246)) (ey : Pf Γ (entry E y y') (2^246))
    (yes : Pf Γ (eqAt w p x y) (2^246)) : Pf Γ (eqAt v p x' y') (2^246+200) :=
  binary h vp ex ey (.eq 0 1) (by decide) h.equality yes

def apart (w : Site n) (p x y : Fin n) :=
  DC.First.tr p w.carrier w.order (two x y) (.imp (.eq 0 1) .bot)

theorem Transport.notEqual (h : Transport Γ w v E κ) (vp : Pf Γ (Force.valid w p) 512)
    (ex : Pf Γ (entry E x x') (2^246)) (ey : Pf Γ (entry E y y') (2^246))
    (yes : Pf Γ (apart w p x y) (2^246)) : Pf Γ (apart v p x' y') (2^246+200) :=
  binary h vp ex ey (.imp (.eq 0 1) .bot) (by decide) h.denial yes

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end

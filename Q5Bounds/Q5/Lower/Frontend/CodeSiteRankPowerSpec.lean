import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionReverseEntry
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionPreorder
import Q5Bounds.Q5.Lower.Frontend.CodeNumericNames

/-! # A local criterion for a power name

One and the same name z must work for all ambient names Y in all
extensions. The first clause checks the two activations at a common
condition. The second asks only for a dense representative of Y. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
open private Line.powersF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private basis lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private atomicAt targetMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
namespace Power
variable {b : Fin n}

def query : HF.Formula 2 := Superhuge.subset 0 1

def Dense (Γ : List (HF.Formula n)) (w : Site n) (u z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t y, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (named (w.map f) y) 512 →
    InclusionTest Δ (w.map f) t y (f u) →
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ q b, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) q (g t)) (2^245) →
        Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) q b (g (f z))) (2^246) →
        Pf Ξ (eqAt (w.map (g ∘ f)) q (g y) b) (2^248) →
        Pf Ξ .bot (2^248+1024)) → Pf Δ .bot (2^249+2^248)

structure Rows (Γ : List (HF.Formula n)) (w : Site n) (u z : Fin n) : Prop where
  cover : Union.Compress Γ w z u
  recode : Dense Γ w u z

theorem Rows.map (r : Rows Γ w u z) (i : Force.extend f Γ Δ) :
    Rows Δ (w.map f) (f u) (f z) :=
  ⟨Union.Compress.map r.cover i,fun j => r.recode (comp i j)⟩

def Produce (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ u,
    Inside Γ (targetSite α) (α 12) u (57+2^120) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ z,
      Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (2^243) →
      Rows Δ (targetSite (f ∘ α)) (f u) z → Pf Δ .bot (2^250)) →
    Pf Γ .bot (2^250+2^249)

attribute [local irreducible] eqAt

/-- The implication for an arbitrary ambient member, deduced from
    the literal cover by opening the two memberships successively. -/
private theorem covered (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (rows : Rows Γ w u z) (vp : Pf Γ (Force.valid w p) 512)
    (yz : Pf Γ (memAt w p y z) 512) (ay : Pf Γ (memAt w p a y) 512) :
    Pf Γ (memAt w p a u) (2^247+16) := by
  refine Decide.regular (σ:=two a u) (d:=2^247) A vp (.mem 0 1) (by decide) ?_
  intro m Δ f i r vr rp no
  rw [SetArithmetic.two_map] at no
  have D := A.map i
  let link := Force.self D.order (pad vr (by decide))
  have j : Union.Denial Δ (w.map f) r r (f a) (f z) (f z) (f u) (2^245) :=
    ⟨D,O.map i,(rows.map i).cover,vr,vr,pad link (by decide),no,
      pad (ap (D.here.refl r (f z)) vr) (by decide)⟩
  have h := lower D (carryValid i vp) vr rp (carryMem i yz)
  let P := memAt (w.map f) r (f a) (f y)
  have k := Force.addContext Δ P
  have m := (j.map k).contradiction (v:=f y)
    (pad (carryMem k h) (by decide)) (get List.mem_cons_self)
  have g := lower D (carryValid i vp) vr rp (carryMem i ay)
  exact pad (m.inlineProof g) (by decide)

theorem forward (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (rows : Rows Γ w u z) (vp : Pf Γ (Force.valid w p) 512)
    (ux : Pf Γ (eqAt w p u x) (2^245)) (yz : Pf Γ (memAt w p y z) 512) :
    Pf Γ (tr w p (two y x) query) (2^248) := by
  unfold query Superhuge.subset
  refine pad (Decide.forallI (d:=2^247+2^246+10) (by decide) ?_) (by decide)
  intro m Δ f i a _
  refine Decide.belowI (d:=2^247+2^246) (by decide) ?_
  intro k Ξ g j t vt tp ay
  rw [atomicAt] at ay ⊢
  have l := comp i j
  have B := A.map l
  have b := B.lowerEq (carryValid l vp) vt tp (carryEq l ux)
  have yz' := lower B (carryValid l vp) vt tp (carryMem l yz)
  let P := memAt (w.map (g ∘ f)) t (g (f y)) (g (f z))
  have h := Force.addContext Ξ P
  have c := covered (a:=g a) (y:=g (f y)) (B.map h) ((O.map l).map h)
    ((rows.map l).map h) (carryValid h vt) (get List.mem_cons_self) (carryMem h ay)
  exact pad (Decide.transport B vt (ap (B.here.refl t (g a)) vt) b (c.inlineProof yz'))
    (by decide)

private theorem useSubset (h : Pf Γ (tr w p (two y x) query) 512)
    (vt : Pf Γ (Force.valid w t) 512) (tp : Pf Γ (edge w t p) (2^245))
    (live : Pf Γ (named w a) Decide.H) (l : Pf Γ (memAt w t a y) Decide.H) :
    Pf Γ (memAt w t a x) (Decide.H+8) := by
  unfold query Superhuge.subset at h
  have use := Force.allE (by decide) h live
  exact Force.mp (e:=Decide.H) (by decide) use (pad vt (by decide)) (pad tp (by decide)) l

private theorem asTest (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vt : Pf Γ (Force.valid w t) 512)
    (tp : Pf Γ (edge w t p) 512)
    (xu : Pf Γ (eqAt w p x u) (2^245)) (h : Pf Γ (tr w p (two y x) query) 512) :
    InclusionTest Γ w t y u := by
  intro m Δ f i r a vr rt na ay
  have D := A.map i
  have rp : Pf Δ (edge (w.map f) r (f p)) (2^245) :=
    pad (Foundation.chain D (pad (carryValid i vp) (by decide))
      (pad (carryValid i vt) (by decide)) (pad vr (by decide)) rt (carryEdge i tp)) (by decide)
  have eq := D.lowerEq (carryValid i vp) vr rp (carryEq i xu)
  have k := carryTr i h
  rw [SetArithmetic.two_map] at k
  exact pad (Decide.transport D vr (ap (D.here.refl r a) vr) eq (useSubset k vr rp na ay)) (by decide)

private theorem regularMember (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (step : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ r, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) 512 →
        Pf Δ (notMem (w.map f) r (f y) (f z)) 512 → Pf Δ .bot d) :
    Pf Γ (memAt w p y z) (max d T+16) := by
  refine Decide.regular (σ:=two y z) (d:=d) A v (.mem 0 1) (by decide) ?_
  intro m Δ f i r vr rp no
  rw [SetArithmetic.two_map] at no
  exact step i r vr rp no

attribute [local irreducible] tr memAt Atoms.EqLogic.active
set_option maxHeartbeats 45000 in
theorem backward (A : Foundation.Data Γ w) (rows : Rows Γ w u z)
    (vp : Pf Γ (Force.valid w p) 512) (live : Pf Γ (named w y) 512)
    (xu : Pf Γ (eqAt w p x u) (2^245)) (h : Pf Γ (tr w p (two y x) query) 512) :
    Pf Γ (memAt w p y z) (2^249+2^248+16) := by
  refine regularMember (d:=2^249+2^248) A vp ?_
  intro m Δ f i r vr rp no
  have k := carryTr i h
  rw [SetArithmetic.two_map] at k
  have l : InclusionTest Δ (w.map f) r (f y) (f u) := asTest (A.map i) (carryValid i vp) vr rp (carryEq i xu) k
  have ny : Pf Δ (named (w.map f) (f y)) 512 := carry i live
  refine Rows.recode rows i r (f y) vr ny l ?_
  intro a Ξ g j q b vq qr active eq
  have yes := assignChild (x:=g (f y)) (y:=b) (z:=g (f z)) (w:=w.map (g ∘ f)) (p:=q) (d:=2^248) (A.map (comp i j)) vq active eq
  exact pad (denyMem vq qr (carryNotMem j no) yes) (by decide)

end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end

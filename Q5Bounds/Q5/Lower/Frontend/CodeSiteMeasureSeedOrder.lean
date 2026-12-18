import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphFn

/-! # The trace reflects equality and compares membership

The two literal representatives of a repeated output are equal at
the common refinement. Reflect this equality to the inputs. For
membership, use the same refinement for both entries and transport
the corresponding membership test to their literal representatives.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K tr named get pad comp carry edge)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z t' : Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt memAt eqAt

open Force (carryValid carryEdge carryTr ap)
open private Foundation.symmetric from Q5Bounds.Q5.Lower.Frontend.CodeForceSubstitution

private theorem equalInputs (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (nx : Pf Γ (named (targetSite α) x) T)
    (ny : Pf Γ (named (targetSite α) y) T)
    (nz : Pf Γ (named (targetSite α) z) T)
    (first : Pf Γ (tr (targetSite α) p (three G x z) (entry 0 1 2)) (2*T))
    (second : Pf Γ (tr (targetSite α) p (three G y z) (entry 0 1 2)) (2*T)) :
    Pf Γ (tr (targetSite α) p (two x y) (.eq 0 1)) (300*T) := by
  refine pad (Decide.regular (d:=290*T) (σ:=two x y) (Listing.basis e) vp
    (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have e' := comp e i
  have A := Listing.basis e'
  have v := carryValid i vp
  have link := Foundation.chain A (validAt e') (pad v (by decide)) (pad vq (by decide)) qp
    (carryEdge i pin)
  have l := carryTr i first
  have r := carryTr i second
  rw [SetArithmetic.three_map] at l r
  have ll := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) l
  have rr := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) r
  refine pad (Resolve.twice (h.map i) (d:=280*T) e' vq (pad link (by decide)) (carry i nx)
    (carry i nz) (carry i ny) (carry i nz) (pad ll (by decide)) (pad rr (by decide)) ?_)
    (by decide)
  intro l Ξ g j r a b c v vr rq pin' sa sc ab cv xa zb yc zv _ _ _ _
  have ij := comp i j
  have D := Listing.basis (comp e ij)
  have flip := ap (Foundation.symmetric D (pad vr (by decide)) (g (f z)) b) zb
  have same := ap (ap (ap (D.here.trans r b (g (f z)) v) vr) flip) zv
  have pre := jump.eqBack ij r a c b v (pad vr (by decide)) pin' sa sc ab cv (pad same (by decide))
  have rev := ap (Foundation.symmetric D (pad vr (by decide)) (g (f y)) c) yc
  have matchLeft := ap (ap (ap (D.here.trans r (g (f x)) a c) vr) xa) pre
  have result := ap (ap (ap (D.here.trans r (g (f x)) c (g (f y))) vr) matchLeft) rev
  have reject := Decide.carryNotEq (w:=(targetSite α).map f) j no
  exact pad (Decide.denyEq vr rq reject result) (by decide)

theorem Resolve.injectiveAt (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (jump : Atomic Γ α S) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => G) (Image.injective (0 : Fin 1))) (319*T) := by
  unfold Image.injective
  refine pad (Decide.forallI (d:=300*T+32) (by decide) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.forallI (d:=300*T+26) (by decide) ?_
  intro l Ξ g j y ny
  refine Decide.forallI (d:=300*T+20) (by decide) ?_
  intro k Θ u a z nz
  refine Decide.belowI (d:=300*T+10) (by decide) ?_
  intro r Λ b c p vp pp first
  refine Decide.belowI (d:=300*T) (by decide) ?_
  intro s Δ' t d q vq qp second
  rw [entryAtSlots] at first second
  rw [eqAtSlots]
  have cd := comp c d
  have acd := comp a cd
  have jacd := comp j acd
  have all := comp i jacd
  have e' := comp e all
  have A := Listing.basis e'
  have va := pad (carryValid d vp) (show 512 ≤ T by decide)
  have link := Force.join A.order (validAt e') va (pad vq (by decide))
    (pad qp (by decide)) (pad (carryEdge d pp) (by decide))
  have r := carryTr d first
  rw [SetArithmetic.three_map] at r
  have p' := Force.down A.order (by decide) va (pad vq (by decide)) (pad qp (by decide)) r
  exact equalInputs (h.map all) e' (jump.map all) vq link
    (pad (carry jacd nx) (by decide)) (pad (carry acd ny) (by decide))
    (pad (carry cd nz) (by decide)) (pad p' (by decide)) (pad second (by decide))

private theorem transportHere {w : Force.Site n} {e : Nat} (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (edge : Pf Γ (edge w q p) e) (h : Pf Γ (memAt w p x y) d) :
    Pf Γ (memAt w q x y) (max T (max d e)+4) := by
  have rule := (Force.Laws.here A.order).down (r:=2) (.mem 0 1) p q (two x y)
  unfold memAt at h ⊢
  exact pad (e:=max T (max d e)+4) (ap (ap (ap (ap rule vp) vq) edge) h)
    (by unfold T; omega)

private theorem compareRows (back : Bool) (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+10))
    (nx : Pf Γ (named (targetSite α) x) T)
    (ny : Pf Γ (named (targetSite α) y) T)
    (nz : Pf Γ (named (targetSite α) z) T)
    (nt : Pf Γ (named (targetSite α) t') T)
    (first : Pf Γ (tr (targetSite α) p (three G x y) (entry 0 1 2)) (3*T))
    (second : Pf Γ (tr (targetSite α) p (three G z t') (entry 0 1 2)) (3*T))
    (hyp : Pf Γ (memAt (targetSite α) p (if back then y else x) (if back then t' else z)) 512) :
    Pf Γ (tr (targetSite α) p (two (if back then x else y) (if back then z else t'))
      (.mem 0 1)) (300*T) := by
  refine pad (Decide.regular (d:=290*T)
    (σ:=two (if back then x else y) (if back then z else t')) (Listing.basis e) vp
    (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have e' := comp e i
  have A := Listing.basis e'
  have v := carryValid i vp
  have link := Foundation.chain A (validAt e') (pad v (by decide)) (pad vq (by decide)) qp
    (carryEdge i pin)
  have l := carryTr i first
  have r := carryTr i second
  rw [SetArithmetic.three_map] at l r
  have ll := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) l
  have rr := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) r
  refine pad (Resolve.twice (h.map i) (d:=280*T) e' vq (pad link (by decide)) (carry i nx)
    (carry i ny) (carry i nz) (carry i nt) (pad ll (by decide)) (pad rr (by decide)) ?_)
    (by decide)
  intro l Ξ g j r a b c v vr rq pin' sa sc ab cv xa yb zc tv _ _ _ _
  have ij := comp i j
  have D := Listing.basis (comp e ij)
  have rp := Foundation.chain D (pad (carryValid ij vp) (by decide))
    (pad (carryValid j vq) (by decide)) (pad vr (by decide)) rq (carryEdge j qp)
  have original := transportHere D (carryValid ij vp) vr rp (Foundation.carryMem ij hyp)
  have reject := Decide.carryNotMem (w:=(targetSite α).map f) j no
  cases back
  · have src := Decide.transport D vr xa zc original
    have img := jump.mem ij r a c b v (pad vr (by decide)) pin' sa sc ab cv (pad src (by decide))
    have by' := ap (Foundation.symmetric D (pad vr (by decide)) (g (f y)) b) yb
    have vt := ap (Foundation.symmetric D (pad vr (by decide)) (g (f t')) v) tv
    exact pad (Decide.denyMem vr rq reject (Decide.transport D vr by' vt img)) (by decide)
  · have img := Decide.transport D vr yb tv original
    have src := jump.memBack ij r a c b v (pad vr (by decide)) pin' sa sc ab cv (pad img (by decide))
    have ax := ap (Foundation.symmetric D (pad vr (by decide)) (g (f x)) a) xa
    have cz := ap (Foundation.symmetric D (pad vr (by decide)) (g (f z)) c) zc
    exact pad (Decide.denyMem vr rq reject (Decide.transport D vr ax cz src)) (by decide)

private theorem memAtSlots {l : Nat} (w : Force.Site n) (p : Fin n) (σ : Fin l → Fin n) (i j : Fin l) :
    tr w p σ (.mem i j) = tr w p (two (σ i) (σ j)) (.mem 0 1) := by
  change tr w p σ (rename (two i j) (.mem 0 1)) = _
  rw [Force.trRename,SetArithmetic.two_map]

private theorem direction {l : Nat} (back : Bool) (σ : Fin l → Fin n)
    (a b c d : Fin l) (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (nx : Pf Γ (named (targetSite α) (σ a)) T)
    (ny : Pf Γ (named (targetSite α) (σ b)) T)
    (nz : Pf Γ (named (targetSite α) (σ c)) T)
    (nt : Pf Γ (named (targetSite α) (σ d)) T)
    (first : Pf Γ (tr (targetSite α) p (three G (σ a) (σ b)) (entry 0 1 2)) (2*T))
    (second : Pf Γ (tr (targetSite α) p (three G (σ c) (σ d)) (entry 0 1 2)) (2*T)) :
    Pf Γ (tr (targetSite α) p σ (.imp (.mem (if back then b else a) (if back then d else c))
      (.mem (if back then a else b) (if back then c else d)))) (300*T+10) := by
  refine Decide.belowI (d:=300*T) (by simp only [depth]; decide) ?_
  intro m Δ f i q vq qp hyp
  rw [Listing.atomicAt] at hyp
  rw [memAtSlots]
  have e' := comp e i
  have A := Listing.basis e'
  have v := carryValid i vp
  have link := Foundation.chain A (validAt e') (pad v (by decide)) (pad vq (by decide)) qp
    (carryEdge i pin)
  have l := carryTr i first
  have r := carryTr i second
  rw [SetArithmetic.three_map] at l r
  have ll := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) l
  have rr := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) r
  have main := compareRows back (h.map i) e' (jump.map i) vq link
    (carry i nx) (carry i ny) (carry i nz) (carry i nt) (pad ll (by decide)) (pad rr (by decide))
  cases back <;> exact main hyp

private theorem compareBoth {l : Nat} (σ : Fin l → Fin n) (a b c d : Fin l)
    (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (nx : Pf Γ (named (targetSite α) (σ a)) T)
    (ny : Pf Γ (named (targetSite α) (σ b)) T)
    (nz : Pf Γ (named (targetSite α) (σ c)) T)
    (nt : Pf Γ (named (targetSite α) (σ d)) T)
    (first : Pf Γ (tr (targetSite α) p (three G (σ a) (σ b)) (entry 0 1 2)) (2*T))
    (second : Pf Γ (tr (targetSite α) p (three G (σ c) (σ d)) (entry 0 1 2)) (2*T)) :
    Pf Γ (tr (targetSite α) p σ (Superhuge.both (.mem a c) (.mem b d))) (301*T) := by
  refine pad (Decide.both (d:=300*T+10) (Listing.basis e).order vp (by simp only [depth]; decide)
    (by simp only [depth]; decide) ?_ ?_) (by decide)
  · exact direction false σ a b c d h e jump vp pin nx ny nz nt first second
  · exact direction true σ a b c d h e jump vp pin nx ny nz nt first second

theorem Resolve.preservesAt (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (jump : Atomic Γ α S) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => G) (preserves (0 : Fin 1))) (319*T) := by
  unfold preserves
  refine pad (Decide.forallI (d:=301*T+38) (by decide) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.forallI (d:=301*T+32) (by decide) ?_
  intro l Ξ g j z nz
  refine Decide.forallI (d:=301*T+26) (by decide) ?_
  intro k Θ u a y ny
  refine Decide.forallI (d:=301*T+20) (by decide) ?_
  intro n₁ Ψ v b t' nt
  refine Decide.belowI (d:=301*T+10) (by decide) ?_
  intro r Λ o c p vp pp first
  refine Decide.belowI (d:=301*T) (by decide) ?_
  intro s Δ' t d q vq qp second
  rw [entryAtSlots] at first second
  have cd := comp c d
  have bcd := comp b cd
  have abcd := comp a bcd
  have jabcd := comp j abcd
  have all := comp i jabcd
  have e' := comp e all
  have A := Listing.basis e'
  have va := pad (carryValid d vp) (show 512 ≤ T by decide)
  have link := Force.join A.order (validAt e') va (pad vq (by decide))
    (pad qp (by decide)) (pad (carryEdge d pp) (by decide))
  have r := carryTr d first
  rw [SetArithmetic.three_map] at r
  have p' := Force.down A.order (by decide) va (pad vq (by decide)) (pad qp (by decide)) r
  refine compareBoth _ 3 1 2 0 (h.map all) e' (jump.map all) vq link ?_ ?_ ?_ ?_ ?_ ?_
  · exact pad (carry jabcd nx) (by decide)
  · exact pad (carry bcd ny) (by decide)
  · exact pad (carry abcd nz) (by decide)
  · exact pad (carry cd nt) (by decide)
  · exact pad p' (by decide)
  · exact pad second (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end

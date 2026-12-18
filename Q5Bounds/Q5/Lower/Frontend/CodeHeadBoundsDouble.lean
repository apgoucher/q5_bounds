import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCoordinates
import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionPair

/-! # Extensionality of forced doubletons at a head

An arbitrary active child of one doubleton must belong to the other.
At a condition denying this membership, open both membership laws.
Their disjunctions can be compared using just transitivity of forced
equality on the two endpoints. All names here are unrestricted.
-/
set_option pp.maxSteps 2300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open GraphKit (depth)
open Source.Forcing.Realize
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq included)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Dependent (openBoth)
open Dependent.Transition (doubleAt)
open Decide (notMem notEq carryNotMem carryNotEq denyEq denyMem)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open private Power.Recode.equality from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerComparison
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q i x a b u v z y c : Fin n}

namespace Double

private abbrev eitherAt (w : Site n) (p x u v : Fin n) :=
  Force.tr w p (three x u v) (orF (.eq 0 1) (.eq 0 2))

private theorem exclude (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (eqAt w p u a) (2^245+4)) (no : Pf Γ (notEq w p x a) 512) :
    Pf Γ (notEq w p x u) (2^245+100) := by
  refine pad (Decide.belowI (σ:=two x u) (a:=.eq 0 1) (b:=.bot)
    (d:=2^245+90) (by decide) ?_) (by decide)
  intro m Δ f k q vq qp xu
  rw [SetArithmetic.two_map] at xu
  have B := A.map k
  have ua := B.lowerEq (carryValid k vp) vq qp (carryEq k h)
  have xa := ap (ap (ap (B.here.trans q (f x) (f u) (f a)) vq) xu) ua
  exact pad (denyEq vq qp (carryNotEq k no) xa) (by decide)

private theorem shift (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (eqAt w p u a) (2^245)) (r : Pf Γ (eqAt w p v b) (2^245))
    (h : Pf Γ (eitherAt w p x u v) (2^245)) :
    Pf Γ (eitherAt w p x a b) (2^245+120) := by
  refine Decide.belowI (σ:=three x a b) (a:=Force.N (.eq 0 1)) (b:=.eq 0 2)
    (d:=2^245+110) (by decide) ?_
  intro m Δ f k q vq qp no
  rw [SetArithmetic.three_map] at no ⊢
  have B := A.map k
  have ua := B.lowerEq (carryValid k vp) vq qp (carryEq k l)
  have vb := B.lowerEq (carryValid k vp) vq qp (carryEq k r)
  have neg := exclude (x:=f x) B vq ua no
  have hh := Force.carryTr k h
  rw [SetArithmetic.three_map] at hh
  have xv := Force.mp (σ:=three (f x) (f u) (f v)) (a:=Force.N (.eq 0 1)) (b:=.eq 0 2)
    (e:=2^245+100) (by decide) hh (pad vq (by decide)) (pad qp (by decide)) neg
  exact pad (ap (ap (ap (B.here.trans q (f x) (f v) (f b)) vq) xv) vb) (by decide)

private abbrev vec (x u v z : Fin n) : Fin 4 → Fin n := Fin.cases x (three u v z)
private def casesF : HF.Formula 4 := orF (.eq 0 1) (.eq 0 2)
private def fw : HF.Formula 4 := .imp (.mem 0 3) casesF
private def bw : HF.Formula 4 := .imp casesF (.mem 0 3)
private theorem vecMap (f : Fin n → Fin m) (x u v z : Fin n) :
    f ∘ vec x u v z = vec (f x) (f u) (f v) (f z) := by
  have h : f ∘ vec x u v z = Fin.cases (f x) (f ∘ three u v z) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [h,SetArithmetic.three_map]

private theorem point (x : Fin n) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (h : Pf Γ (doubleAt w p u v z) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
      Pf Δ (tr q (f w.carrier) (f w.order) (vec (f x) (f u) (f v) (f z)) fw) (2^240) →
      Pf Δ (tr q (f w.carrier) (f w.order) (vec (f x) (f u) (f v) (f z)) bw) 0 →
      Pf Δ .bot e) : Pf Γ .bot (max (max (d+2) (2^239)) e+25) := by
  have a := everyAt (φ:=andF fw bw) (σ:=three u v z) (by decide +kernel) h x
  refine openBoth (a:=fw) (b:=bw) (σ:=vec x u v z) O vp .arrow (by decide +kernel) a ?_
  intro m Δ f k q vq qp l r
  rw [vecMap] at l r
  exact go k q (pad vq (by decide)) qp l r

private theorem send (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (l : Pf Γ (tr p w.carrier w.order (vec x u v z) fw) (2^240))
    (h : Pf Γ (memAt w q x z) (2^244+64)) :
    Pf Γ (eitherAt w q x u v) (2^245) := by
  unfold fw at l
  exact pad (applyAt (by decide +kernel) l vq qp h) (by decide)

private theorem receive (O : Force.Preorder Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (r : Pf Γ (tr q w.carrier w.order (vec x a b c) bw) 0)
    (h : Pf Γ (eitherAt w q x a b) (2^245+120)) :
    Pf Γ (memAt w q x c) (2^245+125) := by
  unfold bw at r
  exact applyAt (by decide +kernel) r vq (ap (O.refl q) vq) h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate eqAt memAt

private theorem carryBelow (k : Force.extend f Γ Δ) {q : Fin m}
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Δ (Force.valid (w.map f) q) 512)
    (qp : Pf Δ (edge (w.map f) q (f p)) (2^239))
    (h : Pf Γ (doubleAt w p u v z) d) :
    Pf Δ (doubleAt (w.map f) q (f u) (f v) (f z)) (max d (2^239)+200) := by
  have hh := carryAt (σ:=three u v z) (a:=doubleton (0:Fin 3) 1 2) k h
  rw [SetArithmetic.three_map] at hh
  have sz : depth (doubleton (0:Fin 3) 1 2) ≤ 16 := by decide +kernel
  exact pad (descend (a:=doubleton (0:Fin 3) 1 2) (O.map k) (.every .arrow)
    (sz.trans (by decide)) (carryValid k vp) vq qp hh) (by omega)

private theorem oppose (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) (2^244+4)) (vb : Pf Γ (eqAt w p v b) (2^244+4))
    (l : Pf Γ (doubleAt w p u v z) (2^245)) (r : Pf Γ (doubleAt w p a b c) (2^245))
    (mem : Pf Γ (memAt w p x z) (2^244+28)) (no : Pf Γ (notMem w p x c) 512) :
    Pf Γ .bot (2^245+400) := by
  refine pad (point (e:=2^245+300) x O vp l ?_) (by decide)
  intro m Δ f i q vq qp fwq _
  have second := carryBelow i O vp vq qp r
  refine pad (point (e:=2^245+160) (f x) (O.map i) vq second ?_) (by decide)
  intro t Θ g k s vs sq _ bws
  have ik := comp i k
  have os := O.map ik
  have B := A.map ik
  have hp := carryValid ik vp
  have hq := carryValid k vq
  have qp' := carryEdge k qp
  have sp := chainJoin os hp hq vs sq qp'
  have hx := lower B hp vs sp (carryMem ik mem)
  have l' := carryAt k fwq
  rw [vecMap] at l'
  have h := send (w:=w.map (g ∘ f)) vs sq l' (pad hx (by decide))
  have left := B.lowerEq hp vs sp (carryEq ik ua)
  have right := B.lowerEq hp vs sp (carryEq ik vb)
  have moved := shift B vs (pad left (by decide)) (pad right (by decide)) h
  have yes := receive os vs bws moved
  have no' := carryNotMem ik no
  exact pad (denyMem (w:=w.map (g ∘ f)) vs sp no' yes) (by decide)

private theorem inclusion (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) (2^244)) (vb : Pf Γ (eqAt w p v b) (2^244))
    (l : Pf Γ (doubleAt w p u v z) 0) (r : Pf Γ (doubleAt w p a b c) 0) :
    Pf Γ (included w p z c) (2^247+14) := by
  refine includeVia ?_
  intro m Δ f i t x vt tp act
  have D := A.map i
  have member := Decide.childMember D vt act
  unfold memAt
  refine pad (Decide.regular (d:=2^245+400) (σ:=two x (f c))
    D vt (.mem 0 1) (by decide) ?_) (by decide)
  intro j Θ g k q vq qt no
  rw [SetArithmetic.two_map] at no
  have ik := comp i k
  have B := A.map ik
  have hp := carryValid ik vp
  have ht := carryValid k vt
  have tp' := carryEdge k tp
  have qp := chainJoin (O.map ik) hp ht vq qt tp'
  have ml := lower B ht vq qt (carryMem k member)
  have left := B.lowerEq hp vq qp (carryEq ik ua)
  have right := B.lowerEq hp vq qp (carryEq ik vb)
  have ll := carryBelow ik O vp vq (pad qp (by decide)) l
  have rr := carryBelow ik O vp vq (pad qp (by decide)) r
  exact oppose B (O.map ik) vq left right (pad ll (by decide)) (pad rr (by decide)) ml no

private theorem both (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (l : Pf Γ (doubleAt w p u v z) 0) (r : Pf Γ (doubleAt w p a b c) 0) :
    Pf Γ (eqAt w p z c) (2^247+2^246+24) := by
  have h := inclusion A O vp (pad ua (by decide)) (pad vb (by decide)) l r
  have k := inclusion A O vp (A.symmetry vp ua) (A.symmetry vp vb) r l
  exact Power.Recode.equality A vp (pad h (by decide)) k

end Double

/-- Equality of the two coordinates suffices even if the doubletons
themselves have different realizations in the ground. -/
theorem doubleSame (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (l : Pf Γ (doubleAt w p u v z) (2^248)) (r : Pf Γ (doubleAt w p a b c) (2^248)) :
    Pf Γ (eqAt w p z c) (2^248+4) := by
  let Δ := doubleAt w p a b c :: doubleAt w p u v z :: Γ
  have inc : ∀ h ∈ Γ, h ∈ Δ := fun _ t => .tail _ (.tail _ t)
  have j : Force.extend id Γ Δ := Atoms.EqLogic.keep inc
  have h : Pf Δ (eqAt w p z c) (2^247+2^246+24) :=
    Double.both (w:=w) (u:=u) (a:=a) (v:=v) (b:=b) (A.map j) (O.map j)
      (vp.weaken inc) (ua.weaken inc) (vb.weaken inc)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply (l.cut ((Order.extra _ r).cut h)).enlarge _ (by decide)
  have dl : depth (doubleAt w p u v z) ≤ 640 :=
    (Critical.forceDepth (doubleton (0:Fin 3) 1 2) p w.carrier w.order
      (three u v z)).trans (by decide +kernel)
  have dr : depth (doubleAt w p a b c) ≤ 640 :=
    (Critical.forceDepth (doubleton (0:Fin 3) 1 2) p w.carrier w.order
      (three a b c)).trans (by decide +kernel)
  have h₀ := Atoms.EqLogic.eqDepth w p z c
  simp only [price,depth,K]
  omega

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end

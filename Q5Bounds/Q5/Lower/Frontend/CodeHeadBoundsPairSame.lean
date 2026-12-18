import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsDouble

/-! # Identifying a forced ordered pair from its two coordinates

Open the two existential witnesses of the first pair at a refinement.
The three doubleton laws of the other pair persist to that refinement.
Doubleton extensionality identifies the singleton, then the unordered
pair, then the outer pair. Atomic regularity returns to the input head.
-/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open GraphKit (depth)
open Source.Forcing.Realize
open Force (Pf K Site get pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt carryEq)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Dependent (openBoth openEx)
open Dependent.Transition (doubleAt indexDouble pairBelow)
open private Double.carryBelow from Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsDouble
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q i x a b u v z y c s t r : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate eqAt

namespace Pair
private def dataF : HF.Formula 5 :=
  andF (doubleton 2 2 1) (andF (doubleton 2 3 0) (doubleton 1 0 4))

private theorem extract (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (pair : Pf Γ (IsPair w p u v z) (2^239+218))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q i x, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239+32) →
      Pf Δ (doubleAt (w.map f) q (f u) (f u) i) (2^248) →
      Pf Δ (doubleAt (w.map f) q (f u) (f v) x) (2^248) →
      Pf Δ (doubleAt (w.map f) q i x (f z)) (2^248) → Pf Δ .bot e) :
    Pf Γ .bot (max (2^240) e+88) := by
  change Pf Γ (tr p w.carrier w.order (three u v z) (ex (ex dataF))) _ at pair
  refine pad (openEx (e:=max (2^240) e+69) O vp (by decide +kernel) pair ?_) (by omega)
  intro m Δ f k q i vq qp h
  have vq' := pad vq (by decide : 0 ≤ 512)
  refine pad (openEx (e:=max (2^240) e+50) (O.map k) vq' (by decide +kernel) h ?_) (by omega)
  intro l Θ g j r x vr rq h'
  have kj := comp k j
  have vr' := pad vr (by decide : 0 ≤ 512)
  have v₁ := carryValid j vq'
  have rp := chainJoin (O.map kj) (carryValid kj vp) v₁ vr' rq (carry j qp)
  unfold dataF at h'
  refine pad (openBoth (a:=doubleton (2:Fin 5) 2 1) (e:=max (2^240) e+25) (O.map kj) vr' (.every .arrow)
    (by decide +kernel) h' ?_) (by omega)
  intro b Λ h₁ a t vt tr' one rest
  have kja := comp kj a
  have vt' := pad vt (by decide : 0 ≤ 512)
  have v₂ := carryValid a vr'
  have tp := chainJoin (O.map kja) (carryValid kja vp) v₂ vt' tr' (carry a rp)
  refine pad (openBoth (a:=doubleton (2:Fin 5) 3 0) (e:=e) (O.map kja) vt' (.every .arrow)
    (by decide +kernel) rest ?_) (by omega)
  intro b' Ξ h₂ a' s vs st both outer
  have full := comp kja a'
  have vs' := pad vs (by decide : 0 ≤ 512)
  have v₃ := carryValid a' vt'
  have sp := chainJoin (O.map full) (carryValid full vp) v₃ vs' st (carry a' tp)
  erw [indexDouble (w:=w.map (h₁ ∘ g ∘ f))] at one
  erw [indexDouble (w:=w.map (h₂ ∘ h₁ ∘ g ∘ f))] at both outer
  have one' := Double.carryBelow a' (O.map kja) vt' vs' st one
  exact go full s (h₂ (h₁ (g i))) (h₂ (h₁ x)) vs' (pad sp (by decide))
    (pad one' (by decide)) (pad both (by decide)) (pad outer (by decide))

private theorem compare (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) d) (vb : Pf Γ (eqAt w p v b) d)
    (l : Pf Γ (doubleAt w p u v z) (2^248)) (r : Pf Γ (doubleAt w p a b c) (2^248)) :
    Pf Γ (eqAt w p z c) (max d (2^248+4)+6) := by
  let Δ := eqAt w p v b :: eqAt w p u a :: Γ
  have inc : ∀ h ∈ Γ, h ∈ Δ := fun _ t => .tail _ (.tail _ t)
  have j : Force.extend id Γ Δ := Atoms.EqLogic.keep inc
  have h : Pf Δ (eqAt w p z c) (2^248+4) :=
    doubleSame (w:=w) (u:=u) (a:=a) (v:=v) (b:=b) (A.map j) (O.map j)
      (vp.weaken inc) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
      (l.weaken inc) (r.weaken inc)
  apply (ua.cut ((Order.extra _ vb).cut h)).enlarge _ (by omega)
  have d₁ := Atoms.EqLogic.eqDepth w p u a
  have d₂ := Atoms.EqLogic.eqDepth w p v b
  have d₃ := Atoms.EqLogic.eqDepth w p z c
  simp only [price,depth,K]
  omega

private theorem down (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^240))
    (h : Pf Γ (doubleAt w p a b c) 0) :
    Pf Γ (doubleAt w q a b c) (2^248) := by
  have k := Force.addContext Γ (edge w q p)
  have v := Double.carryBelow (q:=q) k O vp (carryValid k vq) (get List.mem_cons_self) h
  exact pad (v.inlineProof qp) (by decide)

private theorem fromParts (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (pair : Pf Γ (IsPair w p u v z) 0)
    (one : Pf Γ (doubleAt w p a a s) 0) (both : Pf Γ (doubleAt w p a b t) 0)
    (outer : Pf Γ (doubleAt w p s t c) 0) :
    Pf Γ (eqAt w p z c) (2^248+160) := by
  unfold eqAt
  refine pad (Decide.regular (d:=2^248+120) (σ:=two z c) A vp (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f k q vq qp no
  rw [SetArithmetic.two_map] at no
  have h := carryAt (σ:=three u v z) (a:=ordered (0:Fin 3) 1 2) k pair
  rw [SetArithmetic.three_map] at h
  have pq := pairBelow (O.map k) (carryValid k vp) vq (pad qp (by decide)) h
  refine pad (extract (e:=2^248+32) (O.map k) vq pq ?_) (by decide)
  intro j Θ g l r i x vr rq first second pair'
  have kl := comp k l
  have hp := carryValid kl vp
  have hq := carryValid l vq
  have B := A.map kl
  have O' := O.map kl
  have qp' := carryEdge l qp
  have rp := chainJoin O' hp hq vr rq qp'
  have rp' := pad rp (by decide : _ ≤ 2^240)
  have ea := B.lowerEq hp vr rp (carryEq kl ua)
  have eb := B.lowerEq hp vr rp (carryEq kl vb)
  have h₁ := carryAt (σ:=three a a s) (a:=doubleton (0:Fin 3) 1 2) kl one
  have h₂ := carryAt (σ:=three a b t) (a:=doubleton (0:Fin 3) 1 2) kl both
  have h₃ := carryAt (σ:=three s t c) (a:=doubleton (0:Fin 3) 1 2) kl outer
  rw [SetArithmetic.three_map] at h₁ h₂ h₃
  have e₁ := compare B O' vr ea ea first (down O' hp vr rp' h₁)
  have e₂ := compare B O' vr ea eb second (down O' hp vr rp' h₂)
  have e₃ := compare B O' vr e₁ e₂ pair' (down O' hp vr rp' h₃)
  have no' := Decide.carryNotEq (w:=w.map f) (p:=q) (x:=f z) (y:=f c) l no
  exact pad (Decide.denyEq vr rq no' e₃) (by decide)

private theorem size (w : Site n) (p a b c : Fin n) :
    depth (doubleAt w p a b c) ≤ 640 :=
  (Critical.forceDepth (doubleton (0:Fin 3) 1 2) p w.carrier w.order
    (three a b c)).trans (by decide +kernel)
end Pair

theorem pairSame (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (ua : Pf Γ (eqAt w p u a) 512) (vb : Pf Γ (eqAt w p v b) 512)
    (pair : Pf Γ (IsPair w p u v z) 0)
    (one : Pf Γ (doubleAt w p a a s) (2^248))
    (both : Pf Γ (doubleAt w p a b t) (2^248))
    (outer : Pf Γ (doubleAt w p s t c) (2^248)) :
    Pf Γ (eqAt w p z c) (2^248+256) := by
  let Δ := doubleAt w p s t c :: doubleAt w p a b t :: doubleAt w p a a s :: Γ
  have inc : ∀ h ∈ Γ, h ∈ Δ := fun _ t => .tail _ (.tail _ (.tail _ t))
  have j : Force.extend id Γ Δ := Atoms.EqLogic.keep inc
  have h : Pf Δ (eqAt w p z c) (2^248+160) :=
    Pair.fromParts (w:=w) (s:=s) (t:=t) (A.map j) (O.map j)
      (vp.weaken inc) (ua.weaken inc) (vb.weaken inc) (pair.weaken inc)
      (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self)
  apply (one.cut ((Order.extra _ both).cut ((Order.extra _ (Order.extra _ outer)).cut h))).enlarge _
    (by decide)
  have d₁ := Pair.size w p a a s
  have d₂ := Pair.size w p a b t
  have d₃ := Pair.size w p s t c
  have h₀ := Atoms.EqLogic.eqDepth w p z c
  simp only [price,depth,K]
  omega

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end

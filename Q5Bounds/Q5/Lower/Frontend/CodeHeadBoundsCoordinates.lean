import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsRead
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsRows
import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionLink

/-! # A common refinement for both coordinates of a history entry

The index is decided before the second coordinate. Persist the equation
for that index, and the ordered-pair assertion about the original name,
to the condition where the second coordinate is decided.
-/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site get pad carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Decide (carryCheck)
open Dependent (History)
open Dependent.Transition (pairBelow)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q I X i x a b u v z j J Y s : Fin n}

def AtCoordinates (Γ : List (HF.Formula n)) (w : Site n) (p I X z : Fin n)
    (e : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q i x a b u v, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (edge (w.map f) q (f p)) (2^239+80) →
      Pf Δ (.mem i (f I)) 24 → Pf Δ (.mem x (f X)) 24 →
      Pf Δ (checkAt a i) 24 → Pf Δ (checkAt b x) 24 →
      Pf Δ (eqAt (w.map f) q u a) 512 → Pf Δ (eqAt (w.map f) q v b) 512 →
      Pf Δ (IsPair (w.map f) q u v (f z)) 0 → Pf Δ .bot e

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate eqAt memAt checkAt

private theorem carried (f : Fin n → Fin m) (k : Force.extend f Γ Δ)
    (h : Pf Γ (IsPair w p u v z) d) :
    Pf Δ (IsPair (w.map f) (f p) (f u) (f v) (f z)) d := by
  have c := carryAt (σ:=three u v z) (a:=ordered (0:Fin 3) 1 2) k h
  rw [SetArithmetic.three_map] at c
  exact c

/-- Cuts return all local hypotheses at the grades expected by the
ground product test and the equality rules. -/
private theorem supply (go : AtCoordinates Γ w p I X z e)
    (k : Force.extend f Γ Δ) {q i x a b u v : Fin m}
    (vq : Pf Δ (Force.valid (w.map f) q) 512)
    (qp : Pf Δ (edge (w.map f) q (f p)) (2^239+80))
    (hi : Pf Δ (.mem i (f I)) 54) (hx : Pf Δ (.mem x (f X)) 24)
    (ci : Pf Δ (checkAt a i) 24) (cx : Pf Δ (checkAt b x) 24)
    (left : Pf Δ (eqAt (w.map f) q u a) (2^244+4))
    (right : Pf Δ (eqAt (w.map f) q v b) 512)
    (pair : Pf Δ (IsPair (w.map f) q u v (f z)) (2^239+436)) :
    Pf Δ .bot (e+2^245) := by
  let Θ := HF.Formula.mem i (f I) :: eqAt (w.map f) q u a ::
    IsPair (w.map f) q u v (f z) :: Δ
  have incl : ∀ p ∈ Δ, p ∈ Θ := fun _ h => .tail _ (.tail _ (.tail _ h))
  have l : Force.extend f Γ Θ := fun r hr => incl _ (k r hr)
  have h := go l q i x a b u v (vq.weaken incl) (qp.weaken incl)
    (get List.mem_cons_self) (hx.weaken incl) (ci.weaken incl) (cx.weaken incl)
    (get (.tail _ List.mem_cons_self)) (right.weaken incl)
    (get (.tail _ (.tail _ List.mem_cons_self)))
  have h' := h.inlineProof (hi.weaken (fun _ t => .tail _ (.tail _ t)))
  have h'' := h'.inlineProof (left.weaken (fun _ t => .tail _ t))
  exact pad (h''.inlineProof pair) (by omega)

/-- Decode the index in the checked length and then decide the value.
No choice of a simultaneous family of conditions is required. -/
private theorem decideRow (E : Order.EqEnv Γ) (D : Foundation.Data Γ w)
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (c : Pf Γ (checkAt J I) 512) (y : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245)) (go : AtCoordinates Γ w p I X z e) :
    AtPair Γ w p j Y z (max (2^246) e + 2^245 + 1400) := by
  intro m Δ f k q u v vq qp uj vy pair
  have v₀ := carryValid k vp
  have len := lower (D.map k) v₀ vq qp (carryMem k hj)
  have ord' := carry k ord
  rw [Order.Compose.renOrd] at ord'
  refine pad (readIndex (d:=2^246) (e:=max (2^246) e+2^245+208)
    (E.map k) (D.map k) (o.map k) vq ord' (carryCheck k c)
    (pad len (by decide)) (pad uj (by decide)) ?_) (by omega)
  intro l Θ g t r i a vr rq hi ci ei
  have kt := comp k t
  have vq' := carryValid t vq
  have yy := lower (D.map kt) vq' vr rq (carryMem t vy)
  have pr := pairBelow (o.map kt) vq' vr rq (carried g t pair)
  have qp' := carryEdge t qp
  have rp := chainJoin (o.map kt) (carryValid kt vp) vq' vr rq qp'
  refine pad (readMember (e:=e+2^245) (E.map kt) (o.map kt) vr
    (carryCheck kt y) yy ?_) (by unfold Force.T; omega)
  intro l' Ξ h n' s x b vs sr hx cx ex'
  have full := comp kt n'
  have vr' := carryValid n' vr
  have left := (D.map full).lowerEq vr' vs sr (carryEq n' ei)
  have ps := pairBelow (o.map full) vr' vs (pad sr (by decide)) (carried h n' pr)
  have rp' := carryEdge (w:=w.map (g ∘ f)) n' rp
  have sp := chainJoin (o.map full) (carryValid full vp) vr' vs sr rp'
  exact supply (q:=s) (i:=h i) (x:=x) (a:=h a) (b:=b)
    (u:=h (g u)) (v:=h (g v)) go full vs (pad sp (by decide)) (carry n' hi) hx
    (carryCheck n' ci) cx left ex' ps

theorem readCoordinates (E : Order.EqEnv Γ) (D : Foundation.Data Γ w)
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (c : Pf Γ (checkAt J I) 512) (y : Pf Γ (checkAt Y X) 512)
    (hj : Pf Γ (memAt w p j J) (2^245))
    (hist : Pf Γ (History w p j Y s) (2^245))
    (hz : Pf Γ (memAt w p z s) (2^245)) (go : AtCoordinates Γ w p I X z e) :
    Pf Γ .bot (max (2^246) e + 2^245 + 1600) := by
  exact pad (readHistory D o vp hist hz (decideRow E D o vp ord c y hj go)) (by omega)

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end

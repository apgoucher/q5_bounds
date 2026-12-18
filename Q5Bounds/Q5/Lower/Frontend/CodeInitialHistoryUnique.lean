import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryAgreement
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistorySelection

/-! # Uniqueness of legal histories

Apply ground induction to the checked coordinates, comparing the
witnessing prefixes of both choices at each coordinate. The same
comparison with nested domains identifies a prefix of a longer
legal history with a shorter legal history. -/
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
/-- First transfer entries of the two prefixes to their respective
full histories. Then replace the common index by its actual check. -/
theorem agree (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^242))
    (ck : Pf Γ (checkAt j a) 512) (g : AtChecks Γ w p a s t)
    (l : forwards Γ w q j u s) (h : forwards Γ w q j v t) :
    Agrees Γ w q j u v (2^248+2^246+2^238) := by
  intro m Δ f k r i x y vr rq mem first second
  have left := l k r i x vr rq mem first
  have right := h k r i y vr rq mem second
  have rp := chainJoin (C.O.map k) (carryValid k vp) (carryValid k vq) vr rq (carryEdge k qp)
  exact atName (C.map k) (carryValid k vp) vr (pad rp (by decide))
    (carryCheck k ck) (g.map k) mem left right

end Coordinates

namespace Coordinates
open Q5Bounds.Choice.SetForcing
variable {l h c J X : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem joinEq (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (eqAt w p x z) d) (r : Pf Γ (eqAt w p z y) e) :
    Pf Γ (eqAt w p x y) (max (max d e) Force.T+6) :=
  pad (ap (ap (ap (C.A.here.trans p x z y) vp) l) r) (by unfold Force.T; omega)

private theorem compareAt (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^240))
    (rq : Pf Γ (edge w r q) (2^241))
    (pickOne : UniquePick Γ w q Y B F S) (ck : Pf Γ (checkAt j b) 512)
    (old : AtChecks Γ w p b s t)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (short : Pf Γ (legalAt w p t J Y B F S) (2^245))
    (L : Selection Γ w r s j Y B F S u l (2^241))
    (R : Selection Γ w r t j Y B F S v h (2^241))
    (sx : Pf Γ (Link w r s j x) (2^241)) (ty : Pf Γ (Link w r t j y) (2^241)) :
    Pf Γ (eqAt w r x y) (2^248+2^246+2^239+3000) := by
  have earlier : Agrees Γ w r j u v (2^248+2^246+2^238) :=
    Coordinates.agree C vp vr (pad rp (by decide)) ck old
      (forward C (pad L.past (by decide))) (forward C (pad R.past (by decide)))
  have uv := sameHistory C vr earlier L.hist R.hist
  have lh := comparePicks C pickOne vr rq uv (pad L.select (by decide)) (pad R.select (by decide))
  have left := history C vr (lowerLegal C vp vr (pad rp (by decide)) long)
  have right := history C vr (lowerLegal C vp vr (pad rp (by decide)) short)
  have e₁ := entryEquality C vr (pad left (by decide)) sx L.entry
  have e₂ := entryEquality C vr (pad right (by decide)) R.entry ty
  exact pad (joinEq C vr (joinEq C vr e₁ lh) e₂) (by decide)

set_option maxHeartbeats 800000 in
private theorem atStep (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (pq : Pf Γ (edge w p q) 512)
    (pickOne : UniquePick Γ w q Y B F S)
    (ck : Pf Γ (checkAt j b) 512)
    (ci : Pf Γ (checkAt i a) 512) (cj : Pf Γ (checkAt J c) 512)
    (ba : Pf Γ (.mem b a) 2048) (bc : Pf Γ (.mem b c) 2048)
    (old : AtChecks Γ w p b s t)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (short : Pf Γ (legalAt w p t J Y B F S) (2^245))
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) 512)
    (sx : Pf Γ (Link w r s j x) 0) (ty : Pf Γ (Link w r t j y) 0) :
    Pf Γ (eqAt w r x y) (2^248+2^246+2^239+4000) := by
  let cost := 2^248+2^246+2^239
  refine pad (Decide.regular (σ:=two x y) (d:=cost+3900) C.A vr (.eq 0 1) (by decide) ?_)
    (by decide)
  intro n₁ Γ₁ f₁ k₁ z vz zr no
  rw [SetArithmetic.two_map] at no
  have D := C.map k₁
  have v₁ := carryValid k₁ vp
  have v₂ := carryValid k₁ vr
  have zp := chainJoin D.O v₁ v₂ vz zr (carryEdge k₁ rp)
  have first := lowerLegal D v₁ vz (pad zp (by decide)) (carryLegal k₁ long)
  refine pad (select (e:=cost+3600) D vz (carryCheck k₁ ci) (carryCheck k₁ ck)
    (carry k₁ ba) first ?_) (by decide)
  intro n₂ Γ₂ f₂ k₂ e u l ve ez L
  have k := comp k₁ k₂
  have E := C.map k
  have v₃ := carryValid k vp
  have v₄ := carryValid k₂ vz
  have ep := chainJoin E.O v₃ v₄ ve ez (carryEdge k₂ zp)
  have second := lowerLegal E v₃ ve (pad ep (by decide)) (carryLegal k short)
  refine pad (select (e:=cost+3230) E ve (carryCheck k cj) (carryCheck k ck)
    (carry k bc) second ?_) (by decide)
  intro n₃ Γ₃ f₃ k₃ e' v h ve' ee R
  have all := comp k k₃
  have back := comp k₂ k₃
  have M := C.map all
  have ve₁ := carryValid k₃ ve
  have vp₁ := carryValid all vp
  have vz₁ := carryValid back vz
  have vr₁ := carryValid all vr
  have e'p := chainJoin M.O vp₁ ve₁ ve' ee (carryEdge k₃ ep)
  have e'q := chainJoin M.O (carryValid all vq) vp₁ ve' e'p (carryEdge all pq)
  have e'z := chainJoin M.O vz₁ ve₁ ve' ee (carryEdge k₃ ez)
  have e'r := chainJoin M.O vr₁ vz₁ ve' e'z (carryEdge back zr)
  have L' := (L.map k₃).below M ve₁ ve' ee
  have R' := R.below M ve' ve' (pad (ap (M.O.refl e') ve') (by decide))
  have left := lowerLink M vr₁ ve' (pad e'r (by decide)) (Short.carryLink all sx)
  have right := lowerLink M vr₁ ve' (pad e'r (by decide)) (Short.carryLink all ty)
  have checked := carryCheck all ck
  have same := compareAt M vp₁ ve' (pad e'p (by decide)) (pad e'q (by decide))
    (pickOne.map all) checked (old.map all) (carryLegal all long) (carryLegal all short)
    L' R' left right
  have denial := Decide.carryNotEq (w:=w.map f₁) (p:=z) (x:=f₁ x) (y:=f₁ y) back no
  exact pad (Decide.denyEq ve' e'z denial same) (by decide)

/-- The right domain may be the left domain or a shorter ordinal. -/
def Under (Γ : List (HF.Formula n)) (c a : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ b, Pf Δ (.mem b (f c)) 0 → Pf Δ (.mem b (f a)) 2048

private theorem allEntries (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (pq : Pf Γ (edge w p q) 512)
    (paid : GroundRules.Ready Γ [coordinateRule]) (pickOne : UniquePick Γ w q Y B F S)
    (oc : Pf Γ (ordinalFormula c) 1024) (sub : Under Γ c a)
    (ci : Pf Γ (checkAt i a) 512) (cj : Pf Γ (checkAt J c) 512)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (short : Pf Γ (legalAt w p t J Y B F S) (2^245)) :
    Hit Γ (.all (test w p c s t)) (2^248+2^246+2^240) := by
  refine (prove (d:=2^248+2^246+2^239+4000) paid ?_).pad (by decide)
  intro m Δ f k b j r x y ih bc ck vr rp sx ty
  have ord := carry k oc
  rw [Order.Compose.renOrd] at ord
  exact atStep (C.map k) (carryValid k vp) (carryValid k vq) (carryEdge k pq)
    (pickOne.map k) (pad ck (by decide)) (carryCheck k ci) (carryCheck k cj)
    (sub k b bc) (pad bc (by decide)) (before ih ord bc)
    (carryLegal k long) (carryLegal k short) vr rp sx ty

theorem ident (w : Site n) (Γ : List (HF.Formula n)) (p J t : Fin n) :
    forwards Γ w p J t t := by
  intro m Δ f k r i x vr rp mem hit
  exact pad hit (by decide)

private theorem historySize (w : Site n) (p j Y u : Fin n) :
    depth (History w p j Y u) ≤ 640 :=
  (Source.Forcing.Realize.Critical.forceDepth (seqFormula (0:Fin 3) 1 2)
    p w.carrier w.order (three u j Y)).trans (by decide +kernel)

private theorem cutThree {P Q R Z : HF.Formula n}
    (h : Pf (R :: Q :: P :: Γ) Z (2^248+2^246+2^239+2530))
    (full : Pf Γ P (2^248+2^246+2^240)) (left : Pf Γ Q (2^246)) (right : Pf Γ R (2^246))
    (a : depth P ≤ 267) (b : depth Q ≤ 640) (c : depth R ≤ 640) (d : depth Z ≤ 256) :
    Pf Γ Z (2^248+2^246+2^241) := by
  apply (((h.impI.impI.impI.mp full).mp left).mp right).enlarge _ (by decide)
  simp only [price,depth,Force.K]
  omega

/-- Use the induction result as a single hypothesis for both inclusions. -/
private theorem finish (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ck : Pf Γ (checkAt J c) 512) (fwd : forwards Γ w p J v s)
    (left : Pf Γ (History w p J Y v) (2^246)) (right : Pf Γ (History w p J Y t) (2^246))
    (full : Hit Γ (.all (test w p c s t)) (2^248+2^246+2^240)) :
    Pf Γ (eqAt w p v t) (2^248+2^246+2^241) := by
  let P := HF.Formula.all (test w p c s t)
  let Δ := History w p J Y t :: History w p J Y v :: P :: Γ
  have k : Force.extend id Γ Δ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ (.tail _ h)))
  have D : Short.Rules Δ w := C.map k
  have v₁ : Pf Δ (Force.valid w p) 512 := carryValid k vp
  have g : AtChecks Δ w p c s t :=
    after ⟨get (.tail _ (.tail _ List.mem_cons_self)),full.size⟩
  have h : Agrees Δ w p J v t (2^248+2^246+2^238) :=
    Coordinates.agree D v₁ v₁ (pad (ap (D.O.refl p) v₁) (by decide)) (carryCheck k ck)
      g (fun j => fwd (comp k j)) (ident w Δ p J t)
  have l := sameHistory (Y:=Y) D v₁ h (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have d : depth P ≤ 267 := Nat.succ_le_succ (testSize w p c s t)
  exact cutThree l full.pf left right d (historySize w p J Y v) (historySize w p J Y t)
    ((Atoms.EqLogic.eqDepth w p v t).trans (by decide))

theorem equalAt (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (pq : Pf Γ (edge w p q) (2^241))
    (paid : GroundRules.Ready Γ [coordinateRule]) (pickOne : UniquePick Γ w q Y B F S)
    (oc : Pf Γ (ordinalFormula c) 1024) (sub : Under Γ c a)
    (ci : Pf Γ (checkAt i a) 512) (cj : Pf Γ (checkAt J c) 512)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (short : Pf Γ (legalAt w p t J Y B F S) (2^245))
    (hist : Pf Γ (History w p J Y v) (2^246)) (fwd : forwards Γ w p J v s) :
    Pf Γ (eqAt w p v t) (2^248+2^246+2^242) := by
  let P := edge w p q
  have k := Force.addContext Γ P
  have D : Short.Rules (P :: Γ) w := C.map k
  have v₁ := Order.extra P vp
  have v₂ := Order.extra P vq
  have full := allEntries D v₁ v₂ (get List.mem_cons_self) (paid.map k) (pickOne.map k)
    (Order.extra P oc) (fun j => sub (comp k j)) (Order.extra P ci) (Order.extra P cj)
    (Order.extra P long) (Order.extra P short)
  have right := history D v₁ (Order.extra P short)
  have g := finish (v:=v) D v₁ (Order.extra P cj) (fun j => fwd (comp k j))
    (Order.extra P hist) (pad right (by decide)) full
  apply (pq.cut g).enlarge _ (by decide)
  have e := Atoms.EqLogic.edgeDepth w p q
  have h := Atoms.EqLogic.eqDepth w p v t
  simp only [price,depth,Force.K]
  omega

end Coordinates
open Coordinates

theorem uniqueLegal (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ord : Pf Γ (ordinalFormula η) 512) (paid : GroundRules.Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S) : UniqueLegal Γ w q η Y B F S := by
  intro m Δ f k p a i s t vp pq lt ci l r
  have o := carry k ord
  rw [Order.Compose.renOrd] at o
  have oa := Order.Compose.ordinalDown o lt
  have hist := Coordinates.history (C.map k) vp l
  exact Coordinates.equalAt (C.map k) vp (carryValid k vq) pq (paid.map k) (u.map k)
    (pad oa (by decide)) (fun _ _ h => pad h (by decide)) ci ci l r
    (pad hist (by decide)) (Coordinates.ident _ _ _ _ _)

theorem uniquePrefix (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ord : Pf Γ (ordinalFormula η) 512) (paid : GroundRules.Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) (2^241))
    (lt : Pf Γ (.mem a η) 512) (ci : Pf Γ (checkAt i a) 512)
    (ba : Pf Γ (.mem b a) 512) (cj : Pf Γ (checkAt j b) 512)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (short : Pf Γ (legalAt w p t j Y B F S) (2^245))
    (seq : Pf Γ (History w p j Y v) (2^241))
    (pr : Pf Γ (Coordinates.shortAt w p j v s) (2^242)) :
    Pf Γ (eqAt w p v t) (2^248+2^246+2^242) := by
  have oa := Order.Compose.ordinalDown ord lt
  have ob := Order.Compose.ordinalDown oa ba
  have sub : Under Γ b a := by
    intro m Δ f k h hb
    have o := carry k oa
    rw [Order.Compose.renOrd] at o
    exact pad (Order.Compose.trans o (carry k ba) hb) (by decide)
  exact Coordinates.equalAt C vp vq pq paid u (pad ob (by decide)) sub ci cj long short
    (pad seq (by decide)) (forward C pr)
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

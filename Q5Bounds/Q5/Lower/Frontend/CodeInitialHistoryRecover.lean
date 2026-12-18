import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRecoverValue
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortActive
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortInjectLow

/-! # Recover the input of a successful old move

The constructed history need not itself be a literal child of any name in the
old graph. Instead read the ordered pair of the forced entry. At one common
refinement the argument is equal to an active child of the pair's singleton.
Each literal child receives a graph output before the next read. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open Force (Pf Site K pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open Foundation (carryMem)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {α : Fin 7 → Fin n}
  {w : Site n} {p q η B T t x a i u r h C C' B' r' x' : Fin n}
  {U E W R L Y κ l z v y X V : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open Measure.Pinned (image)
open private First.member from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRename

namespace Recover

private theorem child (c : Initial.Context Γ E W R L Y κ l) (k : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (base : Pf Γ (image E z) 560)
    (mem : Pf Γ (memAt w p a z) (2^246))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
        Pf Δ (image (f E) y) 560 → Pf Δ (eqAt (w.map f) q (f a) y) 512 →
        Pf Δ .bot d) :
    Pf Γ .bot (max d (2^246)+300) := by
  have pp : Pf Γ (edge w p p) (2^239) := pad (ap (k.O.refl p) vp) (by decide)
  refine pad (Foundation.witness (q:=p) (k:=max 560 d+48) (e:=2^239) mem
    (pad vp (by decide)) pp ?_) (by omega)
  intro m Δ f j q y vq qp act eq
  have b : Pf Δ (image (f E) (f z)) 560 := carry j base
  refine openImage (h:=d) (p:=.bot) b (of_decide_eq_true rfl) ?_
  intro m' Ξ g i t t'
  have ji := comp j i
  have h := fromActive (c.map ji) (k.E.map ji) t' (carryActive i act)
  exact go ji (g q) (g y) (carryValid (f:=g) (w:=w.map f) i vq)
    (carryEdge (f:=g) (w:=w.map f) i qp) h (carryEq (f:=g) (w:=w.map f) i eq)

private theorem first (c : Initial.Context Γ E W R L Y κ l) (k : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (base : Pf Γ (image E z) 560)
    (pr : Pf Γ (pairAt w p u y z) (2^246))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q U, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^238+12) →
        Pf Δ (image (f E) U) 560 → Pf Δ (eqAt (w.map f) q (f u) U) 512 →
        Pf Δ .bot d) :
    Pf Γ .bot (max d (2^246)+1000) := by
  let b := max d (2^246)
  refine pad (Short.Inject.Low.unpack (e:=b+800) k.O vp pr ?_) (by unfold b; omega)
  intro m Δ f j q l' z' vq qp singleton _ outer
  have k' := k.map j
  have out := Short.Inject.hasMember k'.A k'.O vq outer (.inl rfl)
  have inn := Short.Inject.hasMember k'.A k'.O vq singleton (.inl rfl)
  refine pad (child (d:=b+400) (z:=f z) (a:=l') (c.map j) k' vq (carry j base)
    (pad out (by decide)) ?_) (by unfold b; omega)
  intro m' Ξ g i r l₀ vr rq slot eq
  have ji := comp j i
  have t := k.map ji
  have vq' := carryValid i vq
  have rp := chainJoin t.O (carryValid ji vp) vq' vr rq (carryEdge (f:=g) (w:=w.map f) i qp)
  have mem := lower t.A vq' vr rq (carryMem (f:=g) (w:=w.map f) i inn)
  have move := First.member t.A vr (g (f u)) (g (f u)) (g l') l₀
  have here := ap (t.A.here.refl r (g (f u))) vr
  have now := ap (ap (ap move here) eq) mem
  refine pad (child (d:=d) (a:=g (f u)) (c.map ji) t vr slot (pad now (by decide)) ?_)
    (by unfold b; omega)
  intro m'' Ω h e v U vv rv hit same
  have all := comp ji e
  have val := chainJoin (k.O.map all) (carryValid all vp) (carryValid (f:=h) (w:=w.map (g ∘ f)) e vr)
    vv rv (carryEdge (f:=h) (w:=w.map (g ∘ f)) e rp)
  exact go all v U vv (pad val (by decide)) hit same

theorem argument (c : Initial.Context Γ E W R L Y κ l) (k : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (rr : Pf Γ (entry E r r') 0)
    (link : Pf Γ (Link w p r u y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q U U', Pf Δ (Force.valid (w.map f) q) 512 →
        Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (entry (f E) U U') 0 → Pf Δ (eqAt (w.map f) q (f u) U) 512 →
        Pf Δ .bot d) :
    Pf Γ .bot (max d (2^246)+1500) := by
  refine pad (Short.openLink (e:=max d (2^246)+1200) k vp link ?_) (by omega)
  intro m Δ f j b z vb bp act pr
  have k' := k.map j
  have base := fromActive (u:=f r) (v:=f r') (c.map j) k'.E (carry j rr) act
  refine pad (first (d:=max 560 d+48) (c.map j) k' vb base pr ?_) (by omega)
  intro m' Ξ g i v U vv vb' hit same
  have ji := comp j i
  have val := chainJoin (k.O.map ji) (carryValid ji vp) (carryValid (f:=g) (w:=w.map f) i vb)
    vv vb' (carryEdge (f:=g) (w:=w.map f) i bp)
  refine openImage (h:=d) (p:=.bot) hit (of_decide_eq_true rfl) ?_
  intro m'' Ω h e U' edge'
  have low : Pf Ξ (edge (w.map (g ∘ f)) v (g (f p))) (2^239) := pad val (by decide)
  have all := comp ji e
  exact go all (h v) (h U) U' (carryValid (f:=h) (w:=w.map (g ∘ f)) e vv)
    (carryEdge (f:=h) (w:=w.map (g ∘ f)) e low)
    edge' (carryEq (f:=h) (w:=w.map (g ∘ f)) e same)

end Recover

/-! At the last refinement, use the very same active output for the graph
entry and for the movement of the old range. -/
private theorem moveBoth (k : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (left : Pf Γ (eqAt w p u U) (2^244+4))
    (right : Pf Γ (eqAt w p v V) 512)
    (row : Pf Γ (Link w p r u v) (2^241)) :
    Pf Γ (Link w p r U V) (2^246) := by
  have self : Pf Γ (eqAt w p r r) (2^245) :=
    pad (ap (k.A.here.refl p r) vp) (by decide)
  have back := Short.Inject.flipEq k.A vp left
  have same : EqualAt Γ w p (three r u v) (three r U V) (2^245) :=
    ⟨Fin.cases self (Fin.cases (pad left (by decide))
       (Fin.cases (pad right (by decide)) fun i => i.elim0)),
     Fin.cases self (Fin.cases (pad back (by decide))
       (Fin.cases (pad (k.A.symmetry vp right) (by decide)) fun i => i.elim0))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (same.transfer k.A vp (by decide) sm) row) (by decide +kernel)

namespace Recover

private def Send (Γ : List (HF.Formula n)) (w : Site n) (E h x r u : Fin n) (d : Nat) : Prop :=
  ∀ {o} {Δ : List (HF.Formula o)} {f : Fin n → Fin o}, Force.extend f Γ Δ →
    ∀ p U U' y Y', Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (edge (w.map f) p (f h)) (2^239) →
      Pf Δ (entry (f E) U U') 0 → Pf Δ (entry (f E) y Y') 0 →
      Pf Δ (Atoms.EqLogic.active (w.map f) p y (f x)) (2^246) →
      Pf Δ (eqAt (w.map f) p (f u) U) (2^246) →
      Pf Δ (Link (w.map f) p (f r) U y) (2^246) → Pf Δ .bot d

private theorem Send.map (b : Send Γ w E h x r u d) (i : Force.extend f Γ Δ) :
    Send Δ (w.map f) (f E) (f h) (f x) (f r) (f u) d := fun j => b (comp i j)

private theorem Send.finish (b : Send Γ w E h x r u d)
    (live : Pf Γ (Force.valid w p) 512) (below : Pf Γ (edge w p h) (2^240))
    (ee : Pf Γ (entry E U V) 0) (hit : Pf Γ (image E y) 560)
    (act : Pf Γ (Atoms.EqLogic.active w p y x) 512)
    (left : Pf Γ (eqAt w p u U) (2^244+4))
    (row : Pf Γ (Link w p r U y) (2^246)) :
    Pf Γ .bot (max d (2^240)+100) := by
  refine pad (openImage (p:=.bot) (h:=max d (2^240)+30) hit (of_decide_eq_true rfl) ?_)
    (by omega)
  intro m Δ f j Y' edge'
  let P := edge (w.map f) (f p) (f h)
  have z := comp j (Force.addContext Δ P)
  have hi : Pf (P :: Δ) (entry (f E) (f U) (f V)) 0 := carry z ee
  have out := b z (f p) (f U) (f V) (f y) Y' (carryValid z live)
    (get List.mem_cons_self) hi (Order.extra P edge') (pad (carryActive z act) (by decide))
    (pad (carryEq z left) (by decide)) (Short.carryLink z row)
  apply ((carryEdge j below).cut out).enlarge _ (by omega)
  exact of_decide_eq_true rfl

private theorem Send.reply (b : Send Γ w E h x r u d)
    (c : Initial.Context Γ E W R L Y κ l) (k : Short.Rules Γ w)
    (xx : Pf Γ (entry E x X) 0) (vh : Pf Γ (Force.valid w h) 512)
    (vv : Pf Γ (Force.valid w v) 512) (vp : Pf Γ (edge w v p) (2^239))
    (below : Pf Γ (edge w v h) (2^239+6)) (ee : Pf Γ (entry E U V) 0)
    (eq : Pf Γ (eqAt w v u U) 512) (mem : Pf Γ (memAt w p y x) (2^244+4))
    (via : Pf Γ (Link w v r u y) (2^240)) :
    Pf Γ .bot (max d (2^245)+500) := by
  refine pad (Foundation.witness (k:=max d (2^240)+100) (q:=v) (e:=2^239) mem
    (pad vv (by decide)) vp ?_) (by omega)
  intro m Δ f j z y' live step act yeq
  have k' := k.map j
  have old := carryValid j vv
  have left := k'.A.lowerEq old live step (carryEq j eq)
  have row := Short.belowLink k'.O old live (pad step (by decide)) (Short.carryLink j via)
  have ans := moveBoth k' live left yeq (pad row (by decide))
  have hit := fromActive (u:=f x) (v:=f X) (c.map j) k'.E (carry j xx) act
  have zh := chainJoin k'.O (carryValid j vh) old live step (carryEdge j below)
  exact Send.finish (U:=f U) (V:=f V) (b.map j) live (pad zh (by decide))
    (carry j ee) hit act left ans

private theorem Send.accept (b : Send Γ w E h x r u d)
    (c : Initial.Context Γ E W R L Y κ l) (k : Short.Rules Γ w)
    (xx : Pf Γ (entry E x X) 0) (rr : Pf Γ (entry E r r') 0)
    (vh : Pf Γ (Force.valid w h) 512) (vp : Pf Γ (Force.valid w p) 512)
    (ph : Pf Γ (edge w p h) (2^239)) (mem : Pf Γ (memAt w p y x) (2^244+4))
    (link : Pf Γ (Link w p r u y) 0) :
    Pf Γ .bot (max d (2^246)+2400) := by
  refine pad (argument (d:=max d (2^245)+500) c k vp rr link ?_) (by omega)
  intro m Δ f i v U V vv step ee eq
  have old := carryValid i vp
  have op := k.O.map i
  have via := Short.belowLink op old vv step (Short.carryLink i link)
  have below := chainJoin op (carryValid i vh) old vv step (carryEdge i ph)
  exact Send.reply (U:=U) (V:=V) (y:=f y) (p:=f p) (X:=f X) (b.map i)
    (c.map i) (k.map i) (carry i xx) (carryValid i vh)
    vv step below ee eq (carryMem i mem) (pad via (by decide))

end Recover

theorem Scope.represent (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (vh : Pf Γ (.mem h C) 512) (hq : Pf Γ (entry B h q) (2^239))
    (lt : Pf Γ (.mem a η) 0) (ci : Pf Γ (checkAt i a) 0)
    (seq : Pf Γ (History ⟨C,B,q⟩ h i x u) (2^248))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h' U U' y Y', Pf Δ (.mem h' (f C)) 512 → Pf Δ (entry (f B) h' (f h)) (2^239) →
        Pf Δ (entry (f (α 0)) U U') 0 → Pf Δ (entry (f (α 0)) y Y') 0 →
        Pf Δ (Atoms.EqLogic.active ⟨f C,f B,f q⟩ h' y (f x)) (2^246) →
        Pf Δ (eqAt ⟨f C,f B,f q⟩ h' (f u) U) (2^246) →
        Pf Δ (Link ⟨f C,f B,f q⟩ h' (f r) U y) (2^246) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^248) + 2^243) := by
  have send : Recover.Send Γ ⟨C,B,q⟩ (α 0) h x r u d := go
  refine pad (s.nextValue (d:=max d (2^246)+2400) vh hq lt ci seq ?_) (by omega)
  intro m Δ f j p₁ y vp₁ ph mem link
  have a' := s.map j
  exact Recover.Send.accept (p:=p₁) (y:=y) (send.map j)
    a'.graph a'.early a'.images.range a'.images.rule
    (carry j vh) vp₁ ph mem link

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end


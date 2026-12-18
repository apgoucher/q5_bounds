import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixEarlierPost

/-! # Earlier entries of a mixed history

Read the comparison to the starting condition recorded in the step.
Its ground row identifies an admissible value. The protected history
therefore covers that value, which allows the reverse comparison to
be written at the same refinement. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Decide (carryCheck)
open GraphKit.Orders (cutF)
open HeadForcing HeadForcing.Dependent HeadForcing.Dependent.Transition
open Short (Admits Arc Earlier belowLink carryLink)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {A : QuotientRows.Args n}
  {p q z s i x j J X Y Z R B F T t b y a r v u : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate checkAt

open private MixedHistory.Deny MixedHistory.refute MixedHistory.viaDeny
  from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortEarlier
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

private theorem linkSize (w : Site n) (p B x y : Fin n) : depth (Link w p B x y) ≤ 1000 :=
  (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) p
    w.carrier w.order (three B x y)).trans (by decide +kernel)

private theorem checked {x' Y' : Fin n}
    (C : Short.Rules Γ A.head) (cone : Short.Cone Γ A.w y F)
    (write : Short.Write Γ A.head A.w F A.θ B)
    (vq : Pf Γ (Force.valid A.head q) 512)
    (vr : Pf Γ (Force.valid A.head r) 512)
    (rq : Pf Γ (edge A.head r q) (2^240))
    (zf : Pf Γ (.mem z F) 512) (cz : Pf Γ (cutF z A.θ q) 512)
    (chk : Pf Γ (checkAt Z z) 512)
    (cover : MixedHistory.Protect Γ A i q s z)
    (hj : Pf Γ (.mem j i) 24) (cj : Pf Γ (checkAt J j) 24)
    (entryAt : Pf Γ (Link A.head r s J b) (2^247))
    (row : Short.Row Γ A.head A.w F A.θ r b t x x' Y Y') :
    Pf Γ (Link A.head r B Z b) (2^248+2^247+2^241+100) := by
  obtain ⟨p,c,v,l⟩ := row.laws.first
  let P := edge A.head r p
  let Q := eqAt A.head r b Y
  let V := Force.valid A.w x
  let Δ := Q :: P :: V :: Γ
  have k : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ h))
  have eq : Pf Δ (eqAt A.head r b Y) 512 := get List.mem_cons_self
  have adm : Admits Δ A.head A.θ r x (2^239) :=
    ⟨p,Order.extra Q (Order.extra P (Order.extra V c)),carryValid k v,
      get (.tail _ List.mem_cons_self)⟩
  have v₀ : Pf Δ (Force.valid A.head r) 512 := carryValid k vr
  have h := MixedHistory.replace (C.A.map k) v₀
    (pad (ap ((C.A.map k).here.refl r J) v₀) (by decide)) (pad eq (by decide))
    (carryLink k entryAt)
  let H := Link A.head r s J Y
  have a₀ := Force.addContext Δ H
  have all := comp k a₀
  have cp := Order.extra H (Order.extra Q (Order.extra P (Order.extra V cz)))
  have cv := cover all j J r x Y (carry all hj) (carryCheck all cj)
    (carryValid all vr) (carryEdge all rq) (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (pad (carryCheck all row.ca) (by decide)) (adm.map a₀) (get List.mem_cons_self)
  have h' := coveredLink (A:=A) (B:=B) (C.map all) (fun j => write (comp all j))
    (carryValid all vq) (carryValid all vr) (carryEdge all rq) (carry all zf) cp
    (carryCheck all chk) (carry all row.laws.left) (carryCheck all row.ca) (adm.map a₀)
    (Order.extra H eq) cv
  have sz := linkSize A.head r B Z b
  have h₀ := Greatest.Permutation.cite h (linkSize A.head r s J Y) sz h'
  have h₁ := Greatest.Permutation.cite (Order.extra P (Order.extra V row.left))
    ((Atoms.EqLogic.eqDepth ..).trans (by decide)) sz h₀
  have h₂ := Greatest.Permutation.cite (Order.extra V l) (of_decide_eq_true rfl) sz h₁
  exact pad (Greatest.Permutation.cite (cone.valid row.laws.left) (of_decide_eq_true rfl)
    sz h₂) (by decide)

private theorem action (C : Short.Rules Γ A.head)
    (route : Short.Preserves Γ A.head A.w)
    (read : Short.Read Γ A.head A.w F A.θ B)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (yes : Pf Γ (StepAt A.head p j s b X B T t) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x x' Y Y', Pf Δ (Force.valid (A.head.map f) q) 512 →
        Pf Δ (edge (A.head.map f) q (f p)) (2^239+20) →
        Short.Row Δ (A.head.map f) (A.w.map f) (f F) (f A.θ) q
          (f b) (f t) x x' Y Y' → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e (2^248))+2^243+100) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next at yes
  refine pad (HeadForcing.Normal.takeRight (e:=max e (2^248)+2^243+40)
    C.O vp (by decide +kernel) yes ?_) (by omega)
  intro m Δ f k r vr rp body
  have vr' := pad vr (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Dependent.openBoth (a:=entry (4:Fin 7) 0 6)
    (e:=max e (2^248)+2^243) (C.O.map k) vr' .arrow
    (by decide +kernel) body ?_) (by omega)
  intro o Ξ g l q vq qr link _
  have kl := comp k l
  have vq' := pad vq (by decide : 0 ≤ 512)
  erw [Short.linkSlots (w:=A.head.map (g ∘ f))] at link
  refine pad (Short.Read.decode (e:=e) (Short.Read.map read kl)
    (C.map kl) (Short.Preserves.map route kl) vq' link ?_) (by omega)
  intro n' Θ h a u x x' Y Y' vu uq row
  have w := comp kl a
  have vq'' := carryValid a vq'
  have vp' := carryValid w vp
  have O := C.O.map w
  have vr'' := carryValid (comp l a) vr'
  have rp' := carryEdge (comp l a) rp
  have qr' := carryEdge a qr
  have qp := chainJoin O vp' vr'' vq'' qr' rp'
  have up := chainJoin O vp' vq'' vu uq qp
  exact go w u x x' Y Y' vu (pad up (by decide)) row

attribute [local irreducible] eqAt memAt

private theorem rejects (C : Short.Rules Γ A.head)
    (route : Short.Preserves Γ A.head A.w)
    (cone : Short.Cone Γ A.w y F)
    (read : Short.Read Γ A.head A.w F A.θ B) (write : Short.Write Γ A.head A.w F A.θ B)
    (vq : Pf Γ (Force.valid A.head q) 512)
    (ca : Pf Γ (checkAt a i) 24)
    (ok : Pf Γ (GoodAt A.head q a s X B T t) (2^247))
    (zf : Pf Γ (.mem z F) 512)
    (cz : Pf Γ (cutF z A.θ q) 512) (chk : Pf Γ (checkAt Z z) 512)
    (cover : MixedHistory.Protect Γ A i q s z)
    (vr : Pf Γ (Force.valid A.head r) 512)
    (rq : Pf Γ (edge A.head r q) (2^238+18))
    (hi : Pf Γ (memAt A.head r j a) (2^245+4))
    (entryAt : Pf Γ (Link A.head r s j b) (2^245))
    (no : Pf Γ (MixedHistory.Deny A.head r B Z b) 0) :
    Pf Γ .bot (2^248+2^247+2^245) := by
  refine pad (HeadForcing.Normal.readMember (e:=2^248+2^247+2^244)
    C.E C.O vr (pad ca (by decide)) hi ?_) (by decide)
  intro m Δ f k h j' J vh hr hj cj eq
  have R := C.map k
  have vq' := carryValid k vq
  have vr' := carryValid k vr
  have hq := chainJoin R.O vq' vr' vh hr (carryEdge k rq)
  have idx := lower R.A vr' vh hr (carryMem k hi)
  have value := belowLink R.O vr' vh (pad hr (by decide)) (carryLink k entryAt)
  have good := refinePrefix R.O vq' vh (pad hq (by decide)) (carryPrefix k ok)
  have law := MixedHistory.step R.O vh good (pad idx (by decide)) (pad value (by decide))
  have ground := MixedHistory.replace R.A vh (pad eq (by decide))
    (pad (ap (R.A.here.refl h (f b)) vh) (by decide)) value
  refine pad (action (A:=A.map f) (e:=2^248+2^247+2^242) R
    (Short.Preserves.map route k) (Short.Read.map read k) vh law ?_) (by decide)
  intro l Ξ g u p x x' Y Y' vp ph row
  have ku := comp k u
  have D := C.map ku
  have vh' := carryValid u vh
  have pr := chainJoin D.O (carryValid ku vr) vh' vp ph (carryEdge u hr)
  have pq := chainJoin D.O (carryValid ku vq) vh' vp ph (carryEdge u hq)
  have atP := MixedHistory.descendLink D.O vh' vp ph (carryLink u ground)
  have cut := carry ku cz
  rw [Order.Compose.renCut] at cut
  have pos := checked (A:=A.map (g ∘ f)) (B:=g (f B)) D (cone.map ku)
    (fun j => write (comp ku j)) (carryValid ku vq) vp (pad pq (by decide))
    (carry ku zf) cut (carryCheck ku chk) (cover.map ku)
    (carry u hj) (carryCheck u cj) (pad atP (by decide)) row
  exact pad (MixedHistory.refute ku C.O vr vp (pad pr (by decide)) no pos) (by decide)

/-- Both the comparison to the start and all earlier comparisons,
for the protected lower bound and its literal check. -/
theorem earlier (rules : Short.Rules Γ A.head) (high : Force.Preorder Γ A.w)
    (route : Short.Preserves Γ A.head A.w)
    (_same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (cone : Short.Cone Γ A.w y F)
    (read : Short.Read Γ A.head A.w F A.θ B) (write : Short.Write Γ A.head A.w F A.θ B)
    (vy : Pf Γ (Force.valid A.w y) 512) (vp : Pf Γ (Force.valid A.head p) 512)
    (cy : Pf Γ (cutF y A.θ p) 512) (ct : Pf Γ (checkAt t y) 512)
    (_cx : Pf Γ (checkAt X F) 512)
    (vq : Pf Γ (Force.valid A.head q) 512)
    (qp : Pf Γ (edge A.head q p) (2^239+18))
    (ca : Pf Γ (checkAt a i) 24)
    (_hist : Pf Γ (History A.head q a X s) (2^247))
    (ok : Pf Γ (GoodAt A.head q a s X B T t) (2^247))
    (vz : Pf Γ (Force.valid A.w z) 512) (zf : Pf Γ (.mem z F) 512)
    (zy : Pf Γ (edge A.w z y) (2^244))
    (cz : Pf Γ (cutF z A.θ q) 512) (chk : Pf Γ (checkAt Z z) 512)
    (cover : MixedHistory.Protect Γ A i q s z) :
    Pf Γ (Link A.head q B Z t) (2^249) ∧ Short.Earlier Γ A.head q a s B Z (2^249) (2^238+12) := by
  refine ⟨startLink (A:=A) rules high write cone vy vp cy ct vq qp vz zf zy cz chk,?_⟩
  intro m Δ f k u j b vu uq hi entryAt
  refine pad (MixedHistory.viaDeny (w:=A.head.map f) (p:=u) (B:=f B)
    (x:=f Z) (y:=b) (e:=2^248+2^247+2^245) ?_) (by decide)
  intro o Ξ g l r vr ru no
  have kl := comp k l
  have D := rules.map kl
  have vu' := carryValid l vu
  have vq' := carryValid kl vq
  have rq := chainJoin D.O vq' vu' vr ru (carryEdge l uq)
  have idx := lower D.A vu' vr ru (carryMem l hi)
  have row := belowLink D.O vu' vr (pad ru (by decide)) (carryLink l entryAt)
  have cut := carry kl cz
  rw [Order.Compose.renCut] at cut
  have ca' := carryCheck kl ca
  have ok' := carryPrefix kl ok
  have chk' := carryCheck kl chk
  exact rejects (A:=A.map (g ∘ f)) (j:=g j) (b:=g b) (r:=r)
    D (Short.Preserves.map route kl) (cone.map kl) (Short.Read.map read kl)
    (fun j => write (comp kl j)) vq' ca' ok' (carry kl zf) cut chk' (cover.map kl)
    vr rq (pad idx (by decide)) (pad row (by decide)) no

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
end

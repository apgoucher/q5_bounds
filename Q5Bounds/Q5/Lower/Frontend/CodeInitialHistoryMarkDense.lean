import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkBase
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkRows
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortEarlier

/-! # Each earlier index can be marked below any starting head -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w V : Site n} {X T Z : Fin n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open GraphKit.Orders (cutF)
open Atoms.EqLogic (carryActive carryEq)
open Power.Recode.Common.MixedHistory (replace)
open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite
variable {κ h h₀ o k J : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem activeSize (w : Site n) (p b X : Fin n) :
    depth (Atoms.EqLogic.active w p b X) ≤ 200 :=
  (Atoms.EqLogic.activeDepth ..).trans (by decide)

theorem linkSize (w : Site n) (p T i u : Fin n) :
    depth (Link w p T i u) ≤ 240 :=
  (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2)
    p w.carrier w.order (three T i u)).trans (by decide +kernel)

theorem recast (C : Short.Rules Γ V) (vo : Pf Γ (Force.valid V o) 512)
    (cj : Pf Γ (checkAt J j) 512) (ci : Pf Γ (checkAt i j) 512)
    (a : Pf Γ (Link V o T J u) 512) : Pf Γ (Link V o T i u) (2^247) := by
  have gt := C.uniq (Force.sameContext Γ) j J i cj ci
  have eq := Decide.toForced C.E C.A vo (pad gt (by decide))
  let A := eqAt V o J i
  have R := C.A.map (Force.addContext Γ A)
  have same : Pf (A::Γ) (eqAt V o J i) (2^245) := get List.mem_cons_self
  have refl := pad (ap (C.A.here.refl o u) vo) (show _ ≤ 2^245 by decide)
  exact pad ((Power.Recode.Common.MixedHistory.replace R (Order.extra A vo)
    same (Order.extra A refl) (Order.extra A a)).inlineProof eq) (by decide)

theorem moveActive (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vh : Pf Γ (Force.valid w h) 512) (hp : Pf Γ (edge w h p) (2^246))
    (a : Pf Γ (Atoms.EqLogic.active w p b X) 512) :
    Pf Γ (Atoms.EqLogic.active w h b X) (2^246+2^240) := by
  let A := edge w h p
  have live := Force.active_down (x:=b) (y:=X) (O.map (Force.addContext Γ A))
    (Order.extra A vp) (Order.extra A vh) (get List.mem_cons_self) (Order.extra A a)
  exact pad (live.inlineProof hp) (by decide)

theorem Table.publish (tab : Table Γ w V Z T S σ X E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (g : Pf Γ (entry E b u) 2048)
    (par : Pf Γ (checkAt S σ) 512) (lt : Pf Γ (.mem j σ) 24) (ci : Pf Γ (checkAt i j) 512)
    (ac : Pf Γ (Atoms.EqLogic.active w p b X) (2^247))
    (yes : Pf Γ (promised V Z T p i u) (2^247)) :
    Pf Γ (Link w p F i b) (2^248+9100) := by
  let A := Atoms.EqLogic.active w p b X
  let B := promised V Z T p i u
  have z : Force.extend id Γ (B::A::Γ) := Atoms.EqLogic.keep fun _ t => .tail _ (.tail _ t)
  have a : Pf (B::A::Γ) A 512 := get (.tail _ List.mem_cons_self)
  have y : Pf (B::A::Γ) B 512 := get List.mem_cons_self
  have sp : depth (point w V Z T X p i b u) ≤ 430 := by
    rw [point,depth_and]
    have r := activeSize w p b X
    have t := promisedSize V Z T p i u
    omega
  have mark := (done a).leftRight (done y) sp
  have posted := (tab.map z).insert (C.map z) (carryValid z vp) (pad (carry z g) (by decide))
    (carryCheck z par) (pad (carry z lt) (by decide)) (carryCheck z ci) a (pad mark (by decide))
  apply (ac.cut ((Order.extra A yes).cut posted)).enlarge _ (by decide)
  have l := linkSize (w.map id) (id p) (id F) (id i) b
  have m := activeSize w p b X
  have h := promisedSize V Z T p i u
  simp only [price,depth,K]
  omega

def Dense (Γ : List (HF.Formula n)) (w V : Site n) (Z T h₀ σ X E F : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ j i h, Pf Δ (.mem j (f σ)) 24 → Pf Δ (checkAt i j) 24 →
      Pf Δ (Force.valid (w.map f) h) 512 → Pf Δ (edge (w.map f) h (f h₀)) (2^245) →
    ∀ {d : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
      ∀ p b u, Pf Ξ (Force.valid (w.map (g ∘ f)) p) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) p (g h)) (2^245) →
        Pf Ξ (entry (g (f E)) b u) 2048 →
        Pf Ξ (memAt (w.map (g ∘ f)) p b (g (f X))) (2^247) →
        Pf Ξ (Link (w.map (g ∘ f)) p (g (f F)) (g i) b) (2^248+9100) →
        Pf Ξ (promised (V.map (g ∘ f)) (g (f Z)) (g (f T)) p (g i) u) 512 →
        Pf Ξ .bot d) → Pf Δ .bot (max d (2^249)+2^246)

theorem Dense.map (a : Dense Γ w V Z T h₀ σ X E F) (k : Force.extend f Γ Δ) :
    Dense Δ (w.map f) (V.map f) (f Z) (f T) (f h₀) (f σ) (f X) (f E) (f F) :=
  fun j => a (comp k j)

theorem Base.below (s : Base Γ w V κ Z h₀) (vo : Pf Γ (Force.valid V o) 512)
    (cov : Covers Γ V Z k o)
    (va : Pf Γ (Force.valid w a) 512) (oa : Pf Γ (edge V o a) (2^239))
    (vr : Pf Γ (Force.valid V r) 512) (rz : Pf Γ (edge V r Z) (2^245))
    (rk : Pf Γ (edge V r k) (2^245)) (vp : Pf Γ (Force.valid w p) 512)
    (c : Pf Γ (cutF r κ p) 512) : Pf Γ (edge w p a) (2^247+2^246) := by
  have ro := Covers' cov vr rz rk
  have ra := ap (ap (ap (ap (ap (s.later.O.trans a o r) (s.ramps.up va)) vo) vr) ro) oa
  let P := edge V r a
  have j := Force.addContext Γ P
  have e := s.projects j r a p (carryValid j vr) (carryValid j va) (carryValid j vp)
    (shiftCut j c) (get List.mem_cons_self)
  exact pad (e.inlineProof ra) (by decide)

private theorem presentMarked (s : Base Γ w V κ Z h₀) (tab : Table Γ w V Z T S σ X E F)
    (par : Pf Γ (checkAt S σ) 512) (lt : Pf Γ (.mem j σ) 24)
    (ci : Pf Γ (checkAt i j) 512) (cj : Pf Γ (checkAt J j) 512)
    (vo : Pf Γ (Force.valid V o) 512) (vk : Pf Γ (Force.valid w k) 512)
    (cov : Covers Γ V Z k o) (held : Pf Γ (Link V o T J u) 512)
    (vp : Pf Γ (Force.valid w p) 512) (pk : Pf Γ (edge w p k) (2^245))
    (vh : Pf Γ (Force.valid w h) 512) (kh : Pf Γ (edge w k h) (2^245))
    (va : Pf Γ (Force.valid w a) 512) (pa : Pf Γ (edge w p a) (2^247+2^246))
    (ac : Pf Γ (Atoms.EqLogic.active w a b X) 512) (g : Pf Γ (entry E b u) 2048)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
        Pf Δ (edge (w.map f) (f p) (f h)) (2^245) →
        Pf Δ (memAt (w.map f) (f p) (f b) (f X)) (2^247) →
        Pf Δ (Link (w.map f) (f p) (f F) (f i) (f b)) (2^248+9100) →
        Pf Δ (promised (V.map f) (f Z) (f T) (f p) (f i) (f u)) 512 →
        Pf Δ .bot d) : Pf Γ .bot (max d (2^249)+128) := by
  have ph := chainJoin s.early.O vh vk vp pk kh
  have indexed := recast s.later vo cj ci held
  let A := edge w p a
  let B := Link V o T i u
  let D := edge w p h
  let P := promised V Z T p i u
  have j : Force.extend id Γ (D :: B :: A :: Γ) :=
    Atoms.EqLogic.keep fun _ t => .tail _ (.tail _ (.tail _ t))
  have sj := s.map j
  have vp' := carryValid j vp
  have low : Pf (D :: B :: A :: Γ) A (2^246) := get (.tail _ (.tail _ List.mem_cons_self))
  have here := moveActive sj.early.O (carryValid j va) vp' low (carryActive j ac)
  have yes := sj.promise (Covers.map cov j) (carryValid j vo) (carryValid j vk)
    vp' (carryEdge j pk) (i:=i) (get (.tail _ List.mem_cons_self))
  have out := (tab.map j).publish sj.early vp' (carry j g) (carryCheck j par)
    (carry j lt) (carryCheck j ci) (pad here (by decide)) yes
  have mem := Decide.childMember sj.early.A vp' here
  have ok := go (comp j (Force.addContext _ P)) (get (.tail _ List.mem_cons_self))
    (pad (Order.extra P mem) (by unfold Force.T; decide)) (Order.extra P out)
    (get List.mem_cons_self)
  refine pad (Exclusion.cut pa (by exact (Atoms.EqLogic.edgeDepth ..).le.trans (by decide))
    (Exclusion.cut (Order.extra A indexed) ((linkSize ..).trans (by decide))
      (Exclusion.cut (Order.extra B (Order.extra A ph)) ?_
        (Exclusion.cut yes ((promisedSize ..).trans (by decide)) ok)))) (by omega)
  exact (Atoms.EqLogic.edgeDepth ..).le.trans (by decide)

theorem Table.dense (tab : Table Γ w V Z T S σ X E F) (s : Base Γ w V κ Z h₀)
    (par : Pf Γ (checkAt S σ) 512) (old : Old.Name Γ w X E Y)
    (m : Marks Γ w V Z h₀ σ Y T) : Dense Γ w V Z T h₀ σ X E F := by
  intro n₁ Δ f j a i h lt ci vh low d go
  let D := max d (2^249)
  refine pad (m (d:=D+3*2^243) j a h lt vh low ?_) (by unfold D; omega)
  intro n₂ Ξ g l k o J u vk kh vo cj obs link cov
  have jl := comp j l
  have R := s.map jl
  refine pad ((old.map jl).inspect (d:=D+2*2^243+5000) R.later obs ?_) (by unfold D; omega)
  intro n₃ Λ z t r b vr or' live image
  have path := comp jl t
  have L := s.map path
  have vh₁ := carryValid (comp l t) vh
  have vk₁ := carryValid t vk
  have kh₁ := carryEdge t kh
  have kh₀ := chainJoin L.early.O L.low vh₁ vk₁ kh₁ (carryEdge (comp l t) low)
  let A := edge (w.map (z ∘ (g ∘ f))) (z k) (z (g (f h₀)))
  have w₁ := Force.addContext Λ A
  have L₁ := L.map w₁
  refine pad (Exclusion.cut kh₀ ((Atoms.EqLogic.edgeDepth ..).le.trans (by decide))
    (L₁.ramps.lift (d:=D+2^243+1000) L₁.live L₁.low L₁.cut (Order.extra A vk₁)
      (get List.mem_cons_self) ?_)) (by unfold D; omega)
  intro n₄ Θ c y r' vr' rz rk
  have t₁ := comp w₁ y
  have t₂ := comp t t₁
  have L₂ := s.map (comp jl t₂)
  have vk₂ := carryValid t₂ vk
  refine pad (L₂.ramps.project (d:=D+128) vr' vk₂ rk ?_) (by unfold D; omega)
  intro n₅ Λ₀ b' x p vp cut pk
  have t₃ := comp t₁ x
  have t₄ := comp t t₃
  have back := comp l t₄
  have all := comp j back
  have L₃ := s.map all
  have vo' := carryValid t₄ vo
  have va' := carryValid t₃ vr
  have rE := carryEdge t₃ or'
  have vr₁ := carryValid x vr'
  have rz₁ := carryEdge x rz
  have rk₁ := carryEdge x rk
  have pa := L₃.below vo' (Covers.map cov t₄) va' rE vr₁ rz₁ rk₁ vp cut
  have name : Pf Λ₀ (entry (b' (c (z (g (f E))))) (b' (c b)) (b' (c (z u)))) 2048 :=
    carry t₃ image
  have par₁ := carryCheck all par
  have lt₁ := carry back lt
  have ci₁ := carryCheck back ci
  have cj₁ := carryCheck t₄ cj
  have vk₁' := carryValid t₄ vk
  have yes₁ := Short.carryLink t₄ link
  have vh₂ := carryValid back vh
  have kh₂ := carryEdge t₄ kh
  have ac := carryActive t₃ live
  refine presentMarked (d:=d) (i:=b' (c (z (g i)))) (j:=b' (c (z (g a)))) L₃
    (tab.map all) par₁ lt₁ (pad ci₁ (by decide)) cj₁ vo' vk₁'
    (Covers.map cov t₄) yes₁ vp pk vh₂ kh₂ va' pa ac name ?_
  intro m' Υ f' e ph mem row promise
  exact go (comp back e) (f' p) (f' (b' (c b))) (f' (b' (c (z u))))
    (carryValid e vp) ph (carry e name) mem row promise

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end

/-! # Totality of the marked table on the earlier order -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w V : Site n} {X T Z : Fin n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private PathName.offered from Q5Bounds.Q5.Lower.Frontend.CodeInitialListingOffer
open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite
variable {η : Fin n}
local notation "cost" => (2^249+2^246)

private theorem extract {σ : Fin 4 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order σ (.mem 0 2)) 0) :
    Pf Γ (memAt w p (σ 0) (σ 2)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem answerAt (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (mem : Pf Γ (memAt w p b Y) (2^247)) (l : Pf Γ (Link w p F i b) (2^248+9100))
    (eq : Pf Γ (eqAt w p x i) (2^246)) (t : Fin n) :
    Pf Γ (found w p F t Y x) (2^248+2^247) := by
  let σ : Fin 4 → Fin n := Fin.cases i (three F t Y)
  let ρ : Fin 5 → Fin n := Fin.cases b σ
  let P := eqAt w p x i
  have a := PathName.offered (σ:=ρ) C vp mem (pad l (by decide))
  have y := forceEx (φ:=foundF) (σ:=σ) (i:=b) C.O vp .arrow (by decide +kernel) a
  have R : Short.Rules (P::Γ) w := C.map (Force.addContext Γ P)
  have ans := transportFound (i:=i) (x:=x) (T:=F) (t:=t) (Y:=Y) R.A
    (Order.extra P vp) (get List.mem_cons_self) (Order.extra P y)
  exact pad (ans.inlineProof eq) (by decide +kernel)

theorem answer (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vp : Pf Γ (Force.valid w p) 512)
    (pq : Pf Γ (edge w p q) 0)
    (parent : Pf Γ (checkAt t η) 512) (mem : Pf Γ (memAt w p x t) 0)
    (cov : Dense Γ w V Z T q η Y E F) :
    Pf Γ (found w p F t Y x) (cost+7000) := by
  let σ : Fin 4 → Fin n := Fin.cases x (three F t Y)
  refine pad (regularEx (P:=foundF) (σ:=σ) (d:=2^248+2^247+5600) (e:=cost+6400)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f j u vu up take
  have old := lower (C.A.map j) (carryValid j vp) vu up (Foundation.carryMem j mem)
  refine pad (HeadForcing.Normal.readMember (e:=cost+5700)
    (C.E.map j) (C.O.map j) vu (Decide.carryCheck j parent) old ?_) (by decide)
  intro l Ξ g k v a i vv vu' lt ck eq
  have all := comp j k
  have o := C.O.map all
  have vp₁ := carryValid all vp
  have vq₁ := carryValid all vq
  have lu := carryValid k vu
  have toP := carryEdge k up
  have v₁ := chainJoin o vp₁ lu vv vu' toP
  have vq' := chainJoin o vq₁ vp₁ vv v₁ (carryEdge all pq)
  refine pad (cov (d:=2^248+2^247+5700) all a i v lt ck vv (pad vq' (by decide)) ?_) (by decide)
  intro o Θ h l r b _ vr rv _ hb hit _
  have full := comp all l
  have kv := comp k l
  have vv' := carryValid l vv
  have vu₃ := carryValid kv vu
  have vu₄ := carryEdge l vu'
  have ru := chainJoin (C.O.map full) vu₃ vv' vr rv vu₄
  have oldEq := Atoms.EqLogic.carryEq l eq
  have eq' := (C.A.map full).lowerEq vv' vr rv oldEq
  have y := answerAt (i:=h i) (x:=h (g (f x))) (C.map full) vr hb hit (pad eq' (by unfold Force.T; decide)) (h (g (f t)))
  let P := edge (w.map (h ∘ (g ∘ f))) r (h (g u))
  have step := Force.addContext Θ P
  refine pad (Exclusion.cut ru ((Atoms.EqLogic.edgeDepth ..).le.trans (by decide))
    (take (comp kv step) r (Order.extra P vr) (get List.mem_cons_self) ?_)) (by decide)
  unfold σ
  rw [vectorMap]
  exact pad (Order.extra P y) (by decide)

open HeadForcing.Normal (noStrays)

theorem supplies
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (parent : Pf Γ (checkAt t η) 512) (cov : Dense Γ w V Z T q η Y E F) :
    Pf Γ (tr q w.carrier w.order (three F t Y) supply) (cost+7014) := by
  refine introEvery (φ:=.imp (.mem 0 2) (ex foundF)) (d:=cost+7010) (by decide +kernel) ?_
  intro m Δ f j x
  rw [SetArithmetic.three_map]
  let σ : Fin 4 → Fin m := Fin.cases x (three (f F) (f t) (f Y))
  refine introAt (σ:=σ) (a:=.mem 0 2) (b:=ex foundF) (d:=cost+7000) (f q)
    (by decide +kernel) ?_
  intro b Θ g k v vv vq' h
  have a := comp j k
  have mem := extract (w:=w.map (g ∘ f)) (σ:=g ∘ σ) h
  unfold σ
  rw [vectorMap]
  have par' := Decide.carryCheck a parent
  exact Readback.answer (V:=V.map (g ∘ f)) (x:=g x) (C.map a) (carryValid a vq) (pad vv (by decide))
    vq' par' mem (Dense.map cov a)

/-- A functional marked table with dense decisions is a history. -/
theorem Table.history (tab : Table Γ w V Z T t η Y E F)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (parent : Pf Γ (checkAt t η) 512) (cov : Dense Γ w V Z T q η Y E F)
    (fn : Pf Γ (tr q w.carrier w.order (three F t Y) (functional 0)) (2^248+2^247)) :
    Pf Γ (History w q t Y F) (cost+10214) := by
  have rest := forceBoth (P:=supply) (S:=noStrays) C.A C.O vq
    (.inl (.every .arrow)) (.every .arrow) (by decide +kernel)
    (supplies C vq parent cov) (tab.noStray C parent q)
  exact forceBoth (P:=functional 0) (S:=andF supply noStrays)
    C.A C.O vq (.inl (.every (.every (.every .arrow)))) .arrow (by decide +kernel) fn rest

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end

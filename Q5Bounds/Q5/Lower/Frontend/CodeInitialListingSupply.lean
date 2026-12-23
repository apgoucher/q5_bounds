import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingOffer

/-! # Existence at a checked index -/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q η Y B F S T t x a i b : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- A forced existential yields a link without deciding which representative
will witness it. The observer may first strengthen the condition. -/
theorem Allocated.output (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (parent : Pf Γ (checkAt t η) 512) (lt : Pf Γ (.mem a η) 24) (ck : Pf Γ (checkAt i a) 24)
    (yes : Pf Γ (present w q i Y B F S) (2^248+2^247)) :
    Pf Γ (found w q T t Y i) (2^248+2^247+3200) := by
  let σ : Fin 4 → Fin n := Fin.cases i (three T t Y)
  refine pad (regularEx (P:=foundF) (σ:=σ) (d:=2^248+21100) (e:=2^248+2^247+2700)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f j v vv vq' take
  have now := carry j yes
  rw [presentMap] at now
  have sm := presentDepth.trans (by decide : 80 ≤ 140)
  have tr₁ := descend (a:=ex resultF) (C.O.map j) .arrow sm
    (carryValid j vq) vv (pad vq' (by decide)) now
  refine pad (openEx (a:=resultF) (e:=2^248+22300) (C.O.map j) vv sm tr₁ ?_)
    (by have := presentDepth; omega)
  intro l Ξ g k p b vp pv mv
  have all := comp j k
  have act := pad vp (by decide : 0 ≤ 512)
  have vp' := carryValid all vq
  have v₁ := carryValid k vv
  have v₂ := carryEdge k vq'
  have pq := chainJoin (C.O.map all) vp' v₁ act pv v₂
  rw [resultF,reindex,slotsMap] at mv
  have h := (tab.map all).offer (a:=(g ∘ f) a) (i:=(g ∘ f) i) (b:=b) (C.map all) act vp'
    (pad pq (by decide)) (Decide.carryCheck all parent) (pad (carry all lt) (by decide))
    (pad (Decide.carryCheck all ck) (by decide)) mv
  refine pad (take k p act (pad pv (by decide)) ?_) (by decide)
  unfold σ
  rw [vectorMap]
  exact h

/-- This is the only information needed from the induction on the
length. The language of the hypothesis does not mention T. -/
def Covered (Γ : List (HF.Formula n)) (w : Site n) (q η Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i, Pf Δ (.mem a (f η)) 24 → Pf Δ (checkAt i a) 24 →
      Pf Δ (present (w.map f) (f q) i (f Y) (f B) (f F) (f S)) (2^248+2^247)

theorem Covered.map {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (r : Covered Γ w q η Y B F S) (j : Force.extend f Γ Δ) :
    Covered Δ (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) := by
  intro k Ξ g h
  exact r (comp j h)

theorem transportFound (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p x i) 512) (ans : Pf Γ (found w p T t Y i) d) :
    Pf Γ (found w p T t Y x) (max d (2^246)+1) := by
  have self (a : Fin n) : Pf Γ (eqAt w p a a) (2^245) :=
    pad (ap (A.here.refl p a) vp) (by decide)
  have same : EqualAt Γ w p (Fin.cases i (three T t Y)) (Fin.cases x (three T t Y)) (2^245) :=
    ⟨Fin.cases (pad (A.symmetry vp eq) (by decide)) (fun j => self (three T t Y j)),
     Fin.cases (pad eq (by decide)) (fun j => self (three T t Y j))⟩
  have law := same.transfer (a:=ex foundF) A vp (by decide) (by decide +kernel)
  have pull := pad law (by decide +kernel : _ ≤ 2^246)
  exact pad (ap pull ans) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

/-! # Totality for every name from existence at each checked predecessor -/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q η Y B F S T t x a i b : Fin n}
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

theorem Allocated.answer (tab : Allocated Γ w t η q Y B F S T) (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vp : Pf Γ (Force.valid w p) 512)
    (pq : Pf Γ (edge w p q) 0)
    (parent : Pf Γ (checkAt t η) 512) (mem : Pf Γ (memAt w p x t) 0)
    (cov : Covered Γ w q η Y B F S) :
    Pf Γ (found w p T t Y x) (2^248+2^247+7000) := by
  let σ : Fin 4 → Fin n := Fin.cases x (three T t Y)
  refine pad (regularEx (P:=foundF) (σ:=σ) (d:=2^248+2^247+5600) (e:=2^248+2^247+6400)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f j u vu up take
  have old := lower (C.A.map j) (carryValid j vp) vu up (Foundation.carryMem j mem)
  refine pad (HeadForcing.Normal.readMember (e:=2^248+2^247+5700)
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
  have out := (tab.map all).output (C.map all) vq₁ (Decide.carryCheck all parent)
    lt ck (cov all a i lt ck)
  have yes := descend (a:=ex foundF) o .arrow (by decide +kernel)
    vq₁ vv (pad vq' (by decide)) out
  have r := transportFound (i:=i) (T:=(g ∘ f) T) (t:=(g ∘ f) t) (Y:=(g ∘ f) Y)
    (C.A.map all) vv eq yes
  refine pad (take k v vv (pad vu' (by decide)) ?_) (by decide)
  unfold σ
  rw [vectorMap]
  exact pad r (by decide +kernel)

open HeadForcing.Normal (noStrays)

private theorem extract {σ : Fin 4 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order σ (.mem 0 2)) 0) :
    Pf Γ (memAt w p (σ 0) (σ 2)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Allocated.supplies (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (parent : Pf Γ (checkAt t η) 512) (cov : Covered Γ w q η Y B F S) :
    Pf Γ (tr q w.carrier w.order (three T t Y) supply) (2^248+2^247+7014) := by
  refine introEvery (φ:=.imp (.mem 0 2) (ex foundF)) (d:=2^248+2^247+7010) (by decide +kernel) ?_
  intro m Δ f j x
  rw [SetArithmetic.three_map]
  let σ : Fin 4 → Fin m := Fin.cases x (three (f T) (f t) (f Y))
  refine introAt (σ:=σ) (a:=.mem 0 2) (b:=ex foundF) (d:=2^248+2^247+7000) (f q)
    (by decide +kernel) ?_
  intro b Θ g k v vv vq' h
  have a := comp j k
  have mem := extract (w:=w.map (g ∘ f)) (σ:=g ∘ σ) h
  unfold σ
  rw [vectorMap]
  exact (tab.map a).answer (x:=g x) (C.map a) (carryValid a vq) (pad vv (by decide))
    vq' (Decide.carryCheck a parent) mem (cov.map a)

/-- No forced-member and coverage verification is left to the ground
induction. It suffices to supply functionality and existence of moves
at each checked predecessor. -/
theorem Allocated.history (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (parent : Pf Γ (checkAt t η) 512) (cov : Covered Γ w q η Y B F S)
    (fn : Pf Γ (tr q w.carrier w.order (three T t Y) (VonNeumannArithmetic.functional 0)) (2^248+2^247)) :
    Pf Γ (History w q t Y T) (2^248+2^247+10214) := by
  have rest := forceBoth (P:=supply) (S:=noStrays) C.A C.O vq
    (.inl (.every .arrow)) (.every .arrow) (by decide +kernel)
    (tab.supplies C vq parent cov) (tab.noStray C parent q)
  exact forceBoth (P:=VonNeumannArithmetic.functional 0) (S:=andF supply noStrays)
    C.A C.O vq (.inl (.every (.every (.every .arrow)))) .arrow (by decide +kernel) fn rest

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

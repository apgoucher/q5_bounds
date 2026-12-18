import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDecode
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortActive

/-! # Reading the move predicate from a forced path entry

The stored row and the observation can use different representatives
for both coordinates. Decode the row and use injectivity before applying
formula congruence, at the condition where the two pairs agree.
-/
set_option pp.maxSteps 1600
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing.Dependent (Link)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt)
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p u x y q i a b η Y B F S r z c H T t : Fin n}

theorem regularEx {P : HF.Formula (k+1)} {σ : Fin k → Fin n}
    (O : Force.Preorder Γ w) (small : depth (ex P) ≤ 140)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f p)) 0 →
        (∀ {l} {Θ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Θ →
          ∀ r, Pf Θ (Force.valid (w.map (g ∘ f)) r) 512 →
            Pf Θ (edge (w.map (g ∘ f)) r (g v)) (2^239) →
            Pf Θ (tr r (g (f w.carrier)) (g (f w.order)) ((g ∘ f) ∘ σ) (ex P)) d →
            Pf Θ .bot (max d (2^240)+10)) → Pf Δ .bot e) :
    Pf Γ (tr p w.carrier w.order σ (ex P)) (e+10) := by
  let A := HF.Formula.all (.imp P .bot)
  change depth (.imp A .bot) ≤ 140 at small
  refine introAt (a:=A) (b:=.bot) p small ?_
  intro m Δ f j v vv low deny
  have vv' : Pf Δ (Force.valid (w.map f) v) 512 := pad vv (by decide)
  refine body j v vv' low ?_
  intro l Θ g h r vr rv yes
  have s : depth A ≤ 140 := by rw [depth] at small; omega
  have vv₁ := carryValid h vv'
  have no := descend (a:=A) (O.map (comp j h)) (.every .arrow) s
    vv₁ vr rv (carryAt h deny)
  have rr := ap ((O.map (comp j h)).refl r) vr
  exact pad (applyAt (a:=A) (b:=.bot) small yes vr rr no) (by omega)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate
private theorem reverseEq (A : Foundation.Data Γ w)
    (hp : Pf Γ (Force.valid w p) 512) (h : Pf Γ (eqAt w p x y) d) :
    Pf Γ (eqAt w p y x) (d+Force.T) := by
  let l := Force.addContext Γ (eqAt w p x y)
  have rev := (A.map l).symmetry (x:=x) (y:=y) (carryValid l hp) (get List.mem_cons_self)
  exact rev.inlineProof h

theorem congrNext (A : Foundation.Data Γ w)
    (hp : Pf Γ (Force.valid w p) 512)
    (ix : Pf Γ (eqAt w p i x) (2^248+30000))
    (by' : Pf Γ (eqAt w p b y) (2^248+30000))
    (yes : Pf Γ (nextAt w p i b Y B F S) (2^241)) :
    Pf Γ (nextAt w p x y Y B F S) (2^248+2^246) := by
  let k := 2^248+2^245
  have self (v : Fin n) : Pf Γ (eqAt w p v v) k := pad (ap (A.here.refl p v) hp) (by decide)
  have revI := reverseEq A hp ix
  have revB := reverseEq A hp by'
  have same : EqualAt Γ w p (slots i b Y B F S) (slots x y Y B F S) k :=
    ⟨Fin.cases (pad ix (by decide)) (Fin.cases (pad by' (by decide))
        fun j => self (tail B F S Y j)),
     Fin.cases (pad revI (by decide)) (Fin.cases (pad revB (by decide))
        fun j => self (tail B F S Y j))⟩
  have law := same.transfer (a:=nextF) A hp (by decide) (nextDepth.trans (by decide))
  exact pad (ap law yes) (by have := nextDepth; unfold k; omega)

theorem Allocated.ofLink (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (Link w p T x y) d) :
    Pf Γ (nextAt w p x y Y B F S) (max d (2^248+2^246)+6000) := by
  let k := 2^248+2^246
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have sn := nextDepth.trans (by decide : 76 ≤ 140)
  refine pad (regularEx (σ:=slots x y Y B F S) (d:=k) (e:=max d k+5600) C.O sn ?_) (by unfold k; omega)
  intro m Δ f j v vv low take
  have e := C.map j
  have down := descend (a:=entry (0:Fin 3) 1 2) e.O .arrow sm (carryValid j vp)
    vv (pad low (by decide)) (carryAt j h)
  rw [SetArithmetic.three_map] at down
  refine pad (Short.openLink (e:=k+3800) e vv down ?_) (by unfold k; omega)
  intro l Ξ g u r z vr rv act pair
  have ju := comp j u
  refine pad ((tab.map ju).inspect (d:=k+2100) (Q:=.bot) (C.E.map ju) (C.O.map ju)
    vr act (of_decide_eq_true rfl) ?_) (by omega)
  intro a Λ l' v' _ i b _ _ o mv
  have all := comp ju v'
  have hpair := carry v' pair
  rw [Short.Inject.pairRename] at hpair
  have vr' := carryValid v' vr
  refine pad (Short.Inject.inject (e:=k+1000) (C.A.map all) (C.O.map all)
    vr' o hpair ?_) (by unfold k; omega)
  intro n' Θ j' z' r' live toR eqI eqB
  have back := comp (comp u v') z'
  have path := comp j back
  have vr₁ := carryValid z' vr'
  have mv₁ := carry z' mv
  rw [nextMap] at mv₁
  have low₁ := descend (a:=nextF) (C.O.map path) .arrow sn vr₁ live
    (pad toR (by decide)) mv₁
  have yes := congrNext (C.A.map path) live eqI eqB (pad low₁ (by omega))
  have liveV := carryValid back vv
  have edgeV := carryEdge (comp v' z') rv
  have edge₁ := chainJoin (C.O.map path) liveV vr₁ live toR edgeV
  refine pad (take back r' live (pad edge₁ (by decide)) ?_) (by unfold k; omega)
  rw [slotsMap]
  exact yes

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end

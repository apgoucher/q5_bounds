import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortArc

/-! # Decoding a comparison to an actual ground row -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W : Site n} {v u r x c l F : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- The rule at an active child only reads the ground list. Both
ordered-pair arguments are still unknown at its invocation. -/
def Read (Γ : List (HF.Formula n)) (w W : Site n) (F κ B : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p c, Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) p c (f B)) 512 →
    ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
      ∀ x y r, Pf Ξ (ordered x y r) 24 → Pf Ξ (checkAt (g c) r) 512 →
        Arc Ξ (w.map (g ∘ f)) (W.map (g ∘ f)) (g (f F)) (g (f κ)) (g p) x y (2^244) →
        Pf Ξ .bot e) → Pf Δ .bot (max e (2^248)+2^242)

structure Row (Γ : List (HF.Formula n)) (w W : Site n) (F κ p x y i j a b : Fin n) : Prop where
  ca : Pf Γ (checkAt a i) 512
  cb : Pf Γ (checkAt b j) 512
  left : Pf Γ (eqAt w p x a) (2^248+30000)
  right : Pf Γ (eqAt w p y b) (2^248+30000)
  laws : Arc Γ w W F κ p i j (2^244+12)

theorem Row.map (u : Row Γ w W F κ p x y i t a b) (j : Force.extend f Γ Δ) :
    Row Δ (w.map f) (W.map f) (f F) (f κ) (f p) (f x) (f y) (f i) (f t) (f a) (f b) :=
  ⟨carryCheck j u.ca,carryCheck j u.cb,carryEq j u.left,carryEq j u.right,u.laws.map j⟩

theorem Read.decode (u : Read Γ w W F κ B) (C : Rules Γ w) (route : Preserves Γ w W)
    (vp : Pf Γ (Force.valid w p) 512) (v : Pf Γ (Link w p B x y) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q i j a b, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Row Δ (w.map f) (W.map f) (f F) (f κ) q (f x) (f y) i j a b → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e (2^248))+2^243) := by
  let bnd := max e (2^248+100000)
  refine pad (openLink (e:=bnd+2^242+700) C vp v ?_) (by unfold bnd; omega)
  intro m Δ f k q c vq qp act pr
  refine pad (u (e:=bnd+650) k q c vq act ?_) (by unfold bnd; omega)
  intro l Ξ g j i t r ord check arc
  have kj := comp k j
  refine pad (withCheck (Q:=.bot) (d:=bnd+600) (C.checks.map kj) i
    (of_decide_eq_true rfl) ?_) (by unfold bnd; omega)
  intro o Θ h z a ca
  have kjz := comp kj z
  refine pad (withCheck (Q:=.bot) (d:=bnd+550) (C.checks.map kjz) (h t)
    (of_decide_eq_true rfl) ?_) (by unfold bnd; omega)
  intro o' Λ α z' b cb
  have all := comp kjz z'
  have both := comp z z'
  have jboth := comp j both
  have D := C.map all
  have v₁ := carryValid jboth vq
  have c₁ := carryCheck z' ca
  have c₂ := carryCheck both check
  have ord' : Pf Λ (ordered (α (h i)) (α (h t)) (α (h r))) 24 := carry both ord
  have yes := Inject.checkPair D.A D.E D.O D.pair D.zero D.uniq v₁
    (pad c₁ (by decide)) (pad cb (by decide)) c₂ ord'
  have actual := carry jboth pr
  rw [Inject.pairRename] at actual
  refine pad (Inject.inject (e:=e) D.A D.O v₁ actual yes ?_) (by unfold bnd; omega)
  intro o'' Υ β z'' s vs sq left right
  have full := comp all z''
  have rest := comp jboth z''
  have O := C.O.map full
  have vq' := carryValid rest vq
  have pq := carryEdge rest qp
  have sp := chainJoin O (carryValid full vp) vq' vs sq pq
  have arc' := arc.map (comp both z'')
  have u' := arc'.down O (fun m => route (comp full m)) vq' vs (pad sq (by decide))
  have cc₁ := carryCheck z'' c₁
  have cc₂ := carryCheck z'' cb
  exact go full s (β (α (h i))) (β (α (h t))) (β (α a)) (β b)
    vs (pad sp (by decide)) ⟨pad cc₁ (by decide),pad cc₂ (by decide),left,right,u'⟩
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end


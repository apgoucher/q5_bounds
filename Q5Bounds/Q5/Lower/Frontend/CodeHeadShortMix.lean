import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier

/-! # From a ground lower bound to the requested step

For a short history the cone F is the value set. Taking U to be
its check leaves activity certified by the row test T. The mix keeps
the distinguished first value t. Meet one row below that mix, then
compose its comparison with every comparison on the prefix. -/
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
variable {v F Z : Fin n}

/-- Transitivity of the comparison name B at a single condition. -/
def Composes (Γ : List (HF.Formula n)) (w : Site n) (B : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q x y z, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (Link (w.map f) q (f B) x y) (max d (2^244)+1500) →
      Pf Δ (Link (w.map f) q (f B) y z) (max d (2^244)+1500) →
      Pf Δ (Link (w.map f) q (f B) x z) (max d (2^244)+2^246)

/-- Start with any checked index x and ground lower bound z projecting
to v. The requested row is met by an actual ground y below z. -/
def Meets (Γ : List (HF.Formula n)) (w : Site n) (I F B T κ : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x a v z Z, Pf Δ (.mem x (f I)) 24 → Pf Δ (checkAt a x) 24 →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (.mem z (f F)) 512 →
      Pf Δ (cutF z (f κ) v) 512 → Pf Δ (checkAt Z z) 512 →
      ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ q y b, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) q (g v)) 512 →
          Pf Ξ (.mem y (g (f F))) 512 → Pf Ξ (checkAt b y) 512 →
          Pf Ξ (Link (w.map (g ∘ f)) q (g (f B)) b (g Z)) d →
          Pf Ξ (Link (w.map (g ∘ f)) q (g (f T)) (g a) b) d → Pf Ξ .bot e) →
      Pf Δ .bot (max d e + 2^244)

/-- The distinguished record in the mix pays for the edge to t, even
when the history has no ordinary entries. The cut must be exactly v. -/
def Mix (Γ : List (HF.Formula n)) (w : Site n) (p I X F B T t κ : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x a s v, Pf Δ (.mem x (f I)) 24 → Pf Δ (checkAt a x) 24 →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f p)) (2^239+18) →
      Pf Δ (History (w.map f) v a (f X) s) (2^247) →
      Pf Δ (GoodAt (w.map f) v a s (f X) (f B) (f T) (f t)) (2^247) →
      ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ z Z, Pf Ξ (.mem z (g (f F))) 512 → Pf Ξ (cutF z (g (f κ)) (g v)) 512 →
          Pf Ξ (checkAt Z z) 512 → Pf Ξ (Link (w.map (g ∘ f)) (g v) (g (f B)) Z (g (f t))) d →
          Earlier Ξ (w.map (g ∘ f)) (g v) (g a) (g s) (g (f B)) Z d (2^238+12) →
          Pf Ξ .bot e) →
      Pf Δ .bot (max d e + 2^244)

theorem Composes.map (u : Composes Γ w B d) (j : Force.extend f Γ Δ) :
    Composes Δ (w.map f) (f B) d := fun k => u (comp j k)

theorem Composes.step (u : Composes Γ w B d) (A : Foundation.Data Γ w)
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) 512)
    (value : Pf Γ (memAt w q y X) (2^245))
    (floor : Pf Γ (Link w p B z t) d) (hit : Pf Γ (Link w q T i y) d)
    (down : Pf Γ (Link w q B y z) d) (all : Earlier Γ w p i s B z d (2^238+12)) :
    Pf Γ (StepAt w q i s y X B T t) (max d (2^244)+2^246+4900) := by
  have start := belowLink O vp vq (pad qp (by decide)) floor
  have first := u (Force.sameContext Γ) q y z t vq (pad down (by omega)) (pad start (by omega))
  refine pad (issue (d:=max d (2^244)+2^246) A O vq
    (pad value (by omega)) first (pad hit (by omega)) ?_) (by omega)
  intro m Δ f j r x a vr rq idx cell
  have o := O.map j
  have vq' := carryValid j vq
  have rp := chainJoin o (carryValid j vp) vq' vr rq (carryEdge j qp)
  have right := all j r x a vr (pad rp (by decide)) idx cell
  have left := belowLink o vq' vr (pad rq (by decide)) (carryLink j down)
  exact u j r (f y) (f z) a vr (pad left (by omega)) (pad right (by omega))

theorem Mix.checked (u : Mix Γ w p I X F B T t κ d)
    (meet : Meets Γ w I F B T κ d) (trans : Composes Γ w B d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (cy : Pf Γ (checkAt X F) 512) :
    CheckedMoves Γ w p I X X B T t (max d (2^244)+2^246+4900) := by
  intro m Δ f j x a s v hx ca vv pv sq pre e go
  refine pad (u (e:=max d e + 2^244) j x a s v hx ca vv pv sq pre ?_) (by omega)
  intro l Ξ g k z Z hz cut ck floor past
  have jk := comp j k
  have hv := carryValid k vv
  have ch := carryCheck k ca
  refine meet (e:=e) jk (g x) (g a) (g v) z Z (carry k hx) ch hv hz cut ck ?_
  intro o Θ α r q y b vq qp hy cb lt hit
  have jkr := comp jk r
  have kr := comp k r
  have b' := A.map jkr
  have act := Decide.Graph.realiseAt (w.map (α ∘ (g ∘ f))) q (E.map jkr)
    (carryPair jkr pair) (carry jkr zero) (uniq.map jkr) (carryCheck jkr cy) hy cb
  have value := pad (Decide.childMember b' vq act) (by decide : _ ≤ 2^245)
  have below := carryLink r floor
  have prev : Earlier Θ (w.map (α ∘ (g ∘ f))) (α (g v)) (α (g a)) (α (g s)) (α (g (f B)))
      (α Z) d (2^238+12) := by
    intro v Λ β i
    exact past (comp r i)
  have actv := carryValid r hv
  have step := Composes.step (p:=α (g v)) (q:=q) (s:=α (g s)) (i:=α (g a)) (t:=α (g (f t)))
    (X:=α (g (f X))) (T:=α (g (f T))) (z:=α Z) (y:=b)
    (trans.map jkr) b' (O.map jkr) actv vq qp
    value below hit lt prev
  exact go kr q b vq qp (pad value (by omega)) step

end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end


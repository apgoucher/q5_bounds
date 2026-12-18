import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardBoth
import Q5Bounds.Q5.Lower.Frontend.CodeSearchPeel

/-! # Supply the induction and reuse the two graph update deductions

All ground laws here have proofs at the verifier input. On the forced
side we use three fixed sentences for both seeds and updates. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_rename)
open SetArithmetic (rename two three)
open DecoderArithmetic.Values (Data rel renRel)
open GroundMatrix.Terms
open Atoms.EqLogic (eqAt)
open Decide.Numericity (Decompose)
open DecoderArithmetic.Values (closedMap addSize mulSize value)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b c x y z u : Fin n} {R : HF.Formula 3}
attribute [local irreducible] Force.tr checkAt rel

open private setupSeparate from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
variable {Ω : List (HF.Formula 1)}

def extra (Ω : List (HF.Formula 1)) :=
  closedAtInput (ax symbols.add) :: closedAtInput (ax symbols.mul) ::
  closedAtInput (RawSeparate.sepF Iteration.P) :: Ω

theorem extraBackground (b : Background Ω) : Background (extra Ω) :=
  insert addSize (insert mulSize (b.consClosed Iteration.separation (by decide) (by decide)))

theorem extraAt {P : HF.Formula 0} (h : closedAtInput P ∈ Ω) :
    Order.closed 12 P ∈ site Ω := by
  have k : closedAtInput P ∈ base Ω := .tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ h)))))
  exact .tail _ (Order.Compose.source (k:=11) (setupKept (collectionKept k)))

theorem available (Ω : List (HF.Formula 1)) : Steps (site (extra Ω)) progressSite := by
  have r := checks (extra Ω)
  exact ⟨siteData _,extraAt (.tail _ (.tail _ List.mem_cons_self)),r,setupNumbers r,
    Decide.Numericity.fromGround r.eq (setupSeparate _) (setupGround _).seed,
    extraAt List.mem_cons_self,extraAt (.tail _ List.mem_cons_self)⟩

/-- The three fixed sentences still requiring deductions on the forcing side. -/
structure Fixed (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  pair : AtEach Γ w (PureZFCore.sentence .pairing) (72*T)
  cycle : AtEach Γ w AddAdvance.noCycle (72*T)
  patch : AtEach Γ w AddAdvance.patchF (72*T)

private theorem small : ∀ u ∈ AddAdvance.premises, depth u ≤ 2^238 := by
  intro u h
  simp only [AddAdvance.premises,AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact of_decide_eq_true rfl

theorem advance {P : HF.Formula 0} (r : CheckRules Γ w) (v : Pf Γ (Force.valid w p) T)
    (a : Pf Γ (tr w p Fin.elim0 (PureZFCore.sentence .pairing)) (72*T)) (e : ForcedUnique.Equalities Γ w p (72*T))
    (c : Pf Γ (tr w p Fin.elim0 AddAdvance.noCycle) (72*T))
    (k : Pf Γ (tr w p Fin.elim0 AddAdvance.patchF) (72*T))
    (h : AddSeed.Pf AddAdvance.premises P d) : Pf Γ (tr w p Fin.elim0 P) (72*T+20*d) := by
  apply forceFromBound (cap:=2^238) (base:=3*T) (by decide) (by decide)
    (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
    h (by decide) small r.data.order v (fun i => i.elim0) _ (by decide)
  intro u i
  simp only [AddAdvance.premises,AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c
  · exact k
  · exact e.refl
  · exact e.symm
  · exact e.trans
  · exact e.mem
  · exact e.ext
  · exact a

theorem Fixed.update {P : HF.Formula 0} {e : Nat} (h : Fixed (site Ω) progressSite)
    (q : AddSeed.Pf AddAdvance.premises P d) (l : 72*T+20*d ≤ e) :
    AtEach (site Ω) progressSite P e := by
  intro m Δ f i p v
  have s := (setupNumbers (checks Ω)).map i
  have a := advance ((checks Ω).map i) v (h.pair i v)
    (ForcedUnique.equalities s.data s.closed v (by decide)) (h.cycle i v) (h.patch i v) q
  exact pad a l

theorem Fixed.seed {P : HF.Formula 0} (h : Fixed (site Ω) progressSite)
    (q : AddSeed.Pf AddSeed.theory P 820) :
    AtEach (site Ω) progressSite P (80*T) :=
  h.update (q.weaken (fun _ i => .tail _ (.tail _ i))) (by decide)

theorem combine (h : Fixed (site (extra Ω)) progressSite)
    (one : Uniqueness (site (extra Ω)) progressSite) :
    Equations (site (extra Ω)) progressSite := by
  have s := available Ω
  have add : Transfer (site (extra Ω)) progressSite symbols.add (90*T) :=
    s.sum (peelAdd s.ground s.separate) (h.seed AddSeed.add.initial)
      (h.update AddAdvance.pureAdvance (by decide))
  have mul : Transfer (site (extra Ω)) progressSite symbols.mul (96*T) :=
    s.product add (peelMul s.ground s.separate) (h.seed AddSeed.multiply.initial)
      (h.update MulAdvance.pureAdvance (by decide))
  intro B r σ a b
  refine Operation.equations (Ω:=extra Ω) ?_ mul one σ a b
  intro m Δ f i p σ τ v g q
  exact pad (add i v g q) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end

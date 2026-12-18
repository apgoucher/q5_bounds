import Q5Bounds.Q5.Lower.Frontend.CodeSearchAdjoinPatch
import Q5Bounds.Q5.Lower.Frontend.CodeSearchNoCycle
import Q5Bounds.Q5.Lower.Frontend.CodeSearchRowFacts

/-! # One name construction suffices for the two arithmetic inductions

Use the same translation of filtered adjunction for both operations.
The empty set used in ordinary pairing comes from the existing
inductive-set witness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open Patch (covers separate selected)
open AddAdvance (patch patched patchF)
variable {n d : Nat} {Γ : List (HF.Formula n)} {g v w p A q : Fin n}

def axiomsForBuild : List (HF.Formula 0) :=
  [sentence, NumberSetup.seed, Order.eqRefl, Order.eqSymm, Order.eqTrans,
    Order.eqMem, GroundMatrix.Equality.extF]

theorem pairing : Pf axiomsForBuild (PureZFCore.sentence .pairing) 3096 := by
  apply pair.supplyAll (e:=96) le_rfl
  intro u i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact get (.tail _ List.mem_cons_self)
  · exact ordinary.weaken fun _ h => by
      rcases List.mem_singleton.mp h with rfl
      exact List.mem_cons_self
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem update : Pf axiomsForBuild patchF 3861 := by
  apply graphUpdate.supplyAll (e:=3096) le_rfl
  intro u i
  simp only [AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact get List.mem_cons_self
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  · exact pairing

private theorem small : ∀ u ∈ axiomsForBuild, depth u ≤ 2^238 := by
  intro u i
  simp only [axiomsForBuild,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact of_decide_eq_true rfl

variable {Ω : List (HF.Formula 1)}

theorem translate {P : HF.Formula 0} (h : AtEach (site Ω) Force.progressSite sentence (64*Force.T))
    (a : Pf axiomsForBuild P d) (smallD : d ≤ 4000) :
    AtEach (site Ω) Force.progressSite P (72*Force.T) := by
  intro m Δ f i p v
  have c := (setupNumbers (checks Ω)).map i
  have e := ForcedUnique.equalities c.data c.closed v (h:=64*Force.T) (by decide)
  refine Force.pad (d:=64*Force.T+20*d) ?_ (by unfold Force.T; omega)
  apply Force.forceFromBound (cap:=2^238) (base:=3*Force.T) (by decide) (by decide)
    (Force.persistBound (by decide) (by decide)) (Force.dneBound (by decide) (by decide))
    a (by decide) small c.data.order v (fun i => i.elim0) _ (by decide)
  intro u k
  simp only [axiomsForBuild,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h i v
  · exact Force.pad (ForcedUnique.seed (collectionInputs (base Ω)) i p) (by decide)
  · exact e.refl
  · exact e.symm
  · exact e.trans
  · exact e.mem
  · exact e.ext

abbrev prepared (Ω : List (HF.Formula 1)) := input (NoCycle.augment Ω)

def Supply (Ω : List (HF.Formula 1)) :=
  AtEach (site (prepared Ω)) Force.progressSite sentence (64*Force.T)

theorem fixed (h : Supply Ω) : Fixed (site (prepared Ω)) Force.progressSite :=
  ⟨translate h pairing (by decide), NoCycle.ready Ω, translate h update (by decide)⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end

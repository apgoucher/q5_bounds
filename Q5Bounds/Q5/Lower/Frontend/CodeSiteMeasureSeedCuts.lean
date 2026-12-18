import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionDomain

/-! # Opening the old name domain and its images at the seed height

The allocator continues at height 320*T. Cut the proofs of the named
hypotheses into the continuation so their heights contribute by max.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (carrierF)
open Order.Compose (done Hit Goal ordOfReg level)
open Order.Compose.Joint.Ordinals (headClosed)
open Force (Pf T Site named get pad ap carry comp carryValid carryEdge tr edge)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded graphSlots)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private levelExists riseAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionDomain
open Prepared.Bearing.HeadSite.Five (names namesSize namesMap domainLaw nameDomain keptInitial)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {w : Site n} {U W M H L S x p R J : Fin n}

theorem withDomainCut (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M) (hi : Universe Γ (Upper.index α L) H W M)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ S, Domain Δ (f ∘ α) (f W) (f M) (f L) S → Pf Δ .bot d) :
    Pf Γ .bot (max d (2*T)+200) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := (headClosed (setupTheory Λ)).map e
  have paid : closedAtInput domainLaw ∈ site Ω := retained List.mem_cons_self
  have law : Order.closed n domainLaw ∈ Γ := k _ (setupKept (keptInitial paid))
  have data : FamilySite.Data Γ (targetSite α) W (α 9) L (α 11) M := hi.data
  have s := nameDomain data.low.ground (pad (ordOfReg data.low.reg) (by decide))
    (levelExists (α:=α) data.low) law
  let P := names 0 (α 9).succ
  let Q := Order.describes carrierF (α 3).succ (α 9).succ
  let Ξ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j := Force.addContext Ξ Q
  have a := comp i j
  have entryC := carry (comp e i) (Prepared.Bearing.HeadSite.facts _).sourceE
  rw [Line.rename_comp,SetArithmetic.two_map] at entryC
  have t : Domain (Q :: Ξ) ((id ∘ Fin.succ) ∘ α) W.succ M.succ L.succ 0 :=
    ⟨data.map a,get List.mem_cons_self,get (.tail _ List.mem_cons_self),carry a (riseAt e un)⟩
  have out : Pf Ξ .bot (max (d+2) T+1) := by
    apply (entryC.cut (go a 0 t)).enlarge _ le_rfl
    simp only [price,GraphKit.depth_rename,depth,Force.K]
    decide +kernel
  have h : price (ex P)+64 ≤ Force.K := by
    have small : depth P ≤ 460 := namesSize ..
    rw [price,GraphKit.depth_ex]
    unfold Force.K
    omega
  exact pad (s.exE (q:=.bot) out h (of_decide_eq_true rfl)) (by unfold T;omega)

theorem Domain.withImageCut (h : Domain Γ α W M L S)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (l : Inside Γ (targetSite α) L R T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ J, Pf Δ (.mem (f R) (f S)) 0 → Pf Δ (entry (f (α 5)) (f R) J) 0 →
        Pf Δ (named (targetSite (f ∘ α)) J) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (4*T)+200) := by
  let P := HF.Formula.mem R S
  let Ξ := P :: Γ
  let Q := entry (α 5).succ R.succ 0
  let Θ := Q :: Ξ.map (rename Fin.succ)
  let A := named (targetSite (Fin.succ ∘ α)) 0
  have i := Force.addContext Γ P
  have j := Order.added Q Ξ
  have k := Force.addContext Θ A
  have t := comp i j
  have z := comp t k
  have im := Measure.Pinned.namesImage e (x:=S) (pad h.namesAt (by decide))
  have down : Pf Γ (Measure.Pinned.downward (α 5)) 192 :=
    carry e (Measure.Pinned.downwardAt _)
  have yes : Pf Ξ (Measure.Pinned.image (α 5) R) (T+635+8) :=
    Measure.Pinned.Signed.belowImage (pad (Order.extra P down) (by decide))
      (Order.extra P im) (get List.mem_cons_self)
  have s' := h.map t
  have mem : Pf Θ (.mem R.succ S.succ) 0 :=
    carry j (get (u:=P) List.mem_cons_self)
  have l' : Pf Θ A (T+709) :=
    Measure.Pinned.namedAt (x:=R.succ) (z:=S.succ) (y:=0) (comp e t)
      (pad s'.namesAt (by decide)) (get List.mem_cons_self) (pad mem (by decide))
  have b := go z 0 (Order.extra A mem) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have out : Pf Θ .bot (max (d+2) (T+709)+1) := by
    apply (l'.cut b).enlarge _ le_rfl
    simp only [price,A,named,depth,Force.K]
    decide +kernel
  have r := yes.exE (q:=.bot) out (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  apply ((h.old l).cut r).enlarge _ (by unfold T; omega)
  simp only [price,depth,Force.K]
  decide +kernel

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end

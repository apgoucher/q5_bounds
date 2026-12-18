import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignVariable
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMember

/-! # Exporting internal answer evidence to a prescribed address

The assignment proof chooses its own output code. Uniqueness of the
three numerical pair operations lets the caller read that result at a
separately computed address, without fixing the chosen answer table.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.Unary.Alignment (takeBoth)
open Row.Rejection.Probe.Logic.Special.Alignment (withAddress)
open Row.MP.Witness.Reach.Pure (zeroUnique pairFunctional)
open private Row.Unary.Alignment.oneSame
  from Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignVariable
variable {h' r' w' : Fin n}

private theorem addressPair (A : Base Γ) (v : Pf Γ (.eq x i) d) (u : Pf Γ (.eq y j) e)
    (p : Pf Γ (pairF x y z) 24) (q : Pf Γ (pairF i j w) 24) :
    Pf Γ (.eq z w) (d+e+410000) := by
  let P := pairF x y z
  let Q := pairF i j w
  let R := HF.Formula.eq x i
  let S := HF.Formula.eq y j
  have B := A.map (Force.comp (Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q))
    (Force.comp (Force.addContext (Q::P::Γ) R) (Force.addContext (R::Q::P::Γ) S)))
  have t := pairFunctional (x:=x) (i:=i) (y:=y) (j:=j) (z:=z) (w:=w) (d:=0) B
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
  have k := (t.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof
    (extra R (extra Q (extra P u)))
  exact pad (((k.inlineProof (extra Q (extra P v))).inlineProof (extra P q)).inlineProof p)
    (by omega)

private theorem addressLabel (A : Base Γ) (hk : k ≤ 1)
    (p : Pf Γ (numeralF h k) 24) (q : Pf Γ (numeralF h' k) 24) :
    Pf Γ (.eq h h') 2000 := by
  let P := numeralF h k
  let Q := numeralF h' k
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q))
  have t : AddSeed.Pf (Q::P::Γ) (.eq h h') 1800 := by
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
    · exact AddSeed.pad (zeroUnique (x:=h) (y:=h') B
        (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)) (by decide)
    exact Row.Unary.Alignment.oneSame (x:=h) (y:=h') B.facts.data.basis.env
      (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  exact pad (((t.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof
    (extra P q)).inlineProof p) (by decide)

theorem addressSame (A : Base Γ) (hk : k ≤ 1)
    (left : Address Γ k i p a b h r w) (right : Address Γ k j p a b h' r' w') :
    Pf Γ (.eq i j) 1500000 := by
  have rfl' := Order.AtRank.refl (k:=K) (by decide) A.eq
  have e₁ := addressPair A (rfl' a) (rfl' b) left.inner right.inner
  have e₂ := addressPair A (rfl' p) e₁ left.middle right.middle
  have e₃ := addressLabel A hk left.label right.label
  exact pad (addressPair A e₃ e₂ left.outer right.outer) (by decide)

private theorem moveCan (A : Base Γ) (sg : depth good ≤ 1000)
    (eq : Pf Γ (.eq i j) 1500000) (ok : Pf Γ (can good i) 0) :
    Pf Γ (can good j) 2000000 := by
  have h : Order.AtRank.Agree K Γ (atSlot i) (atSlot j) 1500005 := by
    refine Fin.cases ?_ ?_
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.eq eq⟩
    intro u
    have v := Order.AtRank.refl (k:=K) (by decide) A.eq u
    exact ⟨pad v (by decide),pad v (by decide)⟩
  have sm := canSize sg (0 : Fin (n+1))
  have t := Order.AtRank.congr A.eq (can good (0 : Fin (n+1))) (by unfold K; omega)
    _ _ h (by decide)
  rw [renameCan,renameCan] at t
  exact pad (ap t ok) (by omega)

theorem canAtAddress (A : Base Γ) (sg : depth good ≤ 1000) (hk : k ≤ 1)
    (target : Address Γ k i p a b h r w) (ok : Pf Γ (CanHit good k p a b) d) :
    Pf Γ (can good i) (d+3000000) := by
  have sm := canSize sg i
  refine pad (takeBoth (d:=2000200) ok ((canHitSize sg hk ..).trans (by decide))
    (sm.trans (by decide)) ?_) (by omega)
  intro Θ e val idx
  rw [renameCan]
  refine withAddress idx hk ((canSize sg ..).trans (by decide)) ?_
  intro m Δ f u h' r' w' raw
  have z := Force.comp e u
  have v := carry u val
  rw [renameCan] at v ⊢
  exact moveCan (A.map z) sg (addressSame (A.map z) hk raw (target.map z)) v

theorem canAtIndex (A : Base Γ) (sg : depth good ≤ 1000) (hk : k ≤ 1)
    (target : Pf Γ (index k i p a b) 0) (ok : Pf Γ (CanHit good k p a b) d) :
    Pf Γ (can good i) (d+3000200) := by
  refine withAddress (d:=d+3000000) target hk ((canSize sg i).trans (by decide)) ?_
  intro m Δ f u h' r' w' raw
  have v := carry u ok
  rw [canHitMap] at v
  rw [renameCan]
  exact canAtAddress (A.map u) sg hk raw v

theorem Point.can (A : Base Γ) (sg : depth good ≤ 1000) (pt : Point Γ x z o w y i)
    (ok : Pf Γ (CanHit good 1 x y o) d) :
    Pf Γ (can good i) (d+3000000) := by
  obtain ⟨_,_,target⟩ := pt.entry
  exact canAtAddress A sg (by decide) target ok

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end

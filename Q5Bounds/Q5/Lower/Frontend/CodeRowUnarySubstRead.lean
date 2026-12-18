import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstUse
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounterSub

/-! # Joint use of the two required substitution rows

Vector validity produces a new assignment in the live universe.
Apply the formula comparison at depth zero to that same assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Strong (Pf pad get carry fit ap room bind)
open MP (sat satDepth satMap)
open Propositional (law)
open Recognize (site)
open Row.Rejection (lookupBase liveAssignment additional)
open Row.Rejection.Probe.Logic (Paid)
open Rejection.Probe.Logic.Special.Alignment (zeroBound)
open Alignment (takeBoth reassignSize reassignMap)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Weaken.same from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeaken

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U V T D N v i a w t s x y z g : Fin n} {formula : Bool}

open DecoderArithmetic (done) in
theorem atDepthZero (E : Order.EqEnv Γ) (aliasEq : Pf Γ (.eq V U) 145)
    (ez : Pf Γ (empty z) 0) (live : Pf Γ (.mem t U) 8192)
    (h : Pf Γ (compare true U T D N v z x y) d) (w : Pf Γ (valid U T N v) e) :
    Pf Γ (reassign U D V x y t) (max d e + 10000) := by
  let R := andF (settled U.succ T.succ N.succ v.succ 0 t.succ) (.mem 0 U.succ)
  let Δ := R :: Γ.map (rename Fin.succ)
  have tR : depth (ex R) ≤ 189 := assignSize U T N v t
  have r : Pf Δ R 0 := get List.mem_cons_self
  have ss := fit (show depth R ≤ 4000 by rw [depth_ex] at tR; omega)
  have l := r.right ss
  have m := (done (r.left ss)).and ((done l).and ((done (Strong.raise R live)).and
    (done (zeroBound (z:=z.succ) (Strong.raise R ez) T.succ 0 t.succ))))
  have a₀ : Pf Δ (aligned U.succ T.succ N.succ v.succ z.succ 0 t.succ) 8264 :=
    m (fit ((alignedSize U.succ T.succ N.succ v.succ z.succ 0 t.succ).trans (by decide)))
  have p := Strong.raise R h
  rw [compareMap] at p
  have b := compareUse p a₀
  change Pf Δ (law (sat U.succ D.succ x.succ 0)
    (sat U.succ D.succ y.succ t.succ)) _ at b
  have g := b.left (fit (by simp only [depth_and,depth,satDepth]; decide))
  have k := E.map (bind Γ R)
  have l' := ap (Order.AtRank.mem (by decide) k (Order.AtRank.refl (by decide) k 0)
    (Order.AtRank.symm (by decide) k (Strong.raise R aliasEq))) l
  have sz := reassignSize U D V x y t
  have out : Pf Δ (rename Fin.succ (reassign U D V x y t)) (max d 8264+10+24+24+12) := by
    rw [reassignMap]
    apply Deriv.exI 0 _ (fit ((reassignSize U.succ D.succ V.succ x.succ y.succ t.succ).trans (by decide)))
    rw [Line.rename_and,rename,rename,satMap,satMap]
    apply pad (l'.andI g (fit (by simp only [depth_and,depth,satDepth]; decide)))
    omega
  exact pad ((validAt w live).exE (p:=R) (q:=reassign U D V x y t) out
    (room (tR.trans (by decide))) (room (sz.trans (by decide)))) (by omega)

def AtZero : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 23 → Fin n} {c z}, Data Γ f c →
    Paid Γ additional → Pf Γ (number z) 0 → Pf Γ (empty z) 0 →
    Pf Γ (compare true (f (loc (site 2))) (f (loc (site 4))) (f (loc (site 3)))
      (f 1) (f 5) z (f 0) (f (loc 10))) (2^239+2^238) ∧
    Pf Γ (valid (f (loc (site 2))) (f (loc (site 4))) (f 1) (f 5)) (2^239+2^238)

theorem AtZero.rows (r : AtZero) : Rows := by
  refine atHeader ?_
  intro n Γ f c h fees
  have e := Force.comp toRow h.ctx
  have A := lookupBase.map e
  have zero := (DecoderArithmetic.Values.zero A.facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine pad (takeBoth (d:=2^239+2^238+10000) zero (of_decide_eq_true rfl)
    ((reassignSize ..).trans (by decide)) ?_) (by decide)
  intro Δ j nz ez
  obtain ⟨q,w⟩ := r (h.map j) (fees.map j) nz ez
  rw [reassignMap]
  exact atDepthZero (A.map j).eq (carry (Force.comp e j) Weaken.same) ez
    (carry (Force.comp e j) liveAssignment) q w

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end

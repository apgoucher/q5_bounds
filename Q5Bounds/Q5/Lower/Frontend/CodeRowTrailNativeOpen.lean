import Q5Bounds.Q5.Lower.Frontend.CodeRowReportReduction
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachProduct

/-! # Opening the line's own path

The decoder names the root twice. Transfer reachability to the input
root once and then open the three guarded parameters. Cut the numerical
guards into the context so the smaller arithmetic calculus can use them.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_rename depth_and)
open Strong (Pf K ap extra get pad bind carry fit room)
open MP.Witness (link linkSmall)
open MP.Witness.Reach (same)
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_number Line.rename_num Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i t l M D k v x y : Fin n} {Q : HF.Formula n}

open MP.Witness.Reach (Base matrix matrixSize reachSize exactReach)
open DecoderArithmetic.Path (point)
open Definable (pairAt reach)
variable {X r r' h w : Fin n} {P : HF.Formula n}

private theorem rootPath (A : Base Γ) (a : Probe.LineData Γ X r r' i h k v) :
    Pf Γ (pairAt reach r i) 25000 := by
  have eq : Pf Γ (.eq r' r) 0 := a.matchRoot.enlarge (by decide) le_rfl
  have g : Order.AtRank.Agree Strong.K Γ (two r' i) (two r i) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0))
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.eq eq⟩
    · have u := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq i
      exact ⟨pad u (by decide),pad u (by decide)⟩
  have b := reachSize (0 : Fin 2) 1
  have t := Order.AtRank.congr A.eq (pairAt reach 0 1) (by unfold Strong.K; omega)
    _ _ g (by decide)
  rw [Children.renamePairAt,Children.renamePairAt] at t
  exact pad (ap t (a.path.enlarge (by decide) le_rfl)) (by omega)

private theorem openParameter {B : HF.Formula (n+1)} (h : Pf Γ (guard B) e)
    (small : depth (guard B) ≤ 2000) (size : depth P ≤ 2^245)
    (body : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → Pf Δ B 24 → Pf Δ (rename Fin.succ P) d) :
    Pf Γ P (max e d + 72) := by
  let N := number (0 : Fin (n+1))
  let T := andF N B
  let Θ := T :: Γ.map (rename Fin.succ)
  have t : Pf Θ T 0 := get List.mem_cons_self
  have c : price T ≤ Strong.K := by
    rw [DecoderArithmetic.Path.guard,depth_ex] at small
    exact fit (by unfold T N; omega)
  have a := body (Force.comp (bind Γ T) (Force.addContext Θ N))
    (AddSeed.get List.mem_cons_self) (extra N (t.right c))
  exact pad (Deriv.exE (p:=T) (q:=P) h (a.inlineProof (t.left c))
    (Strong.room (small.trans (by decide))) (by unfold price Strong.K; omega)) (by omega)

set_option maxHeartbeats 4000000 in
private theorem originAndLaw (t : Pf Γ (matrix r i l M w) 24) :
    Pf Γ (DecoderArithmetic.Path.point r l M w) 96 ∧ Pf Γ (MP.Witness.Reach.step i l M w) 96 := by
  have s := matrixSize r i l M w
  have a := t.right (fit (s.trans (by decide)))
  rw [matrix,depth_and,depth_and,depth_and] at s
  have b : price (andF (DecoderArithmetic.Path.point r l M w) (andF (DecoderArithmetic.Path.point i l M w)
      (MP.Witness.Reach.step i l M w))) ≤ Strong.K := by
    apply fit
    rw [depth_and,depth_and]; omega
  have c : price (andF (DecoderArithmetic.Path.point i l M w) (MP.Witness.Reach.step i l M w)) ≤ Strong.K := by
    apply fit
    rw [depth_and]; omega
  exact ⟨pad (a.left b) (by decide),(a.right b).right c⟩

theorem openPath (A : Base Γ) (a : Probe.LineData Γ X r r' i h k v) (s : depth P ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l M w, AddSeed.Pf Δ (number l) 0 → AddSeed.Pf Δ (number M) 0 →
        AddSeed.Pf Δ (number w) 0 → Pf Δ (DecoderArithmetic.Path.point (f r) l M w) 96 →
        Pf Δ (MP.Witness.Reach.step (f i) l M w) 96 → Pf Δ (rename f P) d) :
    Pf Γ P (d+2^230) := by
  have path := rootPath A a
  have small := reachSize r i
  rw [exactReach] at path small
  have inside {n} {b : HF.Formula (n+1)} (t : depth (guard b) ≤ 2000) : depth b ≤ 2000 := by
    rw [DecoderArithmetic.Path.guard,depth_ex,depth_and] at t
    omega
  have left := inside small
  have right := inside left
  refine pad (openParameter (d:=max 24 (max 24 d+72)+72) path small s ?_) (by omega)
  intro Δ g nl p
  refine openParameter (d:=max 24 d+72) p left (by rwa [depth_rename]) ?_
  intro Θ j nM q
  refine openParameter (d:=d) q right (by rwa [depth_rename,depth_rename]) ?_
  intro Λ u nw t
  obtain ⟨mark,law⟩ := originAndLaw t
  rw [Line.rename_comp,Line.rename_comp]
  exact body (Force.comp g (Force.comp j u)) 2 1 0
    (DecoderArithmetic.Values.num (Force.comp j u) nl)
    (DecoderArithmetic.Values.num u nM) nw mark law

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end

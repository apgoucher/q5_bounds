import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumeric
import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagOpen
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGrowth
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermZero

/-! # Domain guards supplied by the assignment row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {T σ r x y j u w : Fin n} {good : HF.Formula 1} {Q : HF.Formula n}

open HistoryAgreement.Graph (Ground)
open GuardRewrite (lift)
open Strong (fit room)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem projectExist {p : HF.Formula (n+1)} (sz : depth p ≤ 1500)
    (w : Pf (p::lift Γ) (.mem x.succ U.succ) d) :
    Pf (ex p::Γ) (.mem x U) (d+48) := by
  have v : Pf (ex p::Γ) (ex p) 0 := get List.mem_cons_self
  have r : Pf (p :: lift (ex p::Γ)) (.mem x.succ U.succ) d := by
    apply w.weaken
    intro u hu
    rcases List.mem_cons.mp hu with rfl | a
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ a)
  exact pad (v.exE (q:=.mem x U) r (room (by rw [depth_ex]; omega))
    (of_decide_eq_true rfl)) (by omega)

open Source.Forcing.Arithmetic.Test (tagged pairF)

private theorem tagNum (h : Pf Γ (tagged 0 x i) d) :
    Pf Γ (number x) (max d 2100+48) := by
  refine Row.MP.Tag.openTag (p:=number x) (e:=2100) (by decide) h
    (of_decide_eq_true rfl) ?_
  intro m Δ g j t _ q
  have k := Row.MP.Witness.Reach.Grow.outputGuard (Γ:=pairF t (g i) (g x) :: Δ)
    (x:=t) (y:=g i) (z:=g x) (AddSeed.get List.mem_cons_self)
  exact pad ((k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof q) (by decide)

private theorem liveNum (g : Ground Γ U) (h : Pf Γ (number x) d) :
    Pf Γ (.mem x U) (d+513) := by
  have p := Force.addContext Γ (number x)
  have v := Row.Rejection.Term.inRegion (g.map p) (i:=x) (get List.mem_cons_self)
  exact v.inlineProof h

private theorem cutHead {p q : HF.Formula n} (v : Pf Γ (andF p q) d)
    (s : depth (andF p q) ≤ 1150) :
    Pf Γ p (d+24) ∧ Pf Γ q (d+24) ∧ depth q ≤ 1150 := by
  have k := fit (s.trans (by decide))
  exact ⟨v.left k,v.right k, by rw [depth_and] at s; omega⟩

theorem rowLive (g : Ground Γ U) (sg : depth good ≤ 1000)
    (v : Pf Γ (assignRow good T σ r a i u x y j) 0) :
    Pf Γ (.mem u U) 3000 ∧ Pf Γ (.mem x U) 3000 ∧
    Pf Γ (.mem y U) 3000 ∧ Pf Γ (.mem j U) 3000 := by
  obtain ⟨nu,h,r₁⟩ := cutHead v (assignRowSize sg ..)
  obtain ⟨nj,h,r₂⟩ := cutHead h r₁
  obtain ⟨_,h,r₃⟩ := cutHead h r₂
  obtain ⟨tx,h,r₄⟩ := cutHead h r₃
  obtain ⟨_,h,r₅⟩ := cutHead h r₄
  obtain ⟨ty,_⟩ := cutHead h r₅
  exact ⟨pad (liveNum g nu) (by decide),pad (liveNum g (tagNum tx)) (by decide),
    pad (liveNum g (tagNum ty)) (by decide),pad (liveNum g nj) (by decide)⟩
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end

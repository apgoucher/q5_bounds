import Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferenceSetup

/-! # Introducing and opening the witnesses for the order induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Unpair (before plusMap plusNumber left right splitAt)

theorem guards (a : Pf Γ (plus x i y) 48) :
    Pf Γ (number x) 512 ∧ Pf Γ (number i) 512 := by
  have z : Pf Γ (AddAdvance.graph x i y) 48 := a
  have r : price (AddAdvance.graph x i y) ≤ K := by rw [price,AddAdvance.graphDepth]; decide
  have t := (z.right r).left
    (by simp only [price,depth_and,AddAdvance.numDepth,AddAdvance.runDepth]; decide)
  exact ⟨pad (z.left r) (by decide),pad t (by decide)⟩

theorem emitSum (a : Pf Γ (plus x i y) d) (b : Pf Γ (before x y) d) :
    Pf Γ (sum x i) (d+36) := by
  have g : Build Γ (sum x i) K (d+36) := by
    apply Build.one (d:=d+24) y
    rw [Line.rename_and,Line.rename_plus]
    exact fun h => ((done a).and (done b) h).enlarge le_rfl (by omega)
  exact g (fit ((sumSize ..).trans (by decide)))

theorem takeSum (a : Pf Γ (sum x i) d) (sm : depth p ≤ 200)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {y : Fin m}, Pf Δ (plus (f x) (f i) y) 24 → Pf Δ (before (f x) y) 24 →
      Pf Δ (rename f p) e) : Pf Γ p (max d e+48) := by
  let v := andF (plus x.succ i.succ 0) (before x.succ 0)
  have s := sumSize x i
  change depth (ex v) ≤ 100 at s
  rw [depth_ex] at s
  have t : Pf (v :: Γ.map (rename Fin.succ)) v 0 := get List.mem_cons_self
  have r : price v ≤ K := fit (by omega)
  exact a.exE (use (bind Γ v) (t.left r) (t.right r))
    (room ((sumSize ..).trans (by decide))) (room (sm.trans (by decide)))

theorem emitGap (ni : Pf Γ (number i) d) (s : Pf Γ (successor i t) d)
    (a : Pf Γ (plus x t y) d) : Pf Γ (gap x y) (d+72) := by
  have l : Build Γ (tail x y i) K (d+36) := by
    apply Build.one (d:=d+24) t
    rw [Line.rename_and,Line.rename_plus]
    exact fun h => ((done s).and (done a) h).enlarge le_rfl (by omega)
  have g : Build Γ (gap x y) K (d+72) := by
    apply Build.one (d:=d+60) i
    rw [Line.rename_and,Line.rename_number,tail,Line.rename_ex,Line.rename_and,Line.rename_plus]
    exact fun h => ((done ni).and l h).enlarge le_rfl (by omega)
  exact g (fit ((gapSize ..).trans (by decide)))

theorem takeGap (a : Pf Γ (gap x y) d) (sm : depth p ≤ 200)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {i t : Fin m}, Pf Δ (number i) 24 → Pf Δ (successor i t) 24 →
        Pf Δ (plus (f x) t (f y)) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 24 e+48)+48) := by
  let v := andF (number (0 : Fin (n+1))) (tail x.succ y.succ 0)
  let w := andF (successor (1 : Fin (n+2)) 0) (plus x.succ.succ 0 y.succ.succ)
  let Θ := v :: Γ.map (rename Fin.succ)
  have h : Pf Θ v 0 := get List.mem_cons_self
  have k : Pf (w :: Θ.map (rename Fin.succ)) w 0 := get List.mem_cons_self
  have s := gapSize x y
  change depth (ex (andF (number (0 : Fin (n+1))) (ex w))) ≤ 120 at s
  rw [depth_ex,depth_and,depth_ex] at s
  have r : price v ≤ K := by
    change price (andF (number (0 : Fin (n+1))) (ex w)) ≤ K
    apply fit
    rw [depth_and,depth_ex]
    omega
  have q : price w ≤ K := fit (by omega)
  have j := Force.comp (bind Γ v) (bind Θ w)
  have ni := num (bind Θ w) (h.left r)
  have u := use j (i:=1) (t:=0) ni (k.left q) (k.right q)
  have t := (h.right r).exE (p:=w) (q:=rename Fin.succ p) (e:=e)
    (by rw [Line.rename_comp];exact u) (room (by rw [depth_ex];omega))
    (room (by rw [depth_rename];omega))
  exact a.exE (p:=v) t (room ((gapSize ..).trans (by decide))) (room (sm.trans (by decide)))

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
end

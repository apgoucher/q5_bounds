import Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeSetup

/-! # Introducing and using adjacent sums

An adjacent pair of sums has two witnesses with a successor
relation between them. Opening the witnesses under an arbitrary
continuation keeps that relation available for the next step. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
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
open private Unpair.twoOpen Unpair.underTwo from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext
open GroundMatrix.Terms

theorem addPairMap (f : Fin n → Fin m) (x b i : Fin n) :
    rename f (addPair x b i) = addPair (f x) (f b) (f i) := by
  simp only [addPair,Line.rename_ex,addRows,Line.rename_and,Line.rename_plus]
  rfl

theorem addPointMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (addPoint x i) = addPoint (f x) (f i) := by
  rw [addPoint,rename,rename,addPairMap]
  rfl

theorem addTestAt (x i : Fin n) : Values.test (addPoint 1 0) x i = addPoint x i := by
  rw [Values.test,addPointMap]; rfl

theorem addEmit (l : Pf Γ (plus x i t) d) (a : Pf Γ (successor t u) d)
    (r : Pf Γ (plus b i u) d) : Pf Γ (addPair x b i) (d+72) := by
  have v : Build Γ (addPair x b i) K (d+72) := by
    refine Build.two (P:=addRows x.succ.succ b.succ.succ i.succ.succ 1 0) (d:=d+48) t u ?_
    rw [addRows,Line.rename_and,Line.rename_and,Line.rename_plus,Line.rename_plus]
    exact fun h => ((done l).and ((done a).and (done r)) h).enlarge le_rfl (by omega)
  exact v (fit ((addPairSize ..).trans (by decide)))

theorem takeAddPair (h : Pf Γ (addPair x b i) d)
    (sm : depth p ≤ 200)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {t u : Fin m}, Pf Δ (plus (f x) (f i) t) 48 →
        Pf Δ (successor t u) 48 → Pf Δ (plus (f b) (f i) u) 48 → Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 0 e+48)+48) := by
  let v := addRows x.succ.succ b.succ.succ i.succ.succ 1 0
  have d₀ := addPairSize x b i
  change depth (ex (ex v)) ≤ 200 at d₀
  rw [depth_ex,depth_ex] at d₀
  let Θ := ex v :: Γ.map (rename Fin.succ)
  have j := Unpair.underTwo Γ v
  have u : Pf (Unpair.twoOpen Γ v) v 0 := get List.mem_cons_self
  have r : price v ≤ K := fit (by omega)
  have h₁ := u.right r
  have s : price (andF (successor (1 : Fin (n+2)) 0) (plus b.succ.succ i.succ.succ 0)) ≤ K := by
    simp only [price,depth_and,AddAdvance.succDepth,Unpair.plusDepth]; decide
  have l := use j (t:=1) (u:=0) (pad (u.left r) (by decide)) (h₁.left s) (h₁.right s)
  have w : Pf Θ (ex v) 0 := get List.mem_cons_self
  have f := w.exE (q:=rename Fin.succ p) (e:=e) (by rw [Line.rename_comp];exact l)
    (room (by rw [depth_ex];omega)) (room (by rw [depth_rename];omega))
  exact h.exE (p:=ex v) f (room ((addPairSize ..).trans (by decide))) (room (sm.trans (by decide)))

theorem addSpecialize (h : Pf Γ (addPoint x i) d) (s : Pf Γ (successor x b) 24) :
    Pf Γ (addPair x b i) (max (d+2) 24+1) := by
  have l := addPairSize x.succ (0 : Fin (n+1)) i.succ
  have a := (h.allE b).enlarge (max_le le_rfl (show price (addPoint x i) ≤ K by
    rw [price,addPoint,depth,depth,AddAdvance.succDepth]
    unfold K GroundMatrix.Terms.Addition.cap
    omega)) le_rfl
  rw [rename,addPairMap] at a
  exact ap a s

theorem addClose (h : Pf (successor x.succ 0 :: Γ.map (rename Fin.succ))
    (addPair x.succ 0 i.succ) d) : Pf Γ (addPoint x i) (d+6) := by
  have l := addPairSize x.succ (0 : Fin (n+1)) i.succ
  apply h.impI.allI.enlarge _ le_rfl
  simp only [price,depth,AddAdvance.succDepth,K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end

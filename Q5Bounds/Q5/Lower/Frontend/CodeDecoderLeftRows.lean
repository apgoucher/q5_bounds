import Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext

/-! # Paired witnesses for multiplication by a successor
The induction parameter is x. Only after opening the predicate
do we take an arbitrary successor b of x. -/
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

def rows (x b i t u : Fin n) :=
  andF (prodF x i t) (andF (plus t i u) (prodF b i u))
def pair (x b i : Fin n) := ex (ex (rows x.succ.succ b.succ.succ i.succ.succ 1 0))
def point (x i : Fin n) :=
  HF.Formula.all (.imp (successor x.succ 0) (pair x.succ 0 i.succ))

theorem pairSize (x b i : Fin n) : depth (pair x b i) ≤ 200 := by
  simp only [pair,depth_ex,rows,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide

theorem pairMap (f : Fin n → Fin m) (x b i : Fin n) :
    rename f (pair x b i) = pair (f x) (f b) (f i) := by
  simp only [pair,Line.rename_ex,rows,Line.rename_and,Line.rename_plus,Line.rename_prod]
  rfl

theorem pointMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (point x i) = point (f x) (f i) := by
  rw [point,rename,rename,pairMap]
  rfl

theorem testAt (x i : Fin n) : Values.test (point 1 0) x i = point x i := by
  rw [Values.test,pointMap]; rfl

theorem emit (l : Pf Γ (prodF x i t) d) (a : Pf Γ (plus t i u) d)
    (r : Pf Γ (prodF b i u) d) : Pf Γ (pair x b i) (d+72) := by
  have v : Build Γ (pair x b i) K (d+72) := by
    refine Build.two (P:=rows x.succ.succ b.succ.succ i.succ.succ 1 0) (d:=d+48) t u ?_
    rw [rows,Line.rename_and,Line.rename_and,Line.rename_prod,Line.rename_plus,Line.rename_prod]
    exact fun h => ((done l).and ((done a).and (done r)) h).enlarge le_rfl (by omega)
  exact v (fit ((pairSize ..).trans (by decide)))

theorem takePair (h : Pf Γ (pair x b i) d)
    (sm : depth p ≤ 200)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {t u : Fin m}, Pf Δ (prodF (f x) (f i) t) 48 →
        Pf Δ (plus t (f i) u) 48 → Pf Δ (prodF (f b) (f i) u) 48 → Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 0 e+48)+48) := by
  let v := rows x.succ.succ b.succ.succ i.succ.succ 1 0
  have d₀ := pairSize x b i
  change depth (ex (ex v)) ≤ 200 at d₀
  rw [depth_ex,depth_ex] at d₀
  let Θ := ex v :: Γ.map (rename Fin.succ)
  have j := Unpair.underTwo Γ v
  have u : Pf (Unpair.twoOpen Γ v) v 0 := get List.mem_cons_self
  have r : price v ≤ K := fit (by omega)
  have h₁ := u.right r
  have s : price (andF (plus (1 : Fin (n+2)) i.succ.succ 0) (prodF b.succ.succ i.succ.succ 0)) ≤ K := by
    simp only [price,depth_and,Unpair.plusDepth,Unpair.prodDepth]; decide
  have l := use j (t:=1) (u:=0) (pad (u.left r) (by decide)) (h₁.left s) (h₁.right s)
  have w : Pf Θ (ex v) 0 := get List.mem_cons_self
  have f := w.exE (q:=rename Fin.succ p) (e:=e) (by rw [Line.rename_comp];exact l)
    (room (by rw [depth_ex];omega)) (room (by rw [depth_rename];omega))
  exact h.exE (p:=ex v) f (room ((pairSize ..).trans (by decide))) (room (sm.trans (by decide)))

theorem specialize (h : Pf Γ (point x i) d) (s : Pf Γ (successor x b) 24) :
    Pf Γ (pair x b i) (max (d+2) 24+1) := by
  have l := pairSize x.succ (0 : Fin (n+1)) i.succ
  have a := (h.allE b).enlarge (max_le le_rfl (show price (point x i) ≤ K by
    rw [price,point,depth,depth,AddAdvance.succDepth]
    unfold K GroundMatrix.Terms.Addition.cap
    omega)) le_rfl
  rw [rename,pairMap] at a
  exact ap a s

theorem close (h : Pf (successor x.succ 0 :: Γ.map (rename Fin.succ))
    (pair x.succ 0 i.succ) d) : Pf Γ (point x i) (d+6) := by
  have l := pairSize x.succ (0 : Fin (n+1)) i.succ
  apply h.impI.allI.enlarge _ le_rfl
  simp only [price,depth,AddAdvance.succDepth,K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
